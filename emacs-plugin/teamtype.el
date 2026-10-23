;; SPDX-FileCopyrightText: 2025 blinry <mail@blinry.org>
;; SPDX-FileCopyrightText: 2025 zormit <nt4u@kpvn.de>
;;
;; SPDX-License-Identifier: AGPL-3.0-or-later

(require 'jsonrpc)
(require 'cl-lib)

;;; Client Management

;; Registry of active clients. Each client is a plist with:
;; :root-dir - the root directory containing .teamtype
;; :process - the teamtype client process
;; :connection - the JSON-RPC connection
;; :files - hash table mapping file paths to file state
(defvar teamtype--clients nil
  "List of active Teamtype clients.")

;;; File State (buffer-local variables)

(defvar-local teamtype--editor-revision 0
  "Number of operations this editor has made to the current buffer.")

(defvar-local teamtype--daemon-revision 0
  "Number of operations received from the daemon for the current buffer.")

(defvar-local teamtype--client nil
  "The teamtype client associated with this buffer.")

(defvar-local teamtype--ignore-changes nil
  "When non-nil, buffer changes are ignored and not sent to daemon.")

;;; Utility Functions

(defun teamtype--find-root (file)
  "Find the root directory containing .teamtype for FILE."
  (locate-dominating-file file ".teamtype"))

(defun teamtype--line-col-to-pos (line col)
  "Convert zero-based LINE and character COL to buffer position."
  (save-excursion
    (goto-char (point-min))
    (forward-line line)
    (+ (line-beginning-position) col)))

(defun teamtype--pos-to-line-col (pos)
  "Convert buffer POS to zero-based line and character position.
Returns a cons (LINE . CHARACTER)."
  (save-excursion
    (goto-char pos)
    (cons (- (line-number-at-pos) 1)
          (- pos (line-beginning-position)))))

(defun teamtype--buffer-content ()
  "Get the entire buffer content as a string."
  (buffer-substring-no-properties (point-min) (point-max)))

(defun teamtype--uri-to-path (uri)
  (url-unhex-string
    (substring uri 7))) ; Remove the 'file://' from the URI. TODO: Make more stable?

(defun teamtype--path-to-uri (path)
  (url-encode-url
    (concat "file://" path)))

;;; Client Management

(defun teamtype--find-or-create-client (root-dir)
  "Find or create a Teamtype client for ROOT-DIR."
  ;; Look for existing client for this root directory.
  (let ((client (cl-find-if (lambda (c) (string= (plist-get c :root-dir) root-dir))
                            teamtype--clients)))
    (or client
        (teamtype--create-client root-dir))))

(defun teamtype--create-client (root-dir)
  "Create a new Teamtype client for ROOT-DIR."
  (let* ((default-directory root-dir) ; Set working directory for the process.
         (process-name (format "teamtype-%s" root-dir))
         (process (make-process
                   :name process-name
                   :buffer nil ; Do not append output of this process to any buffer.
                   :command '("teamtype" "client")
                   :connection-type 'pipe
                   :noquery t))
         (connection (make-instance 'jsonrpc-process-connection
                                    :process process
                                    :notification-dispatcher #'teamtype--handle-notification
                                    :on-shutdown `(lambda (_conn)
                                                    (teamtype--daemon-lost ,root-dir))))
         (client (list :root-dir root-dir
                       :process process
                       :connection connection
                       :files (make-hash-table :test 'equal))))
    (push client teamtype--clients)
    (message "Connected to Teamtype daemon in %s" root-dir)
    client))

(defun teamtype--daemon-lost (root-dir)
  "Tell the user the daemon for ROOT-DIR is gone and stop edits that would not be shared."
  (setq teamtype--clients
        (cl-remove-if (lambda (c) (string= (plist-get c :root-dir) root-dir)) teamtype--clients))
  (dolist (buffer (buffer-list))
    (with-current-buffer buffer
      (when (and teamtype--client (string= (plist-get teamtype--client :root-dir) root-dir))
        (setq-local teamtype--client nil)
        (setq buffer-read-only t))))
  (message "Connection to Teamtype daemon in %s lost. Restart the daemon, then reopen the files." root-dir))

;;; File Operations

(defun teamtype--file-opened ()
  "Handle opening a file in a Teamtype-enabled directory."
  (when buffer-file-name
    (let ((root-dir (teamtype--find-root buffer-file-name)))
      (when root-dir
        (let ((client (teamtype--find-or-create-client root-dir)))
          (teamtype--open-file client buffer-file-name))))))

(defun teamtype--open-file (client filepath)
  "Open FILEPATH with CLIENT."
  ;; Lock files (`.#name`) in the shared directory would be synced as files.
  (setq-local create-lockfiles nil)
  (setq-local teamtype--client client)
  (setq-local teamtype--editor-revision 0)
  (setq-local teamtype--daemon-revision 0)

  (let* ((uri (teamtype--path-to-uri filepath))
         (content (teamtype--buffer-content))
         (connection (plist-get client :connection))
         (process (plist-get client :process)))

    ;; Requests must not block: a blocking `jsonrpc-request' returns at the response and leaves
    ;; an edit notification that follows it unread until the daemon sends more data.
    (teamtype--track-changes)
    (jsonrpc-async-request
     connection 'open `(:uri ,uri :content ,content :diskSync t)
     ;; This file is dynamically bound, so the callbacks get `filepath' by backquote.
     :success-fn `(lambda (result)
                    (when-let ((buffer (find-buffer-visiting ,filepath)))
                      (with-current-buffer buffer
                        (setq-local teamtype--disk-sync (equal result "success:diskSync"))))
                    (message "Teamtype: tracking %s" ,filepath))
     :error-fn `(lambda (err)
                  (message "Teamtype error opening file: %S" err)
                  (when-let ((buffer (find-buffer-visiting ,filepath)))
                    (with-current-buffer buffer
                      (setq-local teamtype--client nil)))))))

(defun teamtype--close-file ()
  "Close the current file in Teamtype."
  (when (and teamtype--client buffer-file-name)
    (let* ((uri (teamtype--path-to-uri buffer-file-name))
           (connection (plist-get teamtype--client :connection)))
      (jsonrpc-notify connection 'close `(:uri ,uri))
      (setq-local teamtype--client nil))))

;;; Change Tracking

(defvar-local teamtype--start-pos nil)
(defvar-local teamtype--end-pos nil)

(defun teamtype--before-change (beg end)
  "Store the changed region."
  (unless teamtype--ignore-changes
    (setq-local teamtype--start-pos (teamtype--pos-to-line-col beg))
    (setq-local teamtype--end-pos (teamtype--pos-to-line-col end))))

(defun teamtype--after-change (beg end _len)
  "Send the change to the daemon after a buffer modification."
  (unless teamtype--ignore-changes
    (when teamtype--client
      (let* ((new-text (buffer-substring-no-properties beg end))
             (uri (teamtype--path-to-uri buffer-file-name))
             (delta `[(:range (:start (:line ,(car teamtype--start-pos)
                                       :character ,(cdr teamtype--start-pos))
                               :end (:line ,(car teamtype--end-pos)
                                       :character ,(cdr teamtype--end-pos)))
                       :replacement ,new-text)])
             (connection (plist-get teamtype--client :connection)))

        (setq-local teamtype--editor-revision (1+ teamtype--editor-revision))

        (jsonrpc-async-request
         connection 'edit
         `(:uri ,uri :revision ,teamtype--daemon-revision :delta ,delta)
         ;; The default success callback fails on the daemon's string result.
         :success-fn #'ignore
         :error-fn (lambda (err) (message "Teamtype edit rejected: %S" err)))))))

(defun teamtype--track-changes ()
  "Start tracking changes for the current buffer."
  (add-hook 'before-change-functions #'teamtype--before-change nil t)
  (add-hook 'after-change-functions #'teamtype--after-change nil t))

;;; Protocol Message Handlers

(defun teamtype--handle-notification (_conn method params)
  "Handle JSON-RPC notifications from daemon."
  (cond
   ((string= method "edit")
    (teamtype--handle-edit-notification params))
   (t
    (message "Unknown teamtype notification: %s" method))))

(defun teamtype--handle-edit-notification (params)
  "Handle an 'edit' notification from the daemon."
  (let* ((uri (plist-get params :uri))
         (revision (plist-get params :revision))
         (delta (plist-get params :delta))
         (filepath (teamtype--uri-to-path uri))
         (buffer (find-buffer-visiting filepath)))

    (when buffer
      (with-current-buffer buffer
        ;; Only apply if revision matches our editor revision
        (when (= revision teamtype--editor-revision)
          (teamtype--apply-delta delta)
          (setq-local teamtype--daemon-revision (1+ teamtype--daemon-revision)))))))

(defun teamtype--apply-delta (delta)
  "Apply DELTA to the current buffer.
Edits are sorted by position (descending) before applying, so that
later edits don't invalidate positions of earlier edits."
  (setq-local teamtype--ignore-changes t)
  ;; An error while applying must not leave local edits ignored for good.
  (unwind-protect
      (save-excursion
        ;; Convert all changes to buffer positions.
        (let ((changes-with-positions
               (mapcar (lambda (change)
                         (let* ((range (plist-get change :range))
                                (replacement (plist-get change :replacement))
                                (start-info (plist-get range :start))
                                (end-info (plist-get range :end))
                                (start-line (plist-get start-info :line))
                                (start-char (plist-get start-info :character))
                                (end-line (plist-get end-info :line))
                                (end-char (plist-get end-info :character))
                                (beg (teamtype--line-col-to-pos start-line start-char))
                                (end (teamtype--line-col-to-pos end-line end-char)))
                           (list beg end replacement)))
                       (append delta nil)))) ; Convert vector to list.
          ;; Sort by start position descending, then by end position descending.
          (setq changes-with-positions
                (sort changes-with-positions
                      (lambda (a b)
                        (or (> (car a) (car b))
                            (and (= (car a) (car b))
                                 (> (cadr a) (cadr b)))))))
          ;; Apply changes in descending order (from end to beginning).
          (dolist (change changes-with-positions)
            (let ((beg (car change))
                  (end (cadr change))
                  (replacement (caddr change)))
              (delete-region beg end)
              (goto-char beg)
              (insert replacement)))))
    (setq-local teamtype--ignore-changes nil)))

;;; User Interface Modifications

(defun teamtype--prevent-prompt-when-file-changes-on-disk ()
  "Disables the supersession check, which is coming up because the daemon writes to disk."
  (defun teamtype--suppress-supersession-check (original-fn &rest args)
  "Suppress supersession checks for teamtype-controlled buffers."
  (if teamtype--client
      nil ; Return nil = don't prompt, proceed with edit.
      (apply original-fn args)))

  (advice-add 'ask-user-about-supersession-threat :around
              #'teamtype--suppress-supersession-check))

;;; Setup

(defvar-local teamtype--disk-sync nil
  "Whether the daemon acknowledged the disk synchronization capability.")

(defun teamtype--before-save (&rest _args)
  "Identify this buffer's save before its bytes reach the file watcher."
  (when (and teamtype--disk-sync teamtype--client buffer-file-name (buffer-modified-p))
    (condition-case nil
        (progn
          (jsonrpc-request (plist-get teamtype--client :connection) 'saving
                           `(:uri ,(teamtype--path-to-uri buffer-file-name)) :timeout 1)
          (set-visited-file-modtime))
      (error nil))))

(defun teamtype--after-save ()
  "Identify the bytes just saved before processing subsequent outside writes."
  (when (and teamtype--disk-sync teamtype--client buffer-file-name)
    (condition-case nil
        (jsonrpc-notify (plist-get teamtype--client :connection) 'saved
                        `(:uri ,(teamtype--path-to-uri buffer-file-name)
                          :content ,(decode-coding-string
                                     (encode-coding-string (teamtype--buffer-content) buffer-file-coding-system)
                                     'utf-8-unix)))
      (error nil))))

(defun teamtype--save (original &rest args)
  "Report failed and cancelled native saves without changing the disk baseline."
  (let ((completed nil))
    (unwind-protect
        (prog1 (apply original args)
          (setq completed (not (buffer-modified-p))))
      (when (and (not completed) teamtype--disk-sync teamtype--client buffer-file-name)
        (condition-case nil
            (jsonrpc-notify (plist-get teamtype--client :connection) 'saveAborted
                            `(:uri ,(teamtype--path-to-uri buffer-file-name)))
          (error nil))))))

(defun teamtype--setup ()
  "Set up Teamtype for the current Emacs session."
  (add-hook 'find-file-hook #'teamtype--file-opened)
  (add-hook 'kill-buffer-hook #'teamtype--close-file)
  (advice-add 'basic-save-buffer :before #'teamtype--before-save)
  (advice-add 'basic-save-buffer :around #'teamtype--save)
  (add-hook 'after-save-hook #'teamtype--after-save)
  (teamtype--prevent-prompt-when-file-changes-on-disk))
(teamtype--setup)

(provide 'teamtype)
