;;; teamtypev.el --- edit shared files together  -*- lexical-binding: nil -*-
;; Written for dynamic binding.  Emacs 31 warns about a file that does not say which it wants.
;;
;; SPDX-FileCopyrightText: 2025 blinry <mail@blinry.org>
;; SPDX-FileCopyrightText: 2025 zormit <nt4u@kpvn.de>
;;
;; SPDX-License-Identifier: AGPL-3.0-or-later

(require 'jsonrpc)
(require 'cl-lib)

;;; Client Management

;; Registry of active clients. Each client is a plist with:
;; :root-dir - the root directory containing .teamtypev
;; :process - the teamtypev client process
;; :connection - the JSON-RPC connection
;; :files - hash table mapping file paths to file state
;; 🧑 "Treat us as a separate project."
(defvar teamtypev--clients nil
  "List of active TeamTypeV clients.")

;;; File State (buffer-local variables)

(defvar-local teamtypev--editor-revision 0
  "Number of operations this editor has made to the current buffer.")

(defvar-local teamtypev--daemon-revision 0
  "Number of operations received from the daemon for the current buffer.")

(defvar-local teamtypev--client nil
  "The teamtypev client associated with this buffer.")

(defvar-local teamtypev--file nil
  "The file of the session, which `buffer-file-name' no longer names after a rename.")

(defvar-local teamtypev--shared nil
  "Whether native writes are forbidden for this buffer.")

(defvar-local teamtypev--synced nil
  "Non-nil once the daemon acknowledged `open' for this buffer in the session.
Edits from the daemon are applied only then: before, or after a close,
they belong to another session.")

(defvar-local teamtypev--session nil
  "A fresh object per `open' request.
It tells the answer to an old request from the answer to the current one.")

(defvar-local teamtypev--shadow nil
  "The text of the buffer as the daemon knows it.
That is the content sent at open, with every edit sent or received since
applied.  Local changes are computed against it.")

(defvar-local teamtypev--ignore-changes nil
  "When non-nil, buffer changes are ignored and not sent to daemon.")

(defvar-local teamtypev--failures 0
  "Number of edits from the daemon that failed to apply in a row.")

(defvar-local teamtypev--confirmed nil
  "The last text that the daemon is known to know: it acknowledged it, or edited it since.")

(defvar-local teamtypev--recovering nil
  "Non-nil from the reopening after a rejected edit until the daemon accepts an edit.")

;; A change of major mode kills the other local variables; the buffer stays shared.
(dolist (variable '(teamtypev--editor-revision teamtypev--daemon-revision teamtypev--client
                    teamtypev--shared teamtypev--synced teamtypev--session teamtypev--shadow
                    teamtypev--ignore-changes teamtypev--failures teamtypev--confirmed
                    teamtypev--recovering teamtypev--file))
  (put variable 'permanent-local t))

;;; Utility Functions

(defun teamtypev--find-root (file)
  "Find the root directory containing .teamtypev for FILE."
  (locate-dominating-file file ".teamtypev"))

(defun teamtypev--line-starts (text)
  "Vector of the offsets at which the lines of TEXT start."
  (let ((starts (list 0))
        (at 0))
    (while (setq at (string-search "\n" text at))
      (push (setq at (1+ at)) starts))
    (vconcat (nreverse starts))))

(defun teamtypev--line-col-to-offset (text line col &optional starts)
  "Offset in TEXT of zero-based LINE and character COL, or nil.
Like the daemon: lines end at newline characters, COL may be at most the line length, and a
final empty line exists only after a final newline.
STARTS, if given, is `teamtypev--line-starts' of TEXT, to look up many positions."
  (let ((starts (or starts (teamtypev--line-starts text))))
    (when (and (integerp line) (integerp col) (< -1 line (length starts)) (>= col 0))
      (let ((bol (aref starts line))
            (eol (if (< (1+ line) (length starts)) (1- (aref starts (1+ line))) (length text))))
        (when (<= col (- eol bol))
          (+ bol col))))))

;; The daemon shares the file's text. Emacs takes the CR of CRLF line ends and the byte order mark
;; out of the buffer, so these convert between the two.
(defun teamtypev--crlf-p ()
  "Whether the buffer's file has CRLF line ends."
  (eql (coding-system-eol-type buffer-file-coding-system) 1))

(defun teamtypev--bom ()
  "The byte order mark that the buffer's file starts with."
  (if (eq (coding-system-get buffer-file-coding-system :bom) t) "\ufeff" ""))

(defun teamtypev--to-shared (text)
  "The shared text of the buffer text TEXT."
  (concat (teamtypev--bom)
          (if (teamtypev--crlf-p) (replace-regexp-in-string "\n" "\r\n" text t t) text)))

(defun teamtypev--from-shared (text)
  "The buffer text of the shared text TEXT."
  (let ((text (string-remove-prefix (teamtypev--bom) text)))
    (if (teamtypev--crlf-p) (replace-regexp-in-string "\r\n" "\n" text t t) text)))

(defun teamtypev--advance (line col text)
  "Zero-based (LINE . CHARACTER) reached by starting at LINE and COL and passing over TEXT."
  (let ((last-newline (cl-position ?\n text :from-end t)))
    (if last-newline
        (cons (+ line (cl-count ?\n text))
              (- (length text) last-newline 1))
      (cons line (+ col (length text))))))

(defun teamtypev--offset-to-line-col (text offset)
  "Zero-based (LINE . CHARACTER) of the character OFFSET in TEXT."
  (teamtypev--advance 0 0 (substring text 0 offset)))

(defun teamtypev--buffer-content ()
  "The shared text of the whole buffer."
  (save-restriction
    (widen)
    (teamtypev--to-shared (buffer-substring-no-properties (point-min) (point-max)))))

;; `url-encode-url' keeps `#', `?' and `%' raw, which the daemon reads as fragment, query and escape.
(defun teamtypev--uri-to-path (uri)
  "Decode the UTF-8 percent-escapes of the `file://' URI URI into a path."
  (decode-coding-string (url-unhex-string (substring uri (length "file://"))) 'utf-8))

(defun teamtypev--path-to-uri (path)
  "Encode every path segment of PATH, so only `/' stays unescaped."
  (concat "file://" (mapconcat #'url-hexify-string (split-string path "/") "/")))

;;; Client Management

(defun teamtypev--find-or-create-client (root-dir)
  "Find or create a TeamTypeV client for ROOT-DIR."
  ;; Look for existing client for this root directory.
  (let ((client (cl-find-if (lambda (c) (string= (plist-get c :root-dir) root-dir))
                            teamtypev--clients)))
    (or client
        (teamtypev--create-client root-dir))))

(defun teamtypev--create-client (root-dir)
  "Create a new TeamTypeV client for ROOT-DIR."
  (let* ((default-directory root-dir) ; Set working directory for the process.
         (process-name (format "teamtypev-%s" root-dir))
         (process (make-process
                   :name process-name
                   :buffer nil ; Do not append output of this process to any buffer.
                   :command '("teamtypev" "client")
                   :connection-type 'pipe
                   :noquery t))
         (connection (make-instance 'jsonrpc-process-connection
                                    :process process
                                    :notification-dispatcher #'teamtypev--handle-notification
                                    :on-shutdown `(lambda (_conn)
                                                    (teamtypev--daemon-lost ,root-dir))))
         (client (list :root-dir root-dir
                       :process process
                       :connection connection
                       :files (make-hash-table :test 'equal))))
    (push client teamtypev--clients)
    (message "Connected to TeamTypeV daemon in %s" root-dir)
    client))

(defun teamtypev--connection-ended-p ()
  "Whether the connection of the current buffer's client has ended.
jsonrpc.el then first reports an error of its own for each unanswered request; after that,
`teamtypev--daemon-lost' does what is needed."
  (when-let ((process (plist-get teamtypev--client :process)))
    (not (process-live-p process))))

(defun teamtypev--daemon-lost (root-dir)
  "Tell the user the daemon for ROOT-DIR is gone and stop edits that would not be shared."
  (setq teamtypev--clients
        (cl-remove-if (lambda (c) (string= (plist-get c :root-dir) root-dir)) teamtypev--clients))
  (let (unconfirmed)
    (dolist (buffer (buffer-list))
      (with-current-buffer buffer
        (when (and teamtypev--client (string= (plist-get teamtypev--client :root-dir) root-dir))
          (unless (equal teamtypev--confirmed (teamtypev--buffer-content))
            (push (buffer-name) unconfirmed))
          (setq-local teamtypev--client nil)
          (setq buffer-read-only t))))
    (message "Connection to TeamTypeV daemon in %s lost. Restart the daemon, then reopen the files.%s" root-dir
             (if unconfirmed
                 (format " What you typed last may be only in the buffer %s: copy it from there first."
                         (string-join unconfirmed ", "))
               ""))))

;;; File Operations

(defun teamtypev--file-opened ()
  "Handle opening a file in a TeamTypeV-enabled directory."
  (when buffer-file-name
    (let ((root-dir (teamtypev--find-root buffer-file-name)))
      (when root-dir
        (let ((client (teamtypev--find-or-create-client root-dir)))
          (teamtypev--open-file client buffer-file-name))))))

(defun teamtypev--protect-files ()
  "Keep Emacs from writing lock, backup and auto-save files, or reverting, in a shared buffer."
  ;; Lock files (`.#name`) in the shared directory would be synced as files.
  (setq-local create-lockfiles nil)
  (setq-local backup-inhibited t)
  (auto-save-mode -1)
  (when (bound-and-true-p auto-revert-mode) (auto-revert-mode -1)))

(defun teamtypev--after-major-mode ()
  "Protect the files of a shared buffer and track its changes again, after its major mode changed."
  (when teamtypev--client
    (teamtypev--protect-files)
    ;; Changing the major mode clears it, and Emacs would then write the file itself.
    (add-hook 'write-contents-functions #'teamtypev--save nil t)
    (teamtypev--track-changes)))

(defun teamtypev--open-answered (filepath session)
  "Handle the daemon's answer to the `open' request SESSION for FILEPATH.
The answer of an older request (the buffer was closed and reopened meanwhile) must not start the
current session: the daemon's edits for the old session precede the answer to the new `open'."
  (when-let ((buffer (find-buffer-visiting filepath)))
    (with-current-buffer buffer
      (setq-local teamtypev--shared t)
      ;; The daemon sends this session's edits after the answer to `open'.
      (when (eq teamtypev--session session)
        (setq-local teamtypev--synced t))))
  (message "TeamTypeV: tracking %s" filepath))

(cl-defun teamtypev--open-file (client filepath &optional base)
  "Open FILEPATH with CLIENT.
With BASE, the text the daemon has for it, send the buffer's difference from it as an edit."
  (unless (memq (coding-system-base buffer-file-coding-system)
                '(utf-8 utf-8-auto utf-8-with-signature prefer-utf-8 us-ascii undecided))
    (message "TeamTypeV: %s is not shared, because only UTF-8 files are and Emacs read it as %s"
             filepath buffer-file-coding-system)
    (cl-return-from teamtypev--open-file nil))
  (condition-case err
      (jsonrpc-request (plist-get client :connection) 'daemonWriter '(:check t))
    (error
     (message "TeamTypeV needs a daemon with daemon-owned saves: %S" err)
     (cl-return-from teamtypev--open-file nil)))
  (teamtypev--protect-files)
  ;; This hook is buffer-local of itself: a global `add-hook' reaches only one buffer.
  (add-hook 'write-contents-functions #'teamtypev--save nil t)
  (setq-local teamtypev--client client)
  (setq-local teamtypev--recovering nil)
  (teamtypev--send-open filepath (or base (teamtypev--buffer-content)))
  (teamtypev--resync))

(defun teamtypev--send-open (filepath content)
  "Start a session for FILEPATH, visited by the current buffer, from the text CONTENT."
  (setq-local teamtypev--editor-revision 0)
  (setq-local teamtypev--daemon-revision 0)
  (setq-local teamtypev--failures 0)
  (setq-local teamtypev--synced nil)
  (setq-local teamtypev--session (list 'session))
  (setq-local teamtypev--shadow content)
  (setq-local teamtypev--confirmed content)
  (setq-local teamtypev--file filepath)

  (let* ((uri (teamtypev--path-to-uri filepath))
         (session teamtypev--session)
         (connection (plist-get teamtypev--client :connection)))

    ;; Requests must not block: a blocking `jsonrpc-request' returns at the response and leaves
    ;; an edit notification that follows it unread until the daemon sends more data.
    (teamtypev--track-changes)
    (jsonrpc-async-request
     connection 'open `(:uri ,uri :content ,content :daemonWrites t)
     ;; This file is dynamically bound, so the callbacks get `filepath' by backquote.
     :success-fn `(lambda (_result) (teamtypev--open-answered ,filepath ',session))
     :error-fn `(lambda (err)
                  (message "TeamTypeV error opening file: %S" err)
                  (when-let ((buffer (find-buffer-visiting ,filepath)))
                    (with-current-buffer buffer
                      (when (and (eq teamtypev--session ',session) (not (teamtypev--connection-ended-p)))
                        (if teamtypev--recovering
                            (teamtypev--give-up (plist-get err :message))
                          (setq-local teamtypev--client nil)
                          (setq-local teamtypev--synced nil))))))
     ;; The daemon answers once it has saved, which takes as long as its disk is full. After a dropped
     ;; answer the buffer would send edits but take none.
     :timeout nil)))

(defun teamtypev--recover (why)
  "Open the file again after the daemon rejected an edit because of WHY, and so forgot the file.
The daemon gets the last text it knew, then the difference to the buffer, so that nothing typed is lost."
  (if teamtypev--recovering
      (teamtypev--give-up why)
    (message "TeamTypeV: the daemon rejected an edit of %s (%s). Reopening it." buffer-file-name why)
    (teamtypev--send-open buffer-file-name teamtypev--confirmed)
    (setq-local teamtypev--recovering t)
    (teamtypev--resync)))

(defun teamtypev--edit-answered (buffer session text error)
  "Handle the daemon's answer to an edit of SESSION in BUFFER that led to TEXT, rejected with ERROR."
  (when (buffer-live-p buffer)
    (with-current-buffer buffer
      ;; Answers to earlier sessions, such as the edits following a rejected one, do not count.
      (when (and teamtypev--client (eq teamtypev--session session)
                 (not (and error (teamtypev--connection-ended-p))))
        (if error
            (teamtypev--recover (plist-get error :message))
          (setq-local teamtypev--confirmed text)
          (setq-local teamtypev--recovering nil))))))

(defun teamtypev--close-file ()
  "Close the current file in TeamTypeV."
  (when (and teamtypev--client (or teamtypev--file buffer-file-name))
    (let* ((uri (teamtypev--path-to-uri (or teamtypev--file buffer-file-name)))
           (connection (plist-get teamtypev--client :connection)))
      (jsonrpc-notify connection 'close `(:uri ,uri))
      (setq-local teamtypev--synced nil)
      (setq-local teamtypev--session nil)
      (setq-local teamtypev--client nil))))

(defun teamtypev--give-up (why)
  "Stop sharing the current buffer because of WHY.
Its text stays.  It becomes read-only and refuses to save, so that it cannot overwrite what others typed."
  (teamtypev--close-file)
  (setq-local teamtypev--shared t)
  (setq buffer-read-only t)
  (display-warning 'teamtypev (format "Stopped sharing %s: %s. Copy what you need, then close the buffer and open the file again."
                                      buffer-file-name why)))

(defun teamtypev--visited-file-renamed ()
  "Move the session to the buffer's new file, after `write-file' or a rename."
  (when (and teamtypev--client (not (equal teamtypev--file buffer-file-name)))
    (teamtypev--close-file)
    (setq-local teamtypev--shared nil)
    (let* ((file buffer-file-name)
           (root (and file (teamtypev--find-root file))))
      (when root
        (teamtypev--open-file
         (teamtypev--find-or-create-client root) file
         ;; The buffer replaces what the new file holds, which is nothing if it does not exist.
         (with-temp-buffer
           (when (file-exists-p file)
             (let ((coding-system-for-read 'utf-8-unix))
               (insert-file-contents file)))
           (buffer-string)))))))

;;; Change Tracking

(defun teamtypev--send-edit (start end replacement)
  "Send the edit replacing START to END (zero-based (LINE . CHARACTER) pairs) with REPLACEMENT.
With nil START the delta is empty."
  (let ((delta (if start
                   `[(:range (:start (:line ,(car start) :character ,(cdr start))
                              :end (:line ,(car end) :character ,(cdr end)))
                      :replacement ,replacement)]
                 []))
        (uri (teamtypev--path-to-uri buffer-file-name))
        (connection (plist-get teamtypev--client :connection)))
    ;; Protocol: send with the number of daemon edits applied, then count it as ours.
    (let ((revision teamtypev--daemon-revision))
      (setq-local teamtypev--editor-revision (1+ teamtypev--editor-revision))
      (jsonrpc-async-request
       connection 'edit
       `(:uri ,uri :revision ,revision :delta ,delta)
       ;; This file is dynamically bound, so the callbacks get their values by backquote.
       ;; The default success callback fails on the daemon\'s string result.
       :success-fn `(lambda (_result)
                      (teamtypev--edit-answered ,(current-buffer) ',teamtypev--session ,teamtypev--shadow nil))
       :error-fn `(lambda (err)
                    (teamtypev--edit-answered ,(current-buffer) ',teamtypev--session nil err))
       ;; A dropped answer would leave `teamtypev--confirmed' behind the daemon.
       :timeout nil))))

(defun teamtypev--send-difference (old new)
  "Send the edit that turns the text OLD into NEW, if they differ."
  (let* ((limit (min (length old) (length new)))
         (prefix 0)
         (suffix 0))
    (while (and (< prefix limit) (eq (aref old prefix) (aref new prefix)))
      (setq prefix (1+ prefix)))
    (while (and (< (+ prefix suffix) limit)
                (eq (aref old (- (length old) suffix 1)) (aref new (- (length new) suffix 1))))
      (setq suffix (1+ suffix)))
    (unless (and (= prefix (length old)) (= prefix (length new)))
      (teamtypev--send-edit (teamtypev--offset-to-line-col old prefix)
                            (teamtypev--offset-to-line-col old (- (length old) suffix))
                            (substring new prefix (- (length new) suffix))))))

(defun teamtypev--resync ()
  "Make the daemon's text, `teamtypev--shadow', the buffer's, by sending the difference."
  (when teamtypev--shadow
    (let ((text (teamtypev--buffer-content)))
      (unless (equal text teamtypev--shadow)
        (let ((old teamtypev--shadow))
          (setq-local teamtypev--shadow text)
          (teamtypev--send-difference old text))))))

(defun teamtypev--after-change (beg end len)
  "Send the change of the region BEG to END, which replaced LEN characters, to the daemon.
The old text is taken from `teamtypev--shadow', not from where Emacs says it changed: some commands
(`upcase-region', `replace-regexp-in-region', ...) report regions that do not match, and some
report an after-change without a before-change.  If the report does not fit what is in the buffer,
the difference is sent instead, so that the daemon never has text other than the buffer's."
  (unless teamtypev--ignore-changes
    (when (and teamtypev--client teamtypev--shadow)
      (let* ((old teamtypev--shadow)
             (text (teamtypev--buffer-content))
             (from (1- beg))
             (to (+ from len))
             (replacement (and (<= 0 from) (<= end (1+ (length text))) (substring text from (1- end))))
             (expected (and replacement (<= to (length old))
                            (concat (substring old 0 from) replacement (substring old to)))))
        (setq-local teamtypev--shadow text)
        (cond
         ((equal old text))             ; Nothing changed.
         ((and expected (equal expected text))
          (teamtypev--send-edit (teamtypev--offset-to-line-col old from)
                                (teamtypev--offset-to-line-col old to)
                                replacement))
         (t (teamtypev--send-difference old text)))))))

(defun teamtypev--track-changes ()
  "Start tracking changes for the current buffer."
  (add-hook 'after-change-functions #'teamtypev--after-change nil t))

;; 🧑 "their save just tells teamtype to write"
(defun teamtypev--save ()
  "Ask the daemon to save this shared buffer without writing it from Emacs."
  (when (or teamtypev--shared teamtypev--client)
    (unless teamtypev--client (user-error "TeamTypeV daemon is disconnected"))
    (jsonrpc-request
     (plist-get teamtypev--client :connection) 'save
     `(:uri ,(teamtypev--path-to-uri buffer-file-name)))
    (set-visited-file-modtime)
    ;; `basic-save-buffer' gives the buffer this coding system, here that of the daemon's answer, and
    ;; so would drop its CRLF line ends.
    (setq last-coding-system-used buffer-file-coding-system)
    ;; Emacs leaves this to a hook that did the saving; the buffer would stay modified.
    (set-buffer-modified-p nil)
    t))

;;; Protocol Message Handlers

(defun teamtypev--handle-notification (_conn method params)
  "Handle JSON-RPC notifications from daemon."
  (cond
   ((string= method "edit")
    (teamtypev--handle-edit-notification params))
   ;; Where the cursors of others are is not shown.
   ((string= method "cursor"))
   (t
    (message "Unknown teamtypev notification: %s" method))))

(defun teamtypev--handle-edit-notification (params)
  "Handle an 'edit' notification from the daemon.

Protocol: `teamtypev--daemon-revision' counts the daemon edits applied, `teamtypev--editor-revision' our
own edits sent.  An edit is applied iff its revision equals `teamtypev--editor-revision'; otherwise the
daemon will send a transformed one.  An edit that cannot be applied is answered with an empty delta
\(counted as our own edit), so that the daemon does not think we applied it."
  (let* ((uri (plist-get params :uri))
         (revision (plist-get params :revision))
         (delta (plist-get params :delta))
         (filepath (teamtypev--uri-to-path uri))
         (buffer (find-buffer-visiting filepath)))

    (when buffer
      (with-current-buffer buffer
        (when (and teamtypev--client teamtypev--synced)
          ;; Normally a no-op: the buffer is what the daemon knows.
          (teamtypev--resync))
        ;; Edits for a buffer that is not synced (open not acknowledged yet, or closed) belong to
        ;; another session.
        (when (and teamtypev--client teamtypev--synced (eql revision teamtypev--editor-revision))
          (if (teamtypev--apply-delta delta)
              (progn
                (setq-local teamtypev--failures 0)
                (setq-local teamtypev--daemon-revision (1+ teamtypev--daemon-revision))
                (setq-local teamtypev--confirmed teamtypev--shadow)
                ;; If something else changed the buffer while applying (hooks), tell the daemon.
                (teamtypev--resync))
            ;; The daemon sends the edit again after the empty one.
            (setq-local teamtypev--failures (1+ teamtypev--failures))
            (if (< teamtypev--failures 3)
                (progn
                  (message "TeamTypeV: could not apply an edit from the daemon, answering with an empty edit")
                  (teamtypev--send-edit nil nil nil))
              (teamtypev--give-up "an edit from the daemon keeps failing"))))))))

(defun teamtypev--resolve-delta (text delta)
  "The list of (BEG END REPLACEMENT) in offsets of TEXT for DELTA, sorted by position, or nil.
Returns the symbol `invalid' if a position does not exist or edits overlap."
  (let* ((starts (teamtypev--line-starts text))
         (changes
          (mapcar (lambda (change)
                   (let* ((range (plist-get change :range))
                          (start (plist-get range :start))
                          (end (plist-get range :end))
                          (replacement (plist-get change :replacement))
                          (beg (teamtypev--line-col-to-offset text (plist-get start :line) (plist-get start :character) starts))
                          (fin (teamtypev--line-col-to-offset text (plist-get end :line) (plist-get end :character) starts)))
                     (if (and beg fin (stringp replacement))
                         (list (min beg fin) (max beg fin) replacement)
                       (throw 'teamtypev-invalid 'invalid))))
                 (append delta nil))))
    (setq changes (sort changes (lambda (a b) (or (< (car a) (car b))
                                                  (and (= (car a) (car b)) (< (cadr a) (cadr b)))))))
    (cl-loop for (a b) on changes
             when (and b (> (cadr a) (car b)))
             do (throw 'teamtypev-invalid 'invalid))
    changes))

(defun teamtypev--apply-changes (text changes)
  "TEXT with the sorted CHANGES of `teamtypev--resolve-delta' made."
  (let ((at 0)
        (parts nil))
    (dolist (change changes)
      (push (substring text at (car change)) parts)
      (push (caddr change) parts)
      (setq at (cadr change)))
    (push (substring text at) parts)
    (mapconcat #'identity (nreverse parts) "")))

(defun teamtypev--buffer-changes (text changes)
  "CHANGES of the shared TEXT as changes of buffer positions.
Touching changes are joined, and none starts or ends between a CR and its LF."
  (let* ((crlf (teamtypev--crlf-p))
         (bom (teamtypev--bom))
         (marked (if (and (not (equal bom "")) (string-prefix-p bom text)) 1 0))
         (next (and crlf (string-search "\r\n" text)))
         (dropped 0)
         (in-line-end (lambda (offset)
                        (and crlf (< 0 offset (length text))
                             (eq (aref text (1- offset)) ?\r) (eq (aref text offset) ?\n))))
         ;; Asked for ascending offsets, so the CRs before them are counted in one pass.
         (position (lambda (offset)
                     (while (and next (< next offset))
                       (setq dropped (1+ dropped)
                             next (string-search "\r\n" text (+ next 2))))
                     (- (1+ offset) dropped (if (> offset 0) marked 0))))
         (joined nil))
    ;; Each is (BEG END . REPLACEMENTS), the replacements in reverse.
    (dolist (change changes)
      (if (and joined (= (cadr (car joined)) (car change)))
          (setcdr (car joined) (cons (cadr change) (cons (caddr change) (cddr (car joined)))))
        (push (list (car change) (cadr change) (caddr change)) joined)))
    (mapcar (lambda (change)
              (let ((beg (car change))
                    (end (cadr change))
                    (replacement (mapconcat #'identity (reverse (cddr change)) "")))
                (when (funcall in-line-end beg)
                  (setq beg (1- beg) replacement (concat "\r" replacement)))
                (when (funcall in-line-end end)
                  (setq end (1+ end) replacement (concat replacement "\n")))
                (list (funcall position beg) (funcall position end)
                      (if crlf
                          (replace-regexp-in-string "\r\n" "\n" replacement t t)
                        replacement))))
            (nreverse joined))))

(defun teamtypev--show-shared-text ()
  "Make the buffer hold the shared text as it is, with CRs and byte order mark as characters."
  (let ((bom (teamtypev--bom))
        (crlf (teamtypev--crlf-p)))
    (set-buffer-file-coding-system 'utf-8-unix t)
    (when crlf
      (goto-char (point-min))
      (while (search-forward "\n" nil t)
        (backward-char)
        (insert "\r")
        (forward-char)))
    (goto-char (point-min))
    (insert bom)))

(defun teamtypev--forget-history (cells)
  "Empty every cons of the undo history CELLS, which other references may share."
  (while (consp cells)
    (let ((next (cdr cells)))
      (setcar cells nil)
      (setcdr cells nil)
      (setq cells next))))

(defun teamtypev--rebase-history (changes)
  "Move the undo history over another's CHANGES, a list of (START END LENGTH).
Each replaced START to END by LENGTH characters.  They are sorted, do not overlap, and their
positions are those before any of them.  The history is cut before the first group that touches
replaced text; return nil then, and non-nil if all of it was kept."
  ;; The conses of the list stay, so `pending-undo-list' and `undo-equiv-table' stay valid.  The
  ;; entries are replaced, never changed, as an undo in a region may hold them too.
  ;; One walk for all changes: walking back in time, an entry moves only the changes after it,
  ;; all by the same amount, which the Fenwick tree `moved' sums up.
  (let* ((n (length changes))
         (starts (vconcat (mapcar #'car changes)))
         (ends (vconcat (mapcar #'cadr changes)))
         (grown (make-vector (1+ n) 0))
         (moved (make-vector (1+ n) 0))
         (cell buffer-undo-list)
         (boundary nil)
         (kept t))
    (dotimes (i n)
      (aset grown (1+ i) (+ (aref grown i)
                            (- (nth 2 (car changes)) (- (aref ends i) (aref starts i)))))
      (setq changes (cdr changes)))
    (cl-labels
        ((moved-by (i)
           (let ((j (1+ i)) (sum 0))
             (while (> j 0)
               (setq sum (+ sum (aref moved j))
                     j (logand j (1- j))))
             sum))
         (move-from (i amount)
           (let ((j (1+ i)))
             (while (<= j n)
               (aset moved j (+ (aref moved j) amount))
               (setq j (+ j (logand j (- j)))))))
         (start-of (i) (+ (aref starts i) (moved-by i)))
         ;; The number of changes that end at POSITION or before it.
         (before (position)
           (let ((low 0) (high n))
             (while (< low high)
               (let ((middle (/ (+ low high) 2)))
                 (if (<= (+ (aref ends middle) (moved-by middle)) position)
                     (setq low (1+ middle))
                   (setq high middle))))
             low))
         (shift (position)
           (let ((k (before position)))
             (+ (if (and (< k n) (< (start-of k) position)) (start-of k) position)
                (aref grown k)))))
      (while (and kept (consp cell))
        (let ((entry (car cell)))
          (pcase entry
            ('nil (setq boundary cell))
            ((pred integerp) (setcar cell (shift entry)))
            (`(t . ,_) nil)
            (`(,(pred markerp) . ,_) nil)
            (`(,(and (pred integerp) from) . ,(and (pred integerp) to))
             (let ((k (before from)))
               (if (and (< k n) (< (start-of k) to))
                   (setq kept nil)
                 (setcar cell (cons (+ from (aref grown k)) (+ to (aref grown k))))
                 (move-from k (- from to)))))
            (`(,(and (pred stringp) string) . ,position)
             (let* ((at (abs position))
                    (k (before at)))
               ;; Others' insertion at the very place of the deletion could go on either side of
               ;; the deleted text; after an undo, a wrong guess removes theirs.
               (if (or (and (> k 0) (= (start-of (1- k)) at))
                       (and (< k n) (< (start-of k) at)))
                   (setq kept nil)
                 (setcar cell (cons string (if (< position 0)
                                               (- (+ at (aref grown k)))
                                             (+ at (aref grown k)))))
                 (move-from k (length string)))))
            (`(nil ,property ,value ,from . ,to)
             (setcar cell `(nil ,property ,value ,(shift from) . ,(shift to))))
            (_ (setq kept nil))))
        (setq cell (cdr cell))))
    (unless kept
      (if boundary
          (progn (teamtypev--forget-history (cdr boundary))
                 (setcdr boundary nil))
        (teamtypev--forget-history buffer-undo-list)
        (setq buffer-undo-list nil)))
    kept))

(defun teamtypev--keep-others-text (&rest _)
  "Refuse to let an undo in a region change what others typed.
Emacs picks the changes within a region by guesswork, which can hit their text."
  (when (and undo-in-progress undo-in-region)
    (user-error "This undo in region would remove what others typed")))

(defun teamtypev--end-stale-undo ()
  "Stop an ongoing undo whose remaining history is no longer part of the buffer's."
  (when (and (consp pending-undo-list)
             (eq (current-buffer) (window-buffer (selected-window))))
    (let ((cell buffer-undo-list))
      (while (and (consp cell) (not (eq cell pending-undo-list)))
        (setq cell (cdr cell)))
      (unless (consp cell)
        (setq pending-undo-list nil)))))

(defun teamtypev--apply-delta (delta)
  "Apply DELTA to the current buffer.  Return non-nil if it was applied.
If it cannot be applied (a position does not exist, the buffer is read-only, ...) the buffer is unchanged.
The edits refer to the text before any of them, so they are applied from the end."
  (setq-local teamtypev--ignore-changes t)
  ;; An error while applying must not leave local edits ignored for good.
  (unwind-protect
      ;; A buffer the user made read-only still shows the shared file.
      (let* ((inhibit-read-only t)
             (origin (point-marker))
             (text teamtypev--shadow)
             (changes (catch 'teamtypev-invalid (teamtypev--resolve-delta text delta))))
        (when (and (listp changes) text)
          (let ((new (teamtypev--apply-changes text changes))
                (applied nil)
                (reshown nil)
                (passed nil))
            (condition-case nil
                (progn
                  (save-excursion
                    ;; The daemon's positions refer to the whole buffer, whatever is narrowed.
                    (save-restriction
                      (widen)
                      ;; The user's undo must not take back what others typed.
                      (let ((buffer-undo-list t))
                       (atomic-change-group
                        ;; A bare LF among CRLF line ends, or a change of the byte order mark.
                        (unless (and (equal (teamtypev--to-shared (teamtypev--from-shared new)) new)
                                     (or (equal (teamtypev--bom) "")
                                         (not (and changes (zerop (car (car changes)))))))
                          (teamtypev--show-shared-text)
                          (setq reshown t))
                        (let ((cursors (save-excursion
                                         ;; Where point was before this function moved it.
                                         (goto-char origin)
                                         (teamtypev--cursors))))
                          (dolist (change (reverse (teamtypev--buffer-changes text changes)))
                            (delete-region (car change) (cadr change))
                            (goto-char (car change))
                            (let ((moved (teamtypev--insert-of-others
                                          (caddr change) (and (= (car change) (cadr change)) cursors))))
                              (setq passed (append moved passed)))
                            (push (list (car change) (cadr change) (length (caddr change)))
                                  applied)))))
                      (when (consp buffer-undo-list)
                        (if reshown
                            (progn (teamtypev--forget-history buffer-undo-list)
                                   (setq buffer-undo-list nil))
                          ;; Pushed from the last change to the first, so sorted.
                          (teamtypev--rebase-history applied))
                        (teamtypev--end-stale-undo))))
                  ;; What the daemon expects the buffer to be now.
                  (setq-local teamtypev--shadow new)
                  (dolist (cursor passed)
                    (condition-case err
                        (teamtypev--move-cursor cursor)
                      (error (message "TeamTypeV: could not move a cursor: %S" err))))
                  t)
              (error nil)))))
    (setq-local teamtypev--ignore-changes nil)))

;;; Cursors

(defun teamtypev--cursors ()
  "(MARKER . OWNER) for point, the mark and the points of the other windows of the buffer."
  (let ((selected (and (eq (window-buffer) (current-buffer)) (selected-window))))
    (append
     (list (cons (point-marker) 'point))
     (and (mark-marker) (marker-position (mark-marker))
          (list (cons (copy-marker (mark-marker)) 'mark)))
     (mapcar (lambda (window) (cons (copy-marker (window-point window)) window))
             (delq selected (get-buffer-window-list nil nil t))))))

(defun teamtypev--move-cursor (cursor)
  "Put the owner of CURSOR where its marker now is."
  (pcase cursor
    (`(,marker . point) (goto-char marker))
    (`(,marker . mark) (set-marker (mark-marker) marker))
    (`(,marker . ,window) (set-window-point window marker))))

(defun teamtypev--insert-of-others (text cursors)
  "Insert TEXT that others typed.  Return those of CURSORS that must move after it.
Whole lines put where a cursor rests at the start of a line go before it, so that it stays with
its own line and what is typed next does not join theirs."
  (let ((passed (and (bolp) (string-suffix-p "\n" text)
                     (seq-filter (lambda (cursor) (= (car cursor) (point))) cursors))))
    (dolist (cursor passed)
      (set-marker-insertion-type (car cursor) t))
    (insert (propertize text 'modification-hooks (list #'teamtypev--keep-others-text)))
    (dolist (cursor passed)
      (set-marker-insertion-type (car cursor) nil))
    passed))

;;; User Interface Modifications

(defun teamtypev--verify-file-modtime (original &optional buffer)
  "Let the daemon reconcile disk changes for shared BUFFER before a save."
  (with-current-buffer (or buffer (current-buffer))
    (if (or teamtypev--client teamtypev--shared)
        t
      (funcall original buffer))))

(defun teamtypev--prevent-prompt-when-file-changes-on-disk ()
  "Disables the supersession check, which is coming up because the daemon writes to disk."
  (defun teamtypev--suppress-supersession-check (original-fn &rest args)
  "Suppress supersession checks for teamtypev-controlled buffers."
  (if teamtypev--client
      nil ; Return nil = don't prompt, proceed with edit.
      (apply original-fn args)))

  (advice-add 'ask-user-about-supersession-threat :around
              #'teamtypev--suppress-supersession-check))

;;; Setup

(defun teamtypev--setup ()
  "Set up TeamTypeV for the current Emacs session."
  (add-hook 'find-file-hook #'teamtypev--file-opened)
  (add-hook 'after-change-major-mode-hook #'teamtypev--after-major-mode)
  (add-hook 'kill-buffer-hook #'teamtypev--close-file)
  (add-hook 'after-set-visited-file-name-hook #'teamtypev--visited-file-renamed)
  (advice-add 'verify-visited-file-modtime :around #'teamtypev--verify-file-modtime)
  (teamtypev--prevent-prompt-when-file-changes-on-disk))
(teamtypev--setup)

(provide 'teamtypev)
