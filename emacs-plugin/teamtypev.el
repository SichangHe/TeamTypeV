;;; teamtypev.el --- edit shared files together  -*- lexical-binding: nil -*-
;; Written for dynamic binding.  Emacs 31 warns about a file that does not say which it wants.
;;
;; SPDX-FileCopyrightText: 2025 blinry <mail@blinry.org>
;; SPDX-FileCopyrightText: 2025 zormit <nt4u@kpvn.de>
;;
;; SPDX-License-Identifier: AGPL-3.0-or-later

(require 'jsonrpc)
(require 'cl-lib)

;;; The session
;; `teamtypev client --session' keeps it: what the daemon knows, unanswered edits, reconnecting.
;; This plugin reports each change as the whole text, applies a patch only when nothing newer is
;; unreported, and tells a new client its counts and text.  See docs/editor-session.md.

;; 🧑 "Treat us as a separate project."
(defvar teamtypev--clients nil
  "The running clients, each a plist with :root-dir, :connection, :ready and :restarts.")

(defvar-local teamtypev--client nil
  "The teamtypev client of the current buffer, while it is shared.")

(defvar-local teamtypev--tab nil
  "The name of the buffer's session; a new one for each opening.")

(defvar-local teamtypev--file nil
  "The file of the session, which `buffer-file-name' no longer names after a rename.")

(defvar-local teamtypev--synced nil
  "Non-nil once the daemon accepted the file.
Until then, and for a file that it refuses, the buffer is an ordinary one.")

(defvar-local teamtypev--unshared-because nil
  "Why the buffer is not shared, to say it once and to try again.")

(defvar-local teamtypev--region nil
  "(BEG END GROWN): all changes since the last report lie between BEG and END.
There are GROWN more characters between them than at that report.")

(defvar-local teamtypev--hooked-tick nil
  "`buffer-chars-modified-tick' after the last change that a hook told of.")

(defvar-local teamtypev--whole nil
  "Non-nil when the client's text is not the one that `teamtypev--region' counts from.")

(defvar-local teamtypev--common nil
  "The shared text that the daemon last showed to have, so that the file held it then.")

(defconst teamtypev--n-reported-kept 3
  "How many of the texts that the client was given may still be written to the file.")

(defvar-local teamtypev--reported nil
  "The last texts that the client was given, newest first: the daemon may have written any of them.")

(defvar-local teamtypev--dead-journals nil
  "The journals that a client which gave up left of this buffer: once it is saved, the file has
their text, and a later client is not to report that it lacks it.")

(defvar-local teamtypev--held nil
  "The patches that wait until the user's command ends, in their order.  They count as not applied.")

(defvar-local teamtypev--minibuffer-from nil
  "In a minibuffer, the buffer that it was opened from.")

(defvar teamtypev--replacing nil
  "The buffers in which `perform-replace' runs.")

(defvar-local teamtypev--turn 0
  "How many changes were reported.")

(defvar-local teamtypev--seen 0
  "How many patches were applied.")

(defvar-local teamtypev--landing nil
  "The shared text that a patch makes, while its text may be in the buffer unanswered.
Nothing is reported meanwhile: the text of others would count as typed.")

(defvar-local teamtypev--tick nil
  "`buffer-chars-modified-tick' as of the text that the client last got.")

(defvar-local teamtypev--opened-with nil
  "The text that the buffer was opened with, until the client has kept it.
Nothing is reported before that, and a new client is given this text first.")

(defvar-local teamtypev--failures 0
  "Number of patches that failed to apply in a row.")

(defvar-local teamtypev--ignore-changes nil
  "When non-nil, buffer changes are others'.")

(defvar teamtypev--unreported nil
  "Buffers with changes to report.")

;; A change of major mode kills the other local variables; the buffer stays shared.
(dolist (variable '(teamtypev--client teamtypev--tab teamtypev--file teamtypev--unshared-because
                    teamtypev--synced teamtypev--turn teamtypev--seen teamtypev--tick
                    teamtypev--opened-with teamtypev--failures teamtypev--ignore-changes
                    teamtypev--region teamtypev--hooked-tick teamtypev--whole
                    teamtypev--common teamtypev--reported teamtypev--dead-journals
                    teamtypev--held))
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
  (or (cl-find-if (lambda (c) (string= (plist-get c :root-dir) root-dir)) teamtypev--clients)
      (teamtypev--create-client root-dir)))

(defun teamtypev--create-client (root-dir &optional restarts)
  "Create a new TeamTypeV client for ROOT-DIR, after RESTARTS, the times at which one ended."
  (let* ((default-directory root-dir) ; Set working directory for the process.
         (process (make-process
                   :name (format "teamtypev-%s" root-dir)
                   :buffer nil ; Do not append output of this process to any buffer.
                   :command '("teamtypev" "client" "--session")
                   ;; Without this, what it logs would be among its messages.
                   :stderr (make-pipe-process :name "teamtypev stderr" :noquery t
                                              :buffer " *teamtypev stderr*" :sentinel #'ignore)
                   :connection-type 'pipe
                   :noquery t))
         (connection (make-instance 'jsonrpc-process-connection
                                    :process process
                                    :notification-dispatcher #'teamtypev--handle-notification
                                    :on-shutdown #'teamtypev--client-lost))
         ;; `:hung': the daemon answered no save.
         (client (list :root-dir root-dir :connection connection :ready nil :hung nil :restarts restarts)))
    (push client teamtypev--clients)
    ;; This file is dynamically bound, so the callbacks get `client' by backquote.
    (jsonrpc-async-request connection 'hello `(:pid ,(emacs-pid))
                           :success-fn `(lambda (_) (plist-put ',client :ready t))
                           :error-fn #'ignore
                           :timeout nil)
    client))

(defun teamtypev--base-buffers ()
  "The buffers that are not indirect.
An indirect buffer has a copy of its base buffer's variables, which are not its own."
  (cl-remove-if #'buffer-base-buffer (buffer-list)))

(defun teamtypev--synced-p ()
  "Whether the current buffer's text is shared, which its base buffer knows."
  (buffer-local-value 'teamtypev--synced (or (buffer-base-buffer) (current-buffer))))

(defun teamtypev--buffers (client)
  "The buffers that CLIENT shares."
  (cl-remove-if-not (lambda (buffer) (eq (buffer-local-value 'teamtypev--client buffer) client))
                    (teamtypev--base-buffers)))

(defun teamtypev--client-lost (connection)
  "Start a client anew for the buffers of the one that had CONNECTION, which ended."
  (when-let ((client (cl-find connection teamtypev--clients
                              :key (lambda (c) (plist-get c :connection)))))
    (setq teamtypev--clients (delq client teamtypev--clients))
    (when-let ((buffers (teamtypev--buffers client)))
      (let* ((root-dir (plist-get client :root-dir))
             (restarts (cl-remove-if (lambda (at) (> (- (float-time) at) 60))
                                     (cons (float-time) (plist-get client :restarts)))))
        (cond
         ((not (plist-get client :ready))
          (dolist (buffer buffers)
            (with-current-buffer buffer
              (teamtypev--stopped
               "`teamtypev client --session' did not start: update TeamTypeV"))))
         ((> (length restarts) 3)
          (dolist (buffer buffers)
            (with-current-buffer buffer
              (push (expand-file-name (concat ".teamtypev/tabs/" teamtypev--tab) root-dir)
                    teamtypev--dead-journals)
              (teamtypev--stopped "`teamtypev client' keeps ending"))))
         (t
          (message "TeamTypeV: the client in %s ended; starting it again" root-dir)
          ;; The new one sends what the buffers lack.
          (dolist (buffer buffers)
            (with-current-buffer buffer
              (setq-local teamtypev--held nil)))
          (let ((new (teamtypev--create-client root-dir restarts)))
            (dolist (buffer buffers)
              (with-current-buffer buffer
                (setq-local teamtypev--client new)
                (if teamtypev--opened-with
                    (teamtypev--send 'open (teamtypev--open-params teamtypev--opened-with))
                  ;; The text holds all that was not reported.
                  (setq-local teamtypev--tick (buffer-chars-modified-tick))
                  (setq-local teamtypev--region nil)
                  (teamtypev--send
                   'open (append (teamtypev--open-params (teamtypev--buffer-content))
                                 `(:resume (:turn ,teamtypev--turn
                                            :seen ,teamtypev--seen))))))))))))))

(defun teamtypev--send (method params)
  "Send the notification METHOD with PARAMS to the current buffer's client."
  ;; A client that ended takes nothing; `teamtypev--client-lost' tells the next one all.
  (condition-case nil
      (jsonrpc-notify (plist-get teamtypev--client :connection) method params)
    ;; `json-serialize' takes no text with raw bytes.
    (wrong-type-argument (teamtypev--unreadable method params))
    (error nil)))

(defun teamtypev--bad-line (text)
  "The line of TEXT, from 0, with the first character that is not Unicode, such as a raw byte, or nil."
  (let ((at (string-match-p "[^\0-\uD7FF\uE000-\U0010FFFF]" text)))
    (and at (cl-count ?\n text :end at))))

(defun teamtypev--not-utf-8 (line)
  "Why a buffer whose LINE, from 0, holds raw bytes is not saved or shared."
  (format "line %d holds bytes that are not UTF-8" (1+ line)))

(defun teamtypev--unreadable (method params)
  "Tell the client that the text of METHOD and PARAMS could not be sent, as it is not UTF-8."
  (let ((line (teamtypev--bad-line (teamtypev--buffer-content))))
    (cond
     ((not line))
     ((eq method 'change)
      (setq-local teamtypev--whole t)
      (teamtypev--send 'unreadable `(:tab ,teamtypev--tab :line ,line)))
     ((plist-get params :resume)
      (setq-local teamtypev--whole t)
      (teamtypev--send 'unreadableResume `(:tab ,teamtypev--tab :uri ,(plist-get params :uri)
                                           :resume ,(plist-get params :resume) :line ,line)))
     (t (teamtypev--stopped (teamtypev--not-utf-8 line))))))

;;; File Operations

(defun teamtypev--file-opened ()
  "Share the current buffer if its file is in a TeamTypeV directory."
  ;; `find-file-hook' runs again at a revert.
  (when (and buffer-file-name (not teamtypev--client) (not (buffer-base-buffer))
             (not (file-remote-p buffer-file-name)))
    (let ((root-dir (teamtypev--find-root buffer-file-name)))
      (when root-dir
        (teamtypev--open-file (teamtypev--find-or-create-client root-dir) buffer-file-name
                              (and (buffer-modified-p) (teamtypev--disk-text buffer-file-name)))))))

(defun teamtypev--disk-text (file)
  "The shared text of FILE as it is, which is empty if there is none."
  (with-temp-buffer
    (when (file-exists-p file)
      (let ((coding-system-for-read 'utf-8-unix))
        (insert-file-contents file)))
    (buffer-string)))

(defun teamtypev--file-is-known ()
  "Whether writing the buffer over its file loses nothing of another's."
  (or (not (file-exists-p buffer-file-name))
      (let ((disk (teamtypev--disk-text buffer-file-name)))
        (or (equal disk teamtypev--common)
            (member disk teamtypev--reported)
            (equal disk (teamtypev--buffer-content))))))

(defun teamtypev--note-reported (text)
  "Note that the client was given TEXT.
Only the last few are kept, which the daemon may not have written yet.  An older one on disk was
put there by somebody, such as who removed a line or restored a version."
  (unless (equal text (car teamtypev--reported))
    (setq-local teamtypev--reported (seq-take (cons text teamtypev--reported) teamtypev--n-reported-kept))))

(defun teamtypev--protect-files ()
  "Keep Emacs from writing backup and auto-save files, or reverting, in a shared buffer."
  (setq-local backup-inhibited t)
  (auto-save-mode -1)
  (when (bound-and-true-p auto-revert-mode) (auto-revert-mode -1)))

(defun teamtypev--after-major-mode ()
  "Protect the files of a shared buffer and track its changes again, after its major mode changed."
  (when (and teamtypev--client (not (buffer-base-buffer)))
    ;; Lock files (`.#name`) in the shared directory would be synced as files.
    (setq-local create-lockfiles nil)
    (when teamtypev--synced (teamtypev--protect-files))
    ;; Changing the major mode clears it, and Emacs would then write the file itself.
    (add-hook 'write-contents-functions #'teamtypev--save nil t)
    (teamtypev--track-changes)))

(cl-defun teamtypev--open-file (client filepath &optional disk)
  "Share the current buffer, which visits FILEPATH, through CLIENT.
With DISK, the text of the file, open with it and report the buffer's text as a change."
  (unless (memq (coding-system-base buffer-file-coding-system)
                '(utf-8 utf-8-auto utf-8-with-signature prefer-utf-8 us-ascii undecided))
    (message "TeamTypeV: %s is not shared, because only UTF-8 files are and Emacs read it as %s"
             filepath buffer-file-coding-system)
    (cl-return-from teamtypev--open-file nil))
  (setq-local create-lockfiles nil)
  ;; This hook is buffer-local of itself: a global `add-hook' reaches only one buffer.
  (add-hook 'write-contents-functions #'teamtypev--save nil t)
  (setq-local teamtypev--client client)
  (setq-local teamtypev--tab (format "%x-%x" (emacs-pid) (random most-positive-fixnum)))
  (setq-local teamtypev--file filepath)
  (setq-local teamtypev--turn 0)
  (setq-local teamtypev--seen 0)
  (setq-local teamtypev--failures 0)
  (setq-local teamtypev--synced nil)
  (setq-local teamtypev--region nil)
  (setq-local teamtypev--whole (and disk t))
  (setq-local teamtypev--opened-with (or disk (teamtypev--buffer-content)))
  (setq-local teamtypev--common teamtypev--opened-with)
  (teamtypev--note-reported teamtypev--opened-with)
  (setq-local teamtypev--hooked-tick (buffer-chars-modified-tick))
  (setq-local teamtypev--tick (and (not disk) (buffer-chars-modified-tick)))
  (teamtypev--track-changes)
  (teamtypev--send 'open (teamtypev--open-params teamtypev--opened-with)))

(defun teamtypev--open-params (text)
  "The `open' of the current buffer with TEXT."
  `(:tab ,teamtypev--tab :uri ,(teamtypev--path-to-uri teamtypev--file) :text ,text))

(defun teamtypev--close-file (&optional discard drop)
  "Close the current file in TeamTypeV.  DISCARD: what the daemon does not have is not wanted.
DROP: Emacs writes the file itself, so what the daemon has not answered is not to be sent to it."
  (when (and teamtypev--client (not (buffer-base-buffer)))
    (unless drop (teamtypev--report))
    (teamtypev--send 'close `(:tab ,teamtypev--tab :discard ,(if discard t :json-false)
                              :drop ,(if drop t :json-false)))
    (setq-local teamtypev--held nil)
    (setq-local teamtypev--synced nil)
    (setq-local teamtypev--client nil)))

(defun teamtypev--buffer-killed ()
  "Close the file; killing a modified buffer means that its changes are not wanted."
  (teamtypev--close-file (buffer-modified-p)))

(defvar teamtypev--user-quits nil
  "Non-nil once the user chose to quit, having been asked about unsaved buffers.")

(defun teamtypev--note-quit ()
  "Note that the user quits.  A signal that ends Emacs asks nothing and does not come here."
  (setq teamtypev--user-quits t)
  ;; Runs only if Emacs stays after all.
  (run-at-time 0 nil (lambda () (setq teamtypev--user-quits nil)))
  t)

(defun teamtypev--quit ()
  "Report what is unreported, and close every shared buffer."
  (dolist (buffer (buffer-list))
    (with-current-buffer buffer
      (teamtypev--close-file (and teamtypev--user-quits (buffer-modified-p))))))

(defun teamtypev--before-revert ()
  "A revert takes the file's text in place of the buffer's: end the session."
  (when (and teamtypev--client (not (buffer-base-buffer)))
    ;; Nothing is reported of what goes away.
    (setq-local teamtypev--tick (buffer-chars-modified-tick))
    (teamtypev--close-file t)))

(defun teamtypev--stopped (why)
  "Stop sharing the current buffer because of WHY.
It stays an ordinary buffer, which Emacs saves: it asks first if the file changed meanwhile."
  (let ((was-shared teamtypev--synced)
        (newest (car teamtypev--reported)))
    ;; A file that holds the newest text given will not get an older one written over it.
    (when (and newest (file-exists-p buffer-file-name)
               (equal (teamtypev--disk-text buffer-file-name) newest))
      (setq-local teamtypev--common newest)
      (setq-local teamtypev--reported (list newest)))
    (teamtypev--send 'close `(:tab ,teamtypev--tab :discard :json-false))
    (setq-local teamtypev--held nil)
    (setq-local teamtypev--client nil)
    (setq-local teamtypev--synced nil)
    (when was-shared
      (kill-local-variable 'backup-inhibited)
      (kill-local-variable 'create-lockfiles)
      ;; From now on Emacs asks before it overwrites what it does not know, as for any file.
      (if (teamtypev--file-is-known)
          (set-visited-file-modtime)
        (set-visited-file-modtime '(1 0))))
    (cond
     (was-shared
      (display-warning 'teamtypev (format "%s is no longer shared: %s.  %s" buffer-file-name why
                                          (if (teamtypev--file-is-known)
                                              "Emacs saves it as an ordinary file; sharing is tried again when you save."
                                            "The file has text that this buffer lacks: M-x revert-buffer takes it and drops what only the buffer has, while saving replaces it, others' text included."))))
     ((not (equal why teamtypev--unshared-because))
      (message "TeamTypeV: %s is not shared: %s" buffer-file-name why)))
    (setq-local teamtypev--unshared-because why)))

(defun teamtypev--after-save ()
  "Try again to share a buffer that is not, now that its file holds its text."
  (dolist (journal teamtypev--dead-journals)
    (when (file-exists-p journal) (delete-file journal)))
  (setq-local teamtypev--dead-journals nil)
  ;; Emacs wrote the file: nothing older that a client was given is to come again.
  (when teamtypev--unshared-because
    (setq-local teamtypev--common (teamtypev--buffer-content))
    (setq-local teamtypev--reported nil))
  (cond
   ;; Accepted meanwhile, it would be taken for the older text of the file.
   ((and teamtypev--client (not teamtypev--synced))
    (teamtypev--close-file)
    (teamtypev--file-opened))
   (teamtypev--unshared-because
    (teamtypev--file-opened))))

(defun teamtypev--visited-file-renamed ()
  "Move the session to the buffer's new file, after `write-file' or a rename."
  (when (and teamtypev--client (not (equal teamtypev--file buffer-file-name)))
    (teamtypev--close-file)
    (kill-local-variable 'backup-inhibited)
    (let* ((file buffer-file-name)
           (root (and file (not (file-remote-p file)) (teamtypev--find-root file))))
      (when root
        ;; The buffer replaces what the new file holds, which is nothing if it does not exist.
        (teamtypev--open-file (teamtypev--find-or-create-client root) file
                              (teamtypev--disk-text file))))))

;;; Change Tracking

(defun teamtypev--point ()
  "Where the cursor is in the shared text."
  (save-restriction
    (widen)
    (save-excursion
      (let ((column (- (point) (line-beginning-position)))
            (line (1- (line-number-at-pos (point) t))))
        (list :line line
              :character (+ column (if (= line 0) (length (teamtypev--bom)) 0)))))))

(defun teamtypev--changed-part ()
  "What to report: what changed where that is known, else the whole text."
  (let ((region teamtypev--region))
    (if (and region (not teamtypev--whole) (not (teamtypev--crlf-p)) (equal (teamtypev--bom) "")
             (eql teamtypev--hooked-tick (buffer-chars-modified-tick)))
        (pcase-let ((`(,beg ,end ,grown) region))
          (save-restriction
            (widen)
            `(:region (:from ,(1- beg) :n ,(- end beg grown)
                       :text ,(buffer-substring-no-properties beg end)
                       :length ,(buffer-size)))))
      `(:text ,(teamtypev--buffer-content) :point ,(teamtypev--point)))))

(defun teamtypev--report (&optional even-unchanged)
  "Give the client what changed in the buffer if it did, or if EVEN-UNCHANGED."
  (when (and teamtypev--client (not teamtypev--opened-with) (not teamtypev--landing)
             (or even-unchanged (not (eql teamtypev--tick (buffer-chars-modified-tick)))))
    (setq-local teamtypev--turn (1+ teamtypev--turn))
    ;; Those that wait were made before this: the daemon sends them again.
    (setq-local teamtypev--held nil)
    (let ((part (teamtypev--changed-part)))
      (setq-local teamtypev--tick (buffer-chars-modified-tick))
      (setq-local teamtypev--region nil)
      (setq-local teamtypev--whole nil)
      (teamtypev--note-reported (teamtypev--buffer-content))
      (teamtypev--send 'change `(:tab ,teamtypev--tab ,@part)))))

(defun teamtypev--report-all ()
  "Report the buffers that changed."
  (let ((buffers teamtypev--unreported))
    (setq teamtypev--unreported nil)
    (dolist (buffer buffers)
      (when (buffer-live-p buffer)
        (with-current-buffer buffer
          (teamtypev--report))))))

(defun teamtypev--after-change (beg end length)
  "Note the change of LENGTH characters to those from BEG to END, and report it soon."
  (unless teamtypev--ignore-changes
    (let ((buffer (or (buffer-base-buffer) (current-buffer)))
          (tick (buffer-chars-modified-tick)))
      (with-current-buffer buffer
        (setq-local teamtypev--hooked-tick tick)
        (setq-local teamtypev--region
                    (if teamtypev--region
                        (pcase-let ((`(,from ,to ,grown) teamtypev--region))
                          (list (min from beg) (+ (max to (+ beg length)) (- end beg length))
                                (+ grown (- end beg length))))
                      (list beg end (- end beg length))))
        (unless (memq buffer teamtypev--unreported)
          (unless teamtypev--unreported
            (run-at-time 0 nil #'teamtypev--report-all))
          (push buffer teamtypev--unreported))))))

(defun teamtypev--before-change (&rest _)
  "Note whether the text changed without a hook telling: then where it changed is not known."
  (unless teamtypev--ignore-changes
    (let ((tick (buffer-chars-modified-tick)))
      (with-current-buffer (or (buffer-base-buffer) (current-buffer))
        (unless (eql tick teamtypev--hooked-tick)
          (setq-local teamtypev--whole t))))))

(defun teamtypev--track-changes ()
  "Start tracking changes for the current buffer."
  (add-hook 'before-change-functions #'teamtypev--before-change nil t)
  (add-hook 'after-change-functions #'teamtypev--after-change nil t))

(defun teamtypev--read-on (connection)
  "Read what CONNECTION got behind the answer to a request."
  ;; The answer leaves `jsonrpc-request' by a throw out of the process filter, so that what came in
  ;; one piece with it, such as a patch, would wait until the client says something again.
  (when (and (cl-typep connection 'jsonrpc-process-connection)
             (process-live-p (jsonrpc--process connection)))
    (let ((process (jsonrpc--process connection)))
      (run-at-time 0 nil (process-filter process) process ""))))

;; 🧑 "their save just tells teamtype to write"
(defun teamtypev--ask-to-save (limit-s)
  "Report what is unreported, and ask the client to save within LIMIT-S."
  (teamtypev--report)
  (let ((connection (plist-get teamtypev--client :connection)))
    (unwind-protect
        (jsonrpc-request connection 'save
                         `(:tab ,teamtypev--tab :text ,(teamtypev--buffer-content))
                         :timeout limit-s)
      (teamtypev--read-on connection))))

(defun teamtypev--client-answers (connection)
  "Whether the client of CONNECTION answers.
If so, it has recorded all that was reported to it before."
  (condition-case failure
      ;; No tab has this name, so the client refuses it at once, and does nothing else.
      (progn (jsonrpc-request connection 'save '(:tab "") :timeout 2) t)
    ;; Also a plain `error', which Emacs signals on sending to a stopped process.
    (error (and (alist-get 'jsonrpc-error-code (cdr failure))
               (process-live-p (jsonrpc--process connection))))))

(defun teamtypev--session-save ()
  "Have the client save.  One that ended, or does not answer, is replaced and asked once more.
Return nil once saved, else why not, with whether the text is kept."
  (teamtypev--report)
  (let* ((line (teamtypev--bad-line (teamtypev--buffer-content)))
         (differences 0)
         (failed (and line (list (teamtypev--not-utf-8 line))))
         restarted saved)
    (while (not (or saved failed))
      (let* ((client teamtypev--client)
             (connection (plist-get client :connection))
             (process (jsonrpc--process connection)))
        (condition-case failure
            (progn
              (teamtypev--ask-to-save (if (plist-get client :hung) 1 15))
              (plist-put client :hung nil)
              (setq saved t))
          (error
           (let ((why (or (alist-get 'jsonrpc-error-message (cdr failure))
                          (error-message-string failure)))
                 (code (alist-get 'jsonrpc-error-code (cdr failure))))
             (cond
              ;; The client's answer: jsonrpc gives one that ended a code as well.
              ((and code (process-live-p process))
               (plist-put client :hung nil)
               (if (and (string-match-p "the texts differ" why) (< differences 2))
                   (progn
                     ;; The client has another text than the buffer, whatever made it so.
                     (setq differences (1+ differences))
                     (setq-local teamtypev--whole t)
                     (teamtypev--report t))
                 (setq failed (cons why t))))
              ((and (process-live-p process) (teamtypev--client-answers connection))
               (plist-put client :hung t)
               (setq failed (cons "the TeamTypeV daemon does not answer" t)))
              (restarted
               (setq failed (list "`teamtypev client' does not answer")))
              (t
               (setq restarted t)
               ;; The next one resumes from what this one recorded.
               (when (process-live-p process) (kill-process process))
               (with-timeout (5)
                 (while (eq teamtypev--client client)
                   (accept-process-output nil 0.05)))
               (unless (and teamtypev--client (not (eq teamtypev--client client)))
                 (setq failed (list why))))))))))
    failed))

(defun teamtypev--save ()
  "Ask TeamTypeV to save this shared buffer.
Return nil, for Emacs to write the file itself, if the buffer is not shared, or if saving failed
and the user says to write it anyway.  Only then does Emacs write what TeamTypeV shares."
  (when (and teamtypev--client teamtypev--synced (not (buffer-base-buffer))
             ;; Emacs asks before it writes a write-protected file.
             (file-writable-p buffer-file-name))
    (pcase (teamtypev--session-save)
      (`(,why . ,kept)
       (unless (yes-or-no-p (format "TeamTypeV did not save %s: %s.%s  Write it anyway? "
                                    (file-name-nondirectory buffer-file-name) why
                                    (cond
                                     ((string-match-p "bytes that are not UTF-8" why)
                                      "  Undo, or delete that line, to go on sharing; writing it anyway \
overwrites what others typed since.")
                                     (kept "  What you typed is kept.")
                                     (t ""))))
         (user-error "TeamTypeV: %s is not saved: %s" buffer-file-name why))
       (teamtypev--close-file nil t)
       ;; Else Emacs, which minds the file again from here on, asks a second time.
       (set-visited-file-modtime)
       ;; `teamtypev--after-save' shares it anew.
       (setq-local teamtypev--unshared-because why)
       nil)
      (_
       (setq-local teamtypev--common (teamtypev--buffer-content))
       (setq-local teamtypev--reported nil)
       (set-visited-file-modtime)
       ;; `basic-save-buffer' gives the buffer this coding system, here that of the answer,
       ;; and so would drop its CRLF line ends.
       (setq last-coding-system-used buffer-file-coding-system)
       ;; Emacs leaves this to a hook that did the saving; the buffer would stay modified.
       (set-buffer-modified-p nil)
       t))))

;;; Protocol Message Handlers

(defun teamtypev--missing-lines (copy file)
  "Name the first lines of COPY that FILE lacks."
  (let* ((there (split-string (teamtypev--disk-text file) "\n"))
         (missing (seq-remove (lambda (line) (member line there))
                              (split-string (teamtypev--disk-text copy) "\n" t))))
    (if missing
        (format ".  Not in the file: %s%s"
                (mapconcat (lambda (line) (format "\n  %s" line)) (seq-take missing 3) "")
                (if (nthcdr 3 missing) (format "\n  and %d more lines" (- (length missing) 3)) ""))
      "")))

(defun teamtypev--handle-notification (connection method params)
  "Handle the notification METHOD with PARAMS from the client of CONNECTION."
  (let* ((method (format "%s" method))
         (tab (plist-get params :tab))
         (buffer (and tab (cl-find-if
                           (lambda (buffer)
                             (and (equal (buffer-local-value 'teamtypev--tab buffer) tab)
                                  (buffer-local-value 'teamtypev--client buffer)))
                           (teamtypev--base-buffers)))))
    (cond
     ;; Where the cursors of others are is not shown.
     ((string= method "cursor"))
     ((string= method "connected")
      (cond
       ((plist-get params :why)
        (display-warning 'teamtypev (plist-get params :why)))
       ((eq (plist-get params :up) :json-false)
        (when (cl-some (lambda (buffer) (buffer-local-value 'teamtypev--synced buffer))
                       (teamtypev--base-buffers))
          (message "TeamTypeV: no daemon. What you type is shared once one runs; saving still works.")))
       (t
        (dolist (buffer (teamtypev--base-buffers))
          (with-current-buffer buffer
            ;; Opening a file that was deleted would create it again.  By itself, a buffer is shared
            ;; again only if its text was made from the file's: else what it lacks, such as what others
            ;; typed, would count as deleted.  One without unsaved text takes the file's instead.
            (when (and teamtypev--unshared-because (not teamtypev--client)
                       buffer-file-name (file-exists-p buffer-file-name))
              (cond
               ((teamtypev--file-is-known) (teamtypev--file-opened))
               ;; `teamtypev--file-opened' runs after it.
               ((not (buffer-modified-p)) (revert-buffer t t t)))))))))
     ((and (string= method "copied") (eq (plist-get params :unreadable) t))
      (display-warning 'teamtypev (format "The client could not read what it had kept of a shared file, which may hold text that was never shared: it is in %s"
                                          (plist-get params :file))))
     ((string= method "copied")
      (let ((file (teamtypev--uri-to-path (plist-get params :uri)))
            (copy (plist-get params :file)))
        (display-warning 'teamtypev (format "What an ended Emacs had typed into %s was not put into it, as the file has changed since: it is in %s%s"
                                            file copy (teamtypev--missing-lines copy file)))))
     ;; What a client that ended still had on its way does not count.
     ((and buffer (eq connection (plist-get (buffer-local-value 'teamtypev--client buffer)
                                            :connection)))
      (with-current-buffer buffer
        (pcase method
          ("opened"
           (setq-local teamtypev--synced t)
           (setq-local teamtypev--unshared-because nil)
           (teamtypev--protect-files)
           (message "TeamTypeV: tracking %s" teamtypev--file)
           (when teamtypev--opened-with
             (setq-local teamtypev--opened-with nil)
             (teamtypev--report)))
          ("unreadable"
           (display-warning 'teamtypev (format "%s: line %d holds bytes that are not UTF-8, so nothing is shared from or into this buffer until that is mended."
                                               teamtypev--file (plist-get params :line))))
          ("resend"
           (setq-local teamtypev--whole t)
           (teamtypev--report t))
          ("patch"
           (setq-local teamtypev--held (append teamtypev--held (list params)))
           (teamtypev--apply-held))
          ("stopped" (teamtypev--stopped (plist-get params :why)))
          (_ (message "Unknown teamtypev notification: %s" method))))))))

(defun teamtypev--patch (params)
  "Apply the patch of PARAMS to the current buffer, unless something newer must be reported."
  (cond
   ((not (eql teamtypev--tick (buffer-chars-modified-tick))) (teamtypev--report))
   ((eql (plist-get params :turn) teamtypev--turn)
    ;; Left by an error or a throw, the patch is answered all the same. A C-g waits.
    (let ((inhibit-quit t)
          new)
      (unwind-protect (setq new (teamtypev--apply-delta (plist-get params :delta)))
        (unless new
          (when (equal teamtypev--landing (teamtypev--buffer-content))
            (setq new teamtypev--landing)))
        (setq-local teamtypev--landing nil)
        (teamtypev--answer-patch new))))))

(defun teamtypev--answer-patch (new)
  "Say that the buffer has the patch that made NEW, or if NEW is nil ask for it again."
  (cond
   ;; Closed meanwhile, as by `kill-emacs'.
   ((not teamtypev--client))
   (new
    (setq-local teamtypev--failures 0)
    (setq-local teamtypev--seen (1+ teamtypev--seen))
    (setq-local teamtypev--tick (buffer-chars-modified-tick))
    (setq-local teamtypev--hooked-tick teamtypev--tick)
    (setq-local teamtypev--common new)
    (setq-local teamtypev--reported nil)
    (teamtypev--send 'applied `(:tab ,teamtypev--tab :seen ,teamtypev--seen))
    ;; If something else changed the buffer while applying (hooks), tell the client.
    (unless (equal new (teamtypev--buffer-content))
      (teamtypev--report t)))
   (t
    ;; The daemon sends the patch again after a report.
    (setq-local teamtypev--failures (1+ teamtypev--failures))
    (if (< teamtypev--failures 3)
        (progn
          (message "TeamTypeV: could not apply a patch, asking for it again")
          (teamtypev--report t))
      (teamtypev--stopped "a patch keeps failing")))))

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
  "Apply DELTA to the current buffer.  Return the shared text that it makes if it was applied.
If it cannot be applied (a position does not exist, the buffer is read-only, ...) the buffer is unchanged.
The edits refer to the text before any of them, so they are applied from the end."
  (setq-local teamtypev--ignore-changes t)
  ;; An error while applying must not leave local edits ignored for good.
  (unwind-protect
      ;; A buffer the user made read-only still shows the shared file.
      (let* ((inhibit-read-only t)
             (origin (point-marker))
             (text (teamtypev--buffer-content))
             (changes (catch 'teamtypev-invalid (teamtypev--resolve-delta text delta))))
        (when (and (listp changes) text)
          (let ((new (teamtypev--apply-changes text changes))
                (applied nil)
                (reshown nil)
                (passed nil))
            (condition-case nil
                (progn
                  (setq-local teamtypev--landing new)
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
                        (condition-case err
                            (progn
                              (if reshown
                                  (progn (teamtypev--forget-history buffer-undo-list)
                                         (setq buffer-undo-list nil))
                                ;; Pushed from the last change to the first, so sorted.
                                (teamtypev--rebase-history applied))
                              (teamtypev--end-stale-undo))
                          ;; A history that does not fit the text would damage it.
                          (error (setq buffer-undo-list nil)
                                 (message "TeamTypeV: the undo history is dropped: %S" err))))))
                  (dolist (cursor passed)
                    (condition-case err
                        (teamtypev--move-cursor cursor)
                      (error (message "TeamTypeV: could not move a cursor: %S" err))))
                  new)
              ;; Once the buffer has the text, it must be said to be applied, or it would count as
              ;; typed.
              (error (and (equal (teamtypev--buffer-content) new) new))))))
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

;;; Patches that wait

;; Commands that read positions and then wait for the user change other text if others' lines are
;; added meanwhile: `perform-replace' keeps the match as numbers, and a command given the region gets
;; numbers before it prompts.  So the patches of such a buffer wait, which the session allows.

(defun teamtypev--must-wait-p ()
  "Whether a command of the user that the current buffer's patches would upset is under way."
  (let ((buffer (or (buffer-base-buffer) (current-buffer))))
    (cl-flet ((is-it (other) (and (buffer-live-p other)
                                  (eq (or (buffer-base-buffer other) other) buffer))))
      (or (cl-some #'is-it teamtypev--replacing)
          (cl-loop for depth from 1 to (minibuffer-depth)
                   for minibuffer = (get-buffer (format " *Minibuf-%d*" depth))
                   thereis (and minibuffer
                                (is-it (buffer-local-value 'teamtypev--minibuffer-from minibuffer))))))))

(defconst teamtypev--slice-s 0.2
  "How long patches are applied before Emacs is left to answer.")

(defconst teamtypev--apply-gc-bytes (ash 1 26)
  "The least `gc-cons-threshold' while patches are applied: each makes copies of the whole text.")

(defvar teamtypev--release-timer nil
  "The timer that applies the patches that a slice left.")

(defun teamtypev--apply-held ()
  "Apply the patches that wait, in order, while none has to.
After `teamtypev--slice-s', or when a key waits, the rest come later, so that Emacs answers in between."
  (let ((gc-cons-threshold (max gc-cons-threshold teamtypev--apply-gc-bytes))
        (end (+ (float-time) teamtypev--slice-s))
        (more t))
    (while (and more teamtypev--held teamtypev--client (not (teamtypev--must-wait-p)))
      (teamtypev--patch (pop teamtypev--held))
      (setq more (and (< (float-time) end) (not (input-pending-p)))))
    (when (and (not more) teamtypev--held (not (memq teamtypev--release-timer timer-list)))
      ;; Not at once: a timer that is due may run before a key is read.
      (setq teamtypev--release-timer (run-at-time 0.01 nil #'teamtypev--apply-all-held)))))

(defun teamtypev--apply-all-held ()
  "Apply the patches that wait in any buffer, as far as they may."
  (dolist (buffer (teamtypev--base-buffers))
    (when (buffer-local-value 'teamtypev--held buffer)
      (with-current-buffer buffer
        (teamtypev--apply-held)))))

(defun teamtypev--apply-all-held-soon ()
  "Apply the patches that wait once the command that is under way has ended."
  ;; A timer runs when Emacs next waits, so after what the command still does with what it read.
  (run-at-time 0 nil #'teamtypev--apply-all-held))

(defun teamtypev--note-minibuffer ()
  "Note which buffer the minibuffer that is being set up was opened from."
  (let ((window (minibuffer-selected-window)))
    (setq-local teamtypev--minibuffer-from (and window (window-buffer window)))))

(defun teamtypev--hold-while-replacing (replace &rest args)
  "Call REPLACE, which is `perform-replace', with ARGS while the buffer's patches wait."
  (unwind-protect
      (let ((teamtypev--replacing (cons (current-buffer) teamtypev--replacing)))
        (apply replace args))
    (teamtypev--apply-all-held-soon)))

;;; User Interface Modifications

(defun teamtypev--verify-file-modtime (original &optional buffer)
  "Let the daemon reconcile disk changes for shared BUFFER before a save."
  (with-current-buffer (or buffer (current-buffer))
    (if (teamtypev--synced-p)
        t
      (funcall original buffer))))

(defun teamtypev--prevent-prompt-when-file-changes-on-disk ()
  "Disables the supersession check, which is coming up because the daemon writes to disk."
  (defun teamtypev--suppress-supersession-check (original-fn &rest args)
  "Suppress supersession checks for teamtypev-controlled buffers."
  (if (teamtypev--synced-p)
      nil ; Return nil = don't prompt, proceed with edit.
      (apply original-fn args)))

  (advice-add 'ask-user-about-supersession-threat :around
              #'teamtypev--suppress-supersession-check))

;;; Setup

(defun teamtypev--setup ()
  "Set up TeamTypeV for the current Emacs session."
  (add-hook 'find-file-hook #'teamtypev--file-opened)
  (add-hook 'after-change-major-mode-hook #'teamtypev--after-major-mode)
  (add-hook 'kill-buffer-hook #'teamtypev--buffer-killed)
  (add-hook 'kill-emacs-hook #'teamtypev--quit)
  (add-hook 'kill-emacs-query-functions #'teamtypev--note-quit 'append)
  (add-hook 'before-revert-hook #'teamtypev--before-revert)
  (add-hook 'after-revert-hook #'teamtypev--file-opened)
  (add-hook 'after-save-hook #'teamtypev--after-save)
  (add-hook 'after-set-visited-file-name-hook #'teamtypev--visited-file-renamed)
  (advice-add 'verify-visited-file-modtime :around #'teamtypev--verify-file-modtime)
  (add-hook 'minibuffer-setup-hook #'teamtypev--note-minibuffer)
  (add-hook 'minibuffer-exit-hook #'teamtypev--apply-all-held-soon)
  (advice-add 'perform-replace :around #'teamtypev--hold-while-replacing)
  (teamtypev--prevent-prompt-when-file-changes-on-disk))
(teamtypev--setup)

(provide 'teamtypev)
