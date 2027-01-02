;;; teamtypev-test.el --- tests of the editor side of the daemon-editor protocol  -*- lexical-binding: t; -*-

;; SPDX-FileCopyrightText: 2026 TeamTypeV contributors
;;
;; SPDX-License-Identifier: AGPL-3.0-or-later

;; Without a daemon: `jsonrpc-async-request' is replaced by a recorder.
;; Run from emacs-plugin: emacs --batch -L . -l teamtypev -l test/teamtypev-test.el -f ert-run-tests-batch-and-exit

(require 'ert)
(require 'cl-lib)
(require 'teamtypev)

(defvar teamtypev-test--sent nil "Recorded edit requests, newest first, as (REVISION . DELTA-LIST).")
(defconst teamtypev-test--path "/tmp/teamtypev-test-dir/file.txt")

(defmacro teamtypev-test--with-buffer (content &rest body)
  "Run BODY in a synced, tracked buffer holding CONTENT."
  (declare (indent 1))
  `(let ((teamtypev-test--sent nil))
     (cl-letf (((symbol-function 'jsonrpc-async-request)
                (lambda (_conn method params &rest _)
                  (when (eq method 'edit)
                    (push (cons (plist-get params :revision) (append (plist-get params :delta) nil))
                          teamtypev-test--sent)))))
       (with-temp-buffer
         (insert ,content)
         (setq-local buffer-file-name teamtypev-test--path
                     buffer-file-truename teamtypev-test--path)
         (setq-local teamtypev--client (list :connection nil)
                     teamtypev--synced t
                     teamtypev--editor-revision 0
                     teamtypev--daemon-revision 0
                     teamtypev--shadow (teamtypev--buffer-content))
         (teamtypev--track-changes)
         ,@body))))

(defun teamtypev-test--daemon-edit (revision sl sc el ec text)
  (teamtypev--handle-edit-notification
   (list :uri (teamtypev--path-to-uri teamtypev-test--path) :revision revision
         :delta (vector (list :range (list :start (list :line sl :character sc)
                                           :end (list :line el :character ec))
                              :replacement text)))))

(defun teamtypev-test--range (edit)
  (let ((r (plist-get edit :range)))
    (list (plist-get (plist-get r :start) :line) (plist-get (plist-get r :start) :character)
          (plist-get (plist-get r :end) :line) (plist-get (plist-get r :end) :character)
          (plist-get edit :replacement))))

(defun teamtypev-test--only-edit ()
  (should (= 1 (length teamtypev-test--sent)))
  (should (= 1 (length (cdar teamtypev-test--sent))))
  (teamtypev-test--range (cadar teamtypev-test--sent)))

(ert-deftest teamtypev-narrowed-local-edit-uses-whole-buffer-positions ()
  (teamtypev-test--with-buffer "a\nb\nc"
    (narrow-to-region 5 6)
    (goto-char 5)
    (insert "x")
    (should (equal (teamtypev-test--only-edit) '(2 0 2 0 "x")))))

(ert-deftest teamtypev-replace-regexp-in-region-reports-right-ranges ()
  (teamtypev-test--with-buffer "\U0001F600\na b"
    (replace-regexp-in-region "\n" "Z\n" 1 5)
    (should (equal (teamtypev-test--only-edit) '(0 1 1 0 "Z\n")))))

(ert-deftest teamtypev-region-wide-before-change-narrow-after-change ()
  ;; `upcase-region' reports the whole region before, and only the changed part after.
  (teamtypev-test--with-buffer "éa\nbcd\n"
    (upcase-region 1 8)
    (should (equal (buffer-string) "ÉA\nBCD\n"))
    (should (equal (teamtypev--buffer-content) teamtypev--shadow))
    ;; Applying the sent edits to the old text gives the new text.
    (let ((text "éa\nbcd\n"))
      (dolist (d (reverse teamtypev-test--sent))
        (let* ((e (car (cdr d)))
               (r (teamtypev-test--range e))
               (lines (split-string text "\n"))
               (off (lambda (l c) (+ c (cl-loop for i below l sum (1+ (length (nth i lines))))))))
          (setq text (concat (substring text 0 (funcall off (nth 0 r) (nth 1 r)))
                             (nth 4 r)
                             (substring text (funcall off (nth 2 r) (nth 3 r)))))))
      (should (equal text (buffer-string))))))

(ert-deftest teamtypev-after-change-without-before-change-is-harmless ()
  (teamtypev-test--with-buffer "ab\n"
    (goto-char 2)
    (insert-buffer-substring (current-buffer) 2 2)
    (should (null teamtypev-test--sent))
    (should (= teamtypev--editor-revision 0))))

(ert-deftest teamtypev-local-edit-revisions ()
  (teamtypev-test--with-buffer "ab"
    (goto-char 1)
    (insert "x")
    (should (equal (caar teamtypev-test--sent) 0))
    (should (= teamtypev--editor-revision 1))
    (teamtypev-test--daemon-edit 1 0 0 0 0 "D")
    (should (= teamtypev--daemon-revision 1))
    (goto-char 1)
    (insert "y")
    (should (equal (caar teamtypev-test--sent) 1))
    (should (= teamtypev--editor-revision 2))
    (should (equal (buffer-string) "yDxab"))))

(ert-deftest teamtypev-stale-daemon-edit-is-ignored ()
  (teamtypev-test--with-buffer "ab"
    (insert "x")
    (teamtypev-test--daemon-edit 0 0 0 0 0 "STALE")
    (should (equal (buffer-string) "abx"))
    (should (= teamtypev--daemon-revision 0))
    (should (= 1 (length teamtypev-test--sent)))))

(ert-deftest teamtypev-daemon-edit-applies-in-narrowed-buffer-without-echo ()
  (teamtypev-test--with-buffer "a\nb\nc"
    (narrow-to-region 5 6)
    (teamtypev-test--daemon-edit 0 0 1 0 1 "\U0001F600")
    (should (equal (save-restriction (widen) (buffer-string)) "a\U0001F600\nb\nc"))
    (should (null teamtypev-test--sent))
    (should (= teamtypev--daemon-revision 1))
    (should (buffer-narrowed-p))))

(ert-deftest teamtypev-unappliable-daemon-edit-is-answered-with-empty-delta ()
  (dolist (bad '((5 0 5 0) (0 9 0 9) (1 0 1 0) (0 0 2 0)))
    (teamtypev-test--with-buffer "ab"        ; no final newline: no line 1
      (apply #'teamtypev-test--daemon-edit 0 (append bad '("X")))
      (should (equal (buffer-string) "ab"))
      (should (= teamtypev--daemon-revision 0))
      (should (= teamtypev--editor-revision 1))
      (should (equal teamtypev-test--sent '((0)))) ; revision 0 = daemon_revision, empty delta
      (should (null teamtypev--ignore-changes))
      ;; later local edits are still sent
      (insert "z")
      (should (= 2 (length teamtypev-test--sent))))))

(ert-deftest teamtypev-final-empty-line-exists-only-after-newline ()
  (teamtypev-test--with-buffer "ab\n"
    (teamtypev-test--daemon-edit 0 1 0 1 0 "X")
    (should (equal (buffer-string) "ab\nX"))
    (should (= teamtypev--daemon-revision 1))))

(ert-deftest teamtypev-apply-error-does-not-ignore-later-edits ()
  (teamtypev-test--with-buffer "ab"
    (put-text-property 1 2 'modification-hooks (list (lambda (&rest _) (error "No"))))
    (teamtypev-test--daemon-edit 0 0 0 0 1 "X")
    (should (equal (buffer-string) "ab"))
    (should (null teamtypev--ignore-changes))
    (should (equal teamtypev-test--sent '((0))))))

(ert-deftest teamtypev-edits-outside-a-synced-session-are-dropped ()
  (teamtypev-test--with-buffer "ab"
    (setq-local teamtypev--synced nil)   ; open not acknowledged yet, or closed
    (teamtypev-test--daemon-edit 0 0 0 0 0 "X")
    (should (equal (buffer-string) "ab"))
    (should (= teamtypev--daemon-revision 0))
    (should (null teamtypev-test--sent))))

(ert-deftest teamtypev-open-answer-of-an-old-session-does-not-sync-the-new-one ()
  (teamtypev-test--with-buffer "ab"
    (let ((old (list 'session)) (new (list 'session)))
      (setq-local teamtypev--session new teamtypev--synced nil)
      (cl-letf (((symbol-function 'find-buffer-visiting) (lambda (_) (current-buffer))))
        (teamtypev--open-answered teamtypev-test--path old)
        (should-not teamtypev--synced)
        (teamtypev--open-answered teamtypev-test--path new)
        (should teamtypev--synced)))))

;; Randomized protocol scenarios against a reference state machine of the rules proved in
;; editor_proof: local edits, daemon edits with arbitrary revisions (fitting or not), close, reopen,
;; and answers to current and stale open requests, in random order.
(ert-deftest teamtypev-random-protocol-scenarios ()
  (dotimes (seed 150)
    (random (format "seed-%d" seed))
    (teamtypev-test--with-buffer "abc\ndef\n"
      (let ((live nil) (dr 0) (er 0) (tokens nil) (pending nil))
        (setq-local teamtypev--synced nil)
        (cl-flet ((open () (let ((tok (list 'session)))
                             (push tok tokens)
                             (setq pending tok live nil)
                             (setq-local teamtypev--session tok teamtypev--synced nil)))
                  (close () (setq pending nil live nil)
                            (setq-local teamtypev--session nil teamtypev--synced nil)))
          (open)
          (dotimes (step 40)
            (let* ((kind (1+ (random 7))) (n (length teamtypev-test--sent))
                   (ctx (format "seed %d step %d kind %d" seed step kind)))
              (cl-letf (((symbol-function 'find-buffer-visiting) (lambda (_) (current-buffer))))
                (pcase kind
                  (1 (let* ((tok (or (nth (random (max 1 (length tokens))) tokens) (list 'unknown))))
                       (setq tokens (delq tok tokens))
                       (teamtypev--open-answered teamtypev-test--path tok)
                       (when (and pending (eq tok pending))
                         (setq live t dr 0 er 0 pending nil
                               teamtypev-test--sent nil
                               n 0)
                         (setq-local teamtypev--editor-revision 0 teamtypev--daemon-revision 0
                                     teamtypev--shadow (teamtypev--buffer-content)))))
                  (2 (close))
                  (3 (when (or (null teamtypev--session) (= 1 (random 2))) (open)))
                  (4 (save-excursion (goto-char 1) (insert "x"))
                     (if live
                         (progn (should (= (length teamtypev-test--sent) (1+ n)))
                                (should (= (caar teamtypev-test--sent) dr))
                                (setq er (1+ er)))
                       (when teamtypev--synced (ert-fail ctx))))
                  (t (let* ((revs (list er er (1- er) (1+ er) 0))
                            (rev (nth (random (length revs)) revs))
                            (fits (> (random 3) 0))
                            (before (buffer-string)))
                       (if fits
                           (teamtypev-test--daemon-edit rev 0 0 0 0 "D")
                         (teamtypev-test--daemon-edit rev 40 0 40 0 "BAD"))
                       (if (and live (= rev er))
                           (if fits
                               (progn (should (equal (buffer-string) (concat "D" before)))
                                      (should (= (length teamtypev-test--sent) n))
                                      (setq dr (1+ dr)))
                             (should (equal (buffer-string) before))
                             (should (= (length teamtypev-test--sent) (1+ n)))
                             (should (equal (car teamtypev-test--sent) (cons dr nil)))
                             (setq er (1+ er)))
                         (should (equal (buffer-string) before))
                         (should (= (length teamtypev-test--sent) n)))))))
              (when live
                (should (= teamtypev--daemon-revision dr))
                (should (= teamtypev--editor-revision er))))))))))

(ert-deftest teamtypev-multibyte-positions-count-characters ()
  (teamtypev-test--with-buffer "\U0001F600éb\n"
    (teamtypev-test--daemon-edit 0 0 2 0 3 "Z")
    (should (equal (buffer-string) "\U0001F600eZb\n"))
    (goto-char (point-max))
    (insert "\u65e5")
    (should (equal (teamtypev-test--only-edit) '(1 0 1 0 "日")))))

;;; teamtypev-test.el ends here

(ert-deftest teamtypev-test-uri-roundtrip-keeps-reserved-characters ()
  (dolist (name '("a#b" "a?b" "a%b" "a b" "a\\b" "a\u00e9" "a%20b" "a#b?c%20d e"))
    (let ((path (concat "/d/" name)))
      (should (equal path (teamtypev--uri-to-path (teamtypev--path-to-uri path))))
      (should-not (string-match-p "[#? \\]" (substring (teamtypev--path-to-uri path) 7))))))

(ert-deftest teamtypev-major-mode-change-keeps-sharing ()
  (teamtypev-test--with-buffer "ab"
    (text-mode)
    (insert "x")
    (should (= 1 (length teamtypev-test--sent)))
    (should teamtypev--synced)
    (should (memq #'teamtypev--save write-contents-functions))
    (should-not create-lockfiles)))

(defun teamtypev-test--use-coding (coding)
  "Give the tracked buffer the file coding system CODING, as if its file had been read with it."
  (setq-local buffer-file-coding-system coding)
  (setq teamtypev--shadow (teamtypev--buffer-content)))

(defun teamtypev-test--position (text offset)
  (let ((lines (split-string (substring text 0 offset) "\n")))
    (list :line (1- (length lines)) :character (length (car (last lines))))))

(ert-deftest teamtypev-crlf-and-bom-are-part-of-the-shared-text ()
  (teamtypev-test--with-buffer "a\nb\n"
    (teamtypev-test--use-coding 'utf-8-with-signature-dos)
    (should (equal teamtypev--shadow "\ufeffa\r\nb\r\n"))
    (goto-char 3)
    (insert "new\n")
    (should (equal (teamtypev-test--only-edit) '(1 0 1 0 "new\r\n")))
    ;; The daemon's diffs start and end between a CR and its LF.
    (teamtypev-test--daemon-edit 1 0 3 1 4 "")
    (should (equal (buffer-string) "a\nb\n"))
    (should (equal teamtypev--shadow "\ufeffa\r\nb\r\n"))
    (should (eq buffer-file-coding-system 'utf-8-with-signature-dos))
    ;; A bare LF cannot be shown in such a buffer: the CRs become visible.
    (teamtypev-test--daemon-edit 1 1 0 1 0 "lf\n")
    (should (equal (buffer-string) "\ufeffa\r\nlf\nb\r\n"))
    (should (equal (teamtypev--buffer-content) teamtypev--shadow))
    (should (= 1 (length teamtypev-test--sent)))))

(ert-deftest teamtypev-random-daemon-edits-of-crlf-buffers ()
  (random "crlf")
  (let ((atoms ["a" "é" "\r" "\n" "\r\n" "\r\n" "\ufeff"]))
    (dotimes (case 1500)
      (teamtypev-test--with-buffer (nth (random 4) '("" "x\ny" "xx\n\n" "x\n"))
        (teamtypev-test--use-coding (if (zerop (random 2)) 'utf-8-dos 'utf-8-with-signature-dos))
        (let* ((text teamtypev--shadow)
               (from (random (1+ (length text))))
               (to (+ from (random (1+ (- (length text) from)))))
               (new (mapconcat (lambda (_) (aref atoms (random (length atoms)))) (make-list (random 4) nil) ""))
               (expected (concat (substring text 0 from) new (substring text to))))
          ;; As the daemon sends a replacement: an insertion and a deletion at one place.
          (teamtypev--handle-edit-notification
           (list :uri (teamtypev--path-to-uri teamtypev-test--path) :revision 0
                 :delta (vector (list :range (list :start (teamtypev-test--position text from)
                                                   :end (teamtypev-test--position text from))
                                      :replacement new)
                                (list :range (list :start (teamtypev-test--position text from)
                                                   :end (teamtypev-test--position text to))
                                      :replacement ""))))
          (unless (and (equal (teamtypev--buffer-content) expected) (null teamtypev-test--sent))
            (ert-fail (list case text from to new (teamtypev--buffer-content)))))))))

(ert-deftest teamtypev-shares-every-utf-8-coding-system ()
  (dolist (case '((utf-8-unix . t) (utf-8-with-signature-unix . t) (utf-8-dos . t) (prefer-utf-8-unix . t)
                  (undecided-unix . t) (us-ascii-unix . t) (iso-latin-1-unix . nil)))
    (with-temp-buffer
      (setq-local buffer-file-coding-system (car case))
      (let (opened)
        (cl-letf (((symbol-function 'jsonrpc-request) #'ignore)
                  ((symbol-function 'jsonrpc-async-request)
                   (lambda (_conn method &rest _) (when (eq method 'open) (setq opened t)))))
          (teamtypev--open-file (list :connection nil :process nil) teamtypev-test--path))
        (should (equal (list (car case) opened) (list (car case) (cdr case))))))))

(ert-deftest teamtypev-read-only-buffer-follows-and-failing-edits-stop ()
  (teamtypev-test--with-buffer "ab"
    (setq buffer-read-only t)
    (teamtypev-test--daemon-edit 0 0 0 0 0 "R")
    (should (equal (buffer-string) "Rab"))
    (should (null teamtypev-test--sent))
    (let (closed)
      (cl-letf (((symbol-function 'jsonrpc-notify) (lambda (_conn method _params) (push method closed))))
        (dotimes (_ 6)
          (teamtypev-test--daemon-edit teamtypev--editor-revision 9 0 9 0 "BAD")))
      (should (equal teamtypev-test--sent '((1) (1))))
      (should (equal closed '(close)))
      (should buffer-read-only)
      (should-error (teamtypev--save) :type 'user-error))))

(ert-deftest teamtypev-open-answer-from-the-daemon-starts-applying-edits ()
  (with-temp-buffer
    (setq-local buffer-file-name teamtypev-test--path
                buffer-file-truename teamtypev-test--path)
    (let (answer)
      (cl-letf (((symbol-function 'jsonrpc-request) #'ignore)
                ((symbol-function 'jsonrpc-async-request)
                 (lambda (_conn method _params &rest args)
                   (when (eq method 'open) (setq answer (plist-get args :success-fn)))))
                ((symbol-function 'find-buffer-visiting) (lambda (_) (current-buffer))))
        (teamtypev--open-file (list :connection nil) teamtypev-test--path)
        (funcall answer "success")
        (teamtypev-test--daemon-edit 0 0 0 0 0 "theirs")))
    (should (equal (buffer-string) "theirs"))
    (set-buffer-modified-p nil)))

(ert-deftest teamtypev-late-answers-count-and-unanswered-text-is-named ()
  "The daemon answers `open' and edits once it has saved, however long that takes.
When it dies instead, jsonrpc.el reports an error for each request, and the user learns where the text is."
  (let ((process (make-process :name "teamtypev-test" :command '("sleep" "60") :noquery t))
        requests messages)
    (with-temp-buffer
      (rename-buffer "typed-here" t)
      (setq-local buffer-file-name teamtypev-test--path
                  buffer-file-truename teamtypev-test--path)
      (insert "ab")
      (cl-letf (((symbol-function 'jsonrpc-request) #'ignore)
                ((symbol-function 'jsonrpc-async-request)
                 (lambda (_conn method _params &rest args) (push (cons method args) requests)))
                ((symbol-function 'find-buffer-visiting) (lambda (_) (current-buffer)))
                ((symbol-function 'message) (lambda (&rest args) (push (apply #'format args) messages))))
        (teamtypev--open-file (list :root-dir "/tmp/teamtypev-test-dir/" :process process)
                              teamtypev-test--path)
        (goto-char 1)
        (insert "typed")
        (should (equal (mapcar #'car requests) '(edit open)))
        (dolist (request requests)
          (should (plist-member (cdr request) :timeout))
          (should-not (plist-get (cdr request) :timeout)))
        (delete-process process)
        (dolist (request requests)
          (funcall (plist-get (cdr request) :error-fn) '(:code -1 :message "Server died")))
        (should (= 2 (length requests)))
        (teamtypev--daemon-lost "/tmp/teamtypev-test-dir/"))
      (should buffer-read-only)
      (should (equal (buffer-string) "typedab"))
      (should (string-match-p "only in the buffer typed-here" (car messages)))
      (set-buffer-modified-p nil))))

(ert-deftest teamtypev-rejected-edit-reopens-without-losing-text ()
  (let (requests closed)
    (teamtypev-test--with-buffer "ab\n"
      (cl-letf (((symbol-function 'jsonrpc-async-request)
                 (lambda (_conn method params &rest args)
                   (setq requests (append requests (list (list method params args))))))
                ((symbol-function 'jsonrpc-notify) (lambda (_conn method _params) (push method closed)))
                ((symbol-function 'find-buffer-visiting) (lambda (_) (current-buffer))))
        (cl-flet ((params (n) (nth 1 (nth n requests)))
                  (answer (n key) (funcall (plist-get (nth 2 (nth n requests)) key) '(:message "Invalid edit")))
                  (type (text) (goto-char 1) (insert text)))
          (type "1")
          (answer 0 :success-fn)
          (type "2")
          (type "3")
          (answer 1 :error-fn)
          (answer 2 :error-fn)         ; of the session given up: ignored
          (should (equal (mapcar #'car requests) '(edit edit edit open edit)))
          (should (equal (plist-get (params 3) :content) "1ab\n"))
          (should (equal (plist-get (params 4) :revision) 0))
          (should (equal (teamtypev-test--range (aref (plist-get (params 4) :delta) 0)) '(0 0 0 0 "32")))
          (answer 3 :success-fn)
          (teamtypev-test--daemon-edit 1 0 0 0 0 "D")
          (should (equal (buffer-string) "D321ab\n"))
          (answer 4 :error-fn)         ; rejected again before anything was accepted
          (should (equal closed '(close)))
          (should buffer-read-only)
          (should (equal (buffer-string) "D321ab\n"))
          (should (= 5 (length requests))))))))

(ert-deftest teamtypev-saving-any-shared-buffer-asks-the-daemon ()
  (let ((file (make-temp-file "teamtypev-test")))
    (with-temp-buffer
      (setq-local buffer-file-name file
                  buffer-file-truename file)
      (set-visited-file-modtime)
      (setq-local buffer-file-coding-system 'utf-8-dos)
      (let (saved)
        (cl-letf (((symbol-function 'jsonrpc-request)
                   (lambda (_conn method _params)
                     (when (eq method 'save)
                       ;; As the real request leaves it, having read the daemon's answer.
                       (setq last-coding-system-used 'utf-8-unix saved t))))
                  ((symbol-function 'jsonrpc-async-request) #'ignore))
          (teamtypev--open-file (list :connection nil) file)
          (insert "x")
          (save-buffer))
        (set-buffer-modified-p nil)
        (should saved)
        (should (eq buffer-file-coding-system 'utf-8-dos))))
    (delete-file file)))

(ert-deftest teamtypev-save-as-moves-the-session-to-the-new-file ()
  (let* ((dir (file-name-as-directory (make-temp-file "teamtypev-test" t)))
         requests)
    (make-directory (concat dir ".teamtypev"))
    (cl-letf (((symbol-function 'teamtypev--find-or-create-client) (lambda (_) (list :connection nil)))
              ((symbol-function 'jsonrpc-request)
               (lambda (_conn method params)
                 (setq requests (append requests (list (cons method params))))))
              ((symbol-function 'jsonrpc-async-request)
               (lambda (_conn method params &rest _)
                 (setq requests (append requests (list (cons method params))))))
              ((symbol-function 'jsonrpc-notify)
               (lambda (_conn method params)
                 (setq requests (append requests (list (cons method params)))))))
      (dolist (target '(("new.txt" . nil) ("old.txt" . "theirs\n")))
        (when (cdr target)
          (write-region (cdr target) nil (concat dir (car target))))
        (with-temp-buffer
          (insert "mine\n")
          (setq-local buffer-file-name (concat dir "a.txt")
                      buffer-file-truename buffer-file-name)
          (teamtypev--open-file (list :connection nil) buffer-file-name)
          (setq requests nil)
          (write-file (concat dir (car target)))
          (should (equal (mapcar #'car requests) '(close daemonWriter open edit save)))
          (should (string-suffix-p "a.txt" (plist-get (cdr (nth 0 requests)) :uri)))
          (should (string-suffix-p (car target) (plist-get (cdr (nth 2 requests)) :uri)))
          (should (equal (plist-get (cdr (nth 2 requests)) :content) (or (cdr target) "")))
          (should (equal teamtypev--shadow "mine\n"))
          (set-buffer-modified-p nil))))
    (delete-directory dir t)))

(defun teamtypev-test--filter (regexp text)
  "The characters of TEXT that match REGEXP, in order."
  (let ((case-fold-search nil))
    (mapconcat (lambda (c) (if (string-match-p regexp (string c)) (string c) "")) text "")))

(defun teamtypev-test--random-string (alphabet max)
  (mapconcat (lambda (_) (string (aref alphabet (random (length alphabet))))) (make-list (1+ (random max)) nil) ""))

(defun teamtypev-test--local-position (text offset)
  (list :line (cl-count ?\n text :end offset)
        :character (- offset (1+ (or (cl-position ?\n text :from-end t :end offset) -1)))))

(defun teamtypev-test--remote-edits (changes)
  "Have another person make CHANGES, a list of (START END REPLACEMENT) in offsets of the buffer."
  (let ((text (teamtypev--buffer-content)))
    (teamtypev--handle-edit-notification
     (list :uri (teamtypev--path-to-uri teamtypev-test--path) :revision teamtypev--editor-revision
           :delta (vconcat (mapcar (lambda (change)
                                     (list :range (list :start (teamtypev-test--local-position text (car change))
                                                        :end (teamtypev-test--local-position text (cadr change)))
                                           :replacement (caddr change)))
                                   changes))))))

(defun teamtypev-test--remote-edit (start end replacement)
  "Have another person replace the offsets START to END of the buffer with REPLACEMENT."
  (teamtypev-test--remote-edits (list (list start end replacement))))

(defun teamtypev-test--daemon-change (line)
  "The change that indents LINE."
  (list :range (list :start (list :line line :character 0) :end (list :line line :character 0))
        :replacement "  "))

(defun teamtypev-test--random-changes (size replacing)
  "One to three changes in order in a text of SIZE characters, deleting some if REPLACING."
  (let ((points (sort (cl-loop repeat (* 2 (1+ (random 3))) collect (random (1+ size))) #'<)))
    (cl-loop for (start limit) on points by #'cddr
             for end = (if replacing (min limit (+ start (random 4))) start)
             collect (list start end (if (and replacing (zerop (random 2))) ""
                                       (teamtypev-test--random-string "XYZ" 2))))))

(defun teamtypev-test--replay (model)
  "Apply the recorded local edits to MODEL, the daemon's text, and forget them."
  (dolist (sent (reverse teamtypev-test--sent) (progn (setq teamtypev-test--sent nil) model))
    (dolist (edit (cdr sent))
      (pcase-let* ((`(,sl ,sc ,el ,ec ,text) (teamtypev-test--range edit))
                   (beg (teamtypev--line-col-to-offset model sl sc))
                   (end (teamtypev--line-col-to-offset model el ec)))
        (setq model (concat (substring model 0 beg) text (substring model end)))))))

(defvar teamtypev-test--last-command nil)

(defun teamtypev-test--command (function)
  "Run FUNCTION as the command loop would, one undo group per command.
Return nil if it had nothing to do."
  (setq last-command teamtypev-test--last-command this-command function)
  (let ((done (condition-case nil
                  (progn (funcall function) t)
                (user-error (setq this-command nil)))))
    (setq teamtypev-test--last-command this-command)
    (undo-boundary)
    done))

;; 🧑 "when others' inserted text ends with a newline and lands exactly at a cursor in column 0,
;; the cursor goes after it: it stays with its own line."
(ert-deftest teamtypev-a-line-of-others-at-a-resting-cursor-goes-before-it ()
  (save-window-excursion
    (teamtypev-test--with-buffer "a\n\n"
      (switch-to-buffer (current-buffer))
      (let ((other (split-window)))
        (goto-char 3)
        (set-window-point other 3)
        (set-marker (mark-marker) 3)
        (teamtypev-test--daemon-edit 0 1 0 1 0 "X\n")
        (should (= (point) 5))
        (should (= (window-point other) 5))
        (should (= (mark t) 5))
        (insert "typed")
        (should (equal (buffer-string) "a\nX\ntyped\n"))))))

(ert-deftest teamtypev-other-inserts-leave-the-cursor-where-it-is ()
  (teamtypev-test--with-buffer "ab\n"
    (goto-char 2)                        ; not at the start of a line
    (teamtypev-test--daemon-edit 0 0 1 0 1 "X\n")
    (should (= (point) 2))
    (goto-char 1)                        ; no whole line
    (teamtypev-test--daemon-edit 0 0 0 0 0 "Y")
    (should (= (point) 1))))

(defmacro teamtypev-test--with-undo-buffer (content &rest body)
  (declare (indent 1))
  `(teamtypev-test--with-buffer ""
     (save-window-excursion
       (switch-to-buffer (current-buffer))
       (let ((teamtypev--ignore-changes t))
         (insert ,content))
       (setq teamtypev--shadow (teamtypev--buffer-content))
       (buffer-enable-undo)
       (setq teamtypev-test--last-command nil)
       ,@body)))

(ert-deftest teamtypev-undo-keeps-the-text-of-others ()
  (teamtypev-test--with-undo-buffer "ab\n"
    (teamtypev-test--command (lambda () (interactive) (goto-char 2) (insert "mine")))
    (teamtypev-test--remote-edit 0 0 "THEIRS ")
    (teamtypev-test--command #'undo)
    (should (equal (buffer-string) "THEIRS ab\n"))
    (teamtypev-test--command #'ignore)
    (teamtypev-test--command #'undo-redo)
    (should (equal (buffer-string) "THEIRS amineb\n"))))

(ert-deftest teamtypev-random-undo-with-remote-edits ()
  ;; Others type upper case, the user lower case, and Greek letters were there before: the upper
  ;; case text never changes by what the user does, and undoing all leaves only the others' edits.
  (random "undo")
  (let ((n-full 0) (n-cut 0) (initial "αβγδ\nεζηθ\n"))
    (dotimes (case 600)
      (teamtypev-test--with-undo-buffer initial
        (let ((model initial) (gone nil) (cut nil) (trace nil))
          (cl-letf* ((rebase (symbol-function 'teamtypev--rebase-history))
                     ((symbol-function 'teamtypev--rebase-history)
                      (lambda (&rest args) (let ((ok (apply rebase args))) (unless ok (setq cut t)) ok))))
            (dotimes (step 25)
              (let ((others (teamtypev-test--filter "[A-Z]" (buffer-string)))
                    (kind (random 9))
                    (size (buffer-size)))
                (push kind trace)
                (pcase kind
                  ((or 0 1) (teamtypev-test--command
                             (lambda () (interactive)
                               (goto-char (1+ (random (1+ (buffer-size)))))
                               (insert (teamtypev-test--random-string "abc\n" 3)))))
                  (2 (teamtypev-test--command
                      (lambda () (interactive)
                        ;; Delete some text that is not another's.
                        (goto-char (1+ (random (1+ (buffer-size)))))
                        (let ((start (point)))
                          (skip-chars-forward "^A-Z" (+ start 1 (random 4)))
                          (delete-region start (point))))))
                  (3 (teamtypev-test--command #'undo))
                  (4 (teamtypev-test--command #'undo-redo))
                  (5 (teamtypev-test--command
                      (lambda () (interactive)
                        (let ((transient-mark-mode t))
                          (goto-char (1+ (random (1+ (buffer-size)))))
                          (set-mark (1+ (random (1+ (buffer-size)))))
                          (setq mark-active t)
                          (undo)))))
                  (_ (let ((changes (teamtypev-test--random-changes size (= kind 8))))
                       (setq model (teamtypev-test--replay model))
                       (teamtypev-test--remote-edits changes)
                       (dolist (change (reverse changes))
                         (pcase-let ((`(,start ,end ,new) change))
                           (setq gone (concat gone (teamtypev-test--filter "[α-ω]" (substring model start end)))
                                 model (concat (substring model 0 start) new (substring model end))))))))
                (setq model (teamtypev-test--replay model))
                (unless (and (equal model (buffer-string)) (equal teamtypev--shadow model))
                  (ert-fail (list :diverged case (reverse trace) model (buffer-string))))
                (when (< kind 6)
                  (unless (equal others (teamtypev-test--filter "[A-Z]" (buffer-string)))
                    (ert-fail (list :others case (reverse trace) others (buffer-string)))))))
            (let ((others (teamtypev-test--filter "[A-Z]" (buffer-string))))
              (teamtypev-test--command #'ignore)
              (let ((n 0))
                (while (teamtypev-test--command #'undo)
                  (should (< (cl-incf n) 1000))))
              (setq model (teamtypev-test--replay model))
              (unless (and (equal model (buffer-string))
                           (equal others (teamtypev-test--filter "[A-Z]" model)))
                (ert-fail (list :undo-all case (reverse trace) others model)))
              (if cut
                  (cl-incf n-cut)
                (cl-incf n-full)
                (let ((expected (cl-remove-if (lambda (c) (cl-position c gone))
                                              (teamtypev-test--filter "[α-ω]" initial))))
                  (unless (and (equal (teamtypev-test--filter "[^A-Z\n]" model) expected))
                    (ert-fail (list :not-only-others case (reverse trace) model gone))))))))))
    ;; Both kinds of history must have been exercised.
    (should (> n-full 50))
    (should (> n-cut 100))))

(ert-deftest teamtypev-undo-in-region-spares-the-text-of-others ()
  (teamtypev-test--with-undo-buffer "ab\n"
    (teamtypev-test--remote-edit 0 0 "THEIRS ")
    ;; Emacs's own choice of changes within a region can cover text that was never in them.
    (let ((undo-in-progress t)
          (undo-in-region t))
      (should-error (primitive-undo 1 (list (cons 1 4))) :type 'user-error))
    (should (equal (buffer-string) "THEIRS ab\n"))))

(ert-deftest teamtypev-cursor-notifications-are-silent ()
  (let (messages)
    (cl-letf (((symbol-function 'message) (lambda (&rest args) (push args messages))))
      (teamtypev--handle-notification nil 'cursor '(:uri "file:///x" :ranges [])))
    (should-not messages)))

(ert-deftest teamtypev-many-changes-in-one-edit-are-applied-quickly ()
  ;; Another re-indents a large CRLF file after the user changed many of its lines.
  (teamtypev-test--with-undo-buffer ""
    (let ((teamtypev--ignore-changes t))
      (dotimes (i 5000)
        (insert (format "line %05d of some ordinary text\n" i)))
      (set-buffer-file-coding-system 'utf-8-dos t)
      (setq buffer-undo-list nil)
      (dotimes (i 1000)
        (teamtypev-test--command (lambda () (interactive) (goto-char (1+ (* 33 i 3))) (insert "x")))))
    (setq teamtypev--shadow (teamtypev--buffer-content))
    (let ((delta (vconcat (cl-loop for i below 5000 collect (teamtypev-test--daemon-change i))))
          (start (float-time)))
      (should (teamtypev--apply-delta delta))
      (should (< (- (float-time) start) 20)))
    (teamtypev-test--command #'undo)
    (should (= (buffer-size) (+ (* 5000 35) 999)))))
