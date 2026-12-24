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
