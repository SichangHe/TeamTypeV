;;; teamtypev-test.el --- tests of the editor side of the daemon-editor protocol  -*- lexical-binding: t; -*-

;; SPDX-FileCopyrightText: 2026 TeamTypeV contributors
;;
;; SPDX-License-Identifier: AGPL-3.0-or-later

;; Without a daemon: `jsonrpc-async-request' is replaced by a recorder.
;; Run from emacs-plugin: emacs --batch -L . -l teamtypev -l test/teamtypev-test.el -f ert-run-tests-batch-and-exit

(require 'ert)
(require 'cl-lib)
(require 'teamtypev)

;; Without a client: what would be sent to it is recorded.

(require 'ert)
(require 'cl-lib)
(require 'teamtypev)

(defvar teamtypev-test--sent nil "What the client was sent, newest first, as (METHOD . PARAMS).")
(defvar teamtypev-test--texts nil "The buffer's texts as the client knows them, newest first.")
(defconst teamtypev-test--path "/tmp/teamtypev-test-dir/file.txt")

(defmacro teamtypev-test--with-client (&rest body)
  "Run BODY with what a client would be sent recorded."
  (declare (indent 0))
  `(let (teamtypev-test--sent teamtypev-test--texts teamtypev--unreported)
     (cl-letf (((symbol-function 'jsonrpc-notify)
                (lambda (_conn method params)
                  (push (cons method params) teamtypev-test--sent)
                  (when (plist-get params :text)
                    (push (plist-get params :text) teamtypev-test--texts))
                  (when-let ((region (plist-get params :region)))
                    ;; As the client does it.
                    (let* ((old (car teamtypev-test--texts))
                           (from (plist-get region :from))
                           (new (concat (substring old 0 from) (plist-get region :text)
                                        (substring old (+ from (plist-get region :n))))))
                      (unless (= (length new) (plist-get region :length))
                        (error "The two texts differ: %S %S" old region))
                      (push new teamtypev-test--texts))))))
       ,@body)))

(defun teamtypev-test--shared ()
  "Take the current buffer's text for what its client has."
  (setq-local teamtypev--tick (buffer-chars-modified-tick))
  (setq-local teamtypev--hooked-tick teamtypev--tick)
  (setq teamtypev-test--texts (list (teamtypev--buffer-content))
        teamtypev--unreported nil))

(defmacro teamtypev-test--with-buffer (content &rest body)
  "Run BODY in a shared buffer holding CONTENT."
  (declare (indent 1))
  `(teamtypev-test--with-client
     (with-temp-buffer
       (insert ,content)
       (setq-local buffer-file-name teamtypev-test--path
                   buffer-file-truename teamtypev-test--path)
       (setq-local teamtypev--client (list :connection 'the-client)
                   teamtypev--tab "tab"
                   teamtypev--file teamtypev-test--path
                   teamtypev--synced t)
       (teamtypev-test--shared)
       (teamtypev--track-changes)
       (add-hook 'write-contents-functions #'teamtypev--save nil t)
       (unwind-protect (progn ,@body)
         (setq-local teamtypev--client nil)
         (set-buffer-modified-p nil)))))

(defun teamtypev-test--patch (turn delta)
  (teamtypev--handle-notification 'the-client 'patch (list :tab "tab" :turn turn :delta delta)))

(defun teamtypev-test--patch-one (turn sl sc el ec text)
  (teamtypev-test--patch
   turn (vector (list :range (list :start (list :line sl :character sc)
                                   :end (list :line el :character ec))
                      :replacement text))))

(defun teamtypev-test--methods ()
  (reverse (mapcar #'car teamtypev-test--sent)))

(ert-deftest teamtypev-changes-of-one-command-are-one-report-of-the-whole-text ()
  (teamtypev-test--with-buffer "a\nb\nc"
    (narrow-to-region 5 6)
    (goto-char 5)
    (insert "x")
    (insert "y")
    (should (null teamtypev-test--sent))
    (teamtypev--report-all)
    (should (equal teamtypev-test--sent
                   '((change :tab "tab" :region (:from 4 :n 0 :text "xy" :length 7)))))
    (should (equal (car teamtypev-test--texts) "a\nb\nxyc"))
    (should (= teamtypev--turn 1))
    (teamtypev--report-all)
    (should (= (length teamtypev-test--sent) 1))))

(ert-deftest teamtypev-applies-a-patch-and-says-so ()
  (teamtypev-test--with-buffer "a\nb\nc"
    (narrow-to-region 5 6)
    (teamtypev-test--patch-one 0 0 1 0 1 "\U0001F600")
    (should (equal (save-restriction (widen) (buffer-string)) "a\U0001F600\nb\nc"))
    (should (equal teamtypev-test--sent '((applied :tab "tab" :seen 1))))
    (should (buffer-narrowed-p))
    (teamtypev--report-all)
    (should (= (length teamtypev-test--sent) 1))))

;; An older text that the client was given is on disk only if somebody put it there.
(ert-deftest teamtypev-only-what-may-still-be-written-is-overwritten-unasked ()
  (let ((file (make-temp-file "teamtypev-test")))
    (unwind-protect
        (cl-flet ((known (disk) (write-region disk nil file nil 'silent) (teamtypev--file-is-known)))
          (teamtypev-test--with-buffer "e"
            (setq-local buffer-file-name file)
            (mapc #'teamtypev--note-reported '("a" "b" "c" "d" "e"))
            (should (known "c"))         ; the daemon may still be at it
            (should-not (known "b"))
            (write-region "e" nil file nil 'silent)
            (cl-letf (((symbol-function 'display-warning) #'ignore)
                      ((symbol-function 'message) #'ignore))
              (teamtypev--stopped "a test"))
            (should-not (known "d"))))  ; the newest was written
      (delete-file file))))

;; A patch comes only once the daemon has saved all it was given before.
(ert-deftest teamtypev-after-a-patch-no-older-text-is-overwritten-unasked ()
  (let ((file (make-temp-file "teamtypev-test")))
    (unwind-protect
        (teamtypev-test--with-buffer "a\n"
          (setq-local buffer-file-name file)
          (teamtypev--note-reported "typed\n")
          (teamtypev-test--patch-one 0 0 0 0 0 "X")
          (write-region "typed\n" nil file nil 'silent)
          (should-not (teamtypev--file-is-known)))
      (delete-file file))))

;; Else the daemon would take the text of the patch for typed, and it would be there twice.
(ert-deftest teamtypev-what-fails-after-a-patch-leaves-it-applied ()
  (dolist (fails '(teamtypev--move-cursor teamtypev--rebase-history teamtypev--end-stale-undo))
    (teamtypev-test--with-buffer "a\n\n"
      (buffer-enable-undo)
      (goto-char 3)
      (push '(1 . 2) buffer-undo-list)
      (cl-letf (((symbol-function fails) (lambda (&rest _) (error "Fails")))
                ((symbol-function 'message) #'ignore))
        (teamtypev-test--patch-one 0 1 0 1 0 "X\n"))
      (should (equal (buffer-string) "a\nX\n\n"))
      (should (equal (teamtypev-test--methods) '(applied))))))

(ert-deftest teamtypev-text-of-an-unanswered-patch-is-never-reported-as-typed ()
  ;; The text of the patch is in the buffer, and `applied' is not said yet.
  (dolist (case `((kill-emacs ,#'teamtypev--quit (close))
                  (error ,(lambda () (error "Fails")) (applied))
                  (quit ,(lambda () (signal 'quit nil)) (applied))
                  (C-g ,(lambda () (setq quit-flag t)) (applied))
                  (throw ,(lambda () (throw 'out nil)) (applied))))
    (pcase-let ((`(,name ,meanwhile ,said) case))
      (teamtypev-test--with-buffer "a\n"
        (let ((interrupt (lambda (new) (funcall meanwhile) new)))
          (advice-add 'teamtypev--apply-delta :filter-return interrupt)
          (unwind-protect
              (condition-case nil
                  (catch 'out (teamtypev-test--patch-one 0 0 0 0 0 "THEIRS\n"))
                ((error quit) nil))
            (advice-remove 'teamtypev--apply-delta interrupt)))
        (setq quit-flag nil)
        (teamtypev--report)
        (should (equal (cons name (teamtypev-test--methods)) (cons name said)))))))

;; When others' inserted text ends with a newline and lands exactly at a cursor in column 0,
;; the cursor goes after it: it stays with its own line.
(ert-deftest teamtypev-a-line-of-others-at-a-resting-cursor-goes-before-it ()
  (save-window-excursion
    (teamtypev-test--with-buffer "a\n\n"
      (switch-to-buffer (current-buffer))
      (let ((other (split-window)))
        (goto-char 3)
        (set-window-point other 3)
        (set-marker (mark-marker) 3)
        (teamtypev-test--patch-one 0 1 0 1 0 "X\n")
        (should (= (point) 5))
        (should (= (window-point other) 5))
        (should (= (mark t) 5))
        (insert "typed")
        (should (equal (buffer-string) "a\nX\ntyped\n"))))))

(ert-deftest teamtypev-other-inserts-leave-the-cursor-where-it-is ()
  (teamtypev-test--with-buffer "ab\n"
    (goto-char 2)                        ; not at the start of a line
    (teamtypev-test--patch-one 0 0 1 0 1 "X\n")
    (should (= (point) 2))
    (goto-char 1)                        ; no whole line
    (teamtypev-test--patch-one 0 0 0 0 0 "Y")
    (should (= (point) 1))))

(ert-deftest teamtypev-a-patch-that-crossed-a-change-is-dropped ()
  (teamtypev-test--with-buffer "ab"
    (insert "x")                        ; not reported yet
    (teamtypev-test--patch-one 0 0 0 0 0 "STALE")
    (should (equal (buffer-string) "abx"))
    (should (equal (teamtypev-test--methods) '(change)))
    (teamtypev-test--patch-one 0 0 0 0 0 "STALE") ; made before the report
    (should (equal (buffer-string) "abx"))
    (should (= teamtypev--seen 0))
    (teamtypev-test--patch-one 1 0 0 0 0 "D")
    (should (equal (buffer-string) "Dabx"))))

;; An indirect buffer has a copy of its base buffer's variables, the patches that wait among them.
(ert-deftest teamtypev-an-indirect-buffer-applies-nothing-that-waits ()
  (teamtypev-test--with-buffer "ab\n"
    (let (clone)
      (cl-letf (((symbol-function 'teamtypev--must-wait-p) (lambda () t)))
        (teamtypev-test--patch-one 0 0 0 0 0 "X"))
      (unwind-protect
          (progn
            (setq clone (make-indirect-buffer (current-buffer) " *teamtypev clone*" t))
            (teamtypev--apply-all-held)
            (should (equal (buffer-string) "Xab\n"))
            ;; The client is told once, and nothing else.
            (should (equal (teamtypev-test--methods) '(applied)))
            (should (= teamtypev--seen 1))
            ;; Nor does its copy tell whether the text is shared.
            (setq-local teamtypev--synced nil)
            (with-current-buffer clone
              (should-not (teamtypev--synced-p))))
        (kill-buffer clone)))))

;; Many patches that waited must not keep Emacs from answering.
(defun teamtypev-test--hold (n)
  "Make N patches wait, each adding a line at the top."
  (cl-letf (((symbol-function 'teamtypev--must-wait-p) (lambda () t)))
    (dotimes (_ n)
      (teamtypev-test--patch-one 0 0 0 0 0 "X\n"))))

(ert-deftest teamtypev-patches-that-waited-are-applied-in-slices ()
  (teamtypev-test--with-buffer "a\n"
    (teamtypev-test--hold 3)
    (let ((teamtypev--slice-s 0) teamtypev--release-timer)
      (teamtypev--apply-held)
      (should (equal (buffer-string) "X\na\n"))
      (should (equal (teamtypev-test--methods) '(applied)))
      (should (memq teamtypev--release-timer timer-list))
      ;; A command that must hold stops the rest.
      (cl-letf (((symbol-function 'teamtypev--must-wait-p) (lambda () t)))
        (teamtypev--apply-held))
      (should (= (length teamtypev--held) 2))
      (teamtypev--apply-held)
      (teamtypev--apply-held)
      (should (equal (buffer-string) "X\nX\nX\na\n"))
      (should (= teamtypev--seen 3))
      (cancel-timer teamtypev--release-timer))))

;; Each patch copies the whole text: with Emacs's own threshold, collecting took most of the time.
(ert-deftest teamtypev-patches-that-waited-are-applied-without-much-collecting ()
  (teamtypev-test--with-buffer (apply #'concat (make-list 5000 (concat (make-string 60 ?x) "\n")))
    (teamtypev-test--hold 100)
    (let ((teamtypev--slice-s 1000)
          (gc-cons-threshold 800000)
          (before gcs-done))
      (teamtypev--apply-held)
      (should (= teamtypev--seen 100))
      (should (< (- gcs-done before) 12)))))

(ert-deftest teamtypev-a-change-without-a-hook-is-reported-before-a-patch ()
  (teamtypev-test--with-buffer "ab"
    (let ((inhibit-modification-hooks t))
      (insert "x"))
    (teamtypev-test--patch-one 0 0 0 0 0 "THEIRS")
    (should (equal (buffer-string) "abx"))
    (should (equal (car teamtypev-test--texts) "abx"))))

(ert-deftest teamtypev-a-patch-that-fails-is-asked-for-again-then-sharing-stops ()
  (teamtypev-test--with-buffer "ab"      ; no final newline: no line 1
    (cl-letf (((symbol-function 'display-warning) #'ignore))
      (dotimes (turn 2)
        (teamtypev-test--patch-one turn 1 0 1 0 "X"))
      (should (equal (teamtypev-test--methods) '(change change)))
      (teamtypev-test--patch-one 2 1 0 1 0 "X"))
    (should (equal (buffer-string) "ab"))
    (should (equal (teamtypev-test--methods) '(change change close)))
    ;; An ordinary buffer then, which Emacs saves.
    (should-not buffer-read-only)
    (should-not teamtypev--client)
    (should-not (teamtypev--save))))

(ert-deftest teamtypev-positions-count-characters-and-a-read-only-buffer-follows ()
  (teamtypev-test--with-buffer "\U0001F600\u00e9b\n"
    (setq buffer-read-only t)
    (teamtypev-test--patch-one 0 0 2 0 3 "Z")
    (should (equal (buffer-string) "\U0001F600\u00e9Z\n"))))

(ert-deftest teamtypev-what-an-ended-connection-still-had-does-not-count ()
  (teamtypev-test--with-buffer "ab"
    (teamtypev--handle-notification
     'old-client 'patch (list :tab "tab" :turn 0 :delta []))
    (should (null teamtypev-test--sent))))

(ert-deftest teamtypev-nothing-is-reported-before-the-client-kept-the-text ()
  (teamtypev-test--with-buffer "ab"
    (setq-local teamtypev--opened-with "ab")
    (insert "x")
    (teamtypev--report-all)
    (should (null teamtypev-test--sent))
    (teamtypev--handle-notification 'the-client 'opened (list :tab "tab"))
    (should (equal (car teamtypev-test--texts) "abx"))))

(defun teamtypev-test--lose-client (ready)
  "End the client of the current buffer, which had said hello if READY."
  (let ((client (list :root-dir "/tmp/teamtypev-test-dir/" :connection 'the-client :ready ready)))
    (setq teamtypev--clients (list client))
    (setq-local teamtypev--client client)
    (teamtypev--client-lost 'the-client)))

(ert-deftest teamtypev-a-new-client-gets-the-counts-and-the-text ()
  (teamtypev-test--with-buffer "ab"
    (cl-letf (((symbol-function 'teamtypev--create-client)
               (lambda (&rest _) (list :connection 'new-client)))
              ((symbol-function 'message) #'ignore))
      (teamtypev-test--patch-one 0 0 0 0 0 "D")
      (insert "x")
      (teamtypev--report-all)
      (insert "y")                      ; the client ends before this is reported
      (setq teamtypev-test--sent nil)
      (teamtypev-test--lose-client t)
      (should (equal (teamtypev-test--methods) '(open)))
      (should (equal (plist-get (cdar teamtypev-test--sent) :text) "Dabxy"))
      (should (equal (plist-get (cdar teamtypev-test--sent) :resume) '(:turn 1 :seen 1))))))

(ert-deftest teamtypev-a-client-without-sessions-says-to-update ()
  (teamtypev-test--with-buffer "ab"
    (setq-local teamtypev--synced nil)
    (let (messages)
      (cl-letf (((symbol-function 'message)
                 (lambda (&rest args) (push (apply #'format args) messages))))
        (teamtypev-test--lose-client nil))
      (should (string-match-p "update TeamTypeV" (car messages)))
      (should-not teamtypev--client)
      (should-not buffer-read-only))))

(ert-deftest teamtypev-test-uri-roundtrip-keeps-reserved-characters ()
  (dolist (name '("a#b" "a?b" "a%b" "a b" "a\\b" "a\u00e9" "a%20b" "a#b?c%20d e"))
    (let ((path (concat "/d/" name)))
      (should (equal path (teamtypev--uri-to-path (teamtypev--path-to-uri path))))
      (should-not (string-match-p "[#? \\]" (substring (teamtypev--path-to-uri path) 7))))))

(ert-deftest teamtypev-major-mode-change-keeps-sharing ()
  (teamtypev-test--with-buffer "ab"
    (text-mode)
    (teamtypev--after-major-mode)
    (insert "x")
    (teamtypev--report-all)
    (should (equal (teamtypev-test--methods) '(change)))
    (should teamtypev--synced)
    (should (memq #'teamtypev--save write-contents-functions))
    (should-not create-lockfiles)))

(ert-deftest teamtypev-crlf-and-bom-are-part-of-the-shared-text ()
  (teamtypev-test--with-buffer "a\nb\n"
    (setq-local buffer-file-coding-system 'utf-8-with-signature-dos)
    (goto-char 3)
    (insert "new\n")
    (teamtypev--report-all)
    (should (equal (car teamtypev-test--texts) "\ufeffa\r\nnew\r\nb\r\n"))
    ;; The daemon's diffs start and end between a CR and its LF.
    (teamtypev-test--patch-one 1 0 3 1 4 "")
    (should (equal (buffer-string) "a\nb\n"))
    (should (eq buffer-file-coding-system 'utf-8-with-signature-dos))
    ;; A bare LF cannot be shown in such a buffer: the CRs become visible.
    (teamtypev-test--patch-one 1 1 0 1 0 "lf\n")
    (should (equal (buffer-string) "\ufeffa\r\nlf\nb\r\n"))
    (should (= teamtypev--seen 2))
    (teamtypev--report-all)
    (should (= teamtypev--turn 1))))

(defun teamtypev-test--position (text offset)
  (let ((lines (split-string (substring text 0 offset) "\n")))
    (list :line (1- (length lines)) :character (length (car (last lines))))))

(ert-deftest teamtypev-random-daemon-edits-of-crlf-buffers ()
  (random "crlf")
  (let ((atoms ["a" "é" "\r" "\n" "\r\n" "\r\n" "\ufeff"]))
    (dotimes (case 1500)
      (teamtypev-test--with-buffer (nth (random 4) '("" "x\ny" "xx\n\n" "x\n"))
        (setq-local buffer-file-coding-system (nth (random 3) '(utf-8-unix utf-8-dos utf-8-with-signature-dos)))
        (goto-char (1+ (random (1+ (buffer-size)))))
        (set-marker (mark-marker) (1+ (random (1+ (buffer-size)))))
        (let* ((text (teamtypev--buffer-content))
               (from (random (1+ (length text))))
               (to (+ from (random (1+ (- (length text) from)))))
               (new (mapconcat (lambda (_) (aref atoms (random (length atoms)))) (make-list (random 4) nil) ""))
               (expected (concat (substring text 0 from) new (substring text to))))
          ;; As the daemon sends a replacement: an insertion and a deletion at one place.
          (teamtypev-test--patch
           0 (vector (list :range (list :start (teamtypev-test--position text from)
                                                   :end (teamtypev-test--position text from))
                                      :replacement new)
                                (list :range (list :start (teamtypev-test--position text from)
                                                   :end (teamtypev-test--position text to))
                                      :replacement "")))
          (unless (and (equal (teamtypev--buffer-content) expected)
                       (equal (teamtypev-test--methods) '(applied)))
            (ert-fail (list case text from to new (teamtypev--buffer-content)))))))))

(ert-deftest teamtypev-shares-every-utf-8-coding-system ()
  (dolist (case '((utf-8-unix . t) (utf-8-with-signature-unix . t) (utf-8-dos . t) (prefer-utf-8-unix . t)
                  (undecided-unix . t) (us-ascii-unix . t) (iso-latin-1-unix . nil)))
    (teamtypev-test--with-client
      (with-temp-buffer
        (setq-local buffer-file-coding-system (car case))
        (cl-letf (((symbol-function 'message) #'ignore))
          (teamtypev--open-file (list :connection nil) teamtypev-test--path))
        (should (equal (list (car case) (teamtypev-test--methods))
                       (list (car case) (and (cdr case) '(open)))))
        (setq-local teamtypev--client nil)))))

(ert-deftest teamtypev-saving-any-shared-buffer-asks-the-client ()
  (let ((file (make-temp-file "teamtypev-test")))
    (teamtypev-test--with-client
      (with-temp-buffer
        (setq-local buffer-file-name file
                    buffer-file-truename file)
        (set-visited-file-modtime)
        (setq-local buffer-file-coding-system 'utf-8-dos)
        (let (saved)
          (cl-letf (((symbol-function 'jsonrpc--process) #'ignore)
                    ((symbol-function 'jsonrpc-request)
                     (lambda (_conn method _params &rest _)
                       (when (eq method 'save)
                         ;; As the real request leaves it, having read the answer.
                         (setq last-coding-system-used 'utf-8-unix saved t)))))
            (teamtypev--open-file (list :connection nil) file)
            (setq-local teamtypev--opened-with nil teamtypev--synced t)
            (insert "x")
            (save-buffer))
          (set-buffer-modified-p nil)
          (should saved)
          (should (equal (teamtypev-test--methods) '(open change)))
          (should (eq buffer-file-coding-system 'utf-8-dos))
          (setq-local teamtypev--client nil))))
    (delete-file file)))

(ert-deftest teamtypev-save-as-moves-the-session-to-the-new-file ()
  (let ((dir (file-name-as-directory (make-temp-file "teamtypev-test" t))))
    (make-directory (concat dir ".teamtypev"))
    (dolist (target '(("new.txt" . nil) ("old.txt" . "theirs\n")))
      (when (cdr target)
        (write-region (cdr target) nil (concat dir (car target))))
      (teamtypev-test--with-client
        (cl-letf (((symbol-function 'teamtypev--find-or-create-client)
                   (lambda (_) (list :connection nil)))
                  ((symbol-function 'jsonrpc-request) #'ignore))
          (with-temp-buffer
            (insert "mine\n")
            (setq-local buffer-file-name (concat dir "a.txt")
                        buffer-file-truename buffer-file-name)
            (teamtypev--open-file (list :connection nil) buffer-file-name)
            (setq teamtypev-test--sent nil)
            (write-file (concat dir (car target)))
            ;; Saved by Emacs before the daemon accepted the new file: it is opened again.
            (should (equal (teamtypev-test--methods) '(close open close open)))
            (should (string-suffix-p (car target) (plist-get (cdar teamtypev-test--sent) :uri)))
            (should (equal (plist-get (cdar teamtypev-test--sent) :text) "mine\n"))
            (setq-local teamtypev--client nil)
            (set-buffer-modified-p nil)))))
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
  (teamtypev--report-all)
  (let ((text (teamtypev--buffer-content)))
    (teamtypev-test--patch
     teamtypev--turn
     (vconcat (mapcar (lambda (change)
                        (list :range (list :start (teamtypev-test--local-position text (car change))
                                           :end (teamtypev-test--local-position text (cadr change)))
                              :replacement (caddr change)))
                      changes)))
    ;; What the client then has.
    (push (teamtypev--buffer-content) teamtypev-test--texts)))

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

(defun teamtypev-test--replay (_model)
  "The text that the client has."
  (teamtypev--report-all)
  (car teamtypev-test--texts))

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

(defmacro teamtypev-test--with-undo-buffer (content &rest body)
  (declare (indent 1))
  `(teamtypev-test--with-buffer ""
     (save-window-excursion
       (switch-to-buffer (current-buffer))
       (let ((teamtypev--ignore-changes t))
         (insert ,content))
       (teamtypev-test--shared)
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
                (unless (equal model (buffer-string))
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
    (let ((delta (vconcat (cl-loop for i below 5000 collect (teamtypev-test--daemon-change i))))
          (start (float-time)))
      (should (teamtypev--apply-delta delta))
      (should (< (- (float-time) start) 20)))
    (teamtypev-test--command #'undo)
    (should (= (buffer-size) (+ (* 5000 35) 999)))))

;;; teamtypev-test.el ends here
