;; SPDX-FileCopyrightText: 2026 Sichang He
;; SPDX-License-Identifier: AGPL-3.0-or-later

(require 'ert)
(require 'cl-lib)
(load-file (expand-file-name "teamtype.el" (file-name-directory load-file-name)))

(ert-deftest teamtype-failed-and-cancelled-save-reports-abort ()
  (dolist (failure '(error quit))
    (let ((file (make-temp-file "teamtype-abort-")) methods)
      (unwind-protect
          (with-temp-buffer
            (set-visited-file-name file)
            (insert "unsaved")
            (setq-local teamtype--client '(:connection nil))
            (setq-local teamtype--disk-sync t)
            (cl-letf (((symbol-function 'jsonrpc-request) (lambda (&rest _) nil))
                      ((symbol-function 'jsonrpc-notify)
                       (lambda (_ method _params) (push method methods)))
                      ((symbol-function 'write-region)
                       (lambda (&rest _) (signal failure '("test save failure")))))
              (let ((debug-on-error nil) (debug-on-quit nil))
                (condition-case nil (basic-save-buffer) (error nil) (quit nil)))
              (should (memq 'saveAborted methods))
              (should-not (memq 'saved methods))))
        (delete-file file)))))

(ert-deftest teamtype-save-with-dead-connection-still-writes-file ()
  (let ((file (make-temp-file "teamtype-save-")))
    (unwind-protect
        (with-temp-buffer
          (set-visited-file-name file)
          (insert "saved despite a dead daemon\n")
          (setq-local teamtype--client '(:connection nil))
          (setq-local teamtype--disk-sync t)
          (basic-save-buffer)
          (should-not (buffer-modified-p))
          (should (equal (with-temp-buffer (insert-file-contents file) (buffer-string))
                         "saved despite a dead daemon\n")))
      (delete-file file))))

(ert-deftest teamtype-old-daemon-does-not-receive-save-requests ()
  (let ((file (make-temp-file "teamtype-old-")))
    (unwind-protect
        (with-temp-buffer
          (set-visited-file-name file)
          (insert "legacy save\n")
          (setq-local teamtype--client '(:connection nil))
          (setq-local teamtype--disk-sync nil)
          (cl-letf (((symbol-function 'jsonrpc-request)
                     (lambda (&rest _) (ert-fail "Unknown request sent to an old daemon")))
                    ((symbol-function 'jsonrpc-notify)
                     (lambda (&rest _) (ert-fail "Unknown notification sent to an old daemon"))))
            (basic-save-buffer)
            (should-not (buffer-modified-p))))
      (delete-file file))))

(ert-deftest teamtype-save-after-path-change-still-writes-file ()
  (let ((file (make-temp-file "teamtype-new-path-")))
    (unwind-protect
        (with-temp-buffer
          (insert "new path\n")
          (setq-local teamtype--client '(:connection nil))
          (setq-local teamtype--disk-sync t)
          (write-file file)
          (should-not (buffer-modified-p)))
      (delete-file file))))

(ert-deftest teamtype-saved-message-matches-crlf-file-bytes ()
  (let ((file (make-temp-file "teamtype-crlf-")) saved-content)
    (unwind-protect
        (with-temp-buffer
          (set-visited-file-name file)
          (insert "line\n")
          (setq-local buffer-file-coding-system 'utf-8-dos)
          (setq-local teamtype--client '(:connection nil))
          (setq-local teamtype--disk-sync t)
          (cl-letf (((symbol-function 'jsonrpc-notify)
                     (lambda (_connection method params)
                       (when (eq method 'saved)
                         (setq saved-content (plist-get params :content))))))
            (basic-save-buffer))
          (should (equal saved-content "line\r\n"))
          (should (equal saved-content
                         (with-temp-buffer
                           (insert-file-contents-literally file)
                           (decode-coding-string (buffer-string) 'utf-8-unix)))))
      (delete-file file))))
