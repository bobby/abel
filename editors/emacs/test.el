;;; test.el --- Tests of abel-mode  -*- lexical-binding: t; -*-

;; `crates/abel-cli/tests/editors.rs' runs these, in a project with a session.

(require 'abel-mode)
(require 'cl-lib)
(require 'imenu)

;; `message' is replaced here, which would compile something.
(setq native-comp-enable-subr-trampolines nil)

(defmacro abel-test--with (text &rest body)
  "Evaluate BODY in a buffer with TEXT, with point where it has `|'."
  (declare (indent 1))
  `(with-temp-buffer
     (insert ,text)
     (abel-mode)
     (goto-char (point-min))
     (when (search-forward "|" nil t) (delete-char -1))
     ,@body))

(defun abel-test--equal (found expected)
  "Fail unless FOUND is EXPECTED."
  (unless (equal found expected) (error "Expected %S, found %S" expected found)))

(defun abel-test--face (text)
  "The face of what is after `|' in TEXT."
  (abel-test--with text
    (font-lock-ensure)
    (get-text-property (point) 'face)))

(defun abel-test--reading ()
  "Lists, highlighting and names."
  (dolist (file command-line-args-left)
    (with-temp-buffer
      (insert-file-contents file)
      (abel-mode)
      (check-parens)
      (font-lock-ensure)))
  (dolist (case '(("(|defn f [] 1)" . font-lock-keyword-face)
                  ("(defn |f [] 1)" . font-lock-function-name-face)
                  ("(defn ^:private |f [] 1)" . font-lock-function-name-face)
                  ("(def ^(Vec (Option s64)) |f 1)" . font-lock-function-name-face)
                  ("(defn ^|:private f [] 1)" . font-lock-preprocessor-face)
                  ("(defn f [^|s64 n] 1)" . font-lock-type-face)
                  ("(defn f [^(Vec (Option |s64)) n] 1)" . font-lock-type-face)
                  ("(defn f [^s64 |n] 1)" . nil)
                  ("(def ^{:tag |s64 :private true} f 1)" . font-lock-type-face)
                  ("(def ^{:tag s64 |:private true} f 1)" . font-lock-constant-face)
                  ("(def ^{:tag (Vec s64)} |f 1)" . font-lock-function-name-face)
                  ("(f |:key)" . font-lock-constant-face)
                  ("(f \\|( 1)" . font-lock-string-face)
                  ("(f \"^|a\")" . font-lock-string-face)))
    (abel-test--equal (abel-test--face (car case)) (cdr case)))
  (abel-test--with "(ns a)\n(def ^(Vec s64) b 1)\n(defn ^:private c [] 1)\n"
    (abel-test--equal (mapcar #'car (imenu--make-index-alist)) '("*Rescan*" "b" "c")))
  (abel-test--with "(f \\( [a b] #{c} ^(Vec d) e 'x|)"
    (up-list)
    (abel-test--equal (point) (point-max)))
  (abel-test--with "(a x' ^(Vec b) [c d]|)"
    (abel-test--equal (buffer-substring (abel--last-form) (point)) "^(Vec b) [c d]")))

(defun abel-test--wait (function)
  "Wait until FUNCTION returns something, and return that."
  (let ((end (+ (float-time) 60)) found)
    (while (not (setq found (funcall function)))
      (when (> (float-time) end) (error "Nothing happened"))
      (accept-process-output nil 0.05))
    found))

(defun abel-test--message (action)
  "What is shown after ACTION."
  (let (shown)
    (cl-letf (((symbol-function 'message)
               (lambda (format &rest rest) (when format (setq shown (apply #'format format rest))))))
      (funcall action)
      (abel-test--wait (lambda () shown)))))

(defun abel-test--session ()
  "Evaluation, types and names."
  (abel-test--message #'abel-connect)
  (find-file "main.abel")
  (abel-test--equal (abel-test--message #'abel-load-buffer) "Loaded main.abel")
  (goto-char (point-max))
  (insert "\n(twice 21)")
  (abel-test--equal (abel-test--message #'abel-eval-last-sexp) "42")
  (insert "\n[(twice 1)]")
  (abel-test--equal (abel-test--message #'abel-show-type) "(Vec s64)")
  (insert "\n(defn wait [^(Fn [] (~> s64)) f] (f))")
  (goto-char (- (point) 3))
  (abel-test--equal (string-match-p "may suspend" (abel-test--message #'abel-eval-defun))
                    (length "; wait : (Fn [(Fn [] (~> s64))] (~> s64)), "))
  ;; Names.
  (goto-char (point-max))
  (insert "\ntwice")
  (let ((xref (car (xref-backend-definitions 'abel "twice"))))
    (abel-test--equal (xref-location-line (xref-item-location xref)) 3))
  (let ((marker (xref-location-marker
                 (xref-item-location (car (xref-backend-definitions 'abel "reduce"))))))
    (with-current-buffer (marker-buffer marker)
      (goto-char marker)
      (abel-test--equal (looking-at-p "reduce") t)))
  (goto-char (point-max))
  (abel-test--equal (abel-test--message
                     (lambda () (abel--eldoc (lambda (text &rest _) (message "%s" text)))))
                    "main/twice : (Fn [s64] s64)")
  (delete-char -2)
  (abel-test--equal (and (member "twice" (mapcar #'car (nth 2 (abel--complete)))) t) t)
  ;; Mistakes.
  (delete-region (line-beginning-position) (point-max))
  (insert "(twice \"a\")")
  (abel-eval-last-sexp)
  (let ((line (line-number-at-pos)))
    (abel-test--wait (lambda () abel--failure))
    (abel-test--equal (alist-get 'line (car (alist-get 'places abel--failure))) line)
    ;; `next-error' goes to it.
    (with-current-buffer "*abel output*"
      (goto-char (point-min))
      (abel-test--equal (and (re-search-forward (caar compilation-error-regexp-alist) nil t) t) t)
      (abel-test--equal (match-string 2) (number-to-string line))))
  (set-buffer-modified-p nil))

(defun abel-test ()
  "Run the tests, with the files that are named."
  (abel-test--reading)
  (abel-test--session)
  (kill-emacs 0))

(defun abel-test-server ()
  "Use the language server in the file that is named."
  (require 'eglot)
  (setq eglot-sync-connect t)
  (find-file (car command-line-args-left))
  (let ((buffer-save-without-query t)) (apply #'eglot (eglot--guess-contact)))
  (goto-char (point-max))
  (let ((xref (car (xref-backend-definitions
                    (run-hook-with-args-until-success 'xref-backend-functions)
                    (progn (insert "\n(twice \"a\")") (backward-char 7)
                           (xref-backend-identifier-at-point 'eglot))))))
    (abel-test--equal (xref-location-line (xref-item-location xref)) 3))
  (abel-test--wait (lambda () (flymake-start) (flymake-diagnostics)))
  (set-buffer-modified-p nil)
  (kill-emacs 0))

(defun abel-test-indentation ()
  "Print the files that are named, indented."
  (let ((coding-system-for-write 'utf-8))
    (dolist (file command-line-args-left)
      (with-temp-buffer
        (insert-file-contents file)
        (abel-mode)
        (let ((inhibit-message t)) (indent-region (point-min) (point-max)))
        (princ (buffer-string)))))
  (kill-emacs 0))

;;; test.el ends here
