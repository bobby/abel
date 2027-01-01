;;; abel-mode.el --- Edit Abel, and use a running session  -*- lexical-binding: t; -*-

;; Version: 0.1.0
;; Package-Requires: ((emacs "29.1"))
;; Keywords: languages, lisp

;;; Commentary:

;; `abel-mode' highlights and indents Abel, and Emacs' commands for lists work in it.
;;
;; `abel-connect' connects to the session that `abel repl --listen' started in the project, and
;; `abel-start' starts one.  Then
;;
;;   C-x C-e  evaluates the form before point
;;   C-M-x    evaluates the definition at point
;;   C-c C-k  loads the file again
;;   C-c C-t  shows the type of the form before point, without evaluating it
;;   C-c C-d  shows what the name at point is
;;   C-c C-c  interrupts what is running
;;   M-.      goes to the definition of the name at point
;;   C-M-i    completes the name at point
;;
;; and the type of the name at point is shown in the echo area, with whether it can suspend.
;;
;; `eglot' starts the language server, `abel lsp', which knows the code of a project without a
;; session.  While it is used, names are found with it.

;;; Code:

(require 'json)
(require 'lisp-mode)
(require 'project)
(require 'xref)

(defgroup abel nil "Abel, a Lisp for WebAssembly components." :group 'languages)

(defcustom abel-program "abel" "The command that starts Abel." :type 'string)

;;; Reading

(defconst abel--name "[^][ \t\n\r\f,(){}\";@^`~\\]+" "Matches a name.")

(defconst abel--annotations "\\(?:\\^\\(?:(.*?)\\|{[^}]*}\\|[^( \t\n]+\\)[ \t\n]+\\)*"
  "Matches the types and properties in front of a name.")

(defconst abel--definitions
  '("def" "deflazy" "defn" "defmacro" "defprotocol" "defrecord" "deftest" "defvariant" "ns")
  "What defines something.")

(defconst abel--forms
  '("->" "->>" "?" "and" "as->" "assert" "atomic" "binding" "case" "comment" "cond" "cond->" "cond->>"
    "condp" "defer" "do" "doseq" "dotimes" "doto" "dyn" "extend" "fn" "for" "if" "if-let"
    "if-not" "is" "let" "loop" "match" "or" "par" "quote" "recur" "select" "some->" "some->>"
    "spawn" "testing" "when" "when-let" "when-not" "while" "with-redefs" "with-scope")
  "What isn't a function.")

(defvar abel-mode-syntax-table
  (let ((table (make-syntax-table lisp-mode-syntax-table)))
    (modify-syntax-entry ?\[ "(]" table)
    (modify-syntax-entry ?\] ")[" table)
    (modify-syntax-entry ?\{ "(}" table)
    (modify-syntax-entry ?\} "){" table)
    (modify-syntax-entry ?, " " table)
    (modify-syntax-entry ?\; "<" table)
    (modify-syntax-entry ?\n ">" table)
    ;; These are parts of names, except in front of one.
    (modify-syntax-entry ?\' "_ p" table)
    (modify-syntax-entry ?# "_ p" table)
    (modify-syntax-entry ?| "_" table)
    (dolist (prefix '(?` ?~ ?@ ?^))
      (modify-syntax-entry prefix "'" table))
    table)
  "What characters mean in Abel.")

(defun abel--match-type (limit)
  "Find the next type or property before LIMIT, with everything in it."
  (let (found)
    (while (and (not found) (search-forward "^" limit t))
      (let ((start (1- (point))) (state (save-excursion (syntax-ppss (1- (point))))))
        (unless (or (nth 3 state) (nth 4 state) (eq (char-before start) ?\\))
          (let ((end (ignore-errors (scan-sexps (point) 1))))
            (when (and end (<= end (max limit (line-end-position))))
              (set-match-data
               (cond
                ((eq (char-after) ?:) (list start end nil nil start end))
                ((not (eq (char-after) ?{)) (list start end start end))
                ;; In a map, only what follows `:tag' is a type.
                ((and (re-search-forward ":tag[ \t\n,]+" end t)
                      (ignore-errors (scan-sexps (point) 1)))
                 (list start end (point) (scan-sexps (point) 1) start (1+ start)))
                (t (list start end nil nil start (1+ start)))))
              (goto-char end)
              (setq found t))))))
    found))

(defconst abel-font-lock-keywords
  `((,(concat "(\\(" (regexp-opt abel--definitions) "\\)\\_>")
     (1 font-lock-keyword-face)
     (,(concat "\\=[ \t\n]*" abel--annotations "\\(" abel--name "\\)")
      nil nil (1 font-lock-function-name-face)))
    (,(concat "(\\(" (regexp-opt abel--forms) "\\)\\(?:[] \t\n)]\\|$\\)") 1 font-lock-keyword-face)
    (abel--match-type (1 font-lock-type-face t t) (2 font-lock-preprocessor-face t t))
    (,(concat "\\(?:^\\|[^^[:word:]]\\)\\(:" abel--name "\\)") 1 font-lock-constant-face)
    (,(concat "\\\\\\(?:" abel--name "\\|.\\)") 0 font-lock-string-face)
    ("\\_<\\(?:true\\|false\\|unit\\)\\_>" 0 font-lock-constant-face)
    ("\\_<[+-]?[0-9][^][ \t\n(){}]*" 0 font-lock-constant-face))
  "What is highlighted in Abel, besides strings and comments.")

;;; Indentation

;; This is how `abel fmt' indents, which `crates/abel-syntax/src/format.rs' explains.

(defconst abel--bodies
  '("as->" "assert" "atomic" "binding" "case" "comment" "cond->" "cond->>" "condp"
    "defer" "doseq" "dotimes" "doto" "extend" "finally" "fn" "for" "if" "if-let"
    "if-not" "let" "loop" "match" "ns" "par" "spawn" "testing" "when" "when-let"
    "when-not" "while")
  "Forms whose contents are indented by two, whatever is on the first line.")

(defconst abel--aligned
  '("and" "cond" "do" "or" "select")
  "Forms whose contents are always below the first one, if that is on the first line.")

(defconst abel--binding
  '("binding" "doseq" "dotimes" "for" "if-let" "let" "loop" "par" "when-let"
    "with-redefs")
  "Forms whose vector has names and values.")

(defconst abel--pairs
  '(("cond" . 1) ("select" . 1) ("match" . 2) ("case" . 2) ("cond->" . 2) ("cond->>" . 2)
    ("condp" . 3))
  "Where pairs start in forms that have them.")

(defun abel--head (open)
  "The name that the list at OPEN starts with, or nothing."
  (save-excursion
    (goto-char open)
    (and (eq (char-after) ?\()
         (progn (forward-char) (looking-at abel--name))
         (match-string-no-properties 0))))

(defun abel--items (open end)
  "Where the forms in the list at OPEN start that are before END.
It is a list with how many are complete, without those after `#_', and the second start."
  (save-excursion
    (goto-char (1+ open))
    (let ((count 0) (starts 0) start second (needs nil))
      (while (progn (forward-comment (buffer-size)) (< (point) end))
        (unless start
          (setq start (point) starts (1+ starts))
          (when (= starts 2) (setq second start)))
        (cond
         ((looking-at "#_") (push 'left-out needs) (forward-char 2))
         ((eq (char-after) ?^) (push 'form needs) (push 'type needs) (forward-char))
         ((looking-at "['`@]\\|~@\\|~[^>]")
          (push 'form needs)
          (forward-char (if (looking-at "~@") 2 1)))
         (t
          (when (looking-at "#[{(]") (forward-char))
          (goto-char (or (ignore-errors (scan-sexps (point) 1)) end))
          ;; This can complete what is in front of it.
          (let ((done nil))
            (while (not done)
              (pcase (pop needs)
                ('form nil)
                ('nil (setq count (1+ count) start nil done t))
                ('left-out (unless needs (setq start nil)) (setq done t))
                (_ (setq done t))))))))
      (list count second))))

(defun abel--hangs-p (open second line)
  "Whether the list at OPEN goes on with an indentation of two after its SECOND form.
The first line after that form decides, up to the one at LINE."
  (save-excursion
    (goto-char open)
    (let ((column (+ 2 (current-column))) (found nil))
      (goto-char second)
      (while (and (not found) (zerop (forward-line)) (<= (point) line))
        (let ((state (save-excursion (syntax-ppss (point)))))
          (when (and (eq (nth 1 state) open) (not (nth 3 state)))
            (skip-chars-forward " \t,")
            (unless (or (eolp) (memq (char-after) '(?\) ?\] ?})))
              (setq found (if (= (current-column) column) 'yes 'no))))))
      (eq found 'yes))))

(defun abel--column (line)
  "The column for the line that starts at LINE, or nothing in a string."
  (save-excursion
    (let* ((state (syntax-ppss line)) (open (nth 1 state)))
      (cond
       ((nth 3 state) nil)
       ((not open) 0)
       (t
        (let* ((inside (progn (goto-char open) (1+ (current-column))))
               (items (abel--items open line))
               (count (car items))
               (second (cadr items))
               (head (abel--head open))
               (outer (nth 1 (syntax-ppss open)))
               (outer-head (and outer (abel--head outer)))
               (value (lambda (from)
                        (if (and (>= count from) (= 1 (% (- count from) 2))) 2 0)))
               (pairs (cdr (assoc head abel--pairs)))
               (extra (if pairs (funcall value pairs) 0)))
          (cond
           ((or (and (eq (char-after open) ?{) (not (eq (char-before open) ?#)))
                (and (eq (char-after open) ?\[)
                     (member outer-head abel--binding)
                     (= 1 (car (abel--items outer open)))))
            (+ inside (funcall value 0)))
           ((not head) inside)
           ((or (member head abel--bodies)
                (string-match-p "\\`\\(?:def\\|with-\\)" head)
                (member outer-head '("extend" "defprotocol" "defrecord" "defvariant"))
                (not second)
                (> second (progn (goto-char open) (line-end-position)))
                (and (not (member head abel--aligned)) (abel--hangs-p open second line)))
            (+ inside 1 extra))
           (t (goto-char second) (+ (current-column) extra)))))))))

(defun abel-indent-function (_indent-point _state)
  "The column for the current line, for commands that are made for Lisp."
  (or (abel--column (line-beginning-position)) (current-indentation)))

(defun abel-indent-line ()
  "Indent this line."
  (let ((from-end (- (point-max) (point)))
        (column (abel--column (line-beginning-position))))
    ;; Lines in strings stay as they are.
    (when column
      (indent-line-to column)
      (when (> (- (point-max) from-end) (point))
        (goto-char (- (point-max) from-end))))))

;;; Sessions

(defvar abel--connections nil "The connection of each project, by its directory.")

(defvar abel--failure nil "The last error that an evaluation led to.")

(defun abel--root ()
  "The directory of the project, which has an `abel.edn' or a session."
  (expand-file-name
   (or (locate-dominating-file default-directory "abel.edn")
       (locate-dominating-file default-directory ".abel-repl")
       default-directory)))

(defun abel--connection ()
  "The connection that this buffer uses, if it is open."
  (let ((process (cdr (assoc (abel--root) abel--connections))))
    (and (process-live-p process) process)))

(defun abel--filter (process text)
  "Handle the messages in TEXT that came from PROCESS."
  (let ((text (concat (process-get process 'rest) text)) (start 0))
    (while (string-match "\n" text start)
      (let ((line (substring text start (match-beginning 0))))
        (setq start (match-end 0))
        (abel--receive process (json-parse-string line :object-type 'alist :null-object nil
                                                  :false-object nil :array-type 'list))))
    (process-put process 'rest (substring text start))))

(defun abel--receive (process message)
  "Give MESSAGE to whoever waits for it at PROCESS."
  (let* ((id (alist-get 'id message))
         (waiting (process-get process 'waiting))
         (handler (alist-get id waiting)))
    (if (not handler)
        ;; A task failed.
        (abel--show-message message)
      (when (alist-get 'done message)
        (process-put process 'waiting (assq-delete-all id waiting)))
      (funcall handler message))))

(defun abel--send (request handler)
  "Send REQUEST, an alist, and give each message of its answer to HANDLER."
  (let ((process (or (abel--connection)
                     (user-error "No session: use M-x abel-connect or M-x abel-start"))))
    (abel--send-to process request handler)))

(defun abel--send-to (process request handler)
  "Send REQUEST to PROCESS, and give each message of its answer to HANDLER."
  (let ((id (1+ (or (process-get process 'count) 0))))
    (process-put process 'count id)
    (when handler
      (process-put process 'waiting (cons (cons id handler) (process-get process 'waiting))))
    (process-send-string
     process
     (concat (encode-coding-string (json-serialize `((id . ,id) ,@request)) 'utf-8) "\n"))))

(defun abel--ask (request)
  "Send REQUEST and wait for the last message of its answer.
If the session is busy, give up soon."
  (let (answer (end (+ (float-time) 1)))
    (abel--send request (lambda (message) (when (alist-get 'done message) (setq answer message))))
    (while (and (not answer) (< (float-time) end))
      (accept-process-output (abel--connection) 0.05))
    answer))

(defun abel-connect ()
  "Connect to the session of this project, which `abel repl --listen' started."
  (interactive)
  (let* ((root (abel--root)) (file (expand-file-name ".abel-repl" root)))
    (unless (file-readable-p file)
      (user-error "There is no session here: use M-x abel-start"))
    (let* ((details (with-temp-buffer
                      (insert-file-contents file)
                      (json-parse-buffer :object-type 'alist)))
           (address (alist-get 'address details))
           (colon (string-match ":[0-9]+\\'" address))
           (host (string-trim (substring address 0 colon) "\\[" "\\]"))
           (process (make-network-process
                     :name "abel" :host host :service (string-to-number (substring address (1+ colon)))
                     :coding 'utf-8 :noquery t :filter #'abel--filter)))
      (setf (alist-get root abel--connections nil nil #'equal) process)
      (abel--send-to process `((op . "hello") (token . ,(alist-get 'token details)))
                     (lambda (message)
                       (message "%s" (or (alist-get 'problem message)
                                         (format "Connected to Abel %s" (alist-get 'abel message))))))
      process)))

(defun abel-start ()
  "Start a session for this project, with a prompt, and connect to it."
  (interactive)
  (let* ((default-directory (abel--root))
         (file (expand-file-name ".abel-repl"))
         (old (file-attribute-modification-time (file-attributes file)))
         (tries 100))
    (require 'comint)
    (pop-to-buffer (make-comint "abel" abel-program nil "repl" "--listen"))
    (while (and (> tries 0)
                (let ((new (file-attribute-modification-time (file-attributes file))))
                  (or (null new) (equal new old))))
      (setq tries (1- tries))
      (accept-process-output nil 0.1))
    (abel-connect)))

(defun abel-interrupt ()
  "Stop what this Emacs is evaluating."
  (interactive)
  (abel--send '((op . "interrupt")) nil))

;;; Results

(defun abel--suspends (suspends)
  "Say what SUSPENDS means, or nothing if a function never suspends."
  (pcase suspends ("may" ", may suspend") ("depends" ", suspends if its arguments do") (_ "")))

(defun abel--show-message (message)
  "Show a MESSAGE of an evaluation."
  (let-alist message
    (cond
     (.diagnostic
      (setq abel--failure .diagnostic)
      (abel--append (concat (alist-get 'rendered .diagnostic) "\n"))
      (display-buffer (abel--output)))
     ((or .out .err) (abel--append (or .out .err)) (display-buffer (abel--output)))
     (.value (message "%s" .value))
     (.defined (message "; %s : %s%s" .defined .type (abel--suspends .suspends)))
     (.broken (abel--append (format "This breaks `%s'.\n" .broken)))
     (.problem (message "%s" .problem)))))

(defun abel--output ()
  "The buffer for output and errors."
  (with-current-buffer (get-buffer-create "*abel output*")
    (unless (derived-mode-p 'compilation-mode)
      (compilation-mode))
    (setq-local compilation-error-regexp-alist '(("^ *--> \\(.+?\\):\\([0-9]+\\):\\([0-9]+\\)$" 1 2 3)))
    (current-buffer)))

(defun abel--append (text)
  "Add TEXT to the output."
  (let ((root (abel--root)))
    (with-current-buffer (abel--output)
      (setq default-directory root)
      (let ((inhibit-read-only t))
        (save-excursion (goto-char (point-max)) (insert text))))))

(defun abel--namespace ()
  "The namespace of this buffer."
  (save-excursion
    (goto-char (point-min))
    (if (re-search-forward (concat "^(ns[ \t\n]+\\(" abel--name "\\)") nil t)
        (match-string-no-properties 1)
      "user")))

(defun abel--place (start)
  "The fields of a request that say that its code is at START in this buffer."
  (save-excursion
    (goto-char start)
    `((namespace . ,(abel--namespace))
      (file . ,(or buffer-file-name (buffer-name)))
      (line . ,(line-number-at-pos nil t))
      (column . ,(1+ (- (point) (line-beginning-position)))))))

(defun abel--text (start end)
  "The text between START and END."
  (buffer-substring-no-properties start end))

(defun abel--last-form ()
  "Where the form before point starts, with what is in front of it."
  (save-excursion
    (backward-sexp)
    (skip-syntax-backward "'")
    (while (save-excursion
             (skip-chars-backward " \t\n,")
             (ignore-errors (backward-sexp) (skip-syntax-backward "'") (eq (char-after) ?^)))
      (backward-sexp)
      (skip-syntax-backward "'"))
    (point)))

(defun abel-eval-region (start end)
  "Evaluate the forms between START and END."
  (interactive "r")
  (abel--send `((op . "eval") (text . ,(abel--text start end)) ,@(abel--place start))
              #'abel--show-message))

(defun abel-eval-last-sexp ()
  "Evaluate the form before point."
  (interactive)
  (abel-eval-region (abel--last-form) (point)))

(defun abel-eval-defun ()
  "Evaluate the definition at point."
  (interactive)
  (save-excursion
    (end-of-defun)
    (let ((end (point)))
      (beginning-of-defun)
      (abel-eval-region (point) end))))

(defun abel-load-buffer ()
  "Load this file again.  What didn't change keeps its state."
  (interactive)
  (let ((name (buffer-name)))
    (abel--send `((op . "load") (file . ,(or buffer-file-name name)) (text . ,(abel--text (point-min) (point-max))))
                (lambda (message)
                  (if (eq (alist-get 'ok message) t)
                      (message "Loaded %s" name)
                    (abel--show-message message))))))

(defun abel-show-type ()
  "Show the type of the form before point, without evaluating it."
  (interactive)
  (let ((start (abel--last-form)))
    (abel--send `((op . "type") (text . ,(abel--text start (point))) ,@(abel--place start))
                (lambda (message)
                  (if-let ((type (alist-get 'type message)))
                      (message "%s" type)
                    (abel--show-message message))))))

(defun abel--describe (name)
  "What NAME is in this buffer, or nil."
  (and name
       (abel--connection)
       (alist-get 'found (abel--ask `((op . "describe") (name . ,name)
                                      (namespace . ,(abel--namespace)))))))

(defun abel--name-at-point ()
  "The name at point."
  (save-excursion
    (skip-chars-backward "^][ \t\n\r\f,(){}\";@^`~\\\\")
    (skip-chars-forward "'#")
    (and (looking-at abel--name) (match-string-no-properties 0))))

(defun abel--summary (found)
  "One line about FOUND."
  (let-alist found
    (format "%s/%s : %s%s" .namespace .name (or .type .kind) (abel--suspends .suspends))))

(defun abel-describe (name)
  "Show what NAME is."
  (interactive (list (abel--name-at-point)))
  (if-let ((found (abel--describe name)))
      (with-help-window (help-buffer)
        (princ (abel--summary found))
        (when-let ((docs (alist-get 'docs found))) (princ (concat "\n\n" docs))))
    (message "`%s' isn't known" name)))

(defun abel--eldoc (callback &rest _)
  "Tell CALLBACK about the name at point."
  (when-let ((name (abel--name-at-point))
             (process (abel--connection)))
    ;; Don't let requests pile up while something runs.
    (unless (process-get process 'waiting)
      (abel--send `((op . "describe") (name . ,name) (namespace . ,(abel--namespace)))
                  (lambda (message)
                    (when-let ((found (alist-get 'found message)))
                      (funcall callback (abel--summary found)
                               :thing name :face 'font-lock-function-name-face))))
      t)))

(defun abel--complete ()
  "Names that complete the one at point."
  (when (abel--connection)
    (let* ((end (point))
           (start (save-excursion (skip-chars-backward "^][ \t\n\r\f,(){}\";@^`~\\\\") (point)))
           (answer (abel--ask `((op . "complete") (prefix . ,(abel--text start end))
                                (namespace . ,(abel--namespace)))))
           (all (mapcar (lambda (one) (cons (alist-get 'text one) one)) (alist-get 'all answer))))
      (list start end all :exclusive 'no
            :annotation-function
            (lambda (name)
              (let-alist (cdr (assoc name all)) (concat "  " (or .type .kind))))))))

(defun abel--xref () "How names are found." 'abel)

(cl-defmethod xref-backend-identifier-at-point ((_ (eql abel)))
  (abel--name-at-point))

(cl-defmethod xref-backend-identifier-completion-table ((_ (eql abel))) nil)

(cl-defmethod xref-backend-definitions ((_ (eql abel)) name)
  (when-let* ((found (abel--describe name)) (place (alist-get 'place found)))
    (let-alist place
      (let* ((path (expand-file-name .file (abel--root)))
             (column (1- .column))
             (location (if (file-exists-p path)
                           (xref-make-file-location path .line column)
                         (with-current-buffer (abel--library-buffer .file)
                           (save-excursion
                             (goto-char (point-min))
                             (forward-line (1- .line))
                             (forward-char column)
                             (xref-make-buffer-location (current-buffer) (point)))))))
        (list (xref-make (abel--summary found) location))))))

(defun abel--library-buffer (file)
  "A buffer with FILE, which is part of Abel."
  (let ((name (format "*%s*" file)) (root (abel--root)))
    (or (get-buffer name)
        (let ((text (alist-get 'text (abel--ask `((op . "source") (file . ,file))))))
          (unless text (user-error "`%s' can't be found" file))
          (with-current-buffer (get-buffer-create name)
            (insert text)
            (abel-mode)
            (setq default-directory root)
            (set-buffer-modified-p nil)
            (read-only-mode)
            (current-buffer))))))

;;; The mode

(defvar abel-mode-map
  (let ((map (make-sparse-keymap)))
    (set-keymap-parent map lisp-mode-shared-map)
    (define-key map (kbd "C-M-q") #'prog-indent-sexp)
    (define-key map (kbd "C-x C-e") #'abel-eval-last-sexp)
    (define-key map (kbd "C-M-x") #'abel-eval-defun)
    (define-key map (kbd "C-c C-r") #'abel-eval-region)
    (define-key map (kbd "C-c C-k") #'abel-load-buffer)
    (define-key map (kbd "C-c C-t") #'abel-show-type)
    (define-key map (kbd "C-c C-d") #'abel-describe)
    (define-key map (kbd "C-c C-c") #'abel-interrupt)
    map)
  "The keys of `abel-mode'.")

;;;###autoload
(define-derived-mode abel-mode prog-mode "Abel"
  "Edit Abel."
  (setq-local comment-start ";" comment-start-skip ";+ *" comment-add 1)
  (setq-local parse-sexp-ignore-comments t)
  (setq-local indent-line-function #'abel-indent-line)
  (setq-local lisp-indent-function #'abel-indent-function)
  (setq-local indent-tabs-mode nil)
  (setq-local open-paren-in-column-0-is-defun-start nil)
  (setq-local font-lock-defaults '(abel-font-lock-keywords nil nil nil))
  (setq-local font-lock-multiline t)
  (setq-local imenu-generic-expression
              `((nil ,(concat "^(" (regexp-opt (remove "ns" abel--definitions))
                              "[ \t]+" abel--annotations "\\(" abel--name "\\)")
                     1)))
  (add-hook 'eldoc-documentation-functions #'abel--eldoc nil t)
  (add-hook 'completion-at-point-functions #'abel--complete nil t)
  (add-hook 'xref-backend-functions #'abel--xref nil t))

;;;###autoload
(with-eval-after-load 'eglot
  (defvar eglot-server-programs)
  (add-to-list 'eglot-server-programs (cons 'abel-mode (lambda (&rest _) (list abel-program "lsp")))))

;;;###autoload
(add-to-list 'auto-mode-alist '("\\.abel\\'" . abel-mode))

(provide 'abel-mode)
;;; abel-mode.el ends here
