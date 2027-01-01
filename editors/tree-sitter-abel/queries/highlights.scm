; Later patterns win in some editors and earlier ones in others, so none of these overlap in a
; way that matters.

(comment) @comment
(discard) @comment
(string) @string
(escape) @string.escape
(character) @character
(number) @number
(boolean) @boolean
((symbol) @constant.builtin (#eq? @constant.builtin "unit"))

; `:key`, and properties such as `^:private`.
(keyword) @string.special.symbol
(property "^" @attribute)
(property (keyword) @attribute)
(property (map (keyword) @attribute))

; Types are only written after `^`.
(type "^" @type)
(type_name) @type
((type_name) @keyword (#eq? @keyword "~>"))

["(" ")" "[" "]" "{" "}" "#{"] @punctuation.bracket
["'" "`" "~" "~@" "@" "#"] @operator
((symbol) @variable.parameter (#match? @variable.parameter "^%[0-9]*$"))

; What defines something, and its name.
(list
  . (symbol) @keyword
  . [(symbol) @type.definition
     (annotated form: (symbol) @type.definition)]
  (#any-of? @keyword "defrecord" "defvariant" "defprotocol"))
(list
  . (symbol) @keyword
  . [(symbol) @function
     (annotated form: (symbol) @function)]
  (#any-of? @keyword "defn" "defmacro" "deftest"))
(list
  . (symbol) @keyword
  . [(symbol) @constant
     (annotated form: (symbol) @constant)]
  (#any-of? @keyword "def" "deflazy"))
(list
  . (symbol) @keyword
  . (symbol) @module
  (#eq? @keyword "ns"))

; What isn't a function.
(list
  . (symbol) @keyword
  (#any-of? @keyword
    "->" "->>" "?" "and" "as->" "assert" "atomic" "binding" "case" "comment" "cond" "cond->" "cond->>"
    "condp" "defer" "do" "doseq" "dotimes" "doto" "dyn" "extend" "fn" "for" "if" "if-let"
    "if-not" "is" "let" "loop" "match" "or" "par" "quote" "recur" "select" "some->" "some->>"
    "spawn" "testing" "when" "when-let" "when-not" "while" "with-redefs" "with-scope"))
