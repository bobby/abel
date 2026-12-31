; Definitions, for lists of what is in a file.
(list
  . (symbol) @_head
  . [(symbol) @name
     (annotated form: (symbol) @name)]
  (#any-of? @_head "defn" "defmacro" "deftest")) @definition.function
(list
  . (symbol) @_head
  . [(symbol) @name
     (annotated form: (symbol) @name)]
  (#any-of? @_head "def" "deflazy")) @definition.constant
(list
  . (symbol) @_head
  . [(symbol) @name
     (annotated form: (symbol) @name)]
  (#any-of? @_head "defrecord" "defvariant")) @definition.class
(list
  . (symbol) @_head
  . (symbol) @name
  (#eq? @_head "defprotocol")) @definition.interface
(list
  . (symbol) @_head
  . (symbol) @name
  (#eq? @_head "ns")) @definition.module
