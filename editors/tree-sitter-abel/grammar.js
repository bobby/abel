/**
 * Abel, as `crates/abel-syntax/src/reader.rs` reads it.
 *
 * Types have nodes of their own, because they are only written after `^`. So a query can tell
 * the `string` in `^(Vec string) names` from a function that is called `string`.
 */

/// <reference types="tree-sitter-cli/dsl" />

// What can be in a name. Everything else ends it.
const PART = "[^\\s,()\\[\\]{}\";@^`~\\\\]";
// How it can start. Digits start numbers, also after a sign.
const START = "[^\\s,()\\[\\]{}\";@^`~\\\\:#'0-9+-]";

const name = new RegExp(`${START}${PART}*|[+-](?:[^\\s,()\\[\\]{}\";@^\`~\\\\0-9]${PART}*)?|~>`);

module.exports = grammar({
  name: "abel",

  extras: ($) => [/[\s,]/, $.comment, $.discard],

  rules: {
    source: ($) => repeat($._form),

    // A line that isn't read.
    comment: () => token(seq(";", /[^\n]*/)),
    // A form that isn't read.
    discard: ($) => seq("#_", $._form),

    _form: ($) => choice($.annotated, $._plain),
    _plain: ($) =>
      choice(
        $.list,
        $.short_function,
        $.vector,
        $.map,
        $.set,
        $.string,
        $.character,
        $.number,
        $.boolean,
        $.keyword,
        $.symbol,
        $.quote,
        $.syntax_quote,
        $.unquote,
        $.unquote_splicing,
        $.deref,
      ),

    // A form with everything that is written before it with `^`.
    annotated: ($) => prec.right(seq(repeat1($._annotation), field("form", $._plain))),
    _annotation: ($) => choice($.type, $.property),
    type: ($) => seq("^", choice($.type_name, $.type_list, $._unquoted)),
    property: ($) => seq("^", choice($.keyword, alias($.property_map, $.map))),
    // `{:tag string :borrow true}`, in which a type can be too.
    property_map: ($) => seq("{", repeat(choice($._tag, $._form)), "}"),
    _tag: ($) => seq(alias(":tag", $.keyword), $._type_form),

    type_name: ($) => $._name,
    // A type with arguments, such as `(Vec string)`.
    type_list: ($) => seq("(", repeat($._type_form), ")"),
    // The parameters of a function's type.
    type_vector: ($) => seq("[", repeat($._type_form), "]"),
    _type_form: ($) => choice($.annotated_type, $._plain_type),
    _plain_type: ($) => choice($.type_name, $.type_list, $.type_vector, $._unquoted),
    // `^:borrow` and such in a function's type.
    annotated_type: ($) => seq(repeat1($.property), $._plain_type),

    list: ($) => seq("(", repeat($._form), ")"),
    // `#(f % 1)`, in which `%` and `%2` are parameters.
    short_function: ($) => seq("#", $.list),
    vector: ($) => seq("[", repeat($._form), "]"),
    map: ($) => seq("{", repeat($._form), "}"),
    set: ($) => seq("#{", repeat($._form), "}"),

    quote: ($) => seq("'", $._form),
    syntax_quote: ($) => seq("`", $._form),
    _unquoted: ($) => choice($.unquote, $.unquote_splicing),
    unquote: ($) => seq("~", $._form),
    unquote_splicing: ($) => seq("~@", $._form),
    deref: ($) => seq("@", $._form),

    string: ($) => seq('"', repeat(choice($._text, $.escape)), token.immediate('"')),
    _text: () => token.immediate(prec(1, /[^"\\]+/)),
    escape: () => token.immediate(/\\(?:u[0-9a-fA-F]{4}|[ntr\\"])/),

    character: () => token(new RegExp(`\\\\(?:[,()\\[\\]{}\";@^\`~\\\\]|${PART}+)`)),
    number: () => token(choice(new RegExp(`[+-]?[0-9]${PART}*`), /##(?:-?Inf|NaN)/)),
    boolean: () => choice("true", "false"),
    keyword: () => token(new RegExp(`:${PART}+`)),
    symbol: ($) => $._name,
    _name: () => token(name),
  },

  word: ($) => $._name,
});
