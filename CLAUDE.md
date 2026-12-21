# corecpp

Core C++ is a well behaved subset of C++17 with a complete formal semantics,
every construction carrying a typing rule and an evaluation rule in natural
semantics, implemented in Lean 4. The specification is the blueprint under
`docs/`, which states every rule and points at the code that implements it.
Repository `git@github.com:ChristianoBraga/corecpp.git`, public
since 2026-09-18.

## Conventions

- Everything in this repository is in English, always. Code, comments,
  docstrings, identifiers, error messages, grammar nonterminals, the
  documentation and the replies about it.
- The identifiers of every Core C++ program are
  English too, in `examples/`, in `tests/Test.lean` and in every snippet of the
  blueprint. A class is `Stack`, `Node`, `Shape` or `Account`, a field is
  `value`, `next` or `balance`, a method is `push`, `pop` or `deposit`.
- RULE ZERO of `~/.claude/CLAUDE.md` applies. Short replies, active voice, no
  first person, no `:`, `-` or `;` in prose, exact domain terminology. Token,
  not "ficha". Closure, not "fechamento". Command (`Cmd`) for assignment,
  block, if, while, for, return, declaration. A statement is a command or an
  expression followed by `;`.
- Every semantic rule is written in natural semantics notation in the comment
  of the case that implements it, with the rule name. Judgments are
  ρ, σ ⊢ e ⇒ r, σ', with r a value `val v` or, for an lvalue, the location
  `lval ℓ` of its object, and ρ, σ ⊢ c ⇒ r, ρ', σ' and, for typing,
  Γ ⊢ e : τ and Γ ⊢ c ⊣ Γ'. A context that needs a value converts r by
  rd(σ, r), the lvalue-to-rvalue conversion. Sequent style as in Kahn
  (1987), hypotheses left of ⊢, subject right of it, result after ⇒.
- One parser function per grammar nonterminal, one evaluator function per
  judgment. The grammar is LL(1), checked by `Grammar.isLL1_grammar`.
- Diagnostics of the Core C++ compiler and interpreter explain every static or
  runtime error carefully. When a rejected program is valid in C++17 (or
  triggers C++17 undefined behaviour), the diagnostic states whether C++17
  accepts it and explains why Core C++ rejects it or maps it to `err`.

## Layout

- `CoreCpp/Templates.lean`, class template instantiation by substitution,
  applied by `check` and by `runWith` before anything else, idempotent.
- The LL(1) construction and the EBNF reader come from the package `ll1`,
  https://github.com/ChristianoBraga/ll1-lean, a lake dependency, with the
  namespaces `LL1` and `LL1.EbnfFile`. Its tests on other languages live
  there. `grammar/core-cpp.ebnf`, the blueprint grammar over token classes, is the
  source of the grammar. `lake exe ebnf2lean` (`tools/Ebnf2Lean.lean`) writes
  it as `CoreCpp/GrammarRules.lean`, never edited by hand, and
  `CoreCpp/GrammarTerm.lean` holds the terminals and the Lean printer.
  `CoreCpp/Grammar.lean` has the table and the theorem `isLL1_grammar`,
  proved by `native_decide` on the generated rules. After an edit of the EBNF
  file, run `lake exe ebnf2lean`, and `tests/Grammar.lean` checks the round
  trip.
- `preproc/`, Preproc, the preprocessor of Core C++, a separate language that
  reads lines and never lexes Core C++. `preproc/Preproc.lean` is the library,
  `preproc/PreprocMain.lean` the executable `ccpp-pre`, run through
  `bin/ccpp-pre`, `preproc/include/` the headers of Core C++, and
  `preproc/ccpp-preproc.md` the design. Its programs are also valid inputs of
  the preprocessor of `g++`. `tests/Preproc.lean` checks it on
  `tests/preproc/`.
- No test file lives at the root.
- `CoreCpp/Token.lean`, `Lexer.lean` (hand written finite automaton, longest
  match, uppercase initial for type identifiers, a pass that marks an
  identifier before `::` as a namespace identifier), `Syntax.lean` (AST), `Parser.lean` (recursive
  descent), `Semantics.lean` (Loc, Val, Error, Env, Store, Ctrl),
  `Pretty.lean`, `Typing.lean` (static semantics), `Eval.lean` (evaluator in the
  monad `M := ExceptT Error (StateM TState)` carrying the derivation trace).
- `CoreCpp/Semantics/`, the semantics as relations, one inductive
  proposition per judgement, one constructor per rule laid out as premises,
  inference line and conclusion, `Dynamic.lean`, `Static.lean` and
  `Library.lean`, the relations of the modules. The evaluator and the type
  checker are their interpreters, on fuel, to be proved sound and complete.
  The design note is `.claude/relational-semantics.md`.
- `CoreCpp/Std/`, the library. The headers declare `std::vector`,
  `std::function` and `assert` without a body, and each declaration names a
  module, a relation in `Semantics/Library.lean` plus a function in `Std/`,
  which the rules of the language take as premises. The language finds a
  module by the declared name and knows none otherwise. `bin/corecpp` runs
  Preproc first.
- `Main.lean`, the executable. `bin/corecpp [ast|check|run|trace] <file | ->`.
  `trace` renders the derivation as on the board, premises over the line of
  inference, conclusion under it, rule at the right, with ρ, σ and the long
  subjects named in a legend and the wide subtrees written apart as 𝒟ₖ.
  The wrapper rebuilds when sources change. It lives in `bin/` because the
  macOS filesystem does not distinguish `corecpp` from `CoreCpp`.
- `tests/Test.lean`, `#eval` tests. Run with `lake env lean tests/Test.lean`. `bin/compare`
  compiles every example with `g++ -std=c++17` and compares the exit codes
  with `bin/corecpp run`.
- `docs/`, the Verso Blueprint package with the semantic rules and pointers to
  the code, written in English because the rendered interface of Verso is
  English only. It requires `leanprover/verso-blueprint` at `v4.32.0` and `corecpp`
  from `..`. The package is named `CoreCppBlueprint`, equal to the library,
  because `vbp` builds `+<package>:olean`. One chapter per group of
  constructions under `docs/CoreCppBlueprint/Chapters/`, with English module
  names, one `:::definition` node per construction or nonterminal
  with the typing and evaluation rules in KaTeX and `(lean := ...)` naming the
  implementing functions. Only definitions, theorems and types are accepted as
  `lean` targets, never constructors. Build with `lake exe vbp build` inside
  `docs/`, preview with `--serve`, output in `docs/_out/site/html-multi/`. The
  site is published at https://christianobraga.github.io/corecpp/ from the
  orphan branch `gh-pages`, which holds a copy of that directory and an empty
  `.nojekyll`. After regenerating, run `bin/group-view`, which makes Group
  View the initial view of the dependency graph, then copy the directory into
  a `gh-pages` worktree, commit and push.
- `examples/*.cpp`, one per concept, all compile with `g++ -std=c++17`, with the
  expected result in the header comment.
- Toolchain `leanprover/lean4:v4.32.2`, one dependency, `ll1`. `lake build` works. The
  BAIF hook that blocks bare `lake build` exempts projects without Mathlib.

## Language decisions in force

- No undefined behaviour. Everything C++17 leaves undefined is either rejected
  statically or the runtime result `error`, which is not a value of the
  language. Null dereference, out of bounds, division by zero, `int`
  overflow, access to a location outside σ, double `delete`, `delete` through a
  base pointer without virtual destructor.
- Deterministic. Where C++17 leaves the order unspecified, Core C++ evaluates
  left to right. Orders C++17 fixes are kept, right before left in assignment.
- `int` is 32 bit two's complement, overflow is `error`. Only `int`, `bool`,
  `void` as basic types.
- ρ maps identifiers to locations, σ maps locations to values, from the first
  rule. Scope exit removes the block's locations from σ. Locations are never
  reused.
- No global variables. Every local declaration has an initialiser, by the
  grammar.
- Every object, vectors included, is created with `new`, lives until `delete`
  or program end, is reached by pointer or reference, and is never copied.
  Destructors run only on `delete`. No objects by value, no copy constructors,
  no RAII, no initialiser lists.
- Lambdas only `[=]`, with copies of basic values and pointers, read only.
  A lambda expression occurs only as the argument of
  `new std::function<F>(λ)`. A `std::function` is an object, created with
  `new`, reached by pointer and called as `(*f)(ē)`, and
  `new std::function<F>()` is the function with no target, whose call is
  `error`. No `[&]`.
- Templates only on classes, instantiated in type position. Overloading by
  argument type. `auto` local.
- Single translation unit, methods defined inside the class. Preproc runs
  before the compiler.
- Inductive big step semantics. Divergence has no derivation, a limitation of
  the style (Kahn, RR-0601, §4.4, p. 11).

## Status on 2026-09-21

The whole design is implemented and tested. Basic types, expressions,
commands, first order functions, classes with fields, pointers, `nullptr`,
`std::vector`, local references, reference parameters, lambdas `[=]` and
`std::function`, classes with methods, constructors, destructors, `delete`,
`this`, `virtual`, single inheritance and namespaces, overloading, operator
members, class templates and `auto`.

Not implemented, and outside the design. Function templates, partial
specialisation, objects by value, copy constructors, RAII, exceptions,
multiple inheritance and separate compilation.
