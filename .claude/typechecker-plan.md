# Plan. Soundness and completeness of the type checker

## The two sides

The specification is `CoreCpp/Semantics/Static.lean`, the relations
`WF`, `HasType`, `LHasType`, `Accept`, `CheckArgs`, `AcceptArgs`,
`MethodSel`, `Check`, `Checks`, `RefReturns`, `FunOk`, `ClassOk` and
`ProgramOk`. The implementation is `CoreCpp/Typing.lean`, the functions
`wellFormed`, `expr`, `lval`, `accept`, `acceptArgs`, `checkArgs`,
`callValue`, `lambdaAt`, `pickOverload`, `resolveFun`, `resolveMethod`,
`methodCall`, `fieldType`, `cmd`, `cmds`, `refReturns`, `fn`, `cls` and
`check`, on fuel. The dynamic side already has this pair of theorems,
`InterpSound.lean` and `InterpComplete.lean`.

## Finding 1. The two sides judge different subjects

The docstring of `Static.lean` states that the subject of the relations is
the program as `Typing.annotate` leaves it. The type checker reads the
program as parsed, ignores the fields `sig` and `static`, and resolves each
overload itself by `pickOverload`, rule T-Overload. So the direct statements
fail in both directions.

- Soundness, `expr fuel p Γ e = .ok τ → HasType p Γ e τ`, fails on a source
  call `f(3)` with two overloads of f. The checker types it, and T-Call needs
  `pickFun f none`, which is `none` for two candidates.
- Completeness, `HasType p Γ e τ → ∃ fuel, expr fuel p Γ e = .ok τ`, fails on
  an annotated call whose `sig` names a candidate that T-Overload does not
  select. With `f(B*)` and `f(D*)` and an argument of type `D*`, the term
  `.call f [d] (some [B*])` has the type of `f(B*)` by T-Call, and the checker
  answers the type of `f(D*)`.

Some rules of the relation apply only to source terms, since `annotate`
rewrites their subjects into member calls. They are T-OpBin, T-OpIndex,
T-LocOpIndex and T-CallThis, each with a premise at `sig = none`.

The faithful statements therefore pair the checker with `annotate`.

Both counterexamples, and the one of Finding 2, have Lean proofs, checked on
2026-11-16 in a scratch file. Theorem `f1a` states
¬ HasType p [] (f(3)) τ for every τ, while `Typing.expr` gives `int`.
Theorem `f1b` derives HasType at `int` for the call annotated with `[B*]`,
while `Typing.expr` gives `bool` at fuel 100 and 10⁵. Theorem `f2` states
¬ FunOk for `f(bool x, int x)`, while `Typing.fn` succeeds. The proofs use
`native_decide` for the computations on the concrete programs, since the
derived `BEq` of `Ty` and the `partial` function `Program.chain` do not
reduce in the kernel.

## Finding 2. Duplicate parameter names

`Typing.fn` binds the parameters as `f.params.reverse.map …`, so the last
parameter of a repeated name comes first in Γ. `FunOk` uses
`TEnv.ofParams`, a fold of `bind` over the reversed list, so the first
parameter comes first. The program

```cpp
int f(bool x, int x) { return x; }
int main() { return f(true, 7); }
```

passes `check`, and `bin/corecpp run` gives 7. `FunOk` fails on f, since
the relation gives x the type `bool`. This is a counterexample to the
soundness of `check` for `ProgramOk`. `g++ -std=c++17` rejects the program with
"redefinition of parameter 'x'". The clause of N4659 that forbids it is
still to locate. `lambdaAt`
and `Accept.lambda` agree with each other. `memberEnv` serves both sides.

A fix rejects repeated parameter names in `fn`, `cls`, `lambdaAt` and in
the relations, as a premise of FunOk, ClassOk and T-Lambda. The order of Γ
then no longer matters for lookup.

Done on 2026-11-16, uncommitted. `Typing.distinctParams` raises
`duplicateParameter` in `fn`, in `cls` for each method and the constructor,
and in `lambdaAt`. The relations carry `FunOk.names`, `ClassOk.paramNames`,
`ClassOk.ctorParamNames` and the premise `hd` of `Accept.lambda`, each a
`List.Nodup` of the names. The rules T-Fun, T-Lambda and T-Class state the
premise in the comments of `Typing.lean` and in the blueprint.
`tests/Test.lean` has four new rejections, a function, a method, a
constructor and a lambda, and its other output is unchanged.

## Finding 3. T-CallLib and T-CallThis overlap

Inside a member of a class with a method named like a function of a header,
for instance `assert`, both T-CallLib and T-CallThis apply. The checker
tries the library first, `annExpr` tries the member first. So `check` and
`annotate` disagree on such a call, and the static relation is not
deterministic there. A fix adds `(f, _) ∉ p.libDecls` to T-CallThis and
puts the library first in `annExpr`, or the reverse order on both sides.
Which order C++ takes is a question of name lookup, N4659 §6.4.1, to read
before choosing.

N4659 §6.4.1 ¶1, p. 50. "the scopes are searched for a declaration in the
order listed in each of the respective categories; name lookup ends as soon
as a declaration is found for the name." ¶8, p. 52, for a name used in a
member function body of a class X, lists in this order a declaration in the
block or an enclosing block (8.1), a member of X or of a base class of X
(8.2), and a declaration in the namespace of X or an enclosing one (8.5).
§6.4.2 ¶3, p. 55. "If X contains a declaration of a class member […] then Y
is empty", Y the set of argument dependent lookup. So a method of the class
or of a base hides a function of the namespace of one name, a function of
the program as much as a function of a header.

Done on 2026-11-16, uncommitted. The member comes first on the static side.
`Typing.expr` and `Typing.annExpr` try T-CallThis before T-CallLib and T-Call.
T-CallThis drops its premise `p.funsNamed f = []`, and T-Call and T-CallLib
gain the premise that no method of Γ(this) has the name. The blueprint
states the rules and cites the two paragraphs. A function and a method of
one name now give the result of `g++`, 2 in `tests/Test.lean`, and a method
`assert` hides the function of `<cassert>`.

Open. The dynamic rule CallThis keeps the opposite order, it requires that
no function of the program and no header has the name. It applies only to a
program that was not annotated, which `run` never evaluates, since
`annotate` rewrites such a call into `this->f(…)`. The evaluator has no
static class, so the order of C++ would need the class of the member body in
ρ or in the call.

## Finding 4. Fixed fuel

`fn`, `cls` and `annotate` run on `typingFuel`, 10⁶. The functions on terms
are complete for some fuel, but `check` is complete only for programs whose
derivations fit that fuel. Two options. State the completeness of `check`
with a premise on the fuel, or compute the fuel from the size of the
program, which bounds it, since the checker never enters another body than
the one under check.

## Finding 5. Two definitions opaque to the kernel

`#print` shows `opaque CoreCpp.Program.chain` and
`opaque CoreCpp.instBEqTy.beq`. The first carries `partial`,
`CoreCpp/Syntax.lean:355`. The second comes from `deriving BEq` on `Ty`,
which nests through `List Ty`, and `deriving DecidableEq` fails on it.
Even `(Ty.bool == Ty.int) = false` fails by `rfl` and by `decide`.

`Program.chain` feeds `subclass`, `compat`, `refCompat`, `locJoin`,
`chainAcyclic`, `findMethods`, `findField` and `allFields`, and the equality
of `Ty` feeds `sigOf … == …`, `pickFun`, `pickMethod`, `Ty.join` and every
`t == τ` of `Typing`. The agreement lemmas below quantify over all types, for
instance `(t == t') = true → t = t'` and `compat p t t = true`. No proof
of such a statement exists for an opaque function, and `native_decide`
decides closed instances only.

The fix keeps every definition extensionally equal.

- A `DecidableEq Ty` written by hand, by structural recursion with an
  auxiliary on `List Ty`, and `BEq Ty` taken from it, so that `LawfulBEq Ty`
  holds. The same for every other derived `BEq` that a relation or the type
  checker reads, `Param`, `Field` and `Expr` among them, after a `#print` of
  each to see which ones are opaque.
- `Program.chain` by structural recursion on its fuel, which already
  decreases in each call, without `partial`.

The check is that `lake build`, `tests/Test.lean`, `bin/compare` and the
blueprint stay green, and that the scratch proofs `f1a`, `f1b` and `f2` go
through with `rfl` and `decide` in place of `native_decide`.

Done on 2026-11-16, uncommitted. `Ty.beq` and `Ty.beqList` are structural,
with `Ty.eq_of_beq` and `Ty.beq_refl`, the instances `LawfulBEq Ty` and
`DecidableEq Ty`, and `Program.chain` has no `partial`. The opaque constants
that `check`, `annotate`, `Typing.expr`, `Typing.cmd`, `HasType`, `Check` and
`ProgramOk` reach are now `Ty.toString` and `Expr.toString`, in error
messages only, and `Templates.instantiate`, the expansion inside `check`. A
statement about `check` takes `expand p₀ = .ok p` as a premise. The derived
`BEq` of `Expr`, `Cmd` and `Val` stays opaque and the static side does not
reach it. The output of `tests/Test.lean` is identical to the one before,
`bin/compare` agrees on 38 examples and differs on the 8 of undefined
behaviour or rejection, and the blueprint builds. The scratch proofs `f1a`,
`f1b` and `f2`, and the checker facts `Typing.expr 100 p2 Γ2 e2` gives
`bool` and `Typing.fn p3 f3` succeeds, check by `rfl` and `decide`, with the
axioms `propext`, `Classical.choice` and `Quot.sound` only.

## Agreement lemmas the proofs need

- `Std.isObject t = true ↔ IsObject t`, and the same for `storable` and
  `Storable`, `bindable` and `Bindable`, `value` and `HasValues`.
- The static functions of the modules, `Std.staticFnsOf`, against the
  relations of `staticOf` in `Semantics/Library.lean`, for `new`, `index`,
  `call`, `delete` and `wf`.
- The arity in the header. T-CallLib and WF-Lib require
  `(L, k) ∈ p.libDecls`. The checker reads `libDecls.any` and
  `libDecls.lookup`. Soundness takes it from the agreement of headers that
  `check` verifies, so the soundness of `expr` carries a premise on the
  program. Completeness needs one declaration per name, which `ProgramOk`
  does not state.
- `fieldType` succeeds exactly when `visibleField` is `some`, given
  `findField c f = some _ → (p.lookupClass c).isSome`.
- `Ty.join` against the cascade of `expr` on `.cond`, and the counts of
  `cls` and `check` against the `eraseDups` of `ClassOk` and `ProgramOk`.
- Fuel monotonicity of every function of `Typing`, as `FuelMono.lean` for
  the evaluator.
- `annotate` changes only bodies, so the relations under p and under
  `annotate p` agree, since no premise of `HasType` reads a body.

## Statements

### Soundness, route 1 of `.claude/progress-plan.md`

For every judgment, the checker on the source term and `annotate` on it
give a derivation for the annotated term.

```
expr fuel p Γ e = .ok τ → annExpr fuel p Γ e = .ok e' → HasType p Γ e' τ
cmd fuel p τᵣ Γ c = .ok Γ' → annCmd fuel p τᵣ Γ c = .ok c' → Check p τᵣ Γ c' Γ'
check p₀ = .ok () → annotate p₀ = .ok q → ProgramOk q
```

Plus `lval`, `accept`, `checkArgs` and `cmds`, all in one induction on the
fuel, as `InterpSound.lean`. This needs Finding 2 fixed. The proof of
`progress` uses the last line.

### Completeness, route 2

Completeness needs a relation whose `sig` comes from a premise, so that the
annotation of a well typed term is unique. That is the elaboration judgment
Γ ⊢ e : τ ⇝ e′ of `.claude/relational-semantics.md`, source term on the left,
annotated term on the right, with T-Overload as a rule.

```
Elab p Γ e τ e' → ∃ fuel, expr fuel p Γ e = .ok τ ∧ annExpr fuel p Γ e = .ok e'
expr … = .ok τ → annExpr … = .ok e' → Elab p Γ e τ e'
Elab p Γ e τ e' → HasType p Γ e' τ
```

T-Overload needs the candidates that do not accept the arguments, a negative
premise on `CheckArgs`, which Lean rejects in a mutual inductive as not
strictly positive. Two remedies.

1. A positive judgment of the argument, Γ ⊢ e ▷ d, with d its value type,
   its location type when it denotes one, or the signature of a lambda, and
   a positive relation for "denotes no location". The fit of a candidate
   becomes a decidable function of d̄, so the premise is a computation.
2. Stratify. A first relation types the arguments, and T-Overload reads
   their types through a function proved to agree with it.

Remedy 1 keeps the rules on the board as one rule per construction.

Determinism of the elaboration follows from that of `HasType` once Finding 3
is fixed, and gives the uniqueness the composition with `run_sound` needs.

## Steps

1. Make the definitions of Finding 5 transparent to the kernel, a
   `DecidableEq Ty` by hand with a lawful `BEq`, the other opaque `BEq`
   instances likewise, and `Program.chain` without `partial`. Done,
   commit `fbe1adc`.
2. Fix Finding 2 on both sides, with a test of the program above. Done,
   commit `ecbd9dc`.
3. Decide Finding 3 from N4659 §6.4.1 and fix both sides. Done, member
   first, on the static side.
4. Prove the agreement lemmas and fuel monotonicity, `Semantics/TypingAgree.lean`.
5. Prove the soundness of route 1, `Semantics/TypingSound.lean`, then
   `check_sound` for `ProgramOk (annotate p)`.
6. Define the elaboration judgment, `Semantics/Elab.lean`, with the remedy
   chosen for T-Overload, and add its nodes to the blueprint.
7. Prove the soundness and completeness of `expr` and `annExpr` for it,
   `Semantics/TypingComplete.lean`, and `Elab → HasType`.
8. Settle Finding 4 and state the completeness of `check`.

## Open choices

1. Steps 1 to 5 alone, or the whole plan with route 2.
2. Fuel premise or fuel from the size of the program, Finding 4.
3. Remedy 1 or 2 for T-Overload.
4. Whether the dynamic rule CallThis follows the order of C++, Finding 3.
