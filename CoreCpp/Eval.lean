import CoreCpp.Syntax
import CoreCpp.Semantics
import CoreCpp.Pretty
import CoreCpp.Typing
import CoreCpp.Std

/-!
# Core C++ evaluator in natural semantics

One function per judgment, with the corresponding rule in the comment of each
case. The judgments are

* ρ, σ ⊢ e ⇒ r, σ', expression evaluation, with r a value `val v` or, for
  an lvalue, the location `lval ℓ` of the object it designates,
* ρ, σ ⊢ c ⇒ r, ρ', σ', command execution,

in the sequent style of Kahn (1987), the hypotheses ρ and σ left of ⊢, the
subject right of it and the result after ⇒. The relations of
`CoreCpp.Semantics` have no `error`, since a case without a rule has no
derivation. The evaluator gives `error` there in place of the result and
propagates it to the result of the program. The evaluation order is left to
right where C++17 leaves it unspecified, and the C++17 order where it is fixed, right
operand before left in assignment and function before arguments in a call. The
store enters expressions because a call inside an expression may change it.
Objects live in the store as records of locations with a dynamic type, pointers
are locations, and an lvalue yields the location of a variable, a field or a
vector element. A context that needs a value reads it, `rd`, the
lvalue-to-rvalue conversion. A
reference parameter binds its name to the location of the argument, a lambda
evaluates to a closure with copies of the variables it uses, a `std::function`
is an object whose one location holds the closure, its target, and a call
through it allocates the copies and the parameters afresh. A use of the
library, `new`, indexing, `delete` and the call of a function declared
without a body, has as premise the function of the module its header
declares, `CoreCpp.Std`, recorded in the trace under the rule of the module. An object of
a class with a constructor is created by `new C(args)`, which allocates the
fields of the whole chain of classes and runs the constructors from the root
base down, `this` is an alias binding to the location of the receiver inside a
member body, a method call runs the method of the static type of the
receiver, or of the dynamic type when the method is virtual, and `delete` runs
the destructors from the dynamic type up and removes the locations of the object from
the store. The static types come from `Typing.annotate`, applied by
`prepare` before the evaluation starts.

The evaluator runs in the monad `M`, which carries the derivation trace. When
tracing is enabled, every rule application records the instance of the rule it
concludes, at its depth in the derivation tree. `renderTrace` then lays the
tree out as a derivation is written on the board, the premises above a line of
inference and the conclusion below it, with the environments, the stores and
the long subjects named in a legend and the subtrees that do not fit printed
apart as named derivations.
-/

namespace CoreCpp

/-- The antecedent of a recorded judgment. The environment and the store are
kept apart from the subject so that the renderer can name them in a legend
instead of repeating them on every line. -/
structure TraceAnte where
  /-- The environment ρ, as printed. -/
  env     : String
  /-- The store σ, as printed. -/
  store   : String
  /-- The expression or the command the judgment is about, as printed. -/
  subject : String
  /-- The letter under which a long subject is named in the legend, `e` for an
  expression and `c` for a command. -/
  kind    : String := "e"
  /-- The arrow of the judgment, `⇒` or `⇒ₗ`. -/
  arrow   : String := "⇒"
  deriving Repr

/-- The consequent of a recorded judgment. `head` is the value, the location,
the control result or the error; the environment and the store are present
only in the judgments that produce them. -/
structure TraceCons where
  /-- The value, the location, the control result or the error, as printed. -/
  head   : String
  /-- The output environment ρ', present for a command. -/
  env?   : Option String := none
  /-- The output store σ', absent when the judgment ends in error. -/
  store? : Option String := none
  deriving Repr

/-- One recorded instance of a judgment, at its depth in the derivation. -/
structure TraceEntry where
  /-- The depth of the instance in the derivation tree, the root at 0. -/
  depth : Nat
  /-- The name of the rule the instance concludes. -/
  rule  : String
  /-- The antecedent, ρ, σ and the subject. -/
  ante  : TraceAnte
  /-- The consequent, the result after the arrow. -/
  cons  : TraceCons
  deriving Repr

/-- The state of the evaluation monad. `enabled` turns tracing on, `depth` is
the depth of the rule application in progress, and `log` holds the recorded
instances in post-order, each premise before its conclusion. -/
structure TState where
  /-- Whether the rule applications are recorded. -/
  enabled : Bool := false
  /-- The depth of the rule application in progress. -/
  depth   : Nat := 0
  /-- The recorded instances, in post-order. -/
  log     : Array TraceEntry := #[]
  /-- The rule an error concludes when the body of `tracedCases` chose it. -/
  pending : Option String := none

/-- The evaluation monad. The state survives an error, so the trace up to the
failing rule is kept. -/
abbrev M := ExceptT Error (StateM TState)

namespace Eval

/-- Runs `k` one level deeper and, when tracing is enabled, records the
instance of the rule `rule` it concludes, or the error, at the current depth
of the derivation. -/
def traced (rule : String) (ante : TraceAnte) (render : α → TraceCons) (k : M α)
    (arrow : String := "⇒") : M α := do
  modify fun s => { s with depth := s.depth + 1 }
  let res : Except Error α ← tryCatch (do let a ← k; pure (.ok a)) (fun e => pure (.error e))
  modify fun s => { s with depth := s.depth - 1 }
  let s ← get
  if s.enabled then
    let cons := match res with
      | .ok a    => render a
      | .error e => { head := s!"error ({e})" }
    modify fun s =>
      { s with log := s.log.push ⟨s.depth, rule, { ante with arrow := arrow }, cons⟩ }
  match res with
  | .ok a    => pure a
  | .error e => throw e

/-- As `traced`, for a case whose rule is known only once the premises are
derived, a use of the library or an operator. The body gives the name of the
rule it concluded, and `fallback` gives the one whose conclusion is the
error. -/
def tracedLib (fallback : Error → String) (ante : TraceAnte) (render : α → TraceCons)
    (k : M (String × α)) (arrow : String := "⇒") : M α := do
  modify fun s => { s with depth := s.depth + 1 }
  let res : Except Error (String × α) ← tryCatch (do let a ← k; pure (.ok a)) (fun e => pure (.error e))
  modify fun s => { s with depth := s.depth - 1 }
  let s ← get
  if s.enabled then
    let (rule, cons) := match res with
      | .ok (r, a) => (r, render a)
      | .error e   => (s.pending.getD (fallback e), { head := s!"error ({e})" })
    modify fun s =>
      { s with log := s.log.push ⟨s.depth, rule, { ante with arrow := arrow }, cons⟩ }
  modify fun s => { s with pending := none }
  match res with
  | .ok (_, a) => pure a
  | .error e   => throw e

/-- As `tracedLib`, for a case whose rules share their first premises. The
body gives the rule it concluded with its result or its error, and an error
before the choice of the rule is recorded under `before`. -/
def tracedCases (before : String) (ante : TraceAnte) (render : α → TraceCons)
    (k : M (String × Except Error α)) (arrow : String := "⇒") : M α :=
  tracedLib (arrow := arrow) (fun _ => before) ante render do
    let (r, res) ← k
    match res with
    | .ok a => pure (r, a)
    | .error e => do
      modify fun s => { s with pending := some r }
      throw e

def confE (e : Expr) (ρ : Env) (σ : Store) : TraceAnte :=
  { env := ρ.toString, store := σ.toString, subject := toString e }
def confC (c : Cmd) (ρ : Env) (σ : Store) : TraceAnte :=
  { env := ρ.toString, store := σ.toString, subject := toString c, kind := "c" }
def showV (r : Val × Store) : TraceCons :=
  { head := toString r.1, store? := some r.2.toString }
def showRes (r : Res × Store) : TraceCons :=
  { head := toString r.1, store? := some r.2.toString }
def showL (r : Loc × Store) : TraceCons :=
  { head := Loc.toString r.1, store? := some r.2.toString }
def showR (r : Ctrl × Env × Store) : TraceCons :=
  { head := toString r.1,
    env? := some r.2.1.toString, store? := some r.2.2.toString }

/--Range check for `int`.

```
n ∈ [−2³¹, 2³¹ − 1]              n ∉ [−2³¹, 2³¹ − 1]
──────────────────              ──────────────────────
int32 n = int n                 int32 n = error (overflow)
```
-/
def int32 (n : Int) : M Val :=
  if Int32.inRange n then pure (.int n) else throw .overflow

/--Unary operators.

```
ρ, σ ⊢ e ⇒ bool b, σ'                    ρ, σ ⊢ e ⇒ int n, σ'
──────────────────────── (Not)           ────────────────────────── (Neg)
ρ, σ ⊢ !e ⇒ bool ¬b, σ'                  ρ, σ ⊢ −e ⇒ int32 (−n), σ'
```
-/
def unop : UnOp → Val → M Val
  | .not, .bool b => pure (.bool !b)
  | .neg, .int n  => int32 (-n)
  | op, v => throw (.typeError s!"unary operator {op.toString} on {v}")

/--Arithmetic and relational binary operators, on already evaluated values.

```
ρ, σ ⊢ e₁ ⇒ int n₁, σ₁    ρ, σ₁ ⊢ e₂ ⇒ int n₂, σ₂
──────────────────────────────────────────────── (Arith, ⊕ ∈ {+, -, *})
ρ, σ ⊢ e₁ ⊕ e₂ ⇒ int32 (n₁ ⊕ n₂), σ₂
```

```
ρ, σ ⊢ e₁ ⇒ int n₁, σ₁    ρ, σ₁ ⊢ e₂ ⇒ int n₂, σ₂    n₂ ≠ 0
──────────────────────────────────────────────────────── (Div, ⊘ ∈ {/, %})
ρ, σ ⊢ e₁ ⊘ e₂ ⇒ int32 (n₁ ⊘ n₂), σ₂          division truncates toward zero, as in C++
```

A zero divisor and a result outside the range of `int` have no derivation,
and `binop` gives `error` for them. The quotient of −2³¹ by −1 is such a
result, while the remainder of −2³¹ by −1 is 0.

```
ρ, σ ⊢ e₁ ⇒ v₁, σ₁    ρ, σ₁ ⊢ e₂ ⇒ v₂, σ₂
─────────────────────────────────────────── (Rel, ⋈ ∈ {==, !=, <, <=, >, >=})
ρ, σ ⊢ e₁ ⋈ e₂ ⇒ bool (v₁ ⋈ v₂), σ₂
```

Two pointers are equal when they are the same location. nullptr equals
only nullptr. There is no order on pointers.

The left operand is evaluated before the right one, the Core C++ choice
where C++17 does not specify the order.
-/
def binop : BinOp → Val → Val → M Val
  | .add, .int a, .int b => int32 (a + b)
  | .sub, .int a, .int b => int32 (a - b)
  | .mul, .int a, .int b => int32 (a * b)
  | .div, .int _, .int 0 => throw .divisionByZero
  | .mod, .int _, .int 0 => throw .divisionByZero
  | .div, .int a, .int b => int32 (a.tdiv b)
  | .mod, .int a, .int b => do let _ ← int32 (a.tdiv b); int32 (a.tmod b)
  | .eq,  .int a, .int b => pure (.bool (a == b))
  | .ne,  .int a, .int b => pure (.bool (a != b))
  | .lt,  .int a, .int b => pure (.bool (a < b))
  | .le,  .int a, .int b => pure (.bool (a ≤ b))
  | .gt,  .int a, .int b => pure (.bool (a > b))
  | .ge,  .int a, .int b => pure (.bool (a ≥ b))
  | .eq,  .bool a, .bool b => pure (.bool (a == b))
  | .ne,  .bool a, .bool b => pure (.bool (a != b))
  | .eq,  .loc a, .loc b => pure (.bool (a == b))
  | .ne,  .loc a, .loc b => pure (.bool (a != b))
  | .eq,  .null, .null => pure (.bool true)
  | .ne,  .null, .null => pure (.bool false)
  | .eq,  .loc _, .null | .eq, .null, .loc _ => pure (.bool false)
  | .ne,  .loc _, .null | .ne, .null, .loc _ => pure (.bool true)
  | op, v₁, v₂ => throw (.typeError s!"operator {op.toString} on {v₁} and {v₂}")

/-- The set fresh(ρ, ρ'), the locations a block allocated, the owned bindings of ρ' ∖ ρ, for scope exit.
The bindings a reference declaration added alias locations that exist before
or outside the block, and those locations stay in σ. -/
def fresh (ρ ρ' : Env) : List Loc :=
  ((ρ'.take (ρ'.length - ρ.length)).filter (·.2.owned)).map (·.2.loc)

/-- The rule that an application of a unary operator concludes. -/
def unopRule : UnOp → String
  | .not => "Not"
  | .neg => "Neg"

/-- The rule that an application of a binary operator concludes, once the
right operand is known. -/
def binopRule : BinOp → Val → String
  | .div, _ | .mod, _ => "Div"
  | .add, _ | .sub, _ | .mul, _ => "Arith"
  | _, _ => "Rel"

/-- The rule whose conclusion is the error, when the operator fails before the
right operand names one. -/
def binopFallback (op : BinOp) : Error → String
  | _ => binopRule op (.int 1)

/-- The boolean a value holds, the premise e ⇒ bool b of the short circuit
operators and of the conditional. Any other value is error, which a well
typed program never reaches. -/
def expectBool (what : String) : Val → M Bool
  | .bool b => pure b
  | v => throw (.typeError s!"{what} is not boolean, got {v}")

/-- σ(ℓ), or error when ℓ ∉ dom σ. -/
def readLoc (σ : Store) (l : Loc) : M Val :=
  match σ.read l with
  | some v => pure v
  | none   => throw (.danglingLocation l)

/-- The location a pointer value holds. nullptr is error, the dereference
that C++ leaves undefined. The location need not be live, and `readLoc`
checks that it is when it is read. -/
def pointee (v : Val) : M Loc :=
  match v with
  | .loc l => pure l
  | .null  => throw .nullDereference
  | v      => throw (.typeError s!"{v} is not a pointer")


/-- The free variables of a lambda body that the enclosing environment binds,
each with its current value, the captures of `[=]`. Reading a captured
variable whose location left the store is error. -/
def captures (ρ : Env) (σ : Store) (ps : List Param) (b : List Cmd) : M (List (String × Val)) := do
  let names := ((b.flatMap Cmd.vars).filter fun x => !(ps.any (·.name == x))).eraseDups
  let mut cap : List (String × Val) := []
  for x in names do
    if let some l := ρ.lookup x then
      cap := cap ++ [(x, ← readLoc σ l)]
  return cap

/-- The functions of the module of a name of the library, which the type
checker has seen declared. -/
def fnsOf (n : String) : M Std.Fns :=
  match Std.fnsOf n with
  | some F => pure F
  | none => throw (.typeError s!"{n} has no semantics in Core C++")

/-- A premise of the library, σ ⊢_L u(v̄) ⇒ r, σ′, recorded in the trace under
the name of the rule of the module that concludes it. -/
def libStep (ρ : Env) (σ : Store) (subject : String) (render : α → TraceCons)
    (k : Except Error (String × α)) : M α :=
  let ante : TraceAnte := { env := ρ.toString, store := σ.toString, subject }
  tracedLib (fun _ => "Lib") ante render (match k with | .ok x => pure x | .error e => throw e)

/-- The target of a std::function object, the closure at its one location,
or error for the function with no target. -/
def target (σ : Store) (v : Val) : M Val := do
  let .lib "std::function" [lt] := v | throw (.notCallable v)
  match ← readLoc σ lt with
  | .null => throw .noTarget
  | w => pure w

/-- rd(σ, r), the value of a result, the lvalue-to-rvalue conversion of
N4659 [conv.lval], §7.1. A glvalue whose location left σ is error. -/
def rd (σ : Store) : Res → M Val
  | .val v => pure v
  | .lval l => readLoc σ l

/-- The location of a glvalue, the premise e ⇒ lval ℓ of the contexts that
need an object. A prvalue is error, which a well typed program never
reaches. -/
def lvalOf : Res → M Loc
  | .lval l => pure l
  | .val v => throw (.typeError s!"{v} is not an lvalue")

/-- The result a call gives through the control c of its body, the premise
`Returns`. A callee declared τ gives the value of the result, read in σ
before the locals leave it, and a method declared τ& the location. -/
def returns (who : String) (σ : Store) (c : Ctrl) (ret : Ty) (ref : Bool) : M Res :=
  match c, ref, ret with
  | .ret r, false, _   => do return .val (← rd σ r)
  | .ret r, true, _    => do return .lval (← lvalOf r)
  | .normal, false, .void => pure (.val .void)
  | .normal, _, _      => throw (.missingReturn who)

mutual

/-- ρ, σ ⊢ e ⇒ r, σ' -/
def expr (fuel : Nat) (fs : FunEnv) (ρ : Env) (σ : Store) (e : Expr) : M (Res × Store) :=
  match fuel with
  | 0 => throw .outOfFuel
  | fuel + 1 =>
    match e with
    /-  ───────────────────────────── (Lit)
        ρ, σ ⊢ n ⇒ val (int32 n), σ                                               -/
    | .intLit n => traced "Lit" (confE e ρ σ) showRes do return (.val (← int32 n), σ)
    /-  ────────────────────────────── (BoolLit)
        ρ, σ ⊢ b ⇒ val (bool b), σ                                                -/
    | .boolLit b => traced "BoolLit" (confE e ρ σ) showRes do return (.val (.bool b), σ)
    /-  ──────────────────────────────── (Null)
        ρ, σ ⊢ nullptr ⇒ val null, σ                                              -/
    | .nullptr => traced "Null" (confE e ρ σ) showRes do return (.val .null, σ)
    /-  ρ(x) = ℓ                         x ∉ ρ    ρ(this) = ℓ    σ(ℓ) = obj C [… x ↦ ℓ_x …]
        ───────────────────── (Var)      ─────────────────────────────────────────── (VarField)
        ρ, σ ⊢ x ⇒ lval ℓ, σ             ρ, σ ⊢ x ⇒ lval ℓ_x, σ      an unqualified field of this

        A variable designates the object at its location. A context that needs
        its value reads it, rd(σ, lval ℓ) = σ(ℓ).                                  -/
    | .var x =>
      match ρ.lookup x with
      | some l => traced "Var" (confE e ρ σ) showRes do return (.lval l, σ)
      | none   => traced "VarField" (confE e ρ σ) showRes do
        match ρ.lookup "this" with
        | some lt =>
          let (l, σ') ← fieldLoc fuel σ lt x
          return (.lval l, σ')
        | none => throw (.undeclaredVariable x)
    /-  ρ(this) = ℓ
        ───────────────────────────── (This)     this is a prvalue, the pointer to the
        ρ, σ ⊢ this ⇒ val (loc ℓ), σ             receiver, bound by the call of the member -/
    | .this => traced "This" (confE e ρ σ) showRes do
      match ρ.lookup "this" with
      | some l => return (.val (.loc l), σ)
      | none => throw (.typeError "this outside a member body")
    /-  ρ, σ ⊢ e ⇒ r, σ'    rd(σ', r) = loc ℓ
        ───────────────────────────────────── (Deref)     nullptr is error, `pointee`
        ρ, σ ⊢ *e ⇒ lval ℓ, σ'                                                     -/
    | .deref e₁ => traced "Deref" (confE e ρ σ) showRes do
      let (r, σ') ← expr fuel fs ρ σ e₁
      return (.lval (← pointee (← rd σ' r)), σ')
    /-  ρ, σ ⊢ e ⇒ lval ℓ, σ'    σ'(ℓ) = obj C [… f ↦ ℓ_f …]
        ──────────────────────────────────────────────────── (Field)
        ρ, σ ⊢ e.f ⇒ lval ℓ_f, σ'                                                  -/
    | .field e₁ f => traced "Field" (confE e ρ σ) showRes do
      let (r, σ') ← expr fuel fs ρ σ e₁
      let (lf, σ'') ← fieldLoc fuel σ' (← lvalOf r) f
      return (.lval lf, σ'')
    /-  ρ, σ ⊢ e ⇒ r, σ'    rd(σ', r) = loc ℓ    σ'(ℓ) = obj C [… f ↦ ℓ_f …]
        ─────────────────────────────────────────────────────────────── (Arrow)    e->f is (*e).f
        ρ, σ ⊢ e->f ⇒ lval ℓ_f, σ'                                                 -/
    | .arrow e₁ f => traced "Arrow" (confE e ρ σ) showRes do
      let (r, σ') ← expr fuel fs ρ σ e₁
      let (lf, σ'') ← fieldLoc fuel σ' (← pointee (← rd σ' r)) f
      return (.lval lf, σ'')
    /-  ρ, σ ⊢ e ⇒ r₁, σ₁    rd(σ₁, r₁) = lib L ℓ̄    ρ, σ₁ ⊢ i ⇒ r₂, σ₂    rd(σ₂, r₂) = v
        σ₂ ⊢_L (lib L ℓ̄)[v] ⇒ ℓ, σ′
        ──────────────────────────────────────────────────────────────────── (Index)
        ρ, σ ⊢ e[i] ⇒ lval ℓ, σ′

        The last premise is the relation index of the module of L, V-Index for
        std::vector. The receiver is evaluated before the index.                   -/
    | .index e₁ i => traced "Index" (confE e ρ σ) showRes do
      let (r₁, σ₁) ← expr fuel fs ρ σ e₁
      let v ← rd σ₁ r₁
      let .lib n _ := v | throw (.typeError s!"{e₁} is not an instance of the library")
      let (r₂, σ₂) ← expr fuel fs ρ σ₁ i
      let w ← rd σ₂ r₂
      let F ← fnsOf n
      let (l, σ₃) ← libStep ρ σ₂ s!"{n}.index({v}, {w})" showL (F.index v w σ₂)
      return (.lval l, σ₃)
    /-  C ∈ dom p    fields(C) = [τ₁ f₁, …, τₙ fₙ]                the chain of C, the root base first
        (ℓᵢ, σᵢ) = alloc σᵢ₋₁ (default τᵢ),  σ₀ = σ            one location per field, with its default value
        (ℓ, σ') = alloc σₙ (obj C [f₁ ↦ ℓ₁, …, fₙ ↦ ℓₙ])       the record, of dynamic type C
        ρ, σ' ⊢ ctors(ℓ, C, e₁ … eₖ) ⇒ σ''                      the constructors of the chain from the root base
                                                               down, each with this ↦ ℓ, the one of C with the
                                                               arguments as in Call, the others with none
        ────────────────────────────────────────────────────────────────────── (New)
        ρ, σ ⊢ new C(e₁, …, eₖ) ⇒ val (loc ℓ), σ''

        A class without a constructor is created by new C() and keeps the
        default values of its fields.                                                -/
    | .newObj c es => traced "New" (confE e ρ σ) showRes do
      let chain := fs.chain c
      if chain.isEmpty then throw (.typeError s!"unknown class {c}")
      let flds := fs.allFields c
      let (ls, σ₁) := σ.allocMany (flds.map fun (f, _) => f.ty.default)
      let (l, σ₂) := σ₁.alloc (.obj c ((flds.map (·.1.name)).zip ls))
      let mut σ := σ₂
      for cd in chain.reverse do
        if let some k := cd.ctor then
          let args := if cd.name == c then es else []
          let (_, σ') ← runMember fuel fs ρ σ l k.params k.body args .void false s!"constructor of {cd.name}"
          σ := σ'
      return (.val (.loc l), σ)
    /-  ρ, σ ⊢ e ⇒ lval ℓ, σ₀ for e.m, or ρ, σ ⊢ e ⇒ r, σ₀ with rd(σ₀, r) = loc ℓ for e->m
        σ₀(ℓ) = obj T […]    S = the static type of e, from the type checker
        m ↦ τ m(p₁ x₁, …, pₖ xₖ) { c } the method m nearest in the chain of S, or of T when that method is virtual
        arguments as in Call, this ↦ ℓ as an alias binding
        [this ↦ ℓ, x₁ ↦ ℓ₁, …, xₖ ↦ ℓₖ], σ'ₖ ⊢ c ⇒ ret r, ρ', σ''
        ────────────────────────────────────────────────────────────────────────── (MethodCall)
        ρ, σ ⊢ e.m(e₁, …, eₖ) ⇒ r', σ'' ∖ ({ℓᵢ | pᵢ by value} ∪ (ρ' ∖ ρ_m))

        The result r' is val (rd(σ'', r)) for a method declared τ, read before
        the locals leave σ, and r itself, a location, for a method declared τ&.

        Dispatch. A virtual method is chosen by the dynamic type T of the object,
        the one nearest T in the chain, so a call through a base pointer reaches
        the override of the derived class. A non virtual method is chosen by
        the static type S, and since Core C++ lets a derived class redefine a
        method only when the base declares it virtual, the two choices agree.
        With normal in place of ret r the result is void if τ = void and error
        (missing return) otherwise.                                                  -/
    | .methodCall recv arrow m es static sig => traced "MethodCall" (confE e ρ σ) showRes do
      let (_, r, σ') ← callMethod fuel fs ρ σ recv arrow m es static sig
      return (r, σ')
    /-  ρ, σ ⊢ e₁ ⇒ v₁, σ₁  …  ρ, σₖ₋₁ ⊢ eₖ ⇒ vₖ, σₖ    σₖ ⊢_L new⟨τ̄⟩(v₁, …, vₖ) ⇒ v, σ′
        ─────────────────────────────────────────────────────────────────────── (NewLib)
        ρ, σ ⊢ new L⟨τ̄⟩(e₁, …, eₖ) ⇒ val v, σ′

        The arguments as in `args`. The last premise is the relation new of the
        module of L, V-New for std::vector, F-New and F-Empty for std::function.    -/
    | .newLib t es => traced "NewLib" (confE e ρ σ) showRes do
      let .lib n ts := t | throw (.typeError s!"{t} is not a type of the library")
      let (vs, σ₁) ← args fuel fs ρ σ es
      let F ← fnsOf n
      let (v, σ₂) ← libStep ρ σ₁ s!"{n}.new({", ".intercalate (vs.map toString)})" showV (F.new ts vs σ₁)
      return (.val v, σ₂)
    /-  ρ, σ ⊢ e ⇒ r, σ'    rd(σ', r) = v    op v = v'
        ─────────────────────────────────────────────── (Not), (Neg)
        ρ, σ ⊢ op e ⇒ val v', σ'

        One premise and one conclusion for the two rules, which `unop` tells
        apart. The derivation cites the rule the operator concludes, `unopRule`. -/
    | .unop op e₁ => tracedLib (fun _ => unopRule op) (confE e ρ σ) showRes do
      let (r, σ) ← expr fuel fs ρ σ e₁
      return (unopRule op, (.val (← unop op (← rd σ r)), σ))
    /-  ρ, σ ⊢ e₁ ⇒ r₁, σ₁    rd(σ₁, r₁) = bool false
        ────────────────────────────────────────────── (And-False)
        ρ, σ ⊢ e₁ && e₂ ⇒ val (bool false), σ₁

        ρ, σ ⊢ e₁ ⇒ r₁, σ₁    rd(σ₁, r₁) = bool true    ρ, σ₁ ⊢ e₂ ⇒ r₂, σ₂    rd(σ₂, r₂) = v
        ──────────────────────────────────────────────────────────────────────────── (And-True)
        ρ, σ ⊢ e₁ && e₂ ⇒ val v, σ₂

        short circuit, e₂ is evaluated only if e₁ is true                          -/
    | .binop .and e₁ e₂ => tracedCases "And-False, And-True" (confE e ρ σ) showRes do
      let (r₁, σ₁) ← expr fuel fs ρ σ e₁
      if ← expectBool "left operand of &&" (← rd σ₁ r₁) then
        return ("And-True", ← tryCatch (.ok <$> do let (r₂, σ₂) ← expr fuel fs ρ σ₁ e₂; return (Res.val (← rd σ₂ r₂), σ₂)) (pure ∘ .error))
      else return ("And-False", .ok (.val (.bool false), σ₁))
    /-  ρ, σ ⊢ e₁ ⇒ r₁, σ₁    rd(σ₁, r₁) = bool true
        ───────────────────────────────────────────── (Or-True)
        ρ, σ ⊢ e₁ || e₂ ⇒ val (bool true), σ₁

        ρ, σ ⊢ e₁ ⇒ r₁, σ₁    rd(σ₁, r₁) = bool false    ρ, σ₁ ⊢ e₂ ⇒ r₂, σ₂    rd(σ₂, r₂) = v
        ───────────────────────────────────────────────────────────────────────────── (Or-False)
        ρ, σ ⊢ e₁ || e₂ ⇒ val v, σ₂                                                 -/
    | .binop .or e₁ e₂ => tracedCases "Or-True, Or-False" (confE e ρ σ) showRes do
      let (r₁, σ₁) ← expr fuel fs ρ σ e₁
      if ← expectBool "left operand of ||" (← rd σ₁ r₁) then return ("Or-True", .ok (.val (.bool true), σ₁))
      else return ("Or-False", ← tryCatch (.ok <$> do let (r₂, σ₂) ← expr fuel fs ρ σ₁ e₂; return (Res.val (← rd σ₂ r₂), σ₂)) (pure ∘ .error))
    /-  ρ, σ ⊢ e₁ ⇒ r₁, σ₁    rd(σ₁, r₁) = v₁    ρ, σ₁ ⊢ e₂ ⇒ r₂, σ₂    rd(σ₂, r₂) = v₂    v₁ ⊕ v₂ = v
        ──────────────────────────────────────────────────────────────────────────────── (Arith), (Div), (Rel)
        ρ, σ ⊢ e₁ ⊕ e₂ ⇒ val v, σ₂          left before right

        The premises of the three rules coincide, and `binop` tells them apart.
        A zero divisor has no derivation, and the trace records its error
        under Div. The derivation cites the rule the operator concludes,
        `binopRule`.                                     -/
    | .binop op e₁ e₂ => tracedLib (binopFallback op) (confE e ρ σ) showRes do
      let (r₁, σ₁) ← expr fuel fs ρ σ e₁
      let v₁ ← rd σ₁ r₁
      let (r₂, σ₂) ← expr fuel fs ρ σ₁ e₂
      let v₂ ← rd σ₂ r₂
      return (binopRule op v₂, (.val (← binop op v₁ v₂), σ₂))
    /-  ρ, σ ⊢ e₁ ⇒ r₁, σ₁    rd(σ₁, r₁) = bool true    ρ, σ₁ ⊢ e₂ ⇒ r, σ₂
        ─────────────────────────────────────────────────────────────── (Cond-T)
        ρ, σ ⊢ e₁ ? e₂ : e₃ ⇒ r, σ₂

        ρ, σ ⊢ e₁ ⇒ r₁, σ₁    rd(σ₁, r₁) = bool false    ρ, σ₁ ⊢ e₃ ⇒ r, σ₂
        ──────────────────────────────────────────────────────────────── (Cond-F)
        ρ, σ ⊢ e₁ ? e₂ : e₃ ⇒ r, σ₂

        The result of the chosen branch, a location when it is an lvalue.        -/
    | .cond e₁ e₂ e₃ => tracedCases "Cond-T, Cond-F" (confE e ρ σ) showRes do
      let (r₁, σ₁) ← expr fuel fs ρ σ e₁
      if ← expectBool "condition" (← rd σ₁ r₁) then
        return ("Cond-T", ← tryCatch (.ok <$> expr fuel fs ρ σ₁ e₂) (pure ∘ .error))
      else return ("Cond-F", ← tryCatch (.ok <$> expr fuel fs ρ σ₁ e₃) (pure ∘ .error))
    /-  f ∉ ρ    f ↦ (τ f (p₁ x₁, …, pₖ xₖ) { c }) in the program
        for each i, left to right, with σ'₀ = σ,
          pᵢ = τᵢ      ρ, σ'ᵢ₋₁ ⊢ eᵢ ⇒ rᵢ, σᵢ    rd(σᵢ, rᵢ) = vᵢ    (ℓᵢ, σ'ᵢ) = alloc σᵢ vᵢ
                                                       call by value, a fresh location with a copy
          pᵢ = τᵢ&     ρ, σ'ᵢ₋₁ ⊢ eᵢ ⇒ lval ℓᵢ, σ'ᵢ   call by reference, the location of the argument
        ρ_f = [x₁ ↦ ℓ₁, …, xₖ ↦ ℓₖ]                    only the parameters, the by value ones owned
        ρ_f, σ'ₖ ⊢ c ⇒ ret r, ρ', σ''    rd(σ'', r) = v
        ──────────────────────────────────────────────────────────────────── (Call)
        ρ, σ ⊢ f(e₁, …, eₖ) ⇒ val v, σ'' ∖ ({ℓᵢ | pᵢ by value} ∪ (ρ' ∖ ρ_f))
                                       the return frees the copies and the locals of the body,
                                       never the referents, after reading the result

        With ρ_f, σ'ₖ ⊢ c ⇒ normal, ρ', σ'' the result is void, σ'' ∖ {ℓᵢ} if τ = void,
        and error (missing return) otherwise.

        ρ(f) = ℓ    rd(σ, lval ℓ) = lib std::function [ℓₜ]    the application as in CallFn
        ──────────────────────────────────────────────────────────────── (CallFn)     a variable f bound to a
        ρ, σ ⊢ f(e₁, …, eₖ) ⇒ val v, σ'                                                std::function object, a
                                                                                       reference parameter, hides
                                                                                       the function named f  -/
    | .call f es sig =>
      match ρ.lookup f with
      | some _ => traced "CallFn" (confE e ρ σ) showRes do
        let (r, σ₁) ← expr fuel fs ρ σ (.var f)
        let (v, σ') ← applyClosure fuel fs ρ σ₁ (← target σ₁ (← rd σ₁ r)) es
        return (.val v, σ')
      | none =>
        if (fs.lookup f).isNone && fs.libDecls.any (·.1 == f) then
          /-  f ∉ ρ    f declared without a body, with k parameters    the arguments as in `args`
              σₖ ⊢_f f(v₁, …, vₖ) ⇒ v, σ′
              ──────────────────────────────────────────────────────────────────── (CallLib)
              ρ, σ ⊢ f(e₁, …, eₖ) ⇒ val v, σ′

              The last premise is the relation call of the module of f, A-True for assert. -/
          traced "CallLib" (confE e ρ σ) showRes do
            unless fs.libDecls.contains (f, es.length) do throw (.arity f)
            let (vs, σ₁) ← args fuel fs ρ σ es
            let F ← fnsOf f
            let (v, σ₂) ← libStep ρ σ₁ s!"{f}({", ".intercalate (vs.map toString)})" showV (F.call vs σ₁)
            return (.val v, σ₂)
        else if (fs.lookup f).isNone && (ρ.lookup "this").isSome then
          -- an unqualified method name inside a member body is this->f(…),
          -- the form Typing.annotate produces; this case serves unannotated programs
          expr fuel fs ρ σ (.methodCall .this true f es none none)
        else traced "Call" (confE e ρ σ) showRes do
        let some fn := fs.lookupSig f sig | throw (.undeclaredFunction f)
        if fn.params.length != es.length then throw (.arity f)
        let mut σ := σ
        let mut ρf : Env := []
        let mut owned : List Loc := []
        for (p, a) in fn.params.zip es do
          if p.byRef then
            let (r, σ') ← expr fuel fs ρ σ a
            σ := σ'
            ρf := ρf.alias p.name (← lvalOf r)
          else
            let (r, σ') ← expr fuel fs ρ σ a
            let (l, σ'') := σ'.alloc (← rd σ' r)
            σ := σ''
            ρf := ρf.extend p.name l
            owned := l :: owned
        let (c, ρ', σ'') ← cmds fuel fs ρf σ fn.body
        let r ← returns f σ'' c fn.ret false
        return (r, σ''.free (owned ++ fresh ρf ρ'))
    /-  ρ, σ ⊢ e ⇒ r, σ₀    rd(σ₀, r) = lib std::function [ℓₜ]    σ₀(ℓₜ) = w    the application of w as below
        ─────────────────────────────────────────────────────────────────────────────── (CallFn)
        ρ, σ ⊢ e(e₁, …, eₖ) ⇒ val v, σ'

        The callee is a std::function object, *f for a pointer f, and w its
        target, a closure. The function with no target, null at ℓₜ, is error.   -/
    | .callFn fe es => traced "CallFn" (confE e ρ σ) showRes do
      let (r, σ₁) ← expr fuel fs ρ σ fe
      let (v, σ') ← applyClosure fuel fs ρ σ₁ (← target σ₁ (← rd σ₁ r)) es
      return (.val v, σ')
    /-  {y₁, …, yₘ} = the free variables of c bound in ρ, minus the xᵢ
        ρ(yⱼ) = ℓⱼ    ℓⱼ ∈ dom σ    wⱼ = σ(ℓⱼ)                             copies, taken at the lambda, read only
        ────────────────────────────────────────────────────────────────── (Lambda)
        ρ, σ ⊢ [=](τ₁ x₁, …, τₖ xₖ) -> τ { c } ⇒ val closure(x⃗, τ, c, [y₁ ↦ w₁, …, yₘ ↦ wₘ]), σ

        The closure holds values, not locations. A captured pointer still reaches
        its object in σ, so an effect through it is visible outside, while a
        captured int or bool is a copy that the body cannot change.              -/
    | .lambda ps r b => traced "Lambda" (confE e ρ σ) showRes do
      let cap ← captures ρ σ ps b
      return (.val (.closure ps r b cap), σ)

  /-- The method m of class s with the signature the type checker chose, the
  nearest in the chain of s, dispatched by the dynamic type t when that method is
  virtual. The signature picks one member of an overload set, and without it,
  in an unannotated program, the first of the name serves. -/
def resolve (fuel : Nat) (fs : FunEnv) (s t m : String) (sig : Option (List Ty)) : M (Method × String) :=
  match fuel with
  | 0 => throw .outOfFuel
  | _ + 1 => do
    let pick (c : String) : Option (Method × String) :=
      match sig with
      | some sg => (fs.findMethods c m).find? fun (md, _) => sigOf md.params == sg
      | none => fs.findMethod c m
    let some (md, k) := pick s | throw (.typeError s!"class {s} has no method {m}")
    if md.virtual then
      let some (md', k') := pick t | throw (.typeError s!"class {t} has no method {m}")
      return (md', k')
    else return (md, k)

  /-- The receiver, the dispatch and the call of a method. The receiver of
  e.m is the object e designates and the receiver of e->m the object e points
  to. The result of a member that returns a reference is a location and the
  result of any other member a value. -/
def callMethod (fuel : Nat) (fs : FunEnv) (ρ : Env) (σ : Store) (recv : Expr) (arrow : Bool) (m : String)
    (es : List Expr) (static : Option String) (sig : Option (List Ty)) : M (Method × Res × Store) :=
  match fuel with
  | 0 => throw .outOfFuel
  | fuel + 1 => do
    let (r₀, σ₀) ← expr fuel fs ρ σ recv
    let l ← if arrow then do pointee (← rd σ₀ r₀) else lvalOf r₀
    let .obj dynType _ ← readLoc σ₀ l | throw (.typeError s!"{recv} does not denote an object")
    let (md, k) ← resolve fuel fs (static.getD dynType) dynType m sig
    let (r, σ') ← runMember fuel fs ρ σ₀ l md.params md.body es md.ret md.retRef s!"{k}::{m}"
    return (md, r, σ')

  /--The call of a member body, a method, a constructor or a destructor, with
  this bound to the location ℓ of the receiver and the arguments bound as in
  Call, by value with a fresh copy and by reference with an alias. The return
  frees the copies and the locals of the body, never the receiver, after the
  result is read. The flag `ref` is whether the member returns a reference.

  ```
  for each i, left to right, with σ'₀ = σ,
    pᵢ = τᵢ      ρ, σ'ᵢ₋₁ ⊢ eᵢ ⇒ rᵢ, σᵢ    rd(σᵢ, rᵢ) = vᵢ    (ℓᵢ, σ'ᵢ) = alloc σᵢ vᵢ
    pᵢ = τᵢ&     ρ, σ'ᵢ₋₁ ⊢ eᵢ ⇒ lval ℓᵢ, σ'ᵢ
  ρ_m = [this ↦ ℓ, x₁ ↦ ℓ₁, …, xₖ ↦ ℓₖ]    ρ_m, σ'ₖ ⊢ c ⇒ k, ρ', σ''    returns(σ'', k) = r
  ────────────────────────────────────────────────────────────────────────── (Member)
  member ℓ (e₁, …, eₖ) ⇒ r, σ'' ∖ ({ℓᵢ | pᵢ by value} ∪ (ρ' ∖ ρ_m))
  ```
  -/
def runMember (fuel : Nat) (fs : FunEnv) (ρ : Env) (σ : Store) (l : Loc) (ps : List Param) (body : List Cmd)
    (es : List Expr) (ret : Ty) (ref : Bool) (who : String) : M (Res × Store) :=
  match fuel with
  | 0 => throw .outOfFuel
  | fuel + 1 => do
    if ps.length != es.length then throw (.arity who)
    let mut σ := σ
    let mut ρm : Env := Env.alias [] "this" l
    let mut owned : List Loc := []
    for (q, a) in ps.zip es do
      if q.byRef then
        let (r, σ') ← expr fuel fs ρ σ a
        σ := σ'
        ρm := ρm.alias q.name (← lvalOf r)
      else
        let (r, σ') ← expr fuel fs ρ σ a
        let (l', σ'') := σ'.alloc (← rd σ' r)
        σ := σ''
        ρm := ρm.extend q.name l'
        owned := l' :: owned
    let (c, ρ', σ'') ← cmds fuel fs ρm σ body
    let r ← returns who σ'' c ret ref
    return (r, σ''.free (owned ++ fresh ρm ρ'))

  /-- The values of arguments, left to right. -/
def args (fuel : Nat) (fs : FunEnv) (ρ : Env) (σ : Store) (es : List Expr) : M (List Val × Store) :=
  match fuel with
  | 0 => throw .outOfFuel
  | fuel + 1 =>
  match es with
    | [] => return ([], σ)
    | e :: es => do
      let (r, σ₁) ← expr fuel fs ρ σ e
      let v ← rd σ₁ r
      let (vs, σ₂) ← args fuel fs ρ σ₁ es
      return (v :: vs, σ₂)

  /-- The application of a closure to values, the judgement the library uses
  through `apply`. -/
def applyVals (fuel : Nat) (fs : FunEnv) (σ : Store) (v : Val) (vs : List Val) : M (Val × Store) :=
  match fuel with
  | 0 => throw .outOfFuel
  | fuel + 1 => do
    let .closure ps r b cap := v | throw (.notCallable v)
    if ps.length != vs.length then throw (.arity "lambda")
    let mut σ := σ
    let mut ρc : Env := []
    let mut ls : List Loc := []
    for (y, w) in cap do
      let (l, σ') := σ.alloc w
      σ := σ'
      ρc := ρc.extend y l
      ls := l :: ls
    for (p, v) in ps.zip vs do
      let (l, σ') := σ.alloc v
      σ := σ'
      ρc := ρc.extend p.name l
      ls := l :: ls
    let (c, ρ'', σ'') ← cmds fuel fs ρc σ b
    let w ← rd σ'' (← returns "lambda" σ'' c r false)
    return (w, σ''.free (ls ++ fresh ρc ρ''))

  /--The application of a closure to arguments.

  ```
  v = closure(x₁ … xₖ, τ, c, [y₁ ↦ w₁, …, yₘ ↦ wₘ])
  the arguments as in `args`, values v₁ … vₖ, store σₖ
  (ℓ'ⱼ, ·) = alloc wⱼ    (ℓᵢ, ·) = alloc vᵢ
  ρ_c = [y₁ ↦ ℓ'₁, …, yₘ ↦ ℓ'ₘ, x₁ ↦ ℓ₁, …, xₖ ↦ ℓₖ]
  ρ_c, σ' ⊢ c ⇒ ret r, ρ'', σ''    rd(σ'', r) = v
  ─────────────────────────────────────────────────────────────── (Apply)
  apply v (e₁, …, eₖ) ⇒ v, σ'' ∖ ({ℓ'ⱼ, ℓᵢ} ∪ (ρ'' ∖ ρ_c))
  ```

  The arguments evaluate left to right, by value. The locations ℓ'ⱼ and ℓᵢ are
  fresh, for the copies and for the parameters. The environment ρ_c holds the
  closure environment and nothing else is visible. On the way out the copies,
  the parameters and the locals leave the store.

  With normal in place of ret r the result is void if τ = void and error
  (missing return) otherwise. A value that is not a closure is error.
  -/
def applyClosure (fuel : Nat) (fs : FunEnv) (ρ : Env) (σ : Store) (v : Val) (es : List Expr) : M (Val × Store) :=
  match fuel with
  | 0 => throw .outOfFuel
  | fuel + 1 => do
    let .closure ps _ _ _ := v | throw (.notCallable v)
    if ps.length != es.length then throw (.arity "lambda")
    let (vs, σ₁) ← args fuel fs ρ σ es
    applyVals fuel fs σ₁ v vs

  /-- The location of field f of the object stored at ℓ, the premise
  σ(ℓ) = obj C [… f ↦ ℓ_f …] of VarField, Field and Arrow. A location outside
  σ is error. -/
def fieldLoc (fuel : Nat) (σ : Store) (l : Loc) (f : String) : M (Loc × Store) :=
  match fuel with
  | 0 => throw .outOfFuel
  | _ + 1 => do
    let .obj c fs ← readLoc σ l | throw (.typeError s!"{Loc.toString l} does not hold an object")
    match fs.lookup f with
    | some lf => return (lf, σ)
    | none    => throw (.typeError s!"class {c} has no field {f}")

  /-- ρ, σ ⊢ c ⇒ r, ρ', σ' -/
def cmd (fuel : Nat) (fs : FunEnv) (ρ : Env) (σ : Store) (c : Cmd) : M (Ctrl × Env × Store) :=
  match fuel with
  | 0 => throw .outOfFuel
  | fuel + 1 =>
    match c with
    /-  ρ, σ ⊢ c₁ … cₙ ⇒ r, ρ', σ'
        ──────────────────────────────────────────── (Block)
        ρ, σ ⊢ { c₁ … cₙ } ⇒ r, ρ, σ' ∖ fresh(ρ, ρ')
        the block discards the extension of ρ and removes from σ the locations it
        allocated, fresh(ρ, ρ') the owned bindings of ρ' ∖ ρ, so an alias made by a
        reference declaration never frees the location it names -/
    | .block cs => traced "Block" (confC c ρ σ) showR do
      let (r, ρ', σ') ← cmds fuel fs ρ σ cs
      return (r, ρ, σ'.free (fresh ρ ρ'))
    /-  ρ, σ ⊢ e ⇒ v, σ₁ stands for ρ, σ ⊢ e ⇒ r, σ₁ with rd(σ₁, r) = v

        ρ, σ ⊢ e ⇒ bool true, σ₁    ρ, σ₁ ⊢ {c₁} ⇒ r, ρ, σ₂          ρ, σ ⊢ e ⇒ bool false, σ₁    ρ, σ₁ ⊢ {c₂} ⇒ r, ρ, σ₂
        ────────────────────────────────────────────────── (If-T)     ─────────────────────────────────────────────────── (If-F)
        ρ, σ ⊢ if (e) {c₁} else {c₂} ⇒ r, ρ, σ₂                        ρ, σ ⊢ if (e) {c₁} else {c₂} ⇒ r, ρ, σ₂             -/
    | .ite e t f => tracedCases "If-T, If-F" (confC c ρ σ) showR do
      let (r, σ₁) ← expr fuel fs ρ σ e
      if ← expectBool "condition of if" (← rd σ₁ r) then
        return ("If-T", ← tryCatch (.ok <$> cmd fuel fs ρ σ₁ (.block t)) (pure ∘ .error))
      else return ("If-F", ← tryCatch (.ok <$> cmd fuel fs ρ σ₁ (.block f)) (pure ∘ .error))
    /-  ρ, σ ⊢ e ⇒ bool false, σ₁
        ──────────────────────────────────────── (While-F)
        ρ, σ ⊢ while (e) {c} ⇒ normal, ρ, σ₁

        ρ, σ ⊢ e ⇒ bool true, σ₁    ρ, σ₁ ⊢ {c} ⇒ normal, ρ, σ₂    ρ, σ₂ ⊢ while (e) {c} ⇒ r, ρ, σ₃
        ────────────────────────────────────────────────────────────────────────────────────── (While-T)
        ρ, σ ⊢ while (e) {c} ⇒ r, ρ, σ₃

        ρ, σ ⊢ e ⇒ bool true, σ₁    ρ, σ₁ ⊢ {c} ⇒ ret r, ρ, σ₂
        ────────────────────────────────────────────────────── (While-Ret)   the return interrupts the loop
        ρ, σ ⊢ while (e) {c} ⇒ ret r, ρ, σ₂

        The condition is a value, as in If. The divergence of while (true) {}
        has no derivation, a limitation of inductive big-step semantics.               -/
    | .while e b => tracedCases "While-F, While-T, While-Ret" (confC c ρ σ) showR do
      let (r, σ₁) ← expr fuel fs ρ σ e
      if ← expectBool "condition of while" (← rd σ₁ r) then
        match ← tryCatch (Except.ok <$> cmd fuel fs ρ σ₁ (.block b)) (pure ∘ Except.error) with
        | .error err => return ("While-T, While-Ret", .error err)
        | .ok (.ret r, _, σ₂) => return ("While-Ret", .ok (.ret r, ρ, σ₂))
        | .ok (.normal, _, σ₂) =>
          return ("While-T", ← tryCatch (.ok <$> cmd fuel fs ρ σ₂ (.while e b)) (pure ∘ .error))
      else return ("While-F", .ok (.normal, ρ, σ₁))
    /-  ρ, σ ⊢ c₀ ⇒ normal, ρ₀, σ₀    ρ₀, σ₀ ⊢ while (e) { {c} cₛ } ⇒ r, ρ₀, σ₁
        ────────────────────────────────────────────────────────────────────── (For)
        ρ, σ ⊢ for (c₀; e; cₛ) {c} ⇒ r, ρ, σ₁ ∖ fresh(ρ, ρ₀)
        the variable of c₀ has the loop as its scope, the body is its own block, and
        the step cₛ runs after the body, outside the body's scope                                       -/
    | .for c₀ e cₛ b => traced "For" (confC c ρ σ) showR do
      let (r₀, ρ₀, σ₀) ← cmd fuel fs ρ σ c₀
      match r₀ with
      | .ret _ => throw (.typeError "return in for initialiser")
      | .normal =>
        let (r, _, σ₁) ← cmd fuel fs ρ₀ σ₀ (.while e [.block b, cₛ])
        return (r, ρ, σ₁.free (fresh ρ ρ₀))
    /-  ρ, σ ⊢ e ⇒ r, σ'
        ─────────────────────────────── (Return)         ──────────────────────────────────────── (ReturnVoid)
        ρ, σ ⊢ return e ⇒ ret r, ρ, σ'                   ρ, σ ⊢ return ⇒ ret (val void), ρ, σ

        The result of the operand, unchanged, a location when it is an lvalue.
        The call converts it by the declared return type of the callee.         -/
    | .ret none => traced "ReturnVoid" (confC c ρ σ) showR do return (.ret (.val .void), ρ, σ)
    | .ret (some e) => traced "Return" (confC c ρ σ) showR do
      let (r, σ') ← expr fuel fs ρ σ e
      return (.ret r, ρ, σ')
    /-  ρ, σ ⊢ e ⇒ r, σ'    rd(σ', r) = v    (ℓ, σ'') = alloc(σ', v)
        ───────────────────────────────────────────────────────────── (Decl)
        ρ, σ ⊢ τ x = e ⇒ normal, ρ[x ↦ ℓ], σ''
        the declaration allocates a fresh location and extends ρ for the following commands -/
    | .decl _ x e => traced "Decl" (confC c ρ σ) showR do
      let (r, σ') ← expr fuel fs ρ σ e
      let (l, σ'') := σ'.alloc (← rd σ' r)
      return (.normal, ρ.extend x l, σ'')
    /-  ρ, σ ⊢ e ⇒ lval ℓ, σ'
        ───────────────────────────────────────────── (DeclRef)
        ρ, σ ⊢ τ& x = e ⇒ normal, ρ[x ↦ₐ ℓ], σ'
        a reference binds a second name to an existing location, nothing is
        allocated and the alias binding ρ[x ↦ₐ ℓ] is not owned, so block exit
        leaves ℓ in σ                                                             -/
    | .declRef _ x e => traced "DeclRef" (confC c ρ σ) showR do
      let (r, σ') ← expr fuel fs ρ σ e
      return (.normal, ρ.alias x (← lvalOf r), σ')
    /-  ρ, σ ⊢ e ⇒ r, σ'    rd(σ', r) = v    (ℓ, σ'') = alloc(σ', v)
        ───────────────────────────────────────────────────────────── (Decl)      the rule Decl for auto
        ρ, σ ⊢ auto x = e ⇒ normal, ρ[x ↦ ℓ], σ''                                  -/
    | .declAuto x e => traced "Decl" (confC c ρ σ) showR do
      let (r, σ') ← expr fuel fs ρ σ e
      let (l, σ'') := σ'.alloc (← rd σ' r)
      return (.normal, ρ.extend x l, σ'')
    /-  ρ, σ ⊢ e₂ ⇒ r, σ₁    rd(σ₁, r) = v    ρ, σ₁ ⊢ e₁ ⇒ lval ℓ, σ₂    ℓ ∈ dom σ₂
        ──────────────────────────────────────────────────────────────────────── (Assign)
        ρ, σ ⊢ e₁ = e₂ ⇒ normal, ρ, σ₂[ℓ ↦ v]
        right operand before left, the order C++17 fixes for assignment            -/
    | .assign e₁ e₂ => traced "Assign" (confC c ρ σ) showR do
      let (r₂, σ₁) ← expr fuel fs ρ σ e₂
      let v ← rd σ₁ r₂
      let (r, σ₂) ← expr fuel fs ρ σ₁ e₁
      let l ← lvalOf r
      if (σ₂.read l).isNone then throw (.danglingLocation l)
      return (.normal, ρ, σ₂.write l v)
    /-  ρ, σ ⊢ e ⇒ r, σ'
        ──────────────────────────── (ExprStmt)      the result is discarded, with no
        ρ, σ ⊢ e; ⇒ normal, ρ, σ'                     conversion (N4659 [expr], §8 paragraph 12) -/
    | .exprStmt e => traced "ExprStmt" (confC c ρ σ) showR do
      let (_, σ') ← expr fuel fs ρ σ e
      return (.normal, ρ, σ')
    /-  ρ, σ ⊢ e ⇒ r, σ₀    rd(σ₀, r) = loc ℓ    σ₀(ℓ) = obj T [f₁ ↦ ℓ₁, …, fₙ ↦ ℓₙ]
        S = the static type of e    S = T or the chain of S has a virtual destructor
        the destructors of the chain of T run from T up to the root, each with this ↦ ℓ, giving σ₁
        ───────────────────────────────────────────────────────────────────────────── (Delete)
        ρ, σ ⊢ delete e ⇒ normal, ρ, σ₁ ∖ {ℓ, ℓ₁, …, ℓₙ}

        ρ, σ ⊢ e ⇒ r, σ₀    rd(σ₀, r) = loc ℓ    σ₀(ℓ) = lib L ℓ̄    σ₀ ⊢_L delete(σ₀(ℓ)) ⇒ void, σ₁
        ───────────────────────────────────────────────────────────────────────────── (DeleteLib)
        ρ, σ ⊢ delete e ⇒ normal, ρ, σ₁ ∖ {ℓ}

        ρ, σ ⊢ e ⇒ r, σ₀    rd(σ₀, r) = null
        ──────────────────────────────────────── (DeleteNull)
        ρ, σ ⊢ delete e ⇒ normal, ρ, σ₀

        With ℓ ∉ dom σ₀ the result is error (double delete), and with S ≠ T and no
        virtual destructor in the chain of S it is error, the two cases C++17
        leaves undefined. delete nullptr does nothing, as in C++.                  -/
    | .delete e static => traced "Delete" (confC c ρ σ) showR do
      let (r, σ₀) ← expr fuel fs ρ σ e
      match ← rd σ₀ r with
      | .null => return (.normal, ρ, σ₀)
      | .loc l =>
        match σ₀.read l with
        | none => throw (.doubleDelete l)
        | some w@(.lib n _) =>
          let F ← fnsOf n
          let σ₁ ← libStep ρ σ₀ s!"{n}.delete({w})" (fun σ' => { head := "", store? := some σ'.toString }) (F.delete w σ₀)
          return (.normal, ρ, σ₁.free [l])
        | some (.obj dynType flds) =>
          let s := static.getD dynType
          if s != dynType && !fs.hasVirtualDtor s then throw (.deleteWithoutVirtualDtor s dynType)
          let mut σ := σ₀
          for cd in fs.chain dynType do
            if let some d := cd.dtor then
              let (_, σ') ← runMember fuel fs ρ σ l [] d.body [] .void false s!"destructor of {cd.name}"
              σ := σ'
          return (.normal, ρ, σ.free (l :: flds.map (·.2)))
        | some w => throw (.typeError s!"delete of {w}, not an object")
      | w => throw (.typeError s!"delete of {w}, not a pointer")

  /--Command sequences.

  ```
  ────────────────────────── (Seq-Empty)
  ρ, σ ⊢ ε ⇒ normal, ρ, σ
  ```

  ```
  ρ, σ ⊢ c ⇒ normal, ρ₁, σ₁    ρ₁, σ₁ ⊢ cs ⇒ r, ρ₂, σ₂
  ──────────────────────────────────────────────────── (Seq)
  ρ, σ ⊢ c cs ⇒ r, ρ₂, σ₂
  ```

  The environment ρ₁ carries the binding of c to the rest of the sequence.

  ```
  ρ, σ ⊢ c ⇒ ret r, ρ₁, σ₁
  ───────────────────────────── (Seq-Ret)   the return interrupts the sequence
  ρ, σ ⊢ c cs ⇒ ret r, ρ₁, σ₁
  ```
  -/
def cmds (fuel : Nat) (fs : FunEnv) (ρ : Env) (σ : Store) (cs : List Cmd) : M (Ctrl × Env × Store) :=
  match fuel with
  | 0 => throw .outOfFuel
  | fuel + 1 =>
  match cs with
    | [] => return (.normal, ρ, σ)
    | c :: cs => do
      let (r, ρ₁, σ₁) ← cmd fuel fs ρ σ c
      match r with
      | .normal => cmds fuel fs ρ₁ σ₁ cs
      | .ret _  => return (r, ρ₁, σ₁)

end

end Eval

/-- Why `run` does not evaluate a program. -/
inductive Rejection where
  /-- The type error that `check` reports. -/
  | illTyped (e : TypeError)
  /-- An error of `annotate` on a program that `check` accepts, an error of
  the implementation. -/
  | implementationError (e : TypeError)
  deriving Repr

def Rejection.toString : Rejection → String
  | .illTyped e => s!"type error: {e}"
  | .implementationError e => s!"implementation error, annotate failed on a well typed program: {e}"

instance : ToString Rejection := ⟨Rejection.toString⟩

/-- The program that runs, p type checked and then annotated with the static
classes of method calls and deletes and the chosen overloads. A program that
fails either step does not run. -/
def prepare (p : Program) : Except Rejection Program := do
  (check p).mapError .illTyped
  (Typing.annotate p).mapError .implementationError

/-- The value of the result of a call, `val v`, the only result a call of a
function gives. -/
def Res.callValue : Res × Store → Except Error Val
  | (.val v, _) => .ok v
  | (.lval l, _) => .error (.typeError s!"main() gave the location {Loc.toString l}")

/-- The result of `main()` in p as given, with the trace when `trace` is set. -/
def evalMain (trace : Bool) (p : Program) (fuel : Nat) : Except Error Val × Array TraceEntry :=
  let (r, s) := (Eval.expr fuel p [] {} (.call "main" [] none)).run.run { enabled := trace }
  (r.bind Res.callValue, s.log)

/-- The result of `main()` in p as given, without the trace. -/
def runMain (p : Program) (fuel : Nat) : Except Error Val := (evalMain false p fuel).1

/-- The outcome of a program. -/
inductive Outcome where
  /-- The program does not pass `prepare`. -/
  | rejected (r : Rejection)
  /-- The program runs and `main()` returns the value v. -/
  | value (v : Val)
  /-- The program runs and ends in the runtime error e, `outOfFuel` included. -/
  | error (e : Error)
  deriving Repr

def Outcome.ofResult : Except Error Val → Outcome
  | .ok v => .value v
  | .error e => .error e

@[simp] theorem Outcome.ofResult_eq_value : Outcome.ofResult r = .value v ↔ r = .ok v := by
  cases r <;> simp [Outcome.ofResult]

@[simp] theorem Outcome.ofResult_eq_error : Outcome.ofResult r = .error e ↔ r = .error e := by
  cases r <;> simp [Outcome.ofResult]

/--Program execution. The initial store is empty, because there are no global
variables, and the result is the value returned by `main()`.

```
main ↦ (int main() { c })    [], ∅ ⊢ main() ⇒ v, σ
─────────────────────────────────────────────────── (Program)
p ⇒ v
```

The objects created with new stay in σ until delete or the end of the
program. The locals of main leave σ with the return of the call, so the
final store holds objects only. A program runs only when it type checks and
annotates, `prepare`, and otherwise the outcome is `rejected`. A rejected
program has an empty trace.
-/
def runWith (trace : Bool) (p : Program) (fuel : Nat := 1000000) : Outcome × Array TraceEntry :=
  match prepare p with
  | .error r => (.rejected r, #[])
  | .ok q => let (r, log) := evalMain trace q fuel; (.ofResult r, log)

def run (p : Program) (fuel : Nat := 1000000) : Outcome := (runWith false p fuel).1

/-! ## Rendering the derivation

The trace is laid out as a derivation is written on the board, the premises
above a line of inference, the conclusion below it and the rule name to the
right. Environments and stores are named ρᵢ and σⱼ in a legend, so a judgment
occupies one short line. A subtree wider than `maxWidth` is pulled out as a
named derivation 𝒟ₖ, printed after the one that uses it, exactly as one does
with a derivation that does not fit the page.
-/

namespace Trace

private def subDigits : Array Char := #['₀','₁','₂','₃','₄','₅','₆','₇','₈','₉']

/-- A natural number in subscript digits. -/
private def sub (n : Nat) : String :=
  (toString n).map fun c => subDigits[c.toNat - '0'.toNat]!

private def indexOf (tbl : Array String) (s : String) : Nat :=
  (tbl.findIdx? (· == s)).getD 0

private def insert (tbl : Array String) (s : String) : Array String :=
  if tbl.contains s then tbl else tbl.push s

/-- A subject longer than this is named in the legend instead of being written
in every judgment that mentions it. -/
private def maxSubject : Nat := 40

/-- The distinct environments, stores and long subjects of a trace, in order of
appearance. -/
private def tables (log : Array TraceEntry) :
    Array String × Array String × Array (String × String) :=
  log.foldl (init := (#[], #[], #[])) fun (es, ss, cs) t =>
    let es := insert es t.ante.env
    let es := match t.cons.env? with | some e => insert es e | none => es
    let ss := insert ss t.ante.store
    let ss := match t.cons.store? with | some x => insert ss x | none => ss
    let cs :=
      if t.ante.subject.length ≤ maxSubject then cs
      else if cs.contains (t.ante.kind, t.ante.subject) then cs
      else cs.push (t.ante.kind, t.ante.subject)
    (es, ss, cs)

/-- The derivation, rebuilt from the post-order log. A node's premises are the
entries that directly precede it one level deeper. -/
private structure DTree where
  entry : TraceEntry
  kids  : List DTree

private partial def forest (log : Array TraceEntry) : List DTree :=
  let stack := log.foldl (init := ([] : List (Nat × DTree))) fun st t =>
    let (kids, rest) := st.span (fun p => p.1 == t.depth + 1)
    (t.depth, ⟨t, (kids.map (·.2)).reverse⟩) :: rest
  (stack.map (·.2)).reverse

private abbrev Block := Array String

private def width (b : Block) : Nat := b.foldl (fun w l => max w l.length) 0

private def pad (n : Nat) (s : String) : String := s ++ "".pushn ' ' (n - s.length)

private def centre (n : Nat) (s : String) : String :=
  let left := (n - s.length) / 2
  pad n ("".pushn ' ' left ++ s)

private def hcat2 (gap : Nat) (a b : Block) : Block :=
  (List.range a.size).toArray.map fun i => a[i]! ++ "".pushn ' ' gap ++ b[i]!

/-- Blocks side by side, their conclusions on the same line. -/
private def hcat (gap : Nat) (bs : List Block) : Block :=
  let h := bs.foldl (fun h b => max h b.size) 0
  let padded := bs.map fun b =>
    let w := width b
    Array.replicate (h - b.size) ("".pushn ' ' w) ++ b.map (pad w)
  match padded with
  | []      => #[]
  | b :: bs => bs.foldl (hcat2 gap) b

private structure Ctx where
  envs     : Array String
  stores   : Array String
  subjects : Array (String × String)

/-- A long subject is written as the name the legend gives it. -/
private def subjectOf (ctx : Ctx) (a : TraceAnte) : String :=
  if a.subject.length ≤ maxSubject then a.subject
  else
    let same := ctx.subjects.filter (·.1 == a.kind)
    s!"{a.kind}{sub ((same.findIdx? (·.2 == a.subject)).getD 0)}"

private def conclusion (ctx : Ctx) (t : TraceEntry) : String :=
  let a := t.ante
  let ante :=
    s!"ρ{sub (indexOf ctx.envs a.env)}, σ{sub (indexOf ctx.stores a.store)} ⊢ {subjectOf ctx a}"
  let parts := [some t.cons.head,
                t.cons.env?.map fun e => s!"ρ{sub (indexOf ctx.envs e)}",
                t.cons.store?.map fun x => s!"σ{sub (indexOf ctx.stores x)}"]
  s!"{ante} {a.arrow} {", ".intercalate (parts.filterMap id)}"

private def close (rule : String) (w : Nat) (concl : String) (above : Block) : Block :=
  (above.push ("".pushn '─' w ++ s!" ({rule})")).push concl

/-- Renders one node, collecting the subderivations too wide to stay inline. -/
private partial def node (ctx : Ctx) (maxWidth : Nat) (t : DTree) :
    StateM (Array Block) Block := do
  let concl := conclusion ctx t.entry
  if t.kids.isEmpty then
    return close t.entry.rule concl.length concl #[]
  let blocks ← t.kids.mapM (node ctx maxWidth)
  let joined := hcat 4 blocks
  let w := max (width joined) concl.length
  if w ≤ maxWidth then
    return close t.entry.rule w concl joined
  let stubs ← (t.kids.zip blocks).mapM fun (k, b) => do
    if k.kids.isEmpty then
      return b
    else
      let n := (← get).size + 1
      modify (·.push b)
      let c := conclusion ctx k.entry
      return #[centre c.length s!"𝒟{sub n}", c]
  let joined := hcat 4 stubs
  let w := max (width joined) concl.length
  return close t.entry.rule w concl joined

private def legend (ctx : Ctx) : Block :=
  let col (name : String) (tbl : Array String) : Block :=
    (List.range tbl.size).toArray.map fun i => s!"{name}{sub i} = {tbl[i]!}"
  let l := col "ρ" ctx.envs
  let r := col "σ" ctx.stores
  let h := max l.size r.size
  let grow (b : Block) : Block := b ++ Array.replicate (h - b.size) ""
  let w := width l
  let states := (hcat2 6 ((grow l).map (pad w)) (grow r)).map (·.trimRight)
  let named := ["e", "c"].foldl (init := (#[] : Block)) fun acc k =>
    let same := ctx.subjects.filter (·.1 == k)
    acc ++ (List.range same.size).toArray.map fun i => s!"{k}{sub i} = {same[i]!.2}"
  states ++ named

end Trace

/-- Renders the trace as a derivation, premises over the line of inference,
the conclusion under it and the rule name at the right. A legend names the
environments ρᵢ, the stores σⱼ and the subjects longer than 40 characters, and
a subtree wider than 100 columns is written apart under a name 𝒟ₖ. -/
def renderTrace (log : Array TraceEntry) : String :=
  if log.isEmpty then "" else
  let (envs, stores, subjects) := Trace.tables log
  let ctx : Trace.Ctx := ⟨envs, stores, subjects⟩
  let (main, subs) := ((Trace.forest log).mapM (Trace.node ctx 100)).run #[]
  let named := (List.range subs.size).map fun i =>
    #[s!"𝒟{Trace.sub (i + 1)}"] ++ subs[i]!.map ("  " ++ ·)
  let blocks := main.map (fun b => b.map ("  " ++ ·)) ++ named
  let render (b : Array String) : String :=
    "\n".intercalate (b.toList.map (·.trimRight))
  "\n\n".intercalate (render (Trace.legend ctx) :: blocks.map render)

end CoreCpp
