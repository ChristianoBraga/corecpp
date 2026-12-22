import CoreCpp.Bare.Dynamic
import CoreCpp.Bare.Check
import Std.Data.HashMap

set_option doc.verso true

/-!
# Executable evaluator for Bare Core C++

Fuel-indexed big-step interpreter of the relational dynamic semantics of Bare
Core C++ ({lit}`CoreCpp.Bare.Dynamic`).

## Termination on a triple of fuels {lit}`(fuel, tag, sub)`

Lean requires every function definition to be total, whereas Core C++ supports
arbitrary loops and recursion. Following the functional big-step semantics
approach, the mutually recursive evaluator proves termination by lexicographic
order on a 3-tuple of natural numbers {lit}`(fuel, tag, sub)`:

1. **{lit}`fuel` (dynamic budget):** decremented only at the two places where
   execution can repeat unboundedly — entering a function, method, constructor
   or destructor body in {lit}`invoke`, and taking the back-edge of a loop in
   {lit}`evalWhile`. Returning {lit}`.outOfFuel` when {lit}`fuel = 0` avoids
   divergence without burning budget on individual AST nodes.
2. **{lit}`tag` (phase rank, {lit}`1` vs {lit}`0`):** distinguishes AST-driven
   evaluators ({lit}`evalExpr`, {lit}`evalArgs`, {lit}`evalCmd`, {lit}`evalCmds`,
   {lit}`evalWhile`, all with {lit}`tag = 1`) from lifecycle and call helpers
   ({lit}`runCtors`, {lit}`runDtors`, {lit}`invoke`, all with {lit}`tag = 0`).
   When an expression such as {lit}`new D(ē)` or a command such as
   {lit}`delete e` hands off to {lit}`runCtors`, {lit}`runDtors` or {lit}`invoke`
   at the same {lit}`fuel`, the class chain length {lit}`clsList.length` is
   incomparable to the AST node's {lit}`sizeOf`; dropping {lit}`tag` from
   {lit}`1` to {lit}`0` makes {lit}`(fuel, 0, _) < (fuel, 1, _)` hold
   unconditionally.
3. **{lit}`sub` (structural measure):** tracks structural progress at fixed
   {lit}`fuel` and {lit}`tag` — {lit}`sizeOf` for AST expressions, argument
   lists and commands ({lit}`sizeOf c + sizeOf body` for {lit}`evalWhile`),
   {lit}`clsList.length + 1` for {lit}`runCtors`/{lit}`runDtors`, and {lit}`0` for
   {lit}`invoke`. Structural sub-steps therefore never consume {lit}`fuel`, and
   completeness proofs combine sequential subderivations via {lit}`max`.

Soundness, completeness and type soundness with respect to
{lit}`CoreCpp.Bare.Dynamic` are proved in {lit}`CoreCpp.Bare.EvalSound`,
{lit}`CoreCpp.Bare.EvalComplete` and {lit}`CoreCpp.Bare.TypeSoundness`.
-/

namespace CoreCpp.Bare.Eval

open CoreCpp.Bare
open CoreCpp.Bare.Dynamic

/-! ## Runtime diagnostics with C++17 comparison -/

/-- Human-readable diagnostic for each runtime trap, stating whether
C++17 leaves the behaviour undefined (or throws an exception) and why Core C++
maps it deterministically to {lit}`err` (exit code 134). -/
def ErrKind.describe : ErrKind → String
  | .overflow =>
    "runtime error: signed 32-bit integer overflow (C++17 leaves signed integer overflow undefined [expr] ¶4; Core C++ traps it with err)"
  | .divByZero =>
    "runtime error: integer division or remainder by zero (C++17 leaves division by zero undefined [expr.mul] ¶4; Core C++ traps it with err)"
  | .nullDeref =>
    "runtime error: dereference or subscript of nullptr (C++17 leaves null pointer dereference undefined [expr.unary.op] ¶1; Core C++ traps it with err)"
  | .emptyArrayDeref =>
    "runtime error: dereference of zero-length dynamic array (C++17 leaves dereferencing a zero-length array pointer undefined [expr.new] ¶7; Core C++ traps it with err)"
  | .outOfBounds =>
    "runtime error: array subscript out of bounds (C++17 leaves out-of-bounds pointer arithmetic undefined [expr.add] ¶4; Core C++ traps it with err)"
  | .uninitRead =>
    "runtime error: read of indeterminate value (C++17 leaves lvalue-to-rvalue conversion of an indeterminate value undefined [dcl.init] ¶12; Core C++ traps it with err)"
  | .danglingLoc =>
    "runtime error: access to deallocated location (C++17 leaves accessing an object outside its lifetime undefined [basic.life] ¶6; Core C++ traps it with err)"
  | .danglingRef =>
    "runtime error: binding or returning a reference to a deallocated location (C++17 leaves forming a reference to a dead object undefined [basic.life] ¶7; Core C++ traps it with err)"
  | .notLiveObj =>
    "runtime error: member access, call or delete on a non-live or deallocated object (C++17 leaves this undefined [basic.life] ¶6; Core C++ traps it with err)"
  | .cdtorAccess =>
    "runtime error: access to derived member outside active constructor/destructor subobject (C++17 leaves this undefined [class.cdtor] ¶3, ¶4; Core C++ traps it with err)"
  | .nonVirtualDelete =>
    "runtime error: delete through base pointer without virtual destructor (C++17 leaves this undefined [expr.delete] ¶3; Core C++ traps it with err)"
  | .deleteNonObj =>
    "runtime error: delete applied to non-object allocation (C++17 leaves mismatched delete undefined [expr.delete] ¶2; Core C++ traps it with err)"
  | .deleteArrNonArr =>
    "runtime error: delete[] applied to non-array allocation (C++17 leaves mismatched delete[] undefined [expr.delete] ¶2; Core C++ traps it with err)"
  | .negativeArraySize =>
    "runtime error: negative dynamic array size (C++17 throws std::bad_array_new_length [expr.new] ¶7; Core C++ has no exceptions and traps it with err)"
  | .missingReturn =>
    "runtime error: control reached end of non-void function without return (C++17 leaves flowing off a value-returning function undefined [stmt.return] ¶2; Core C++ traps it with err)"

/-! ## Local {lit}`Hashable` instances and O(1) $`\Delta` cache -/

private def hashQualName (q : QualName) : UInt64 :=
  mixHash (hash q.ns) (hash q.name)

local instance : Hashable QualName := ⟨hashQualName⟩

mutual
private def hashTy : Ty → UInt64
  | .int => 1
  | .bool => 2
  | .void => 3
  | .nullT => 4
  | .tparam s => mixHash 5 (hash s)
  | .ptr t => mixHash 6 (hashTy t)
  | .cls q ts => mixHash 7 (mixHash (hashQualName q) (hashTyList ts))

private def hashTyList : List Ty → UInt64
  | [] => 11
  | t :: ts => mixHash (hashTy t) (hashTyList ts)
end

local instance : Hashable Ty := ⟨hashTy⟩

private def hashClassKey (c : ClassKey) : UInt64 :=
  mixHash (hashQualName c.qn) (hashTyList c.targs)

local instance : Hashable ClassKey := ⟨hashClassKey⟩

private def hashParamTy (p : ParamTy) : UInt64 :=
  mixHash (hashTy p.ty) (hash p.byRef)

local instance : Hashable ParamTy := ⟨hashParamTy⟩

private def hashBinOp : BinOp → UInt64
  | .add => 1 | .sub => 2 | .mul => 3 | .div => 4 | .mod => 5
  | .eq => 6 | .ne => 7 | .lt => 8 | .le => 9 | .gt => 10 | .ge => 11

local instance : Hashable BinOp := ⟨hashBinOp⟩

private def hashMethodName : MethodName → UInt64
  | .ident s => mixHash 1 (hash s)
  | .op o => mixHash 2 (hashBinOp o)
  | .index => 3

local instance : Hashable MethodName := ⟨hashMethodName⟩

private def hashSig : Sig → UInt64
  | .fn n ps => mixHash 1 (mixHash (hash n) (hash ps))
  | .method c m ps => mixHash 2 (mixHash (hashClassKey c) (mixHash (hashMethodName m) (hash ps)))
  | .ctor c ps => mixHash 3 (mixHash (hashClassKey c) (hash ps))
  | .dtor c => mixHash 4 (hashClassKey c)

local instance : Hashable Sig := ⟨hashSig⟩

local instance : LawfulHashable Sig where
  hash_eq a b h := by
    have heq : a = b := eq_of_beq h
    rw [heq]

local instance : LawfulHashable (Sig × Label) where
  hash_eq a b h := by
    have heq : a = b := eq_of_beq h
    rw [heq]

/-- Pre-populate a {lit}`Std.HashMap` caching every {lit}`(F, ι)` label in {lean}`φ`
for O(1) lookup during evaluation. -/
def buildDeltaMap (φ : FunTable) (Δ : Delta) : Std.HashMap (Sig × Label) Res :=
  (labelsOf φ).foldl (fun hm k =>
    match Δ k with
    | some r => hm.insert k r
    | none => hm) {}

/-- O(1) cached version of {lean}`Δ`, falling back to {lean}`Δ` on cache miss. -/
def fastDelta (φ : FunTable) (Δ : Delta) : Delta :=
  let hm := buildDeltaMap φ Δ
  fun k =>
    match hm[k]? with
    | some r => some r
    | none => Δ k

private theorem buildDeltaMap_foldl_inv (Δ : Delta) :
    ∀ (ks : List (Sig × Label)) (hm : Std.HashMap (Sig × Label) Res),
      (∀ k r, hm[k]? = some r → Δ k = some r) →
      ∀ k r,
        (ks.foldl (fun m k' => match Δ k' with | some r' => m.insert k' r' | none => m) hm)[k]? = some r →
        Δ k = some r
  | [], hm, hinv, k, r, hget => hinv k r hget
  | k₀ :: ks, hm, hinv, k, r, hget => by
    simp only [List.foldl_cons] at hget
    cases hΔ : Δ k₀ with
    | none =>
      simp only [hΔ] at hget
      exact buildDeltaMap_foldl_inv Δ ks hm hinv k r hget
    | some r₀ =>
      simp only [hΔ] at hget
      apply buildDeltaMap_foldl_inv Δ ks (hm.insert k₀ r₀) _ k r hget
      intro k' r' hget'
      rw [Std.HashMap.getElem?_insert] at hget'
      by_cases hbeq : (k₀ == k') = true
      · simp only [hbeq, ↓reduceIte, Option.some.injEq] at hget'
        have heq : k₀ = k' := eq_of_beq hbeq
        subst heq; subst hget'; exact hΔ
      · simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hget'
        exact hinv k' r' hget'

/--
Pointwise extensionality of {name}`fastDelta`.

$$`\dfrac{}{\forall k,\ \mathrm{fastDelta}(\Phi, \Delta)(k) = \Delta(k)}\;\textsf{(FastDelta-Eq)}`

Proof. Every insertion into {name}`buildDeltaMap` preserves the invariant
$`m[k]? = \mathsf{some}\,r \to \Delta(k) = \mathsf{some}\,r`. On a map hit
{name}`fastDelta` returns that $`r`; on a miss it falls back to $`\Delta(k)`.
-/
theorem fastDelta_eq (φ : FunTable) (Δ : Delta) (k : Sig × Label) :
    fastDelta φ Δ k = Δ k := by
  unfold fastDelta
  cases h : (buildDeltaMap φ Δ)[k]? with
  | none => rfl
  | some r =>
    have hinv := buildDeltaMap_foldl_inv Δ (labelsOf φ) {} (fun _ _ h0 => by simp at h0) k r h
    exact hinv.symm

/-! ## Evaluator result types -/

/-- Result of an internal evaluator step: normal completion ({lit}`done`),
budget exhaustion ({lit}`outOfFuel`), or an ill-typed configuration
({lit}`stuck`, proved unreachable for well-typed programs in
{lit}`CoreCpp.Bare.TypeSoundness`). -/
inductive EvalRes (α : Type) where
  | done (a : α)
  | outOfFuel
  | stuck (msg : String)
  deriving Repr, BEq, DecidableEq

/-- Whole-program result of {lit}`evalProgram`. -/
inductive ProgEvalRes where
  | ok (o : Outcome)
  | staticError (msg : String)
  | outOfFuel
  | stuck (msg : String)
  deriving Repr, BEq, DecidableEq

/-! ## Mutually recursive fuel-indexed evaluator -/

/-- Boolean decision procedure for {name}`CoreCpp.Bare.Dynamic.hasObj`. -/
def hasObjBool (σ : Store) (ℓ : Loc) : Bool :=
  match Store.lookup σ ℓ with
  | some (.obj ..) => true
  | _ => false

theorem hasObjBool_eq_true_iff (σ : Store) (ℓ : Loc) :
    hasObjBool σ ℓ = true ↔ hasObj σ ℓ := by
  unfold hasObjBool hasObj
  cases h : Store.lookup σ ℓ with
  | none => simp
  | some sv =>
    cases sv <;> simp

/-- Default CLI execution budget (10,000,000 loop iterations / call frames). -/
def defaultFuel : Nat := 10000000

theorem sizeOf_list_pos {α : Type} [SizeOf α] (xs : List α) : 0 < sizeOf xs := by
  cases xs <;> simp <;> omega

theorem sizeOf_expr_pos (e : Expr) : 0 < sizeOf e := by
  cases e <;> simp <;> omega

mutual

/-- Evaluate expression {lit}`e` under {lit}`(fuel, 1, sizeOf e)`.

Termination uses the lexicographic 3-tuple {lit}`(fuel, tag, sub)` where
{lit}`fuel` bounds calls and loop back-edges, {lit}`tag = 1` sits strictly
above {lit}`runCtors`, {lit}`runDtors` and {lit}`invoke` ({lit}`tag = 0`), and
{lit}`sub = sizeOf e` decreases on every sub-expression. -/
def evalExpr (fuel : Nat) (ct : ClassTable) (φ : FunTable) (Δ : Delta)
    (entry : FunEntry) (ρ : Env) (σ : Store) (e : Expr) :
    EvalRes (Outcome × Store) :=
  match e with
  | .intLit z => .done (.res (.val (.int (Int.ofNat z))), σ)
  | .boolLit b => .done (.res (.val (.bool b)), σ)
  | .nullptr => .done (.res (.val .null), σ)
  | .var x =>
    match ρ.lookup x with
    | some ℓ => .done (.res (.lval ℓ), σ)
    | none => .stuck s!"unbound variable '{x}'"
  | .this =>
    match ρ.thisLoc with
    | none => .stuck "'this' unbound"
    | some ℓ =>
      match rd σ (.lval ℓ) with
      | .ok v => .done (.res (.val v), σ)
      | .err ε => .done (.err ε, σ)
      | .stuck => .stuck "'this' cell does not hold a value"
  | .unop op e₁ =>
    match evalExpr fuel ct φ Δ entry ρ σ e₁ with
    | .outOfFuel => .outOfFuel
    | .stuck m => .stuck m
    | .done (.err ε, σ₁) => .done (.err ε, σ₁)
    | .done (.res r, σ₁) =>
      match rd σ₁ r with
      | .err ε => .done (.err ε, σ₁)
      | .stuck => .stuck "rd failed on unary operand"
      | .ok v =>
        match evalUnOp op v with
        | .ok v' => .done (.res (.val v'), σ₁)
        | .err ε => .done (.err ε, σ₁)
        | .stuck => .stuck "type mismatch in unary operator"
  | .binop _ e₁ e₂ ι =>
    match Δ (entry.sig, ι) with
    | some (.builtinOp op') =>
      match evalExpr fuel ct φ Δ entry ρ σ e₁ with
      | .outOfFuel => .outOfFuel
      | .stuck m => .stuck m
      | .done (.err ε, σ₁) => .done (.err ε, σ₁)
      | .done (.res r₁, σ₁) =>
        match rd σ₁ r₁ with
        | .err ε => .done (.err ε, σ₁)
        | .stuck => .stuck "rd failed on left operand of binary operator"
        | .ok v₁ =>
          match evalExpr fuel ct φ Δ entry ρ σ₁ e₂ with
          | .outOfFuel => .outOfFuel
          | .stuck m => .stuck m
          | .done (.err ε, σ₂) => .done (.err ε, σ₂)
          | .done (.res r₂, σ₂) =>
            match rd σ₂ r₂ with
            | .err ε => .done (.err ε, σ₂)
            | .stuck => .stuck "rd failed on right operand of binary operator"
            | .ok v₂ =>
              match evalBinOp op' v₁ v₂ with
              | .ok v => .done (.res (.val v), σ₂)
              | .err ε => .done (.err ε, σ₂)
              | .stuck => .stuck "type mismatch in binary operator"
    | some (.opMember (.method S (.op op') ps)) =>
      match φ.lookup (.method S (.op op') ps) with
      | some fe =>
        match fe.params with
        | [p] =>
          match evalExpr fuel ct φ Δ entry ρ σ e₁ with
          | .outOfFuel => .outOfFuel
          | .stuck m => .stuck m
          | .done (.err ε, σ₀) => .done (.err ε, σ₀)
          | .done (.res (.val _), _) => .stuck "operator member receiver is not an lvalue"
          | .done (.res (.lval ℓ), σ₀) =>
            match evalExpr fuel ct φ Δ entry ρ σ₀ e₂ with
            | .outOfFuel => .outOfFuel
            | .stuck m => .stuck m
            | .done (.err ε, σ₁) => .done (.err ε, σ₁)
            | .done (.res r₂, σ₁) =>
              match adaptArg σ₁ p.pty.byRef r₂ with
              | .err ε => .done (.err ε, σ₁)
              | .stuck => .stuck "argument adaptation failed on operator member"
              | .ok a =>
                match Store.lookup σ₁ ℓ with
                | some (.obj _ D _ _) =>
                  if S ∈ ct.chain D then
                    invoke fuel ct φ Δ (.method S (.op op') ps) (some ℓ) [a] σ₁
                  else
                    .done (.err .cdtorAccess, σ₁)
                | _ => .done (.err .notLiveObj, σ₁)
        | _ => .stuck "operator member does not have exactly one parameter"
      | none => .stuck "operator member signature missing from Φ"
    | _ => .stuck "missing or invalid Δ entry for binary operator"
  | .and e₁ e₂ =>
    match evalExpr fuel ct φ Δ entry ρ σ e₁ with
    | .outOfFuel => .outOfFuel
    | .stuck m => .stuck m
    | .done (.err ε, σ₁) => .done (.err ε, σ₁)
    | .done (.res r₁, σ₁) =>
      match rd σ₁ r₁ with
      | .err ε => .done (.err ε, σ₁)
      | .ok (.bool false) => .done (.res (.val (.bool false)), σ₁)
      | .ok (.bool true) =>
        match evalExpr fuel ct φ Δ entry ρ σ₁ e₂ with
        | .outOfFuel => .outOfFuel
        | .stuck m => .stuck m
        | .done (.err ε, σ₂) => .done (.err ε, σ₂)
        | .done (.res r₂, σ₂) =>
          match rd σ₂ r₂ with
          | .err ε => .done (.err ε, σ₂)
          | .ok (.bool b) => .done (.res (.val (.bool b)), σ₂)
          | _ => .stuck "non-bool right operand in &&"
      | _ => .stuck "non-bool left operand in &&"
  | .or e₁ e₂ =>
    match evalExpr fuel ct φ Δ entry ρ σ e₁ with
    | .outOfFuel => .outOfFuel
    | .stuck m => .stuck m
    | .done (.err ε, σ₁) => .done (.err ε, σ₁)
    | .done (.res r₁, σ₁) =>
      match rd σ₁ r₁ with
      | .err ε => .done (.err ε, σ₁)
      | .ok (.bool true) => .done (.res (.val (.bool true)), σ₁)
      | .ok (.bool false) =>
        match evalExpr fuel ct φ Δ entry ρ σ₁ e₂ with
        | .outOfFuel => .outOfFuel
        | .stuck m => .stuck m
        | .done (.err ε, σ₂) => .done (.err ε, σ₂)
        | .done (.res r₂, σ₂) =>
          match rd σ₂ r₂ with
          | .err ε => .done (.err ε, σ₂)
          | .ok (.bool b) => .done (.res (.val (.bool b)), σ₂)
          | _ => .stuck "non-bool right operand in ||"
      | _ => .stuck "non-bool left operand in ||"
  | .cond c t eBranch ι =>
    match evalExpr fuel ct φ Δ entry ρ σ c with
    | .outOfFuel => .outOfFuel
    | .stuck m => .stuck m
    | .done (.err ε, σ₁) => .done (.err ε, σ₁)
    | .done (.res rc, σ₁) =>
      match rd σ₁ rc with
      | .err ε => .done (.err ε, σ₁)
      | .ok (.bool b) =>
        let brRes := if b then evalExpr fuel ct φ Δ entry ρ σ₁ t
                     else evalExpr fuel ct φ Δ entry ρ σ₁ eBranch
        match brRes with
        | .outOfFuel => .outOfFuel
        | .stuck m => .stuck m
        | .done (.err ε, σ₂) => .done (.err ε, σ₂)
        | .done (.res r, σ₂) =>
          match Δ (entry.sig, ι) with
          | some (.condCat .lv) => .done (.res r, σ₂)
          | some (.condCat .pr) =>
            match rd σ₂ r with
            | .ok v => .done (.res (.val v), σ₂)
            | .err ε => .done (.err ε, σ₂)
            | .stuck => .stuck "rd failed on conditional prvalue branch"
          | _ => .stuck "missing or invalid Δ entry for conditional"
      | _ => .stuck "non-bool condition in conditional"
  | .call _ es ι =>
    match Δ (entry.sig, ι) with
    | some (.fnCall sig) =>
      match φ.lookup sig with
      | none => .stuck "function signature missing from Φ"
      | some fe =>
        match evalArgs fuel ct φ Δ entry ρ σ es fe.params with
        | .outOfFuel => .outOfFuel
        | .stuck m => .stuck m
        | .done (.err ε, σ₁) => .done (.err ε, σ₁)
        | .done (.ok args, σ₁) => invoke fuel ct φ Δ sig none args σ₁
    | _ => .stuck "missing or invalid Δ entry for function call"
  | .methodCall recv _ es ι =>
    match Δ (entry.sig, ι) with
    | some res =>
      match decodeMethodRes res with
      | some (sig, S, mn, ps, isV) =>
        match φ.lookup sig with
        | none => .stuck "method signature missing from Φ"
        | some fe =>
          match evalExpr fuel ct φ Δ entry ρ σ recv with
          | .outOfFuel => .outOfFuel
          | .stuck m => .stuck m
          | .done (.err ε, σ₀) => .done (.err ε, σ₀)
          | .done (.res (.val _), _) => .stuck "method call receiver is not an lvalue"
          | .done (.res (.lval ℓ), σ₀) =>
            match evalArgs fuel ct φ Δ entry ρ σ₀ es fe.params with
            | .outOfFuel => .outOfFuel
            | .stuck m => .stuck m
            | .done (.err ε, σ₁) => .done (.err ε, σ₁)
            | .done (.ok args, σ₁) =>
              match Store.lookup σ₁ ℓ with
              | some (.obj _ D _ _) =>
                if S ∈ ct.chain D then
                  if isV then
                    match ct.finalOverrider D mn ps with
                    | some targetSig => invoke fuel ct φ Δ targetSig (some ℓ) args σ₁
                    | none => .stuck "virtual method final overrider missing"
                  else
                    invoke fuel ct φ Δ sig (some ℓ) args σ₁
                else
                  .done (.err .cdtorAccess, σ₁)
              | _ => .done (.err .notLiveObj, σ₁)
      | none => .stuck "invalid Δ entry for method call"
    | none => .stuck "missing Δ entry for method call"
  | .field e₁ g =>
    match evalExpr fuel ct φ Δ entry ρ σ e₁ with
    | .outOfFuel => .outOfFuel
    | .stuck m => .stuck m
    | .done (.err ε, σ₁) => .done (.err ε, σ₁)
    | .done (.res (.val _), _) => .stuck "field access receiver is not an lvalue"
    | .done (.res (.lval ℓ), σ₁) =>
      match Store.lookup σ₁ ℓ with
      | some (.obj _ D _ fs) =>
        if g ∈ (ct.fields D).map (·.1.name) then
          match fieldLookup fs g with
          | some ℓ_g => .done (.res (.lval ℓ_g), σ₁)
          | none => .stuck s!"field '{g}' missing from object field map"
        else
          .done (.err .cdtorAccess, σ₁)
      | _ => .done (.err .notLiveObj, σ₁)
  | .deref e₁ =>
    match evalExpr fuel ct φ Δ entry ρ σ e₁ with
    | .outOfFuel => .outOfFuel
    | .stuck m => .stuck m
    | .done (.err ε, σ₁) => .done (.err ε, σ₁)
    | .done (.res r, σ₁) =>
      match rd σ₁ r with
      | .err ε => .done (.err ε, σ₁)
      | .ok .null => .done (.err .nullDeref, σ₁)
      | .ok (.ptr ℓ) =>
        match Store.lookup σ₁ ℓ with
        | none => .done (.err .danglingLoc, σ₁)
        | some (.obj ..) => .done (.res (.lval ℓ), σ₁)
        | some (.arr elems) =>
          match elems[0]? with
          | some ℓ₀ => .done (.res (.lval ℓ₀), σ₁)
          | none => .done (.err .emptyArrayDeref, σ₁)
        | some (.val _) | some .uninit => .stuck "dereferenced pointer does not point to object or array"
      | _ => .stuck "dereference of non-pointer value"
  | .index e₁ e₂ ι =>
    match Δ (entry.sig, ι) with
    | some .builtinSub =>
      match evalExpr fuel ct φ Δ entry ρ σ e₁ with
      | .outOfFuel => .outOfFuel
      | .stuck m => .stuck m
      | .done (.err ε, σ₁) => .done (.err ε, σ₁)
      | .done (.res r₁, σ₁) =>
        match rd σ₁ r₁ with
        | .err ε => .done (.err ε, σ₁)
        | .stuck => .stuck "rd failed on subscript base"
        | .ok v₁ =>
          match evalExpr fuel ct φ Δ entry ρ σ₁ e₂ with
          | .outOfFuel => .outOfFuel
          | .stuck m => .stuck m
          | .done (.err ε, σ₂) => .done (.err ε, σ₂)
          | .done (.res r₂, σ₂) =>
            match rd σ₂ r₂ with
            | .err ε => .done (.err ε, σ₂)
            | .ok (.int i) =>
              match v₁ with
              | .null => .done (.err .nullDeref, σ₂)
              | .ptr ℓ =>
                match Store.lookup σ₂ ℓ with
                | none => .done (.err .danglingLoc, σ₂)
                | some (.arr elems) =>
                  if h : 0 ≤ i ∧ i.toNat < elems.size then
                    have hhi : i.toNat < elems.size := h.2
                    .done (.res (.lval elems[i.toNat]), σ₂)
                  else
                    .done (.err .outOfBounds, σ₂)
                | some _ => .stuck "built-in subscript on non-array pointer"
              | _ => .stuck "built-in subscript on non-pointer value"
            | _ => .stuck "non-int index in built-in subscript"
    | some (.subMember (.method S .index ps)) =>
      match φ.lookup (.method S .index ps) with
      | some fe =>
        match fe.params with
        | [p] =>
          match evalExpr fuel ct φ Δ entry ρ σ e₁ with
          | .outOfFuel => .outOfFuel
          | .stuck m => .stuck m
          | .done (.err ε, σ₀) => .done (.err ε, σ₀)
          | .done (.res (.val _), _) => .stuck "operator[] receiver is not an lvalue"
          | .done (.res (.lval ℓ), σ₀) =>
            match evalExpr fuel ct φ Δ entry ρ σ₀ e₂ with
            | .outOfFuel => .outOfFuel
            | .stuck m => .stuck m
            | .done (.err ε, σ₁) => .done (.err ε, σ₁)
            | .done (.res r₂, σ₁) =>
              match adaptArg σ₁ p.pty.byRef r₂ with
              | .err ε => .done (.err ε, σ₁)
              | .stuck => .stuck "argument adaptation failed on operator[]"
              | .ok a =>
                match Store.lookup σ₁ ℓ with
                | some (.obj _ D _ _) =>
                  if S ∈ ct.chain D then
                    invoke fuel ct φ Δ (.method S .index ps) (some ℓ) [a] σ₁
                  else
                    .done (.err .cdtorAccess, σ₁)
                | _ => .done (.err .notLiveObj, σ₁)
        | _ => .stuck "operator[] does not have exactly one parameter"
      | none => .stuck "operator[] signature missing from Φ"
    | _ => .stuck "missing or invalid Δ entry for subscript"
  | .newObj _ es ι =>
    match Δ (entry.sig, ι) with
    | some (.newObj D) =>
      match ct.effectiveCtor D with
      | none => .stuck "effective constructor missing from 𝒞"
      | some ctor =>
        match evalArgs fuel ct φ Δ entry ρ σ es ctor.params with
        | .outOfFuel => .outOfFuel
        | .stuck m => .stuck m
        | .done (.err ε, σ₁) => .done (.err ε, σ₁)
        | .done (.ok args, σ₁) =>
          match (ct.chain D).reverse with
          | [] => .stuck "empty inheritance chain for class in new"
          | C₁ :: rest =>
            let (fs, σ₂) := allocFields σ₁ (ct.init D)
            let (ℓ, σ₃) := Store.alloc σ₂ (.obj D C₁ .constructing fs)
            match runCtors fuel ct φ Δ (C₁ :: rest) ctor.paramTys ℓ args σ₃ with
            | .outOfFuel => .outOfFuel
            | .stuck m => .stuck m
            | .done (.err ε, σ₄) => .done (.err ε, σ₄)
            | .done (.res _, σ₄) =>
              .done (.res (.val (.ptr ℓ)), Store.update σ₄ ℓ (.obj D D .live fs))
    | _ => .stuck "missing or invalid Δ entry for new object"
  | .newArr _ size ι =>
    match Δ (entry.sig, ι) with
    | some (.newArr iv) =>
      match evalExpr fuel ct φ Δ entry ρ σ size with
      | .outOfFuel => .outOfFuel
      | .stuck m => .stuck m
      | .done (.err ε, σ₁) => .done (.err ε, σ₁)
      | .done (.res r, σ₁) =>
        match rd σ₁ r with
        | .err ε => .done (.err ε, σ₁)
        | .ok (.int z) =>
          if z < 0 then
            .done (.err .negativeArraySize, σ₁)
          else
            let (elems, σ₂) := allocArrayElems σ₁ iv z.toNat
            let (ℓ, σ₃) := Store.alloc σ₂ (.arr elems)
            .done (.res (.val (.ptr ℓ)), σ₃)
        | _ => .stuck "non-int size in new array"
    | _ => .stuck "missing or invalid Δ entry for new array"
termination_by (fuel, 1, sizeOf e)

/-- Evaluate argument list {lean}`es` left to right against parameter list
{lean}`ps` under {lit}`(fuel, 1, sizeOf es)`. -/
def evalArgs (fuel : Nat) (ct : ClassTable) (φ : FunTable) (Δ : Delta)
    (entry : FunEntry) (ρ : Env) (σ : Store) (es : List Expr) (ps : List Param) :
    EvalRes (ArgsOutcome × Store) :=
  match es, ps with
  | [], [] => .done (.ok [], σ)
  | e :: es', p :: ps' =>
    match evalExpr fuel ct φ Δ entry ρ σ e with
    | .outOfFuel => .outOfFuel
    | .stuck m => .stuck m
    | .done (.err ε, σ₁) => .done (.err ε, σ₁)
    | .done (.res r, σ₁) =>
      match adaptArg σ₁ p.pty.byRef r with
      | .err ε => .done (.err ε, σ₁)
      | .stuck => .stuck "argument adaptation failed"
      | .ok a =>
        match evalArgs fuel ct φ Δ entry ρ σ₁ es' ps' with
        | .outOfFuel => .outOfFuel
        | .stuck m => .stuck m
        | .done (.err ε, σ₂) => .done (.err ε, σ₂)
        | .done (.ok rest, σ₂) => .done (.ok (a :: rest), σ₂)
  | _, _ => .stuck "argument list length mismatch"
termination_by (fuel, 1, sizeOf es)

/-- Evaluate command {lean}`c` under {lit}`(fuel, 1, sizeOf c)`. -/
def evalCmd (fuel : Nat) (ct : ClassTable) (φ : FunTable) (Δ : Delta)
    (entry : FunEntry) (ρ : Env) (σ : Store) (c : Cmd) :
    EvalRes (Ctrl × Env × Store × List Loc) :=
  match c with
  | .block cs =>
    match evalCmds fuel ct φ Δ entry ρ σ cs with
    | .outOfFuel => .outOfFuel
    | .stuck m => .stuck m
    | .done (.normal, _, σ₁, L) => .done (.normal, ρ, Store.free σ₁ L, [])
    | .done (.ret r, _, σ₁, L) => .done (.ret r, ρ, Store.free σ₁ L, [])
    | .done (.err ε, _, σ₁, _) => .done (.err ε, ρ, σ₁, [])
  | .ite condExpr t eBranch =>
    match evalExpr fuel ct φ Δ entry ρ σ condExpr with
    | .outOfFuel => .outOfFuel
    | .stuck m => .stuck m
    | .done (.err ε, σ₁) => .done (.err ε, ρ, σ₁, [])
    | .done (.res rc, σ₁) =>
      match rd σ₁ rc with
      | .err ε => .done (.err ε, ρ, σ₁, [])
      | .ok (.bool b) =>
        let brRes := if b then evalCmds fuel ct φ Δ entry ρ σ₁ t
                     else evalCmds fuel ct φ Δ entry ρ σ₁ eBranch
        match brRes with
        | .outOfFuel => .outOfFuel
        | .stuck m => .stuck m
        | .done (.normal, _, σ₂, L) => .done (.normal, ρ, Store.free σ₂ L, [])
        | .done (.ret r, _, σ₂, L) => .done (.ret r, ρ, Store.free σ₂ L, [])
        | .done (.err ε, _, σ₂, _) => .done (.err ε, ρ, σ₂, [])
      | _ => .stuck "non-bool condition in if"
  | .while condExpr body =>
    evalWhile fuel ct φ Δ entry ρ σ condExpr body
  | .retVoid =>
    if entry.ret == ⟨.void, false⟩ then
      .done (.ret (.val .unit), ρ, σ, [])
    else
      .stuck "bare return in non-void function"
  | .ret e =>
    if entry.ret.byRef then
      match evalExpr fuel ct φ Δ entry ρ σ e with
      | .outOfFuel => .outOfFuel
      | .stuck m => .stuck m
      | .done (.err ε, σ₁) => .done (.err ε, ρ, σ₁, [])
      | .done (.res (.val _), _) => .stuck "reference return expression is not an lvalue"
      | .done (.res (.lval ℓ), σ₁) =>
        if (Store.lookup σ₁ ℓ).isSome then
          .done (.ret (.lval ℓ), ρ, σ₁, [])
        else
          .done (.err .danglingRef, ρ, σ₁, [])
    else
      match evalExpr fuel ct φ Δ entry ρ σ e with
      | .outOfFuel => .outOfFuel
      | .stuck m => .stuck m
      | .done (.err ε, σ₁) => .done (.err ε, ρ, σ₁, [])
      | .done (.res r, σ₁) =>
        match rd σ₁ r with
        | .ok v => .done (.ret (.val v), ρ, σ₁, [])
        | .err ε => .done (.err ε, ρ, σ₁, [])
        | .stuck => .stuck "rd failed on return expression"
  | .decl _ x e =>
    match evalExpr fuel ct φ Δ entry ρ σ e with
    | .outOfFuel => .outOfFuel
    | .stuck m => .stuck m
    | .done (.err ε, σ₁) => .done (.err ε, ρ, σ₁, [])
    | .done (.res r, σ₁) =>
      match rd σ₁ r with
      | .err ε => .done (.err ε, ρ, σ₁, [])
      | .stuck => .stuck "rd failed on declaration initializer"
      | .ok v =>
        let (ℓ, σ₂) := Store.alloc σ₁ (.val v)
        .done (.normal, ρ.extend x ℓ, σ₂, [ℓ])
  | .declAuto x e =>
    match evalExpr fuel ct φ Δ entry ρ σ e with
    | .outOfFuel => .outOfFuel
    | .stuck m => .stuck m
    | .done (.err ε, σ₁) => .done (.err ε, ρ, σ₁, [])
    | .done (.res r, σ₁) =>
      match rd σ₁ r with
      | .err ε => .done (.err ε, ρ, σ₁, [])
      | .stuck => .stuck "rd failed on auto declaration initializer"
      | .ok v =>
        let (ℓ, σ₂) := Store.alloc σ₁ (.val v)
        .done (.normal, ρ.extend x ℓ, σ₂, [ℓ])
  | .declRef _ x e =>
    match evalExpr fuel ct φ Δ entry ρ σ e with
    | .outOfFuel => .outOfFuel
    | .stuck m => .stuck m
    | .done (.err ε, σ₁) => .done (.err ε, ρ, σ₁, [])
    | .done (.res (.val _), _) => .stuck "reference declaration initializer is not an lvalue"
    | .done (.res (.lval ℓ), σ₁) =>
      if (Store.lookup σ₁ ℓ).isSome then
        .done (.normal, ρ.extend x ℓ, σ₁, [])
      else
        .done (.err .danglingRef, ρ, σ₁, [])
  | .assign lhs rhs =>
    match evalExpr fuel ct φ Δ entry ρ σ rhs with
    | .outOfFuel => .outOfFuel
    | .stuck m => .stuck m
    | .done (.err ε, σ₁) => .done (.err ε, ρ, σ₁, [])
    | .done (.res r₂, σ₁) =>
      match rd σ₁ r₂ with
      | .err ε => .done (.err ε, ρ, σ₁, [])
      | .stuck => .stuck "rd failed on assignment rhs"
      | .ok v =>
        match evalExpr fuel ct φ Δ entry ρ σ₁ lhs with
        | .outOfFuel => .outOfFuel
        | .stuck m => .stuck m
        | .done (.err ε, σ₂) => .done (.err ε, ρ, σ₂, [])
        | .done (.res (.val _), _) => .stuck "assignment lhs is not an lvalue"
        | .done (.res (.lval ℓ), σ₂) =>
          match Store.lookup σ₂ ℓ with
          | none => .done (.err .danglingLoc, ρ, σ₂, [])
          | some sv =>
            if sv.isValOrUninit then
              .done (.normal, ρ, Store.update σ₂ ℓ (.val v), [])
            else
              .stuck "assignment target is not a value cell"
  | .exprStmt e =>
    match evalExpr fuel ct φ Δ entry ρ σ e with
    | .outOfFuel => .outOfFuel
    | .stuck m => .stuck m
    | .done (.err ε, σ₁) => .done (.err ε, ρ, σ₁, [])
    | .done (.res _, σ₁) => .done (.normal, ρ, σ₁, [])
  | .delete e ι =>
    match evalExpr fuel ct φ Δ entry ρ σ e with
    | .outOfFuel => .outOfFuel
    | .stuck m => .stuck m
    | .done (.err ε, σ₁) => .done (.err ε, ρ, σ₁, [])
    | .done (.res r, σ₁) =>
      match rd σ₁ r with
      | .err ε => .done (.err ε, ρ, σ₁, [])
      | .ok .null => .done (.normal, ρ, σ₁, [])
      | .ok (.ptr ℓ) =>
        match Store.lookup σ₁ ℓ with
        | none => .done (.err .danglingLoc, ρ, σ₁, [])
        | some (.obj D₀ _ .live fs) =>
          match Δ (entry.sig, ι) with
          | some (.deleteCls S) =>
            if ct.vdtor S || D₀ == S then
              match runDtors fuel ct φ Δ (ct.chain D₀) ℓ
                (Store.update σ₁ ℓ (.obj D₀ D₀ .destroying fs)) with
              | .outOfFuel => .outOfFuel
              | .stuck m => .stuck m
              | .done (.err ε, σ₃) => .done (.err ε, ρ, σ₃, [])
              | .done (.res _, σ₃) =>
                .done (.normal, ρ, Store.free σ₃ (ℓ :: fs.map Prod.snd), [])
            else
              .done (.err .nonVirtualDelete, ρ, σ₁, [])
          | _ => .stuck "missing or invalid Δ entry for delete"
        | some (.obj _ _ _ _) => .done (.err .notLiveObj, ρ, σ₁, [])
        | some _ => .done (.err .deleteNonObj, ρ, σ₁, [])
      | _ => .stuck "delete of non-pointer value"
  | .deleteArr e =>
    match evalExpr fuel ct φ Δ entry ρ σ e with
    | .outOfFuel => .outOfFuel
    | .stuck m => .stuck m
    | .done (.err ε, σ₁) => .done (.err ε, ρ, σ₁, [])
    | .done (.res r, σ₁) =>
      match rd σ₁ r with
      | .err ε => .done (.err ε, ρ, σ₁, [])
      | .ok .null => .done (.normal, ρ, σ₁, [])
      | .ok (.ptr ℓ) =>
        match Store.lookup σ₁ ℓ with
        | none => .done (.err .danglingLoc, ρ, σ₁, [])
        | some (.arr elems) =>
          .done (.normal, ρ, Store.free σ₁ (ℓ :: elems.toList), [])
        | some _ => .done (.err .deleteArrNonArr, ρ, σ₁, [])
      | _ => .stuck "delete[] of non-pointer value"
termination_by (fuel, 1, sizeOf c)

/-- Evaluate a {lit}`while` loop under {lit}`(fuel, 1, sizeOf condExpr + sizeOf body)`.
Strictly smaller than {lit}`Cmd.while condExpr body` ({lit}`1 + sizeOf condExpr + sizeOf body`),
evaluates {lean}`condExpr` and {lean}`body` at the same {lean}`fuel`, and
tail-calls itself on {lit}`fuel' < fuel' + 1` on each back-edge (compiling to
an O(1)-stack loop). -/
def evalWhile (fuel : Nat) (ct : ClassTable) (φ : FunTable) (Δ : Delta)
    (entry : FunEntry) (ρ : Env) (σ : Store) (condExpr : Expr) (body : List Cmd) :
    EvalRes (Ctrl × Env × Store × List Loc) :=
  match evalExpr fuel ct φ Δ entry ρ σ condExpr with
  | .outOfFuel => .outOfFuel
  | .stuck m => .stuck m
  | .done (.err ε, σ₁) => .done (.err ε, ρ, σ₁, [])
  | .done (.res rc, σ₁) =>
    match rd σ₁ rc with
    | .err ε => .done (.err ε, ρ, σ₁, [])
    | .ok (.bool false) => .done (.normal, ρ, σ₁, [])
    | .ok (.bool true) =>
      match evalCmds fuel ct φ Δ entry ρ σ₁ body with
      | .outOfFuel => .outOfFuel
      | .stuck m => .stuck m
      | .done (.ret r, _, σ₂, L) => .done (.ret r, ρ, Store.free σ₂ L, [])
      | .done (.err ε, _, σ₂, _) => .done (.err ε, ρ, σ₂, [])
      | .done (.normal, _, σ₂, L) =>
        match fuel with
        | 0 => .outOfFuel
        | fuel' + 1 => evalWhile fuel' ct φ Δ entry ρ (Store.free σ₂ L) condExpr body
    | _ => .stuck "non-bool condition in while"
termination_by (fuel, 1, sizeOf condExpr + sizeOf body)
decreasing_by
  all_goals
    simp_wf
    first
    | exact Prod.Lex.right _ (Prod.Lex.right _ (Nat.lt_add_of_pos_right (sizeOf_list_pos body)))
    | exact Prod.Lex.right _ (Prod.Lex.right _ (Nat.lt_add_of_pos_left (sizeOf_expr_pos condExpr)))
    | exact Prod.Lex.left _ _ (Nat.lt_succ_self _)

/-- Evaluate command list {lean}`cs` sequentially under {lit}`(fuel, 1, sizeOf cs)`. -/
def evalCmds (fuel : Nat) (ct : ClassTable) (φ : FunTable) (Δ : Delta)
    (entry : FunEntry) (ρ : Env) (σ : Store) (cs : List Cmd) :
    EvalRes (Ctrl × Env × Store × List Loc) :=
  match cs with
  | [] => .done (.normal, ρ, σ, [])
  | c :: cs' =>
    match evalCmd fuel ct φ Δ entry ρ σ c with
    | .outOfFuel => .outOfFuel
    | .stuck m => .stuck m
    | .done (.ret r, ρ₁, σ₁, L₁) => .done (.ret r, ρ₁, σ₁, L₁)
    | .done (.err ε, ρ₁, σ₁, L₁) => .done (.err ε, ρ₁, σ₁, L₁)
    | .done (.normal, ρ₁, σ₁, L₁) =>
      match evalCmds fuel ct φ Δ entry ρ₁ σ₁ cs' with
      | .outOfFuel => .outOfFuel
      | .stuck m => .stuck m
      | .done (ctrl, ρ₂, σ₂, L₂) => .done (ctrl, ρ₂, σ₂, L₁ ++ L₂)
termination_by (fuel, 1, sizeOf cs)

/-- Execute base-to-derived constructors {lean}`clsList` under
{lit}`(fuel, 0, clsList.length + 1)`. Uses {lit}`tag = 0` so AST callers
({lit}`tag = 1`) can enter without burning {lean}`fuel`, and
{lit}`sub = clsList.length + 1 > 0` so calls to {lit}`invoke` ({lit}`sub = 0`)
and tail recursion on {lean}`clsList` both decrease {lit}`sub`. -/
def runCtors (fuel : Nat) (ct : ClassTable) (φ : FunTable) (Δ : Delta)
    (clsList : List ClassKey) (dCtorPs : List ParamTy) (ℓ : Loc) (args : List Result)
    (σ : Store) : EvalRes (Outcome × Store) :=
  match clsList with
  | [] => .stuck "empty constructor chain"
  | [C] =>
    match Store.lookup σ ℓ with
    | some (.obj D₀ _ .constructing fs) =>
      invoke fuel ct φ Δ (.ctor C dCtorPs) (some ℓ) args
        (Store.update σ ℓ (.obj D₀ C .constructing fs))
    | _ => .stuck "object not in constructing phase during runCtors"
  | C :: C' :: rest =>
    match Store.lookup σ ℓ with
    | some (.obj D₀ _ .constructing fs) =>
      match invoke fuel ct φ Δ (.ctor C []) (some ℓ) []
        (Store.update σ ℓ (.obj D₀ C .constructing fs)) with
      | .outOfFuel => .outOfFuel
      | .stuck m => .stuck m
      | .done (.err ε, σ₂) => .done (.err ε, σ₂)
      | .done (.res _, σ₂) => runCtors fuel ct φ Δ (C' :: rest) dCtorPs ℓ args σ₂
    | _ => .stuck "object not in constructing phase during runCtors"
termination_by (fuel, 0, clsList.length + 1)

/-- Execute derived-to-base destructors {lean}`clsList` under
{lit}`(fuel, 0, clsList.length + 1)`. -/
def runDtors (fuel : Nat) (ct : ClassTable) (φ : FunTable) (Δ : Delta)
    (clsList : List ClassKey) (ℓ : Loc) (σ : Store) :
    EvalRes (Outcome × Store) :=
  match clsList with
  | [] => .done (.res (.val .unit), σ)
  | C :: rest =>
    match Store.lookup σ ℓ with
    | some (.obj D₀ _ .destroying fs) =>
      match invoke fuel ct φ Δ (.dtor C) (some ℓ) []
        (Store.update σ ℓ (.obj D₀ C .destroying fs)) with
      | .outOfFuel => .outOfFuel
      | .stuck m => .stuck m
      | .done (.err ε, σ₂) => .done (.err ε, σ₂)
      | .done (.res _, σ₂) => runDtors fuel ct φ Δ rest ℓ σ₂
    | _ => .stuck "object not in destroying phase during runDtors"
termination_by (fuel, 0, clsList.length + 1)

/-- Invoke function, method, constructor or destructor {lean}`sig` under
{lit}`(fuel, 0, 0)`. Spends one unit of {lean}`fuel` ({lit}`fuel' + 1 → fuel'`)
to evaluate {lit}`fe.body` in {lit}`evalCmds` ({lit}`tag = 1`). -/
def invoke (fuel : Nat) (ct : ClassTable) (φ : FunTable) (Δ : Delta)
    (sig : Sig) (recv? : Option Loc) (args : List Result) (σ : Store) :
    EvalRes (Outcome × Store) :=
  match φ.lookup sig with
  | none => .stuck "invoked signature missing from Φ"
  | some fe =>
    let liveOk := match recv? with
      | none => true
      | some ℓₜ => hasObjBool σ ℓₜ
    if !liveOk then
      .done (.err .notLiveObj, σ)
    else
      match bind σ recv? fe.params args with
      | none => .stuck "bind failed during invoke"
      | some (ρ, σ₀, L) =>
        match fuel with
        | 0 => .outOfFuel
        | fuel' + 1 =>
          match evalCmds fuel' ct φ Δ fe ρ σ₀ fe.body with
          | .outOfFuel => .outOfFuel
          | .stuck m => .stuck m
          | .done (.ret r, _, σ₁, L_blk) =>
            .done (.res r, Store.free (Store.free σ₁ L_blk) L)
          | .done (.normal, _, σ₁, L_blk) =>
            .done (endResult fe, Store.free (Store.free σ₁ L_blk) L)
          | .done (.err ε, _, σ₁, _) =>
            .done (.err ε, σ₁)
termination_by (fuel, 0, 0)

end

/-! ## Whole-program evaluation -/

/-- Type check {lean}`p` via {name}`CoreCpp.Bare.Check.check`, cache $`\Delta`
with {name}`fastDelta`, and invoke {lit}`main()` with budget {lean}`fuel`. -/
def evalProgram (fuel : Nat) (p : Program) : ProgEvalRes :=
  match Check.check p with
  | .error msg => .staticError msg
  | .ok Δ =>
    match computeInst p with
    | none => .stuck "computeInst failed after successful check"
    | some insts =>
      let ct := buildClassTable p insts
      let φ := buildFunTable p ct
      let Δfast := fastDelta φ Δ
      match invoke fuel ct φ Δfast (.fn "main" []) none [] Store.empty with
      | .done (o, _) => .ok o
      | .outOfFuel => .outOfFuel
      | .stuck msg => .stuck msg

end CoreCpp.Bare.Eval
