import CoreCpp.Bare.Static

set_option doc.verso true

/-!
# Dynamic semantics of Bare Core C++

The relational natural semantics of Bare Core C++ ($`B`), from
{lit}`.claude/bare-core-cpp.md` and {lit}`.claude/bare-dynamic-plan.md`.
One inductive proposition per judgment and one constructor per rule, each
documented in natural semantics notation with Verso KaTeX rules.

Dynamic rules carry no typing premises. With a program $`P` fixed,
$`\mathcal{C} = \mathcal{C}(P)`, $`\Phi = \Phi(P)` and the static resolution
map $`\Delta` (obtained once from $`\vdash_B P \Rightarrow \Delta` in rule
{lit}`Run`) stay fixed across every subderivation.

## Judgments

* $`\rho, \sigma \vdash_{\Delta, F} e \Rightarrow o, \sigma'` ({lit}`EvalExpr`), expression evaluation.
* $`\rho, \sigma \vdash_{\Delta, F} \bar{e} : \bar{\pi} \Rightarrow \bar{a}, \sigma'` ({lit}`EvalArgs`), left-to-right argument evaluation against parameters $`\bar{\pi}`.
* $`\rho, \sigma \vdash_{\Delta, F} c \Rightarrow \mathit{ctrl}, \rho', \sigma', L` ({lit}`EvalCmd`), command evaluation producing control outcome and newly allocated local locations $`L`.
* $`\rho, \sigma \vdash_{\Delta, F} \bar{c} \Rightarrow^* \mathit{ctrl}, \rho', \sigma', L` ({lit}`EvalCmds`), sequential command list evaluation accumulating allocated locals $`L`.
* $`\sigma \vdash_\Delta F(\ell_t?, \bar{a}) \Rightarrow o, \sigma'` ({lit}`Invoke`), function, method, constructor or destructor invocation.
* $`\sigma \vdash_\Delta \mathrm{ctors}(\bar{C}, \bar{\upsilon}_D, \ell, \bar{a}) \Rightarrow o, \sigma'` ({lit}`RunCtors`), base-to-derived constructor chain execution.
* $`\sigma \vdash_\Delta \mathrm{dtors}(\bar{C}, \ell) \Rightarrow o, \sigma'` ({lit}`RunDtors`), derived-to-base destructor chain execution.
* $`\vdash_B P \Downarrow o` ({lit}`ProgEval`), whole-program evaluation.
-/

namespace CoreCpp.Bare.Dynamic

open CoreCpp.Bare

/-! ## Semantic domains -/

/-- Store location $`\ell \in \mathbb{N}`. Locations are allocated monotonically
from {lit}`σ.size` and never reused. -/
abbrev Loc := Nat

/-- Runtime values $`v` of Bare Core C++. -/
inductive Val where
  | int (n : Int)
  | bool (b : Bool)
  | null
  | unit
  | ptr (loc : Loc)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Lifetime phase $`\varphi` of a class object ({lit}`[class.cdtor]`). -/
inductive Phase where
  | constructing
  | live
  | destroying
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Values stored in a cell of $`\sigma`. -/
inductive StoredVal where
  | val (v : Val)
  | uninit
  | obj (completeCls curCls : ClassKey) (phase : Phase) (fields : List (String × Loc))
  | arr (elems : Array Loc)
  deriving Repr, BEq, DecidableEq, Inhabited

def StoredVal.isObj : StoredVal → Bool
  | .obj .. => true
  | _ => false

def StoredVal.isArr : StoredVal → Bool
  | .arr _ => true
  | _ => false

def StoredVal.isValOrUninit : StoredVal → Bool
  | .val _ | .uninit => true
  | _ => false

/-- Expression evaluation result $`r`: a value {lit}`val v` or a location
{lit}`lval ℓ`. -/
inductive Result where
  | val (v : Val)
  | lval (loc : Loc)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Defined runtime trap causes $`\varepsilon`. Every undefined behaviour of
C++17 that is not rejected statically maps deterministically to one of these
traps rather than getting stuck. -/
inductive ErrKind where
  | overflow
  | divByZero
  | nullDeref
  | emptyArrayDeref
  | outOfBounds
  | uninitRead
  | danglingLoc
  | danglingRef
  | notLiveObj
  | cdtorAccess
  | nonVirtualDelete
  | deleteNonObj
  | deleteArrNonArr
  | negativeArraySize
  | missingReturn
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Outcome $`o` of an expression, invocation or whole program. -/
inductive Outcome where
  | res (r : Result)
  | err (e : ErrKind)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Outcome of evaluating an argument list against parameter modes. -/
inductive ArgsOutcome where
  | ok (args : List Result)
  | err (e : ErrKind)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Control outcome of a command or command list. -/
inductive Ctrl where
  | normal
  | ret (r : Result)
  | err (e : ErrKind)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Local variable environment $`\rho`. {lit}`thisLoc` is kept separate from
{lit}`vars` so a raw identifier named {lit}`"this"` can never shadow
{lit}`this`. -/
structure Env where
  vars    : List (String × Loc) := []
  thisLoc : Option Loc := none
  deriving Repr, BEq, DecidableEq, Inhabited

def Env.lookup (ρ : Env) (x : String) : Option Loc :=
  (ρ.vars.find? (·.1 == x)).map (·.2)

def Env.extend (ρ : Env) (x : String) (ℓ : Loc) : Env :=
  { ρ with vars := (x, ℓ) :: ρ.vars }

/-- Field location lookup inside an object's field map $`\bar{g}`. -/
def fieldLookup (fs : List (String × Loc)) (g : String) : Option Loc :=
  (fs.find? (·.1 == g)).map Prod.snd

/-! ## Store $`\sigma` -/

/-- Memory store $`\sigma`, backed by an {name}`Array` of optional stored
values. Allocation appends at index {lit}`σ.size`; deallocation sets freed
entries to {name}`none` without shrinking the array, so locations are never
reused and allocation is deterministic. -/
abbrev Store := Array (Option StoredVal)

namespace Store

def empty : Store := #[]

def lookup (σ : Store) (ℓ : Loc) : Option StoredVal :=
  (σ[ℓ]?).join

def alloc (σ : Store) (sv : StoredVal) : Loc × Store :=
  (σ.size, σ.push (some sv))

def update (σ : Store) (ℓ : Loc) (sv : StoredVal) : Store :=
  σ.setIfInBounds ℓ (some sv)

def free (σ : Store) (ls : List Loc) : Store :=
  ls.foldl (fun s ℓ => s.setIfInBounds ℓ none) σ

@[simp] theorem lookup_empty (ℓ : Loc) : lookup empty ℓ = none := by
  simp [lookup, empty]

@[simp] theorem size_alloc (σ : Store) (sv : StoredVal) :
    (alloc σ sv).2.size = σ.size + 1 := by
  simp [alloc]

@[simp] theorem fst_alloc (σ : Store) (sv : StoredVal) :
    (alloc σ sv).1 = σ.size := rfl

@[simp] theorem size_update (σ : Store) (ℓ : Loc) (sv : StoredVal) :
    (update σ ℓ sv).size = σ.size := by
  simp [update]

@[simp] theorem size_free (σ : Store) (ls : List Loc) :
    (free σ ls).size = σ.size := by
  induction ls generalizing σ with
  | nil => rfl
  | cons ℓ ls ih =>
    simp only [free, List.foldl_cons]
    exact (ih (σ.setIfInBounds ℓ none)).trans (by simp)

theorem lookup_lt_size {σ : Store} {ℓ : Loc} {sv : StoredVal}
    (h : lookup σ ℓ = some sv) : ℓ < σ.size := by
  unfold lookup at h
  by_cases hlt : ℓ < σ.size
  · exact hlt
  · simp [Array.getElem?_eq_none (Nat.le_of_not_lt hlt)] at h

theorem lookup_eq_none_of_ge {σ : Store} {ℓ : Loc} (h : σ.size ≤ ℓ) :
    lookup σ ℓ = none := by
  simp [lookup, Array.getElem?_eq_none h]

@[simp] theorem lookup_alloc_eq (σ : Store) (sv : StoredVal) :
    lookup (alloc σ sv).2 (alloc σ sv).1 = some sv := by
  simp [lookup, alloc]

@[simp] theorem lookup_alloc_ne (σ : Store) (sv : StoredVal) {ℓ : Loc}
    (hne : ℓ ≠ σ.size) :
    lookup (alloc σ sv).2 ℓ = lookup σ ℓ := by
  unfold lookup alloc
  by_cases hlt : ℓ < σ.size
  · simp [Array.getElem?_push_lt hlt, Array.getElem?_eq_getElem hlt]
  · have hge : σ.size + 1 ≤ ℓ := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) hne.symm
    simp [Array.getElem?_eq_none (Nat.le_of_not_lt hlt),
      Array.getElem?_eq_none (show (σ.push (some sv)).size ≤ ℓ by simpa using hge)]

@[simp] theorem lookup_update_eq (σ : Store) {ℓ : Loc} (sv : StoredVal)
    (hlt : ℓ < σ.size) :
    lookup (update σ ℓ sv) ℓ = some sv := by
  simp [lookup, update, hlt]

@[simp] theorem lookup_update_ne (σ : Store) {ℓ ℓ' : Loc} (sv : StoredVal)
    (hne : ℓ' ≠ ℓ) :
    lookup (update σ ℓ sv) ℓ' = lookup σ ℓ' := by
  simp [lookup, update, hne.symm]

@[simp] theorem free_nil (σ : Store) : free σ [] = σ := rfl

theorem free_cons (σ : Store) (ℓ : Loc) (ls : List Loc) :
    free σ (ℓ :: ls) = free (σ.setIfInBounds ℓ none) ls := rfl

theorem free_append (σ : Store) (l₁ l₂ : List Loc) :
    free σ (l₁ ++ l₂) = free (free σ l₁) l₂ := by
  simp [free, List.foldl_append]

private theorem lookup_setIfInBounds_none_eq (σ : Store) (ℓ : Loc) :
    lookup (σ.setIfInBounds ℓ none) ℓ = none := by
  unfold lookup
  by_cases hlt : ℓ < σ.size
  · simp [hlt]
  · simp [hlt]

private theorem lookup_setIfInBounds_none_ne (σ : Store) {ℓ ℓ' : Loc} (hne : ℓ' ≠ ℓ) :
    lookup (σ.setIfInBounds ℓ none) ℓ' = lookup σ ℓ' := by
  simp [lookup, hne.symm]

@[simp] theorem lookup_free_not_mem (σ : Store) (ls : List Loc) {ℓ : Loc}
    (h : ℓ ∉ ls) :
    lookup (free σ ls) ℓ = lookup σ ℓ := by
  induction ls generalizing σ with
  | nil => rfl
  | cons a ls ih =>
    simp only [List.mem_cons, not_or] at h
    rw [free_cons, ih (σ.setIfInBounds a none) h.2, lookup_setIfInBounds_none_ne σ h.1]

@[simp] theorem lookup_free_mem (σ : Store) (ls : List Loc) {ℓ : Loc}
    (h : ℓ ∈ ls) :
    lookup (free σ ls) ℓ = none := by
  induction ls generalizing σ with
  | nil => cases h
  | cons a ls ih =>
    rw [free_cons]
    rcases List.mem_cons.mp h with rfl | hmem
    · by_cases hin : ℓ ∈ ls
      · exact ih _ hin
      · rw [lookup_free_not_mem _ _ hin, lookup_setIfInBounds_none_eq]
    · exact ih _ hmem

end Store

/-! ## Auxiliary semantic operations -/

/-- Result of an atomic auxiliary step ({lit}`rd`, {lit}`evalUnOp`, {lit}`evalBinOp`).
{lit}`stuck` marks an ill-typed runtime configuration ruled out by Type
Soundness. -/
inductive RdRes where
  | ok (v : Val)
  | err (e : ErrKind)
  | stuck
  deriving Repr, BEq, DecidableEq

/-- Lvalue-to-rvalue conversion $`\mathrm{rd}(\sigma, r)`. Reads a value cell
from $`\sigma`, trapping indeterminate reads ({lit}`[dcl.init]` ¶12) and dangling
locations. -/
def rd (σ : Store) : Result → RdRes
  | .val v => .ok v
  | .lval ℓ =>
    match Store.lookup σ ℓ with
    | some (.val v) => .ok v
    | some .uninit => .err .uninitRead
    | none => .err .danglingLoc
    | some (.obj ..) | some (.arr ..) => .stuck

/-- Result of adapting an evaluated argument to a value or reference parameter. -/
inductive AdaptRes where
  | ok (a : Result)
  | err (e : ErrKind)
  | stuck
  deriving Repr, BEq, DecidableEq

/-- Adapt evaluated argument result {lean}`r` according to parameter mode
{lean}`byRef`: lvalue-to-rvalue conversion for value parameters, or liveness
check ({lit}`[basic.life]` ¶7) for reference parameters. -/
def adaptArg (σ : Store) (byRef : Bool) (r : Result) : AdaptRes :=
  if byRef then
    match r with
    | .lval ℓ => if (Store.lookup σ ℓ).isSome then .ok (.lval ℓ) else .err .danglingRef
    | .val _ => .stuck
  else
    match rd σ r with
    | .ok v => .ok (.val v)
    | .err e => .err e
    | .stuck => .stuck

/-- 32-bit signed two's complement range check. -/
def checkInt32Val (n : Int) : RdRes :=
  if Static.int32Min ≤ n && n ≤ Static.int32Max then .ok (.int n) else .err .overflow

/-- Built-in unary operator evaluation. -/
def evalUnOp (op : UnOp) (v : Val) : RdRes :=
  match op, v with
  | .neg, .int n => checkInt32Val (-n)
  | .not, .bool b => .ok (.bool (!b))
  | _, _ => .stuck

/-- Built-in binary operator evaluation ({lit}`[expr]` ¶4, {lit}`[expr.mul]` ¶4). -/
def evalBinOp (op : BinOp) (v₁ v₂ : Val) : RdRes :=
  match v₁, v₂ with
  | .int a, .int b =>
    match op with
    | .add => checkInt32Val (a + b)
    | .sub => checkInt32Val (a - b)
    | .mul => checkInt32Val (a * b)
    | .div =>
      if b == 0 then .err .divByZero
      else if a == Static.int32Min && b == -1 then .err .overflow
      else checkInt32Val (Int.tdiv a b)
    | .mod =>
      if b == 0 then .err .divByZero
      else if a == Static.int32Min && b == -1 then .err .overflow
      else checkInt32Val (Int.tmod a b)
    | .lt => .ok (.bool (a < b))
    | .le => .ok (.bool (a ≤ b))
    | .gt => .ok (.bool (a > b))
    | .ge => .ok (.bool (a ≥ b))
    | .eq => .ok (.bool (a == b))
    | .ne => .ok (.bool (a != b))
  | .bool a, .bool b =>
    match op with
    | .eq => .ok (.bool (a == b))
    | .ne => .ok (.bool (a != b))
    | _ => .stuck
  | .null, .null =>
    match op with
    | .eq => .ok (.bool true)
    | .ne => .ok (.bool false)
    | _ => .stuck
  | .ptr _, .null | .null, .ptr _ =>
    match op with
    | .eq => .ok (.bool false)
    | .ne => .ok (.bool true)
    | _ => .stuck
  | .ptr ℓ₁, .ptr ℓ₂ =>
    match op with
    | .eq => .ok (.bool (ℓ₁ == ℓ₂))
    | .ne => .ok (.bool (ℓ₁ != ℓ₂))
    | _ => .stuck
  | _, _ => .stuck

/-- Runtime value corresponding to a zero-initialization tag. -/
def initValToVal : InitVal → Val
  | .zero => .int 0
  | .fals => .bool false
  | .null => .null

/-- Allocate cells for every field in {lit}`ct.init D`, preserving field order. -/
def allocFields (σ : Store) : List (String × Option InitVal) → List (String × Loc) × Store
  | [] => ([], σ)
  | (name, iv?) :: rest =>
    let sv := match iv? with
      | some iv => StoredVal.val (initValToVal iv)
      | none => StoredVal.uninit
    let (ℓ, σ₁) := Store.alloc σ sv
    let (fs, σ₂) := allocFields σ₁ rest
    ((name, ℓ) :: fs, σ₂)

def allocArrayElemsAux (σ : Store) (v : Val) (acc : Array Loc) : Nat → Array Loc × Store
  | 0 => (acc, σ)
  | n + 1 =>
    let (ℓ, σ₁) := Store.alloc σ (.val v)
    allocArrayElemsAux σ₁ v (acc.push ℓ) n

/-- Allocate {lean}`n` contiguous value cells initialized to {lean}`iv`. -/
def allocArrayElems (σ : Store) (iv : InitVal) (n : Nat) : Array Loc × Store :=
  allocArrayElemsAux σ (initValToVal iv) #[] n

/-- Bind call arguments {lit}`args` to parameters {lit}`params`, allocating a
fresh cell for each value parameter and aliasing the location of each reference
parameter. Returns the variable bindings, updated store, and list of freshly
allocated parameter locations. -/
def bindParams (σ : Store) :
    List Param → List Result → Option (List (String × Loc) × Store × List Loc)
  | [], [] => some ([], σ, [])
  | p :: ps, r :: rs =>
    if p.pty.byRef then
      match r with
      | .lval ℓ =>
        match bindParams σ ps rs with
        | some (vars, σ', L) => some ((p.name, ℓ) :: vars, σ', L)
        | none => none
      | .val _ => none
    else
      match r with
      | .val v =>
        let (ℓ, σ₁) := Store.alloc σ (.val v)
        match bindParams σ₁ ps rs with
        | some (vars, σ₂, L) => some ((p.name, ℓ) :: vars, σ₂, ℓ :: L)
        | none => none
      | .lval _ => none
  | _, _ => none

/-- Full parameter and receiver binding $`\mathrm{bind}(\ell_t?, \bar{\pi}, \bar{a}, \sigma)`
for {lit}`Invoke`. Allocates a fresh cell holding {lit}`ptr ℓₜ` for {lit}`this`
when a receiver is present. -/
def bind (σ : Store) (recv? : Option Loc) (params : List Param) (args : List Result) :
    Option (Env × Store × List Loc) :=
  match recv? with
  | none =>
    match bindParams σ params args with
    | some (vars, σ', L) => some (⟨vars, none⟩, σ', L)
    | none => none
  | some ℓₜ =>
    let (ℓ_this, σ₀) := Store.alloc σ (.val (.ptr ℓₜ))
    match bindParams σ₀ params args with
    | some (vars, σ', L) => some (⟨vars, some ℓ_this⟩, σ', ℓ_this :: L)
    | none => none

/-- Outcome when execution falls off the end of function body {lean}`fe`
without executing {lit}`return`. -/
def endResult (fe : FunEntry) : Outcome :=
  if fe.sig == .fn "main" [] then .res (.val (.int 0))
  else if fe.ret == ⟨.void, false⟩ then .res (.val .unit)
  else .err .missingReturn

/-- Whether location {lean}`ℓ` currently stores an object in {lean}`σ`. Named
{lit}`hasObj` rather than {lit}`live` to avoid confusion with {lit}`Phase.live`. -/
def hasObj (σ : Store) (ℓ : Loc) : Prop :=
  ∃ D₀ D ph fs, Store.lookup σ ℓ = some (.obj D₀ D ph fs)

/-- Receiver liveness check for {lit}`Invoke`: vacuous for global functions,
requires {lit}`hasObj σ ℓₜ` for methods, constructors and destructors. -/
def recvLive (σ : Store) : Option Loc → Prop
  | none => True
  | some ℓₜ => hasObj σ ℓₜ

/-- Extract the static signature, declaring class, method name, parameter types
and virtual flag from a method-call resolution in $`\Delta`. -/
def decodeMethodRes : Res → Option (Sig × ClassKey × MethodName × List ParamTy × Bool)
  | .methodStatic (.method S m ps) => some (.method S m ps, S, m, ps, false)
  | .methodVirtual (.method S m ps) => some (.method S m ps, S, m, ps, true)
  | _ => none

/-! ## Relational dynamic judgments -/

mutual

/-- Expression evaluation judgment
$`\rho, \sigma \vdash_{\Delta, F} e \Rightarrow o, \sigma'`. -/
inductive EvalExpr (ct : ClassTable) (φ : FunTable) (Δ : Delta) :
    FunEntry → Env → Store → Expr → Outcome → Store → Prop where

  /--
  $$`\dfrac{}{\rho, \sigma \vdash_{\Delta, F} z \Rightarrow \mathsf{val}\,z, \sigma}\;\textsf{(E-Int)}`
  -/
  | intLit {entry : FunEntry} {ρ : Env} {σ : Store} {z : Nat} :
      EvalExpr ct φ Δ entry ρ σ (.intLit z) (.res (.val (.int (Int.ofNat z)))) σ

  /--
  $$`\dfrac{}{\rho, \sigma \vdash_{\Delta, F} b \Rightarrow \mathsf{val}\,b, \sigma}\;\textsf{(E-Bool)}`
  -/
  | boolLit {entry : FunEntry} {ρ : Env} {σ : Store} {b : Bool} :
      EvalExpr ct φ Δ entry ρ σ (.boolLit b) (.res (.val (.bool b))) σ

  /--
  $$`\dfrac{}{\rho, \sigma \vdash_{\Delta, F} \mathtt{nullptr} \Rightarrow \mathsf{val}\,\mathsf{null}, \sigma}\;\textsf{(E-Null)}`
  -/
  | nullptr {entry : FunEntry} {ρ : Env} {σ : Store} :
      EvalExpr ct φ Δ entry ρ σ .nullptr (.res (.val .null)) σ

  /--
  $$`\dfrac{\rho(x) = \ell}{\rho, \sigma \vdash_{\Delta, F} x \Rightarrow \mathsf{lval}\,\ell, \sigma}\;\textsf{(E-Var)}`
  -/
  | var {entry : FunEntry} {ρ : Env} {σ : Store} {x : String} {ℓ : Loc} :
      ρ.lookup x = some ℓ →
      EvalExpr ct φ Δ entry ρ σ (.var x) (.res (.lval ℓ)) σ

  /--
  $$`\dfrac{\rho(\mathtt{this}) = \ell \qquad \mathrm{rd}(\sigma, \mathsf{lval}\,\ell) = v}{\rho, \sigma \vdash_{\Delta, F} \mathtt{this} \Rightarrow \mathsf{val}\,v, \sigma}\;\textsf{(E-This)}`
  -/
  | thisVal {entry : FunEntry} {ρ : Env} {σ : Store} {ℓ : Loc} {v : Val} :
      ρ.thisLoc = some ℓ →
      rd σ (.lval ℓ) = .ok v →
      EvalExpr ct φ Δ entry ρ σ .this (.res (.val v)) σ

  /--
  $$`\dfrac{\rho(\mathtt{this}) = \ell \qquad \mathrm{rd}(\sigma, \mathsf{lval}\,\ell) = \mathsf{err}\,\varepsilon}{\rho, \sigma \vdash_{\Delta, F} \mathtt{this} \Rightarrow \mathsf{err}\,\varepsilon, \sigma}\;\textsf{(E-This-Err)}`
  -/
  | thisErr {entry : FunEntry} {ρ : Env} {σ : Store} {ℓ : Loc} {ε : ErrKind} :
      ρ.thisLoc = some ℓ →
      rd σ (.lval ℓ) = .err ε →
      EvalExpr ct φ Δ entry ρ σ .this (.err ε) σ

  /--
  $$`\dfrac{\rho, \sigma \vdash_{\Delta, F} e \Rightarrow r, \sigma_1 \qquad \mathrm{rd}(\sigma_1, r) = v \qquad \mathrm{evalUnOp}(\ominus, v) = v'}{\rho, \sigma \vdash_{\Delta, F} \ominus e \Rightarrow \mathsf{val}\,v', \sigma_1}\;\textsf{(E-UnOp)}`
  -/
  | unopVal {entry : FunEntry} {ρ : Env} {σ σ₁ : Store} {op : UnOp} {e : Expr} {r : Result} {v v' : Val} :
      EvalExpr ct φ Δ entry ρ σ e (.res r) σ₁ →
      rd σ₁ r = .ok v →
      evalUnOp op v = .ok v' →
      EvalExpr ct φ Δ entry ρ σ (.unop op e) (.res (.val v')) σ₁

  /-- Error propagation from operand of unary operator. -/
  | unopErrE {entry : FunEntry} {ρ : Env} {σ σ₁ : Store} {op : UnOp} {e : Expr} {ε : ErrKind} :
      EvalExpr ct φ Δ entry ρ σ e (.err ε) σ₁ →
      EvalExpr ct φ Δ entry ρ σ (.unop op e) (.err ε) σ₁

  /-- Error propagation from {name}`rd` on operand of unary operator. -/
  | unopErrRd {entry : FunEntry} {ρ : Env} {σ σ₁ : Store} {op : UnOp} {e : Expr} {r : Result} {ε : ErrKind} :
      EvalExpr ct φ Δ entry ρ σ e (.res r) σ₁ →
      rd σ₁ r = .err ε →
      EvalExpr ct φ Δ entry ρ σ (.unop op e) (.err ε) σ₁

  /-- Overflow trap on unary negation $`-(-2^{31})`. -/
  | unopErrOp {entry : FunEntry} {ρ : Env} {σ σ₁ : Store} {op : UnOp} {e : Expr} {r : Result} {v : Val} {ε : ErrKind} :
      EvalExpr ct φ Δ entry ρ σ e (.res r) σ₁ →
      rd σ₁ r = .ok v →
      evalUnOp op v = .err ε →
      EvalExpr ct φ Δ entry ρ σ (.unop op e) (.err ε) σ₁

  /--
  $$`\dfrac{\begin{array}{c} \Delta(F, \iota) = \mathsf{builtinOp}(\oplus') \qquad \rho, \sigma \vdash_{\Delta, F} e_1 \Rightarrow r_1, \sigma_1 \qquad \mathrm{rd}(\sigma_1, r_1) = v_1 \\ \rho, \sigma_1 \vdash_{\Delta, F} e_2 \Rightarrow r_2, \sigma_2 \qquad \mathrm{rd}(\sigma_2, r_2) = v_2 \qquad \mathrm{evalBinOp}(\oplus', v_1, v_2) = v \end{array}}{\rho, \sigma \vdash_{\Delta, F} (e_1 \oplus e_2)^\iota \Rightarrow \mathsf{val}\,v, \sigma_2}\;\textsf{(E-BinOp-Builtin)}`
  -/
  | binopBuiltinVal {entry : FunEntry} {ρ : Env} {σ σ₁ σ₂ : Store} {op op' : BinOp} {e₁ e₂ : Expr} {ι : Label}
      {r₁ r₂ : Result} {v₁ v₂ v : Val} :
      Δ (entry.sig, ι) = some (.builtinOp op') →
      EvalExpr ct φ Δ entry ρ σ e₁ (.res r₁) σ₁ →
      rd σ₁ r₁ = .ok v₁ →
      EvalExpr ct φ Δ entry ρ σ₁ e₂ (.res r₂) σ₂ →
      rd σ₂ r₂ = .ok v₂ →
      evalBinOp op' v₁ v₂ = .ok v →
      EvalExpr ct φ Δ entry ρ σ (.binop op e₁ e₂ ι) (.res (.val v)) σ₂

  /-- Error propagation from left operand of built-in binary operator. -/
  | binopBuiltinErr1 {entry : FunEntry} {ρ : Env} {σ σ₁ : Store} {op op' : BinOp} {e₁ e₂ : Expr} {ι : Label} {ε : ErrKind} :
      Δ (entry.sig, ι) = some (.builtinOp op') →
      EvalExpr ct φ Δ entry ρ σ e₁ (.err ε) σ₁ →
      EvalExpr ct φ Δ entry ρ σ (.binop op e₁ e₂ ι) (.err ε) σ₁

  /-- Error propagation from {name}`rd` on left operand of built-in binary operator. -/
  | binopBuiltinErrRd1 {entry : FunEntry} {ρ : Env} {σ σ₁ : Store} {op op' : BinOp} {e₁ e₂ : Expr} {ι : Label}
      {r₁ : Result} {ε : ErrKind} :
      Δ (entry.sig, ι) = some (.builtinOp op') →
      EvalExpr ct φ Δ entry ρ σ e₁ (.res r₁) σ₁ →
      rd σ₁ r₁ = .err ε →
      EvalExpr ct φ Δ entry ρ σ (.binop op e₁ e₂ ι) (.err ε) σ₁

  /-- Error propagation from right operand of built-in binary operator. -/
  | binopBuiltinErr2 {entry : FunEntry} {ρ : Env} {σ σ₁ σ₂ : Store} {op op' : BinOp} {e₁ e₂ : Expr} {ι : Label}
      {r₁ : Result} {v₁ : Val} {ε : ErrKind} :
      Δ (entry.sig, ι) = some (.builtinOp op') →
      EvalExpr ct φ Δ entry ρ σ e₁ (.res r₁) σ₁ →
      rd σ₁ r₁ = .ok v₁ →
      EvalExpr ct φ Δ entry ρ σ₁ e₂ (.err ε) σ₂ →
      EvalExpr ct φ Δ entry ρ σ (.binop op e₁ e₂ ι) (.err ε) σ₂

  /-- Error propagation from {name}`rd` on right operand of built-in binary operator. -/
  | binopBuiltinErrRd2 {entry : FunEntry} {ρ : Env} {σ σ₁ σ₂ : Store} {op op' : BinOp} {e₁ e₂ : Expr} {ι : Label}
      {r₁ r₂ : Result} {v₁ : Val} {ε : ErrKind} :
      Δ (entry.sig, ι) = some (.builtinOp op') →
      EvalExpr ct φ Δ entry ρ σ e₁ (.res r₁) σ₁ →
      rd σ₁ r₁ = .ok v₁ →
      EvalExpr ct φ Δ entry ρ σ₁ e₂ (.res r₂) σ₂ →
      rd σ₂ r₂ = .err ε →
      EvalExpr ct φ Δ entry ρ σ (.binop op e₁ e₂ ι) (.err ε) σ₂

  /-- Arithmetic trap (overflow or division/remainder by zero) on built-in binary operator. -/
  | binopBuiltinErrOp {entry : FunEntry} {ρ : Env} {σ σ₁ σ₂ : Store} {op op' : BinOp} {e₁ e₂ : Expr} {ι : Label}
      {r₁ r₂ : Result} {v₁ v₂ : Val} {ε : ErrKind} :
      Δ (entry.sig, ι) = some (.builtinOp op') →
      EvalExpr ct φ Δ entry ρ σ e₁ (.res r₁) σ₁ →
      rd σ₁ r₁ = .ok v₁ →
      EvalExpr ct φ Δ entry ρ σ₁ e₂ (.res r₂) σ₂ →
      rd σ₂ r₂ = .ok v₂ →
      evalBinOp op' v₁ v₂ = .err ε →
      EvalExpr ct φ Δ entry ρ σ (.binop op e₁ e₂ ι) (.err ε) σ₂

  /--
  $$`\dfrac{\begin{array}{c} \Delta(F, \iota) = \mathsf{opMember}(S\mathtt{{:}{:}operator}\oplus'(\bar{\upsilon})) \qquad \Phi(S\mathtt{{:}{:}operator}\oplus'(\bar{\upsilon})) = F' \qquad \mathrm{params}(F') = [\pi] \\ \rho, \sigma \vdash_{\Delta, F} e_1 \Rightarrow \mathsf{lval}\,\ell, \sigma_0 \qquad \rho, \sigma_0 \vdash_{\Delta, F} e_2 \Rightarrow r_2, \sigma_1 \qquad \mathrm{adaptArg}(\sigma_1, \pi, r_2) = a \\ \sigma_1(\ell) = \mathsf{obj}\,D_0\,D\,\varphi\,\bar{g} \qquad S \in \mathrm{chain}(D) \qquad \sigma_1 \vdash_\Delta S\mathtt{{:}{:}operator}\oplus'(\bar{\upsilon})(\ell, [a]) \Rightarrow o, \sigma_2 \end{array}}{\rho, \sigma \vdash_{\Delta, F} (e_1 \oplus e_2)^\iota \Rightarrow o, \sigma_2}\;\textsf{(E-BinOp-Member)}`
  -/
  | binopMemberOk {entry : FunEntry} {ρ : Env} {σ σ₀ σ₁ σ₂ : Store} {op op' : BinOp} {e₁ e₂ : Expr} {ι : Label}
      {S D₀ D : ClassKey} {ps : List ParamTy} {fe : FunEntry} {p : Param}
      {ℓ : Loc} {r₂ a : Result} {ph : Phase} {fs : List (String × Loc)} {o : Outcome} :
      Δ (entry.sig, ι) = some (.opMember (.method S (.op op') ps)) →
      φ.lookup (.method S (.op op') ps) = some fe →
      fe.params = [p] →
      EvalExpr ct φ Δ entry ρ σ e₁ (.res (.lval ℓ)) σ₀ →
      EvalExpr ct φ Δ entry ρ σ₀ e₂ (.res r₂) σ₁ →
      adaptArg σ₁ p.pty.byRef r₂ = .ok a →
      Store.lookup σ₁ ℓ = some (.obj D₀ D ph fs) →
      S ∈ ct.chain D →
      Invoke ct φ Δ (.method S (.op op') ps) (some ℓ) [a] σ₁ o σ₂ →
      EvalExpr ct φ Δ entry ρ σ (.binop op e₁ e₂ ι) o σ₂

  /-- Error propagation from receiver operand of operator member. -/
  | binopMemberErr1 {entry : FunEntry} {ρ : Env} {σ σ₁ : Store} {op op' : BinOp} {e₁ e₂ : Expr} {ι : Label}
      {S : ClassKey} {ps : List ParamTy} {fe : FunEntry} {p : Param} {ε : ErrKind} :
      Δ (entry.sig, ι) = some (.opMember (.method S (.op op') ps)) →
      φ.lookup (.method S (.op op') ps) = some fe →
      fe.params = [p] →
      EvalExpr ct φ Δ entry ρ σ e₁ (.err ε) σ₁ →
      EvalExpr ct φ Δ entry ρ σ (.binop op e₁ e₂ ι) (.err ε) σ₁

  /-- Error propagation from right operand of operator member. -/
  | binopMemberErr2 {entry : FunEntry} {ρ : Env} {σ σ₀ σ₁ : Store} {op op' : BinOp} {e₁ e₂ : Expr} {ι : Label}
      {S : ClassKey} {ps : List ParamTy} {fe : FunEntry} {p : Param} {ℓ : Loc} {ε : ErrKind} :
      Δ (entry.sig, ι) = some (.opMember (.method S (.op op') ps)) →
      φ.lookup (.method S (.op op') ps) = some fe →
      fe.params = [p] →
      EvalExpr ct φ Δ entry ρ σ e₁ (.res (.lval ℓ)) σ₀ →
      EvalExpr ct φ Δ entry ρ σ₀ e₂ (.err ε) σ₁ →
      EvalExpr ct φ Δ entry ρ σ (.binop op e₁ e₂ ι) (.err ε) σ₁

  /-- Error during argument adaptation on right operand of operator member. -/
  | binopMemberErrArg {entry : FunEntry} {ρ : Env} {σ σ₀ σ₁ : Store} {op op' : BinOp} {e₁ e₂ : Expr} {ι : Label}
      {S : ClassKey} {ps : List ParamTy} {fe : FunEntry} {p : Param} {ℓ : Loc} {r₂ : Result} {ε : ErrKind} :
      Δ (entry.sig, ι) = some (.opMember (.method S (.op op') ps)) →
      φ.lookup (.method S (.op op') ps) = some fe →
      fe.params = [p] →
      EvalExpr ct φ Δ entry ρ σ e₁ (.res (.lval ℓ)) σ₀ →
      EvalExpr ct φ Δ entry ρ σ₀ e₂ (.res r₂) σ₁ →
      adaptArg σ₁ p.pty.byRef r₂ = .err ε →
      EvalExpr ct φ Δ entry ρ σ (.binop op e₁ e₂ ι) (.err ε) σ₁

  /-- Trap when operator member receiver is no longer an object after argument evaluation. -/
  | binopMemberNotObj {entry : FunEntry} {ρ : Env} {σ σ₀ σ₁ : Store} {op op' : BinOp} {e₁ e₂ : Expr} {ι : Label}
      {S : ClassKey} {ps : List ParamTy} {fe : FunEntry} {p : Param} {ℓ : Loc} {r₂ a : Result} :
      Δ (entry.sig, ι) = some (.opMember (.method S (.op op') ps)) →
      φ.lookup (.method S (.op op') ps) = some fe →
      fe.params = [p] →
      EvalExpr ct φ Δ entry ρ σ e₁ (.res (.lval ℓ)) σ₀ →
      EvalExpr ct φ Δ entry ρ σ₀ e₂ (.res r₂) σ₁ →
      adaptArg σ₁ p.pty.byRef r₂ = .ok a →
      ¬ hasObj σ₁ ℓ →
      EvalExpr ct φ Δ entry ρ σ (.binop op e₁ e₂ ι) (.err .notLiveObj) σ₁

  /-- Trap when operator member's declaring class is outside active cdtor chain ({lit}`[class.cdtor]` ¶3). -/
  | binopMemberCdtor {entry : FunEntry} {ρ : Env} {σ σ₀ σ₁ : Store} {op op' : BinOp} {e₁ e₂ : Expr} {ι : Label}
      {S D₀ D : ClassKey} {ps : List ParamTy} {fe : FunEntry} {p : Param}
      {ℓ : Loc} {r₂ a : Result} {ph : Phase} {fs : List (String × Loc)} :
      Δ (entry.sig, ι) = some (.opMember (.method S (.op op') ps)) →
      φ.lookup (.method S (.op op') ps) = some fe →
      fe.params = [p] →
      EvalExpr ct φ Δ entry ρ σ e₁ (.res (.lval ℓ)) σ₀ →
      EvalExpr ct φ Δ entry ρ σ₀ e₂ (.res r₂) σ₁ →
      adaptArg σ₁ p.pty.byRef r₂ = .ok a →
      Store.lookup σ₁ ℓ = some (.obj D₀ D ph fs) →
      S ∉ ct.chain D →
      EvalExpr ct φ Δ entry ρ σ (.binop op e₁ e₂ ι) (.err .cdtorAccess) σ₁

  /--
  $$`\dfrac{\rho, \sigma \vdash_{\Delta, F} e_1 \Rightarrow r_1, \sigma_1 \qquad \mathrm{rd}(\sigma_1, r_1) = \mathsf{false}}{\rho, \sigma \vdash_{\Delta, F} e_1 \mathbin{\&\&} e_2 \Rightarrow \mathsf{val}\,\mathsf{false}, \sigma_1}\;\textsf{(E-And-False)}`
  -/
  | andFalse {entry : FunEntry} {ρ : Env} {σ σ₁ : Store} {e₁ e₂ : Expr} {r₁ : Result} :
      EvalExpr ct φ Δ entry ρ σ e₁ (.res r₁) σ₁ →
      rd σ₁ r₁ = .ok (.bool false) →
      EvalExpr ct φ Δ entry ρ σ (.and e₁ e₂) (.res (.val (.bool false))) σ₁

  /--
  $$`\dfrac{\rho, \sigma \vdash_{\Delta, F} e_1 \Rightarrow r_1, \sigma_1 \qquad \mathrm{rd}(\sigma_1, r_1) = \mathsf{true} \qquad \rho, \sigma_1 \vdash_{\Delta, F} e_2 \Rightarrow r_2, \sigma_2 \qquad \mathrm{rd}(\sigma_2, r_2) = b}{\rho, \sigma \vdash_{\Delta, F} e_1 \mathbin{\&\&} e_2 \Rightarrow \mathsf{val}\,b, \sigma_2}\;\textsf{(E-And-True)}`
  -/
  | andTrue {entry : FunEntry} {ρ : Env} {σ σ₁ σ₂ : Store} {e₁ e₂ : Expr} {r₁ r₂ : Result} {b : Bool} :
      EvalExpr ct φ Δ entry ρ σ e₁ (.res r₁) σ₁ →
      rd σ₁ r₁ = .ok (.bool true) →
      EvalExpr ct φ Δ entry ρ σ₁ e₂ (.res r₂) σ₂ →
      rd σ₂ r₂ = .ok (.bool b) →
      EvalExpr ct φ Δ entry ρ σ (.and e₁ e₂) (.res (.val (.bool b))) σ₂

  /-- Error propagation from left operand of {lit}`&&`. -/
  | andErr1 {entry : FunEntry} {ρ : Env} {σ σ₁ : Store} {e₁ e₂ : Expr} {ε : ErrKind} :
      EvalExpr ct φ Δ entry ρ σ e₁ (.err ε) σ₁ →
      EvalExpr ct φ Δ entry ρ σ (.and e₁ e₂) (.err ε) σ₁

  /-- Error propagation from {name}`rd` on left operand of {lit}`&&`. -/
  | andErrRd1 {entry : FunEntry} {ρ : Env} {σ σ₁ : Store} {e₁ e₂ : Expr} {r₁ : Result} {ε : ErrKind} :
      EvalExpr ct φ Δ entry ρ σ e₁ (.res r₁) σ₁ →
      rd σ₁ r₁ = .err ε →
      EvalExpr ct φ Δ entry ρ σ (.and e₁ e₂) (.err ε) σ₁

  /-- Error propagation from right operand of {lit}`&&`. -/
  | andErr2 {entry : FunEntry} {ρ : Env} {σ σ₁ σ₂ : Store} {e₁ e₂ : Expr} {r₁ : Result} {ε : ErrKind} :
      EvalExpr ct φ Δ entry ρ σ e₁ (.res r₁) σ₁ →
      rd σ₁ r₁ = .ok (.bool true) →
      EvalExpr ct φ Δ entry ρ σ₁ e₂ (.err ε) σ₂ →
      EvalExpr ct φ Δ entry ρ σ (.and e₁ e₂) (.err ε) σ₂

  /-- Error propagation from {name}`rd` on right operand of {lit}`&&`. -/
  | andErrRd2 {entry : FunEntry} {ρ : Env} {σ σ₁ σ₂ : Store} {e₁ e₂ : Expr} {r₁ r₂ : Result} {ε : ErrKind} :
      EvalExpr ct φ Δ entry ρ σ e₁ (.res r₁) σ₁ →
      rd σ₁ r₁ = .ok (.bool true) →
      EvalExpr ct φ Δ entry ρ σ₁ e₂ (.res r₂) σ₂ →
      rd σ₂ r₂ = .err ε →
      EvalExpr ct φ Δ entry ρ σ (.and e₁ e₂) (.err ε) σ₂

  /--
  $$`\dfrac{\rho, \sigma \vdash_{\Delta, F} e_1 \Rightarrow r_1, \sigma_1 \qquad \mathrm{rd}(\sigma_1, r_1) = \mathsf{true}}{\rho, \sigma \vdash_{\Delta, F} e_1 \mathbin{||} e_2 \Rightarrow \mathsf{val}\,\mathsf{true}, \sigma_1}\;\textsf{(E-Or-True)}`
  -/
  | orTrue {entry : FunEntry} {ρ : Env} {σ σ₁ : Store} {e₁ e₂ : Expr} {r₁ : Result} :
      EvalExpr ct φ Δ entry ρ σ e₁ (.res r₁) σ₁ →
      rd σ₁ r₁ = .ok (.bool true) →
      EvalExpr ct φ Δ entry ρ σ (.or e₁ e₂) (.res (.val (.bool true))) σ₁

  /--
  $$`\dfrac{\rho, \sigma \vdash_{\Delta, F} e_1 \Rightarrow r_1, \sigma_1 \qquad \mathrm{rd}(\sigma_1, r_1) = \mathsf{false} \qquad \rho, \sigma_1 \vdash_{\Delta, F} e_2 \Rightarrow r_2, \sigma_2 \qquad \mathrm{rd}(\sigma_2, r_2) = b}{\rho, \sigma \vdash_{\Delta, F} e_1 \mathbin{||} e_2 \Rightarrow \mathsf{val}\,b, \sigma_2}\;\textsf{(E-Or-False)}`
  -/
  | orFalse {entry : FunEntry} {ρ : Env} {σ σ₁ σ₂ : Store} {e₁ e₂ : Expr} {r₁ r₂ : Result} {b : Bool} :
      EvalExpr ct φ Δ entry ρ σ e₁ (.res r₁) σ₁ →
      rd σ₁ r₁ = .ok (.bool false) →
      EvalExpr ct φ Δ entry ρ σ₁ e₂ (.res r₂) σ₂ →
      rd σ₂ r₂ = .ok (.bool b) →
      EvalExpr ct φ Δ entry ρ σ (.or e₁ e₂) (.res (.val (.bool b))) σ₂

  /-- Error propagation from left operand of {lit}`||`. -/
  | orErr1 {entry : FunEntry} {ρ : Env} {σ σ₁ : Store} {e₁ e₂ : Expr} {ε : ErrKind} :
      EvalExpr ct φ Δ entry ρ σ e₁ (.err ε) σ₁ →
      EvalExpr ct φ Δ entry ρ σ (.or e₁ e₂) (.err ε) σ₁

  /-- Error propagation from {name}`rd` on left operand of {lit}`||`. -/
  | orErrRd1 {entry : FunEntry} {ρ : Env} {σ σ₁ : Store} {e₁ e₂ : Expr} {r₁ : Result} {ε : ErrKind} :
      EvalExpr ct φ Δ entry ρ σ e₁ (.res r₁) σ₁ →
      rd σ₁ r₁ = .err ε →
      EvalExpr ct φ Δ entry ρ σ (.or e₁ e₂) (.err ε) σ₁

  /-- Error propagation from right operand of {lit}`||`. -/
  | orErr2 {entry : FunEntry} {ρ : Env} {σ σ₁ σ₂ : Store} {e₁ e₂ : Expr} {r₁ : Result} {ε : ErrKind} :
      EvalExpr ct φ Δ entry ρ σ e₁ (.res r₁) σ₁ →
      rd σ₁ r₁ = .ok (.bool false) →
      EvalExpr ct φ Δ entry ρ σ₁ e₂ (.err ε) σ₂ →
      EvalExpr ct φ Δ entry ρ σ (.or e₁ e₂) (.err ε) σ₂

  /-- Error propagation from {name}`rd` on right operand of {lit}`||`. -/
  | orErrRd2 {entry : FunEntry} {ρ : Env} {σ σ₁ σ₂ : Store} {e₁ e₂ : Expr} {r₁ r₂ : Result} {ε : ErrKind} :
      EvalExpr ct φ Δ entry ρ σ e₁ (.res r₁) σ₁ →
      rd σ₁ r₁ = .ok (.bool false) →
      EvalExpr ct φ Δ entry ρ σ₁ e₂ (.res r₂) σ₂ →
      rd σ₂ r₂ = .err ε →
      EvalExpr ct φ Δ entry ρ σ (.or e₁ e₂) (.err ε) σ₂

  /--
  $$`\dfrac{\rho, \sigma \vdash_{\Delta, F} c \Rightarrow r_c, \sigma_1 \qquad \mathrm{rd}(\sigma_1, r_c) = b \qquad \rho, \sigma_1 \vdash_{\Delta, F} e_b \Rightarrow r, \sigma_2 \qquad \Delta(F, \iota) = \mathsf{condCat}(\mathsf{lv})}{\rho, \sigma \vdash_{\Delta, F} (c \mathbin{?} t \mathbin{:} e)^\iota \Rightarrow r, \sigma_2}\;\textsf{(E-Cond-Lval)}`
  -/
  | condLval {entry : FunEntry} {ρ : Env} {σ σ₁ σ₂ : Store} {c t e : Expr} {ι : Label}
      {rc r : Result} {b : Bool} :
      EvalExpr ct φ Δ entry ρ σ c (.res rc) σ₁ →
      rd σ₁ rc = .ok (.bool b) →
      EvalExpr ct φ Δ entry ρ σ₁ (if b then t else e) (.res r) σ₂ →
      Δ (entry.sig, ι) = some (.condCat .lv) →
      EvalExpr ct φ Δ entry ρ σ (.cond c t e ι) (.res r) σ₂

  /--
  $$`\dfrac{\rho, \sigma \vdash_{\Delta, F} c \Rightarrow r_c, \sigma_1 \qquad \mathrm{rd}(\sigma_1, r_c) = b \qquad \rho, \sigma_1 \vdash_{\Delta, F} e_b \Rightarrow r, \sigma_2 \qquad \Delta(F, \iota) = \mathsf{condCat}(\mathsf{pr}) \qquad \mathrm{rd}(\sigma_2, r) = v}{\rho, \sigma \vdash_{\Delta, F} (c \mathbin{?} t \mathbin{:} e)^\iota \Rightarrow \mathsf{val}\,v, \sigma_2}\;\textsf{(E-Cond-Prval)}`
  -/
  | condPrval {entry : FunEntry} {ρ : Env} {σ σ₁ σ₂ : Store} {c t e : Expr} {ι : Label}
      {rc r : Result} {b : Bool} {v : Val} :
      EvalExpr ct φ Δ entry ρ σ c (.res rc) σ₁ →
      rd σ₁ rc = .ok (.bool b) →
      EvalExpr ct φ Δ entry ρ σ₁ (if b then t else e) (.res r) σ₂ →
      Δ (entry.sig, ι) = some (.condCat .pr) →
      rd σ₂ r = .ok v →
      EvalExpr ct φ Δ entry ρ σ (.cond c t e ι) (.res (.val v)) σ₂

  /-- Error propagation from condition of conditional expression. -/
  | condErrC {entry : FunEntry} {ρ : Env} {σ σ₁ : Store} {c t e : Expr} {ι : Label} {ε : ErrKind} :
      EvalExpr ct φ Δ entry ρ σ c (.err ε) σ₁ →
      EvalExpr ct φ Δ entry ρ σ (.cond c t e ι) (.err ε) σ₁

  /-- Error propagation from {name}`rd` on condition of conditional expression. -/
  | condErrRdC {entry : FunEntry} {ρ : Env} {σ σ₁ : Store} {c t e : Expr} {ι : Label} {rc : Result} {ε : ErrKind} :
      EvalExpr ct φ Δ entry ρ σ c (.res rc) σ₁ →
      rd σ₁ rc = .err ε →
      EvalExpr ct φ Δ entry ρ σ (.cond c t e ι) (.err ε) σ₁

  /-- Error propagation from chosen branch of conditional expression. -/
  | condErrBranch {entry : FunEntry} {ρ : Env} {σ σ₁ σ₂ : Store} {c t e : Expr} {ι : Label}
      {rc : Result} {b : Bool} {ε : ErrKind} :
      EvalExpr ct φ Δ entry ρ σ c (.res rc) σ₁ →
      rd σ₁ rc = .ok (.bool b) →
      EvalExpr ct φ Δ entry ρ σ₁ (if b then t else e) (.err ε) σ₂ →
      EvalExpr ct φ Δ entry ρ σ (.cond c t e ι) (.err ε) σ₂

  /-- Error propagation from {name}`rd` on chosen prvalue branch of conditional expression. -/
  | condErrRdBranch {entry : FunEntry} {ρ : Env} {σ σ₁ σ₂ : Store} {c t e : Expr} {ι : Label}
      {rc r : Result} {b : Bool} {ε : ErrKind} :
      EvalExpr ct φ Δ entry ρ σ c (.res rc) σ₁ →
      rd σ₁ rc = .ok (.bool b) →
      EvalExpr ct φ Δ entry ρ σ₁ (if b then t else e) (.res r) σ₂ →
      Δ (entry.sig, ι) = some (.condCat .pr) →
      rd σ₂ r = .err ε →
      EvalExpr ct φ Δ entry ρ σ (.cond c t e ι) (.err ε) σ₂

  /--
  $$`\dfrac{\Delta(F, \iota) = \mathsf{fnCall}(F') \qquad \Phi(F') = E \qquad \rho, \sigma \vdash_{\Delta, F} \bar{e} : \mathrm{params}(E) \Rightarrow \bar{a}, \sigma_1 \qquad \sigma_1 \vdash_\Delta F'(\bar{a}) \Rightarrow o, \sigma_2}{\rho, \sigma \vdash_{\Delta, F} f(\bar{e})^\iota \Rightarrow o, \sigma_2}\;\textsf{(E-Call)}`
  -/
  | callOk {entry : FunEntry} {ρ : Env} {σ σ₁ σ₂ : Store} {f : String} {es : List Expr} {ι : Label}
      {sig : Sig} {fe : FunEntry} {args : List Result} {o : Outcome} :
      Δ (entry.sig, ι) = some (.fnCall sig) →
      φ.lookup sig = some fe →
      EvalArgs ct φ Δ entry ρ σ es fe.params (.ok args) σ₁ →
      Invoke ct φ Δ sig none args σ₁ o σ₂ →
      EvalExpr ct φ Δ entry ρ σ (.call f es ι) o σ₂

  /-- Error propagation from argument evaluation in a function call. -/
  | callErrArgs {entry : FunEntry} {ρ : Env} {σ σ₁ : Store} {f : String} {es : List Expr} {ι : Label}
      {sig : Sig} {fe : FunEntry} {ε : ErrKind} :
      Δ (entry.sig, ι) = some (.fnCall sig) →
      φ.lookup sig = some fe →
      EvalArgs ct φ Δ entry ρ σ es fe.params (.err ε) σ₁ →
      EvalExpr ct φ Δ entry ρ σ (.call f es ι) (.err ε) σ₁

  /--
  $$`\dfrac{\begin{array}{c} \Delta(F, \iota) = \mathsf{methodStatic}(S\mathtt{{:}{:}}m'(\bar{\upsilon})) \qquad \Phi(S\mathtt{{:}{:}}m'(\bar{\upsilon})) = E \\ \rho, \sigma \vdash_{\Delta, F} e \Rightarrow \mathsf{lval}\,\ell, \sigma_0 \qquad \rho, \sigma_0 \vdash_{\Delta, F} \bar{e} : \mathrm{params}(E) \Rightarrow \bar{a}, \sigma_1 \\ \sigma_1(\ell) = \mathsf{obj}\,D_0\,D\,\varphi\,\bar{g} \qquad S \in \mathrm{chain}(D) \qquad \sigma_1 \vdash_\Delta S\mathtt{{:}{:}}m'(\bar{\upsilon})(\ell, \bar{a}) \Rightarrow o, \sigma_2 \end{array}}{\rho, \sigma \vdash_{\Delta, F} e.m(\bar{e})^\iota \Rightarrow o, \sigma_2}\;\textsf{(Call-Static)}`
  -/
  | methodCallStatic {entry : FunEntry} {ρ : Env} {σ σ₀ σ₁ σ₂ : Store} {recv : Expr} {m : String} {es : List Expr} {ι : Label}
      {S D₀ D : ClassKey} {mn : MethodName} {ps : List ParamTy} {fe : FunEntry}
      {ℓ : Loc} {args : List Result} {ph : Phase} {fs : List (String × Loc)} {o : Outcome} :
      Δ (entry.sig, ι) = some (.methodStatic (.method S mn ps)) →
      φ.lookup (.method S mn ps) = some fe →
      EvalExpr ct φ Δ entry ρ σ recv (.res (.lval ℓ)) σ₀ →
      EvalArgs ct φ Δ entry ρ σ₀ es fe.params (.ok args) σ₁ →
      Store.lookup σ₁ ℓ = some (.obj D₀ D ph fs) →
      S ∈ ct.chain D →
      Invoke ct φ Δ (.method S mn ps) (some ℓ) args σ₁ o σ₂ →
      EvalExpr ct φ Δ entry ρ σ (.methodCall recv m es ι) o σ₂

  /--
  $$`\dfrac{\begin{array}{c} \Delta(F, \iota) = \mathsf{methodVirtual}(S\mathtt{{:}{:}}m'(\bar{\upsilon})) \qquad \Phi(S\mathtt{{:}{:}}m'(\bar{\upsilon})) = E \\ \rho, \sigma \vdash_{\Delta, F} e \Rightarrow \mathsf{lval}\,\ell, \sigma_0 \qquad \rho, \sigma_0 \vdash_{\Delta, F} \bar{e} : \mathrm{params}(E) \Rightarrow \bar{a}, \sigma_1 \\ \sigma_1(\ell) = \mathsf{obj}\,D_0\,D\,\varphi\,\bar{g} \qquad S \in \mathrm{chain}(D) \qquad V(D, m'(\bar{\upsilon})) = F' \qquad \sigma_1 \vdash_\Delta F'(\ell, \bar{a}) \Rightarrow o, \sigma_2 \end{array}}{\rho, \sigma \vdash_{\Delta, F} e.m(\bar{e})^\iota \Rightarrow o, \sigma_2}\;\textsf{(Call-Virtual)}`
  -/
  | methodCallVirtual {entry : FunEntry} {ρ : Env} {σ σ₀ σ₁ σ₂ : Store} {recv : Expr} {m : String} {es : List Expr} {ι : Label}
      {S D₀ D : ClassKey} {mn : MethodName} {ps : List ParamTy} {fe : FunEntry}
      {ℓ : Loc} {args : List Result} {ph : Phase} {fs : List (String × Loc)}
      {targetSig : Sig} {o : Outcome} :
      Δ (entry.sig, ι) = some (.methodVirtual (.method S mn ps)) →
      φ.lookup (.method S mn ps) = some fe →
      EvalExpr ct φ Δ entry ρ σ recv (.res (.lval ℓ)) σ₀ →
      EvalArgs ct φ Δ entry ρ σ₀ es fe.params (.ok args) σ₁ →
      Store.lookup σ₁ ℓ = some (.obj D₀ D ph fs) →
      S ∈ ct.chain D →
      ct.finalOverrider D mn ps = some targetSig →
      Invoke ct φ Δ targetSig (some ℓ) args σ₁ o σ₂ →
      EvalExpr ct φ Δ entry ρ σ (.methodCall recv m es ι) o σ₂

  /-- Error propagation from receiver of a method call. -/
  | methodCallErrRecv {entry : FunEntry} {ρ : Env} {σ σ₀ : Store} {recv : Expr} {m : String} {es : List Expr} {ι : Label}
      {res : Res} {sig : Sig} {S : ClassKey} {mn : MethodName} {ps : List ParamTy} {isV : Bool}
      {fe : FunEntry} {ε : ErrKind} :
      Δ (entry.sig, ι) = some res →
      decodeMethodRes res = some (sig, S, mn, ps, isV) →
      φ.lookup sig = some fe →
      EvalExpr ct φ Δ entry ρ σ recv (.err ε) σ₀ →
      EvalExpr ct φ Δ entry ρ σ (.methodCall recv m es ι) (.err ε) σ₀

  /-- Error propagation from argument list of a method call. -/
  | methodCallErrArgs {entry : FunEntry} {ρ : Env} {σ σ₀ σ₁ : Store} {recv : Expr} {m : String} {es : List Expr} {ι : Label}
      {res : Res} {sig : Sig} {S : ClassKey} {mn : MethodName} {ps : List ParamTy} {isV : Bool}
      {fe : FunEntry} {ℓ : Loc} {ε : ErrKind} :
      Δ (entry.sig, ι) = some res →
      decodeMethodRes res = some (sig, S, mn, ps, isV) →
      φ.lookup sig = some fe →
      EvalExpr ct φ Δ entry ρ σ recv (.res (.lval ℓ)) σ₀ →
      EvalArgs ct φ Δ entry ρ σ₀ es fe.params (.err ε) σ₁ →
      EvalExpr ct φ Δ entry ρ σ (.methodCall recv m es ι) (.err ε) σ₁

  /-- Trap when method receiver is no longer an object after argument evaluation ({lit}`[basic.life]` ¶6). -/
  | methodCallNotObj {entry : FunEntry} {ρ : Env} {σ σ₀ σ₁ : Store} {recv : Expr} {m : String} {es : List Expr} {ι : Label}
      {res : Res} {sig : Sig} {S : ClassKey} {mn : MethodName} {ps : List ParamTy} {isV : Bool}
      {fe : FunEntry} {ℓ : Loc} {args : List Result} :
      Δ (entry.sig, ι) = some res →
      decodeMethodRes res = some (sig, S, mn, ps, isV) →
      φ.lookup sig = some fe →
      EvalExpr ct φ Δ entry ρ σ recv (.res (.lval ℓ)) σ₀ →
      EvalArgs ct φ Δ entry ρ σ₀ es fe.params (.ok args) σ₁ →
      ¬ hasObj σ₁ ℓ →
      EvalExpr ct φ Δ entry ρ σ (.methodCall recv m es ι) (.err .notLiveObj) σ₁

  /-- Trap when method's declaring class is outside active cdtor chain ({lit}`[class.cdtor]` ¶3, ¶4). -/
  | methodCallCdtor {entry : FunEntry} {ρ : Env} {σ σ₀ σ₁ : Store} {recv : Expr} {m : String} {es : List Expr} {ι : Label}
      {res : Res} {sig : Sig} {S D₀ D : ClassKey} {mn : MethodName} {ps : List ParamTy} {isV : Bool}
      {fe : FunEntry} {ℓ : Loc} {args : List Result} {ph : Phase} {fs : List (String × Loc)} :
      Δ (entry.sig, ι) = some res →
      decodeMethodRes res = some (sig, S, mn, ps, isV) →
      φ.lookup sig = some fe →
      EvalExpr ct φ Δ entry ρ σ recv (.res (.lval ℓ)) σ₀ →
      EvalArgs ct φ Δ entry ρ σ₀ es fe.params (.ok args) σ₁ →
      Store.lookup σ₁ ℓ = some (.obj D₀ D ph fs) →
      S ∉ ct.chain D →
      EvalExpr ct φ Δ entry ρ σ (.methodCall recv m es ι) (.err .cdtorAccess) σ₁

  /--
  $$`\dfrac{\rho, \sigma \vdash_{\Delta, F} e \Rightarrow \mathsf{lval}\,\ell, \sigma_1 \qquad \sigma_1(\ell) = \mathsf{obj}\,D_0\,D\,\varphi\,\bar{g} \qquad g \in \mathrm{fields}(D) \qquad \bar{g}(g) = \ell_g}{\rho, \sigma \vdash_{\Delta, F} e.g \Rightarrow \mathsf{lval}\,\ell_g, \sigma_1}\;\textsf{(E-Field)}`
  -/
  | fieldOk {entry : FunEntry} {ρ : Env} {σ σ₁ : Store} {e : Expr} {g : String}
      {ℓ ℓ_g : Loc} {D₀ D : ClassKey} {ph : Phase} {fs : List (String × Loc)} :
      EvalExpr ct φ Δ entry ρ σ e (.res (.lval ℓ)) σ₁ →
      Store.lookup σ₁ ℓ = some (.obj D₀ D ph fs) →
      g ∈ (ct.fields D).map (·.1.name) →
      fieldLookup fs g = some ℓ_g →
      EvalExpr ct φ Δ entry ρ σ (.field e g) (.res (.lval ℓ_g)) σ₁

  /-- Error propagation from receiver of field access. -/
  | fieldErrE {entry : FunEntry} {ρ : Env} {σ σ₁ : Store} {e : Expr} {g : String} {ε : ErrKind} :
      EvalExpr ct φ Δ entry ρ σ e (.err ε) σ₁ →
      EvalExpr ct φ Δ entry ρ σ (.field e g) (.err ε) σ₁

  /-- Trap when field access receiver is not a live object in $`\sigma_1`. -/
  | fieldNotObj {entry : FunEntry} {ρ : Env} {σ σ₁ : Store} {e : Expr} {g : String} {ℓ : Loc} :
      EvalExpr ct φ Δ entry ρ σ e (.res (.lval ℓ)) σ₁ →
      ¬ hasObj σ₁ ℓ →
      EvalExpr ct φ Δ entry ρ σ (.field e g) (.err .notLiveObj) σ₁

  /-- Trap when field does not belong to current cdtor subobject $`D` ({lit}`[class.cdtor]` ¶3). -/
  | fieldCdtor {entry : FunEntry} {ρ : Env} {σ σ₁ : Store} {e : Expr} {g : String}
      {ℓ : Loc} {D₀ D : ClassKey} {ph : Phase} {fs : List (String × Loc)} :
      EvalExpr ct φ Δ entry ρ σ e (.res (.lval ℓ)) σ₁ →
      Store.lookup σ₁ ℓ = some (.obj D₀ D ph fs) →
      g ∉ (ct.fields D).map (·.1.name) →
      EvalExpr ct φ Δ entry ρ σ (.field e g) (.err .cdtorAccess) σ₁

  /--
  $$`\dfrac{\rho, \sigma \vdash_{\Delta, F} e \Rightarrow r, \sigma_1 \qquad \mathrm{rd}(\sigma_1, r) = \mathsf{ptr}\,\ell \qquad \sigma_1(\ell) = \mathsf{obj}\,D_0\,D\,\varphi\,\bar{g}}{\rho, \sigma \vdash_{\Delta, F} {*e} \Rightarrow \mathsf{lval}\,\ell, \sigma_1}\;\textsf{(E-Deref-Obj)}`
  -/
  | derefObj {entry : FunEntry} {ρ : Env} {σ σ₁ : Store} {e : Expr} {r : Result} {ℓ : Loc}
      {D₀ D : ClassKey} {ph : Phase} {fs : List (String × Loc)} :
      EvalExpr ct φ Δ entry ρ σ e (.res r) σ₁ →
      rd σ₁ r = .ok (.ptr ℓ) →
      Store.lookup σ₁ ℓ = some (.obj D₀ D ph fs) →
      EvalExpr ct φ Δ entry ρ σ (.deref e) (.res (.lval ℓ)) σ₁

  /--
  $$`\dfrac{\rho, \sigma \vdash_{\Delta, F} e \Rightarrow r, \sigma_1 \qquad \mathrm{rd}(\sigma_1, r) = \mathsf{ptr}\,\ell \qquad \sigma_1(\ell) = \mathsf{arr}\,(\ell_0 \mathbin{::} \bar{\ell})}{\rho, \sigma \vdash_{\Delta, F} {*e} \Rightarrow \mathsf{lval}\,\ell_0, \sigma_1}\;\textsf{(E-Deref-Arr)}`
  -/
  | derefArr {entry : FunEntry} {ρ : Env} {σ σ₁ : Store} {e : Expr} {r : Result} {ℓ ℓ₀ : Loc} {elems : Array Loc} :
      EvalExpr ct φ Δ entry ρ σ e (.res r) σ₁ →
      rd σ₁ r = .ok (.ptr ℓ) →
      Store.lookup σ₁ ℓ = some (.arr elems) →
      elems[0]? = some ℓ₀ →
      EvalExpr ct φ Δ entry ρ σ (.deref e) (.res (.lval ℓ₀)) σ₁

  /-- Trap on dereferencing a zero-length dynamic array. -/
  | derefEmptyArr {entry : FunEntry} {ρ : Env} {σ σ₁ : Store} {e : Expr} {r : Result} {ℓ : Loc} {elems : Array Loc} :
      EvalExpr ct φ Δ entry ρ σ e (.res r) σ₁ →
      rd σ₁ r = .ok (.ptr ℓ) →
      Store.lookup σ₁ ℓ = some (.arr elems) →
      elems[0]? = none →
      EvalExpr ct φ Δ entry ρ σ (.deref e) (.err .emptyArrayDeref) σ₁

  /-- Trap on dereferencing {lit}`nullptr`. -/
  | derefNull {entry : FunEntry} {ρ : Env} {σ σ₁ : Store} {e : Expr} {r : Result} :
      EvalExpr ct φ Δ entry ρ σ e (.res r) σ₁ →
      rd σ₁ r = .ok .null →
      EvalExpr ct φ Δ entry ρ σ (.deref e) (.err .nullDeref) σ₁

  /-- Trap on dereferencing a dangling pointer. -/
  | derefDangling {entry : FunEntry} {ρ : Env} {σ σ₁ : Store} {e : Expr} {r : Result} {ℓ : Loc} :
      EvalExpr ct φ Δ entry ρ σ e (.res r) σ₁ →
      rd σ₁ r = .ok (.ptr ℓ) →
      Store.lookup σ₁ ℓ = none →
      EvalExpr ct φ Δ entry ρ σ (.deref e) (.err .danglingLoc) σ₁

  /-- Error propagation from operand of dereference. -/
  | derefErrE {entry : FunEntry} {ρ : Env} {σ σ₁ : Store} {e : Expr} {ε : ErrKind} :
      EvalExpr ct φ Δ entry ρ σ e (.err ε) σ₁ →
      EvalExpr ct φ Δ entry ρ σ (.deref e) (.err ε) σ₁

  /-- Error propagation from {name}`rd` on operand of dereference. -/
  | derefErrRd {entry : FunEntry} {ρ : Env} {σ σ₁ : Store} {e : Expr} {r : Result} {ε : ErrKind} :
      EvalExpr ct φ Δ entry ρ σ e (.res r) σ₁ →
      rd σ₁ r = .err ε →
      EvalExpr ct φ Δ entry ρ σ (.deref e) (.err ε) σ₁

  /--
  $$`\dfrac{\begin{array}{c} \Delta(F, \iota) = \mathsf{builtinSub} \qquad \rho, \sigma \vdash_{\Delta, F} e_1 \Rightarrow r_1, \sigma_1 \qquad \mathrm{rd}(\sigma_1, r_1) = \mathsf{ptr}\,\ell \\ \rho, \sigma_1 \vdash_{\Delta, F} e_2 \Rightarrow r_2, \sigma_2 \qquad \mathrm{rd}(\sigma_2, r_2) = i \qquad \sigma_2(\ell) = \mathsf{arr}\,\bar{\ell} \qquad 0 \le i < |\bar{\ell}| \end{array}}{\rho, \sigma \vdash_{\Delta, F} e_1[e_2]^\iota \Rightarrow \mathsf{lval}\,\bar{\ell}[i], \sigma_2}\;\textsf{(E-Index-Builtin)}`
  -/
  | indexBuiltinOk {entry : FunEntry} {ρ : Env} {σ σ₁ σ₂ : Store} {e₁ e₂ : Expr} {ι : Label}
      {r₁ r₂ : Result} {ℓ : Loc} {i : Int} {elems : Array Loc} (hlo : 0 ≤ i) (hhi : i.toNat < elems.size) :
      Δ (entry.sig, ι) = some .builtinSub →
      EvalExpr ct φ Δ entry ρ σ e₁ (.res r₁) σ₁ →
      rd σ₁ r₁ = .ok (.ptr ℓ) →
      EvalExpr ct φ Δ entry ρ σ₁ e₂ (.res r₂) σ₂ →
      rd σ₂ r₂ = .ok (.int i) →
      Store.lookup σ₂ ℓ = some (.arr elems) →
      EvalExpr ct φ Δ entry ρ σ (.index e₁ e₂ ι) (.res (.lval elems[i.toNat])) σ₂

  /-- Trap on out-of-bounds built-in array subscript ({lit}`[expr.add]` ¶4). -/
  | indexBuiltinOOB {entry : FunEntry} {ρ : Env} {σ σ₁ σ₂ : Store} {e₁ e₂ : Expr} {ι : Label}
      {r₁ r₂ : Result} {ℓ : Loc} {i : Int} {elems : Array Loc} :
      Δ (entry.sig, ι) = some .builtinSub →
      EvalExpr ct φ Δ entry ρ σ e₁ (.res r₁) σ₁ →
      rd σ₁ r₁ = .ok (.ptr ℓ) →
      EvalExpr ct φ Δ entry ρ σ₁ e₂ (.res r₂) σ₂ →
      rd σ₂ r₂ = .ok (.int i) →
      Store.lookup σ₂ ℓ = some (.arr elems) →
      ¬ (0 ≤ i ∧ i.toNat < elems.size) →
      EvalExpr ct φ Δ entry ρ σ (.index e₁ e₂ ι) (.err .outOfBounds) σ₂

  /-- Trap on subscripting {lit}`nullptr`. -/
  | indexBuiltinNull {entry : FunEntry} {ρ : Env} {σ σ₁ σ₂ : Store} {e₁ e₂ : Expr} {ι : Label}
      {r₁ r₂ : Result} {i : Int} :
      Δ (entry.sig, ι) = some .builtinSub →
      EvalExpr ct φ Δ entry ρ σ e₁ (.res r₁) σ₁ →
      rd σ₁ r₁ = .ok .null →
      EvalExpr ct φ Δ entry ρ σ₁ e₂ (.res r₂) σ₂ →
      rd σ₂ r₂ = .ok (.int i) →
      EvalExpr ct φ Δ entry ρ σ (.index e₁ e₂ ι) (.err .nullDeref) σ₂

  /-- Trap on subscripting a dangling array pointer. -/
  | indexBuiltinDangling {entry : FunEntry} {ρ : Env} {σ σ₁ σ₂ : Store} {e₁ e₂ : Expr} {ι : Label}
      {r₁ r₂ : Result} {ℓ : Loc} {i : Int} :
      Δ (entry.sig, ι) = some .builtinSub →
      EvalExpr ct φ Δ entry ρ σ e₁ (.res r₁) σ₁ →
      rd σ₁ r₁ = .ok (.ptr ℓ) →
      EvalExpr ct φ Δ entry ρ σ₁ e₂ (.res r₂) σ₂ →
      rd σ₂ r₂ = .ok (.int i) →
      Store.lookup σ₂ ℓ = none →
      EvalExpr ct φ Δ entry ρ σ (.index e₁ e₂ ι) (.err .danglingLoc) σ₂

  /-- Error propagation from base operand of built-in subscript. -/
  | indexBuiltinErr1 {entry : FunEntry} {ρ : Env} {σ σ₁ : Store} {e₁ e₂ : Expr} {ι : Label} {ε : ErrKind} :
      Δ (entry.sig, ι) = some .builtinSub →
      EvalExpr ct φ Δ entry ρ σ e₁ (.err ε) σ₁ →
      EvalExpr ct φ Δ entry ρ σ (.index e₁ e₂ ι) (.err ε) σ₁

  /-- Error propagation from {name}`rd` on base operand of built-in subscript. -/
  | indexBuiltinErrRd1 {entry : FunEntry} {ρ : Env} {σ σ₁ : Store} {e₁ e₂ : Expr} {ι : Label} {r₁ : Result} {ε : ErrKind} :
      Δ (entry.sig, ι) = some .builtinSub →
      EvalExpr ct φ Δ entry ρ σ e₁ (.res r₁) σ₁ →
      rd σ₁ r₁ = .err ε →
      EvalExpr ct φ Δ entry ρ σ (.index e₁ e₂ ι) (.err ε) σ₁

  /-- Error propagation from index operand of built-in subscript. -/
  | indexBuiltinErr2 {entry : FunEntry} {ρ : Env} {σ σ₁ σ₂ : Store} {e₁ e₂ : Expr} {ι : Label}
      {r₁ : Result} {v₁ : Val} {ε : ErrKind} :
      Δ (entry.sig, ι) = some .builtinSub →
      EvalExpr ct φ Δ entry ρ σ e₁ (.res r₁) σ₁ →
      rd σ₁ r₁ = .ok v₁ →
      EvalExpr ct φ Δ entry ρ σ₁ e₂ (.err ε) σ₂ →
      EvalExpr ct φ Δ entry ρ σ (.index e₁ e₂ ι) (.err ε) σ₂

  /-- Error propagation from {name}`rd` on index operand of built-in subscript. -/
  | indexBuiltinErrRd2 {entry : FunEntry} {ρ : Env} {σ σ₁ σ₂ : Store} {e₁ e₂ : Expr} {ι : Label}
      {r₁ r₂ : Result} {v₁ : Val} {ε : ErrKind} :
      Δ (entry.sig, ι) = some .builtinSub →
      EvalExpr ct φ Δ entry ρ σ e₁ (.res r₁) σ₁ →
      rd σ₁ r₁ = .ok v₁ →
      EvalExpr ct φ Δ entry ρ σ₁ e₂ (.res r₂) σ₂ →
      rd σ₂ r₂ = .err ε →
      EvalExpr ct φ Δ entry ρ σ (.index e₁ e₂ ι) (.err ε) σ₂

  /--
  $$`\dfrac{\begin{array}{c} \Delta(F, \iota) = \mathsf{subMember}(S\mathtt{{:}{:}operator[]}(\bar{\upsilon})) \qquad \Phi(S\mathtt{{:}{:}operator[]}(\bar{\upsilon})) = E \qquad \mathrm{params}(E) = [\pi] \\ \rho, \sigma \vdash_{\Delta, F} e_1 \Rightarrow \mathsf{lval}\,\ell, \sigma_0 \qquad \rho, \sigma_0 \vdash_{\Delta, F} e_2 \Rightarrow r_2, \sigma_1 \qquad \mathrm{adaptArg}(\sigma_1, \pi, r_2) = a \\ \sigma_1(\ell) = \mathsf{obj}\,D_0\,D\,\varphi\,\bar{g} \qquad S \in \mathrm{chain}(D) \qquad \sigma_1 \vdash_\Delta S\mathtt{{:}{:}operator[]}(\bar{\upsilon})(\ell, [a]) \Rightarrow o, \sigma_2 \end{array}}{\rho, \sigma \vdash_{\Delta, F} e_1[e_2]^\iota \Rightarrow o, \sigma_2}\;\textsf{(E-Index-Member)}`
  -/
  | indexMemberOk {entry : FunEntry} {ρ : Env} {σ σ₀ σ₁ σ₂ : Store} {e₁ e₂ : Expr} {ι : Label}
      {S D₀ D : ClassKey} {ps : List ParamTy} {fe : FunEntry} {p : Param}
      {ℓ : Loc} {r₂ a : Result} {ph : Phase} {fs : List (String × Loc)} {o : Outcome} :
      Δ (entry.sig, ι) = some (.subMember (.method S .index ps)) →
      φ.lookup (.method S .index ps) = some fe →
      fe.params = [p] →
      EvalExpr ct φ Δ entry ρ σ e₁ (.res (.lval ℓ)) σ₀ →
      EvalExpr ct φ Δ entry ρ σ₀ e₂ (.res r₂) σ₁ →
      adaptArg σ₁ p.pty.byRef r₂ = .ok a →
      Store.lookup σ₁ ℓ = some (.obj D₀ D ph fs) →
      S ∈ ct.chain D →
      Invoke ct φ Δ (.method S .index ps) (some ℓ) [a] σ₁ o σ₂ →
      EvalExpr ct φ Δ entry ρ σ (.index e₁ e₂ ι) o σ₂

  /-- Error propagation from receiver of {lit}`operator[]`. -/
  | indexMemberErr1 {entry : FunEntry} {ρ : Env} {σ σ₁ : Store} {e₁ e₂ : Expr} {ι : Label}
      {S : ClassKey} {ps : List ParamTy} {fe : FunEntry} {p : Param} {ε : ErrKind} :
      Δ (entry.sig, ι) = some (.subMember (.method S .index ps)) →
      φ.lookup (.method S .index ps) = some fe →
      fe.params = [p] →
      EvalExpr ct φ Δ entry ρ σ e₁ (.err ε) σ₁ →
      EvalExpr ct φ Δ entry ρ σ (.index e₁ e₂ ι) (.err ε) σ₁

  /-- Error propagation from index operand of {lit}`operator[]`. -/
  | indexMemberErr2 {entry : FunEntry} {ρ : Env} {σ σ₀ σ₁ : Store} {e₁ e₂ : Expr} {ι : Label}
      {S : ClassKey} {ps : List ParamTy} {fe : FunEntry} {p : Param} {ℓ : Loc} {ε : ErrKind} :
      Δ (entry.sig, ι) = some (.subMember (.method S .index ps)) →
      φ.lookup (.method S .index ps) = some fe →
      fe.params = [p] →
      EvalExpr ct φ Δ entry ρ σ e₁ (.res (.lval ℓ)) σ₀ →
      EvalExpr ct φ Δ entry ρ σ₀ e₂ (.err ε) σ₁ →
      EvalExpr ct φ Δ entry ρ σ (.index e₁ e₂ ι) (.err ε) σ₁

  /-- Error during argument adaptation on index operand of {lit}`operator[]`. -/
  | indexMemberErrArg {entry : FunEntry} {ρ : Env} {σ σ₀ σ₁ : Store} {e₁ e₂ : Expr} {ι : Label}
      {S : ClassKey} {ps : List ParamTy} {fe : FunEntry} {p : Param} {ℓ : Loc} {r₂ : Result} {ε : ErrKind} :
      Δ (entry.sig, ι) = some (.subMember (.method S .index ps)) →
      φ.lookup (.method S .index ps) = some fe →
      fe.params = [p] →
      EvalExpr ct φ Δ entry ρ σ e₁ (.res (.lval ℓ)) σ₀ →
      EvalExpr ct φ Δ entry ρ σ₀ e₂ (.res r₂) σ₁ →
      adaptArg σ₁ p.pty.byRef r₂ = .err ε →
      EvalExpr ct φ Δ entry ρ σ (.index e₁ e₂ ι) (.err ε) σ₁

  /-- Trap when {lit}`operator[]` receiver is no longer an object after index evaluation. -/
  | indexMemberNotObj {entry : FunEntry} {ρ : Env} {σ σ₀ σ₁ : Store} {e₁ e₂ : Expr} {ι : Label}
      {S : ClassKey} {ps : List ParamTy} {fe : FunEntry} {p : Param} {ℓ : Loc} {r₂ a : Result} :
      Δ (entry.sig, ι) = some (.subMember (.method S .index ps)) →
      φ.lookup (.method S .index ps) = some fe →
      fe.params = [p] →
      EvalExpr ct φ Δ entry ρ σ e₁ (.res (.lval ℓ)) σ₀ →
      EvalExpr ct φ Δ entry ρ σ₀ e₂ (.res r₂) σ₁ →
      adaptArg σ₁ p.pty.byRef r₂ = .ok a →
      ¬ hasObj σ₁ ℓ →
      EvalExpr ct φ Δ entry ρ σ (.index e₁ e₂ ι) (.err .notLiveObj) σ₁

  /-- Trap when {lit}`operator[]` declaring class is outside active cdtor chain. -/
  | indexMemberCdtor {entry : FunEntry} {ρ : Env} {σ σ₀ σ₁ : Store} {e₁ e₂ : Expr} {ι : Label}
      {S D₀ D : ClassKey} {ps : List ParamTy} {fe : FunEntry} {p : Param}
      {ℓ : Loc} {r₂ a : Result} {ph : Phase} {fs : List (String × Loc)} :
      Δ (entry.sig, ι) = some (.subMember (.method S .index ps)) →
      φ.lookup (.method S .index ps) = some fe →
      fe.params = [p] →
      EvalExpr ct φ Δ entry ρ σ e₁ (.res (.lval ℓ)) σ₀ →
      EvalExpr ct φ Δ entry ρ σ₀ e₂ (.res r₂) σ₁ →
      adaptArg σ₁ p.pty.byRef r₂ = .ok a →
      Store.lookup σ₁ ℓ = some (.obj D₀ D ph fs) →
      S ∉ ct.chain D →
      EvalExpr ct φ Δ entry ρ σ (.index e₁ e₂ ι) (.err .cdtorAccess) σ₁

  /--
  $$`\dfrac{\begin{array}{c} \Delta(F, \iota) = \mathsf{newObj}(D) \qquad \mathrm{effectiveCtor}(D) = \mathit{ctor} \qquad \rho, \sigma \vdash_{\Delta, F} \bar{e} : \mathrm{params}(\mathit{ctor}) \Rightarrow \bar{a}, \sigma_1 \\ \mathrm{reverse}(\mathrm{chain}(D)) = C_1 \mathbin{::} \bar{C} \qquad \mathrm{allocFields}(\sigma_1, \mathrm{init}(D)) = (\bar{g}, \sigma_2) \\ (\ell, \sigma_3) = \mathrm{alloc}(\sigma_2, \mathsf{obj}\,D\,C_1\,\mathsf{constructing}\,\bar{g}) \qquad \sigma_3 \vdash_\Delta \mathrm{ctors}(C_1 \mathbin{::} \bar{C}, \mathrm{paramTys}(\mathit{ctor}), \ell, \bar{a}) \Rightarrow r, \sigma_4 \end{array}}{\rho, \sigma \vdash_{\Delta, F} (\mathtt{new}\ \tau(\bar{e}))^\iota \Rightarrow \mathsf{val}\,(\mathsf{ptr}\,\ell), \sigma_4[\ell \mapsto \mathsf{obj}\,D\,D\,\mathsf{live}\,\bar{g}]}\;\textsf{(E-New-Obj)}`
  -/
  | newObjOk {entry : FunEntry} {ρ : Env} {σ σ₁ σ₂ σ₃ σ₄ : Store} {ty : Ty} {es : List Expr} {ι : Label}
      {D C₁ : ClassKey} {rest : List ClassKey} {ctor : CtorInfo} {args : List Result}
      {fs : List (String × Loc)} {ℓ : Loc} {r : Result} :
      Δ (entry.sig, ι) = some (.newObj D) →
      ct.effectiveCtor D = some ctor →
      EvalArgs ct φ Δ entry ρ σ es ctor.params (.ok args) σ₁ →
      (ct.chain D).reverse = C₁ :: rest →
      allocFields σ₁ (ct.init D) = (fs, σ₂) →
      Store.alloc σ₂ (.obj D C₁ .constructing fs) = (ℓ, σ₃) →
      RunCtors ct φ Δ (C₁ :: rest) ctor.paramTys ℓ args σ₃ (.res r) σ₄ →
      EvalExpr ct φ Δ entry ρ σ (.newObj ty es ι) (.res (.val (.ptr ℓ)))
        (Store.update σ₄ ℓ (.obj D D .live fs))

  /-- Error propagation from constructor arguments in {lit}`new τ(ē)`. -/
  | newObjErrArgs {entry : FunEntry} {ρ : Env} {σ σ₁ : Store} {ty : Ty} {es : List Expr} {ι : Label}
      {D : ClassKey} {ctor : CtorInfo} {ε : ErrKind} :
      Δ (entry.sig, ι) = some (.newObj D) →
      ct.effectiveCtor D = some ctor →
      EvalArgs ct φ Δ entry ρ σ es ctor.params (.err ε) σ₁ →
      EvalExpr ct φ Δ entry ρ σ (.newObj ty es ι) (.err ε) σ₁

  /-- Error propagation from a constructor body during {lit}`new τ(ē)`. -/
  | newObjErrCtor {entry : FunEntry} {ρ : Env} {σ σ₁ σ₂ σ₃ σ₄ : Store} {ty : Ty} {es : List Expr} {ι : Label}
      {D C₁ : ClassKey} {rest : List ClassKey} {ctor : CtorInfo} {args : List Result}
      {fs : List (String × Loc)} {ℓ : Loc} {ε : ErrKind} :
      Δ (entry.sig, ι) = some (.newObj D) →
      ct.effectiveCtor D = some ctor →
      EvalArgs ct φ Δ entry ρ σ es ctor.params (.ok args) σ₁ →
      (ct.chain D).reverse = C₁ :: rest →
      allocFields σ₁ (ct.init D) = (fs, σ₂) →
      Store.alloc σ₂ (.obj D C₁ .constructing fs) = (ℓ, σ₃) →
      RunCtors ct φ Δ (C₁ :: rest) ctor.paramTys ℓ args σ₃ (.err ε) σ₄ →
      EvalExpr ct φ Δ entry ρ σ (.newObj ty es ι) (.err ε) σ₄

  /--
  $$`\dfrac{\begin{array}{c} \Delta(F, \iota) = \mathsf{newArr}(v_0) \qquad \rho, \sigma \vdash_{\Delta, F} e \Rightarrow r, \sigma_1 \qquad \mathrm{rd}(\sigma_1, r) = z \qquad 0 \le z \\ \mathrm{allocArrayElems}(\sigma_1, v_0, z) = (\bar{\ell}, \sigma_2) \qquad (\ell, \sigma_3) = \mathrm{alloc}(\sigma_2, \mathsf{arr}\,\bar{\ell}) \end{array}}{\rho, \sigma \vdash_{\Delta, F} (\mathtt{new}\ \tau[e]())^\iota \Rightarrow \mathsf{val}\,(\mathsf{ptr}\,\ell), \sigma_3}\;\textsf{(E-New-Arr)}`
  -/
  | newArrOk {entry : FunEntry} {ρ : Env} {σ σ₁ σ₂ σ₃ : Store} {ty : Ty} {e : Expr} {ι : Label}
      {iv : InitVal} {r : Result} {z : Int} {elems : Array Loc} {ℓ : Loc} :
      Δ (entry.sig, ι) = some (.newArr iv) →
      EvalExpr ct φ Δ entry ρ σ e (.res r) σ₁ →
      rd σ₁ r = .ok (.int z) →
      0 ≤ z →
      allocArrayElems σ₁ iv z.toNat = (elems, σ₂) →
      Store.alloc σ₂ (.arr elems) = (ℓ, σ₃) →
      EvalExpr ct φ Δ entry ρ σ (.newArr ty e ι) (.res (.val (.ptr ℓ))) σ₃

  /-- Trap on negative dynamic array size. -/
  | newArrNeg {entry : FunEntry} {ρ : Env} {σ σ₁ : Store} {ty : Ty} {e : Expr} {ι : Label}
      {iv : InitVal} {r : Result} {z : Int} :
      Δ (entry.sig, ι) = some (.newArr iv) →
      EvalExpr ct φ Δ entry ρ σ e (.res r) σ₁ →
      rd σ₁ r = .ok (.int z) →
      z < 0 →
      EvalExpr ct φ Δ entry ρ σ (.newArr ty e ι) (.err .negativeArraySize) σ₁

  /-- Error propagation from size expression of {lit}`new τ[e]()`. -/
  | newArrErrE {entry : FunEntry} {ρ : Env} {σ σ₁ : Store} {ty : Ty} {e : Expr} {ι : Label}
      {iv : InitVal} {ε : ErrKind} :
      Δ (entry.sig, ι) = some (.newArr iv) →
      EvalExpr ct φ Δ entry ρ σ e (.err ε) σ₁ →
      EvalExpr ct φ Δ entry ρ σ (.newArr ty e ι) (.err ε) σ₁

  /-- Error propagation from {name}`rd` on size expression of {lit}`new τ[e]()`. -/
  | newArrErrRd {entry : FunEntry} {ρ : Env} {σ σ₁ : Store} {ty : Ty} {e : Expr} {ι : Label}
      {iv : InitVal} {r : Result} {ε : ErrKind} :
      Δ (entry.sig, ι) = some (.newArr iv) →
      EvalExpr ct φ Δ entry ρ σ e (.res r) σ₁ →
      rd σ₁ r = .err ε →
      EvalExpr ct φ Δ entry ρ σ (.newArr ty e ι) (.err ε) σ₁

/-- Argument list evaluation judgment
$`\rho, \sigma \vdash_{\Delta, F} \bar{e} : \bar{\pi} \Rightarrow \bar{a}, \sigma'`. -/
inductive EvalArgs (ct : ClassTable) (φ : FunTable) (Δ : Delta) :
    FunEntry → Env → Store → List Expr → List Param → ArgsOutcome → Store → Prop where

  /--
  $$`\dfrac{}{\rho, \sigma \vdash_{\Delta, F} [] : [] \Rightarrow [], \sigma}\;\textsf{(E-Args-Nil)}`
  -/
  | nil {entry : FunEntry} {ρ : Env} {σ : Store} :
      EvalArgs ct φ Δ entry ρ σ [] [] (.ok []) σ

  /--
  $$`\dfrac{\rho, \sigma \vdash_{\Delta, F} e \Rightarrow r, \sigma_1 \qquad \mathrm{adaptArg}(\sigma_1, \pi, r) = a \qquad \rho, \sigma_1 \vdash_{\Delta, F} \bar{e} : \bar{\pi} \Rightarrow \bar{a}, \sigma_2}{\rho, \sigma \vdash_{\Delta, F} (e \mathbin{::} \bar{e}) : (\pi \mathbin{::} \bar{\pi}) \Rightarrow (a \mathbin{::} \bar{a}), \sigma_2}\;\textsf{(E-Args-Cons)}`
  -/
  | consOk {entry : FunEntry} {ρ : Env} {σ σ₁ σ₂ : Store} {e : Expr} {es : List Expr}
      {p : Param} {ps : List Param} {r a : Result} {rest : List Result} :
      EvalExpr ct φ Δ entry ρ σ e (.res r) σ₁ →
      adaptArg σ₁ p.pty.byRef r = .ok a →
      EvalArgs ct φ Δ entry ρ σ₁ es ps (.ok rest) σ₂ →
      EvalArgs ct φ Δ entry ρ σ (e :: es) (p :: ps) (.ok (a :: rest)) σ₂

  /-- Error propagation from head argument expression. -/
  | consErrE {entry : FunEntry} {ρ : Env} {σ σ₁ : Store} {e : Expr} {es : List Expr}
      {p : Param} {ps : List Param} {ε : ErrKind} :
      EvalExpr ct φ Δ entry ρ σ e (.err ε) σ₁ →
      EvalArgs ct φ Δ entry ρ σ (e :: es) (p :: ps) (.err ε) σ₁

  /-- Error propagation from adapting head argument (indeterminate read or dangling reference). -/
  | consErrAdapt {entry : FunEntry} {ρ : Env} {σ σ₁ : Store} {e : Expr} {es : List Expr}
      {p : Param} {ps : List Param} {r : Result} {ε : ErrKind} :
      EvalExpr ct φ Δ entry ρ σ e (.res r) σ₁ →
      adaptArg σ₁ p.pty.byRef r = .err ε →
      EvalArgs ct φ Δ entry ρ σ (e :: es) (p :: ps) (.err ε) σ₁

  /-- Error propagation from tail arguments. -/
  | consErrRest {entry : FunEntry} {ρ : Env} {σ σ₁ σ₂ : Store} {e : Expr} {es : List Expr}
      {p : Param} {ps : List Param} {r a : Result} {ε : ErrKind} :
      EvalExpr ct φ Δ entry ρ σ e (.res r) σ₁ →
      adaptArg σ₁ p.pty.byRef r = .ok a →
      EvalArgs ct φ Δ entry ρ σ₁ es ps (.err ε) σ₂ →
      EvalArgs ct φ Δ entry ρ σ (e :: es) (p :: ps) (.err ε) σ₂

/-- Command evaluation judgment
$`\rho, \sigma \vdash_{\Delta, F} c \Rightarrow \mathit{ctrl}, \rho', \sigma', L`. -/
inductive EvalCmd (ct : ClassTable) (φ : FunTable) (Δ : Delta) :
    FunEntry → Env → Store → Cmd → Ctrl → Env → Store → List Loc → Prop where

  /--
  $$`\dfrac{\rho, \sigma \vdash_{\Delta, F} \bar{c} \Rightarrow^* \mathsf{normal}, \rho_1, \sigma_1, L_{\mathrm{blk}}}{\rho, \sigma \vdash_{\Delta, F} \{\, \bar{c} \,\} \Rightarrow \mathsf{normal}, \rho, \sigma_1 \setminus L_{\mathrm{blk}}, []}\;\textsf{(E-Block-Normal)}`
  -/
  | blockNormal {entry : FunEntry} {ρ ρ₁ : Env} {σ σ₁ : Store} {cs : List Cmd} {L : List Loc} :
      EvalCmds ct φ Δ entry ρ σ cs .normal ρ₁ σ₁ L →
      EvalCmd ct φ Δ entry ρ σ (.block cs) .normal ρ (Store.free σ₁ L) []

  /--
  $$`\dfrac{\rho, \sigma \vdash_{\Delta, F} \bar{c} \Rightarrow^* \mathsf{ret}\,r, \rho_1, \sigma_1, L_{\mathrm{blk}}}{\rho, \sigma \vdash_{\Delta, F} \{\, \bar{c} \,\} \Rightarrow \mathsf{ret}\,r, \rho, \sigma_1 \setminus L_{\mathrm{blk}}, []}\;\textsf{(E-Block-Ret)}`
  -/
  | blockRet {entry : FunEntry} {ρ ρ₁ : Env} {σ σ₁ : Store} {cs : List Cmd} {r : Result} {L : List Loc} :
      EvalCmds ct φ Δ entry ρ σ cs (.ret r) ρ₁ σ₁ L →
      EvalCmd ct φ Δ entry ρ σ (.block cs) (.ret r) ρ (Store.free σ₁ L) []

  /-- Error propagation from a block. -/
  | blockErr {entry : FunEntry} {ρ ρ₁ : Env} {σ σ₁ : Store} {cs : List Cmd} {ε : ErrKind} {L : List Loc} :
      EvalCmds ct φ Δ entry ρ σ cs (.err ε) ρ₁ σ₁ L →
      EvalCmd ct φ Δ entry ρ σ (.block cs) (.err ε) ρ σ₁ []

  /--
  $$`\dfrac{\rho, \sigma \vdash_{\Delta, F} c \Rightarrow r_c, \sigma_1 \qquad \mathrm{rd}(\sigma_1, r_c) = b \qquad \rho, \sigma_1 \vdash_{\Delta, F} \bar{c}_b \Rightarrow^* \mathsf{normal}, \rho_2, \sigma_2, L}{\rho, \sigma \vdash_{\Delta, F} \mathtt{if}\ (c)\ \{\, t \,\}\ \mathtt{else}\ \{\, e \,\} \Rightarrow \mathsf{normal}, \rho, \sigma_2 \setminus L, []}\;\textsf{(E-If-Normal)}`
  -/
  | iteNormal {entry : FunEntry} {ρ ρ₂ : Env} {σ σ₁ σ₂ : Store} {c : Expr} {t e : List Cmd}
      {rc : Result} {b : Bool} {L : List Loc} :
      EvalExpr ct φ Δ entry ρ σ c (.res rc) σ₁ →
      rd σ₁ rc = .ok (.bool b) →
      EvalCmds ct φ Δ entry ρ σ₁ (if b then t else e) .normal ρ₂ σ₂ L →
      EvalCmd ct φ Δ entry ρ σ (.ite c t e) .normal ρ (Store.free σ₂ L) []

  /-- Early return from chosen branch of {lit}`if/else`. -/
  | iteRet {entry : FunEntry} {ρ ρ₂ : Env} {σ σ₁ σ₂ : Store} {c : Expr} {t e : List Cmd}
      {rc r : Result} {b : Bool} {L : List Loc} :
      EvalExpr ct φ Δ entry ρ σ c (.res rc) σ₁ →
      rd σ₁ rc = .ok (.bool b) →
      EvalCmds ct φ Δ entry ρ σ₁ (if b then t else e) (.ret r) ρ₂ σ₂ L →
      EvalCmd ct φ Δ entry ρ σ (.ite c t e) (.ret r) ρ (Store.free σ₂ L) []

  /-- Error propagation from chosen branch of {lit}`if/else`. -/
  | iteErrBranch {entry : FunEntry} {ρ ρ₂ : Env} {σ σ₁ σ₂ : Store} {c : Expr} {t e : List Cmd}
      {rc : Result} {b : Bool} {ε : ErrKind} {L : List Loc} :
      EvalExpr ct φ Δ entry ρ σ c (.res rc) σ₁ →
      rd σ₁ rc = .ok (.bool b) →
      EvalCmds ct φ Δ entry ρ σ₁ (if b then t else e) (.err ε) ρ₂ σ₂ L →
      EvalCmd ct φ Δ entry ρ σ (.ite c t e) (.err ε) ρ σ₂ []

  /-- Error propagation from condition of {lit}`if/else`. -/
  | iteErrC {entry : FunEntry} {ρ : Env} {σ σ₁ : Store} {c : Expr} {t e : List Cmd} {ε : ErrKind} :
      EvalExpr ct φ Δ entry ρ σ c (.err ε) σ₁ →
      EvalCmd ct φ Δ entry ρ σ (.ite c t e) (.err ε) ρ σ₁ []

  /-- Error propagation from {name}`rd` on condition of {lit}`if/else`. -/
  | iteErrRdC {entry : FunEntry} {ρ : Env} {σ σ₁ : Store} {c : Expr} {t e : List Cmd} {rc : Result} {ε : ErrKind} :
      EvalExpr ct φ Δ entry ρ σ c (.res rc) σ₁ →
      rd σ₁ rc = .err ε →
      EvalCmd ct φ Δ entry ρ σ (.ite c t e) (.err ε) ρ σ₁ []

  /--
  $$`\dfrac{\rho, \sigma \vdash_{\Delta, F} c \Rightarrow r_c, \sigma_1 \qquad \mathrm{rd}(\sigma_1, r_c) = \mathsf{false}}{\rho, \sigma \vdash_{\Delta, F} \mathtt{while}\ (c)\ \{\, \bar{c} \,\} \Rightarrow \mathsf{normal}, \rho, \sigma_1, []}\;\textsf{(E-While-False)}`
  -/
  | whileFalse {entry : FunEntry} {ρ : Env} {σ σ₁ : Store} {c : Expr} {body : List Cmd} {rc : Result} :
      EvalExpr ct φ Δ entry ρ σ c (.res rc) σ₁ →
      rd σ₁ rc = .ok (.bool false) →
      EvalCmd ct φ Δ entry ρ σ (.while c body) .normal ρ σ₁ []

  /--
  $$`\dfrac{\begin{array}{c} \rho, \sigma \vdash_{\Delta, F} c \Rightarrow r_c, \sigma_1 \qquad \mathrm{rd}(\sigma_1, r_c) = \mathsf{true} \\ \rho, \sigma_1 \vdash_{\Delta, F} \bar{c} \Rightarrow^* \mathsf{normal}, \rho_2, \sigma_2, L \qquad \rho, \sigma_2 \setminus L \vdash_{\Delta, F} \mathtt{while}\ (c)\ \{\, \bar{c} \,\} \Rightarrow \mathit{ctrl}, \rho, \sigma_3, [] \end{array}}{\rho, \sigma \vdash_{\Delta, F} \mathtt{while}\ (c)\ \{\, \bar{c} \,\} \Rightarrow \mathit{ctrl}, \rho, \sigma_3, []}\;\textsf{(E-While-True)}`
  -/
  | whileTrueNormal {entry : FunEntry} {ρ ρ₂ : Env} {σ σ₁ σ₂ σ₃ : Store} {c : Expr} {body : List Cmd}
      {rc : Result} {L : List Loc} {ctrl : Ctrl} :
      EvalExpr ct φ Δ entry ρ σ c (.res rc) σ₁ →
      rd σ₁ rc = .ok (.bool true) →
      EvalCmds ct φ Δ entry ρ σ₁ body .normal ρ₂ σ₂ L →
      EvalCmd ct φ Δ entry ρ (Store.free σ₂ L) (.while c body) ctrl ρ σ₃ [] →
      EvalCmd ct φ Δ entry ρ σ (.while c body) ctrl ρ σ₃ []

  /-- Early return from loop body of {lit}`while`. -/
  | whileTrueRet {entry : FunEntry} {ρ ρ₂ : Env} {σ σ₁ σ₂ : Store} {c : Expr} {body : List Cmd}
      {rc r : Result} {L : List Loc} :
      EvalExpr ct φ Δ entry ρ σ c (.res rc) σ₁ →
      rd σ₁ rc = .ok (.bool true) →
      EvalCmds ct φ Δ entry ρ σ₁ body (.ret r) ρ₂ σ₂ L →
      EvalCmd ct φ Δ entry ρ σ (.while c body) (.ret r) ρ (Store.free σ₂ L) []

  /-- Error propagation from loop body of {lit}`while`. -/
  | whileTrueErr {entry : FunEntry} {ρ ρ₂ : Env} {σ σ₁ σ₂ : Store} {c : Expr} {body : List Cmd}
      {rc : Result} {ε : ErrKind} {L : List Loc} :
      EvalExpr ct φ Δ entry ρ σ c (.res rc) σ₁ →
      rd σ₁ rc = .ok (.bool true) →
      EvalCmds ct φ Δ entry ρ σ₁ body (.err ε) ρ₂ σ₂ L →
      EvalCmd ct φ Δ entry ρ σ (.while c body) (.err ε) ρ σ₂ []

  /-- Error propagation from condition of {lit}`while`. -/
  | whileErrC {entry : FunEntry} {ρ : Env} {σ σ₁ : Store} {c : Expr} {body : List Cmd} {ε : ErrKind} :
      EvalExpr ct φ Δ entry ρ σ c (.err ε) σ₁ →
      EvalCmd ct φ Δ entry ρ σ (.while c body) (.err ε) ρ σ₁ []

  /-- Error propagation from {name}`rd` on condition of {lit}`while`. -/
  | whileErrRdC {entry : FunEntry} {ρ : Env} {σ σ₁ : Store} {c : Expr} {body : List Cmd} {rc : Result} {ε : ErrKind} :
      EvalExpr ct φ Δ entry ρ σ c (.res rc) σ₁ →
      rd σ₁ rc = .err ε →
      EvalCmd ct φ Δ entry ρ σ (.while c body) (.err ε) ρ σ₁ []

  /--
  $$`\dfrac{\mathrm{ret}(F) = \mathsf{void}}{\rho, \sigma \vdash_{\Delta, F} \mathtt{return} \Rightarrow \mathsf{ret}\,(\mathsf{val}\,\mathsf{unit}), \rho, \sigma, []}\;\textsf{(Return-Void)}`
  -/
  | retVoid {entry : FunEntry} {ρ : Env} {σ : Store} :
      entry.ret = ⟨.void, false⟩ →
      EvalCmd ct φ Δ entry ρ σ .retVoid (.ret (.val .unit)) ρ σ []

  /--
  $$`\dfrac{\neg\mathrm{byRef}(\mathrm{ret}(F)) \qquad \rho, \sigma \vdash_{\Delta, F} e \Rightarrow r, \sigma_1 \qquad \mathrm{rd}(\sigma_1, r) = v}{\rho, \sigma \vdash_{\Delta, F} \mathtt{return}\ e \Rightarrow \mathsf{ret}\,(\mathsf{val}\,v), \rho, \sigma_1, []}\;\textsf{(Return)}`
  -/
  | retValOk {entry : FunEntry} {ρ : Env} {σ σ₁ : Store} {e : Expr} {r : Result} {v : Val} :
      entry.ret.byRef = false →
      EvalExpr ct φ Δ entry ρ σ e (.res r) σ₁ →
      rd σ₁ r = .ok v →
      EvalCmd ct φ Δ entry ρ σ (.ret e) (.ret (.val v)) ρ σ₁ []

  /-- Error propagation from operand of value {lit}`return e`. -/
  | retValErrE {entry : FunEntry} {ρ : Env} {σ σ₁ : Store} {e : Expr} {ε : ErrKind} :
      entry.ret.byRef = false →
      EvalExpr ct φ Δ entry ρ σ e (.err ε) σ₁ →
      EvalCmd ct φ Δ entry ρ σ (.ret e) (.err ε) ρ σ₁ []

  /-- Error propagation from {name}`rd` on operand of value {lit}`return e`. -/
  | retValErrRd {entry : FunEntry} {ρ : Env} {σ σ₁ : Store} {e : Expr} {r : Result} {ε : ErrKind} :
      entry.ret.byRef = false →
      EvalExpr ct φ Δ entry ρ σ e (.res r) σ₁ →
      rd σ₁ r = .err ε →
      EvalCmd ct φ Δ entry ρ σ (.ret e) (.err ε) ρ σ₁ []

  /--
  $$`\dfrac{\mathrm{byRef}(\mathrm{ret}(F)) \qquad \rho, \sigma \vdash_{\Delta, F} e \Rightarrow \mathsf{lval}\,\ell, \sigma_1 \qquad \ell \in \mathrm{dom}(\sigma_1)}{\rho, \sigma \vdash_{\Delta, F} \mathtt{return}\ e \Rightarrow \mathsf{ret}\,(\mathsf{lval}\,\ell), \rho, \sigma_1, []}\;\textsf{(Return-Ref)}`
  -/
  | retRefOk {entry : FunEntry} {ρ : Env} {σ σ₁ : Store} {e : Expr} {ℓ : Loc} :
      entry.ret.byRef = true →
      EvalExpr ct φ Δ entry ρ σ e (.res (.lval ℓ)) σ₁ →
      (Store.lookup σ₁ ℓ).isSome = true →
      EvalCmd ct φ Δ entry ρ σ (.ret e) (.ret (.lval ℓ)) ρ σ₁ []

  /-- Error propagation from operand of reference {lit}`return e`. -/
  | retRefErrE {entry : FunEntry} {ρ : Env} {σ σ₁ : Store} {e : Expr} {ε : ErrKind} :
      entry.ret.byRef = true →
      EvalExpr ct φ Δ entry ρ σ e (.err ε) σ₁ →
      EvalCmd ct φ Δ entry ρ σ (.ret e) (.err ε) ρ σ₁ []

  /-- Trap on returning a dangling reference ({lit}`[basic.life]` ¶7). -/
  | retRefDangling {entry : FunEntry} {ρ : Env} {σ σ₁ : Store} {e : Expr} {ℓ : Loc} :
      entry.ret.byRef = true →
      EvalExpr ct φ Δ entry ρ σ e (.res (.lval ℓ)) σ₁ →
      Store.lookup σ₁ ℓ = none →
      EvalCmd ct φ Δ entry ρ σ (.ret e) (.err .danglingRef) ρ σ₁ []

  /--
  $$`\dfrac{\rho, \sigma \vdash_{\Delta, F} e \Rightarrow r, \sigma_1 \qquad \mathrm{rd}(\sigma_1, r) = v \qquad (\ell, \sigma_2) = \mathrm{alloc}(\sigma_1, \mathsf{val}\,v)}{\rho, \sigma \vdash_{\Delta, F} \tau\ x = e \Rightarrow \mathsf{normal}, \rho[x \mapsto \ell], \sigma_2, [\ell]}\;\textsf{(E-Decl)}`
  -/
  | declOk {entry : FunEntry} {ρ : Env} {σ σ₁ σ₂ : Store} {ty : Ty} {x : String} {e : Expr}
      {r : Result} {v : Val} {ℓ : Loc} :
      EvalExpr ct φ Δ entry ρ σ e (.res r) σ₁ →
      rd σ₁ r = .ok v →
      Store.alloc σ₁ (.val v) = (ℓ, σ₂) →
      EvalCmd ct φ Δ entry ρ σ (.decl ty x e) .normal (ρ.extend x ℓ) σ₂ [ℓ]

  /-- Error propagation from initializer of {lit}`τ x = e`. -/
  | declErrE {entry : FunEntry} {ρ : Env} {σ σ₁ : Store} {ty : Ty} {x : String} {e : Expr} {ε : ErrKind} :
      EvalExpr ct φ Δ entry ρ σ e (.err ε) σ₁ →
      EvalCmd ct φ Δ entry ρ σ (.decl ty x e) (.err ε) ρ σ₁ []

  /-- Error propagation from {name}`rd` on initializer of {lit}`τ x = e`. -/
  | declErrRd {entry : FunEntry} {ρ : Env} {σ σ₁ : Store} {ty : Ty} {x : String} {e : Expr} {r : Result} {ε : ErrKind} :
      EvalExpr ct φ Δ entry ρ σ e (.res r) σ₁ →
      rd σ₁ r = .err ε →
      EvalCmd ct φ Δ entry ρ σ (.decl ty x e) (.err ε) ρ σ₁ []

  /--
  $$`\dfrac{\rho, \sigma \vdash_{\Delta, F} e \Rightarrow r, \sigma_1 \qquad \mathrm{rd}(\sigma_1, r) = v \qquad (\ell, \sigma_2) = \mathrm{alloc}(\sigma_1, \mathsf{val}\,v)}{\rho, \sigma \vdash_{\Delta, F} \mathtt{auto}\ x = e \Rightarrow \mathsf{normal}, \rho[x \mapsto \ell], \sigma_2, [\ell]}\;\textsf{(E-Decl-Auto)}`
  -/
  | declAutoOk {entry : FunEntry} {ρ : Env} {σ σ₁ σ₂ : Store} {x : String} {e : Expr}
      {r : Result} {v : Val} {ℓ : Loc} :
      EvalExpr ct φ Δ entry ρ σ e (.res r) σ₁ →
      rd σ₁ r = .ok v →
      Store.alloc σ₁ (.val v) = (ℓ, σ₂) →
      EvalCmd ct φ Δ entry ρ σ (.declAuto x e) .normal (ρ.extend x ℓ) σ₂ [ℓ]

  /-- Error propagation from initializer of {lit}`auto x = e`. -/
  | declAutoErrE {entry : FunEntry} {ρ : Env} {σ σ₁ : Store} {x : String} {e : Expr} {ε : ErrKind} :
      EvalExpr ct φ Δ entry ρ σ e (.err ε) σ₁ →
      EvalCmd ct φ Δ entry ρ σ (.declAuto x e) (.err ε) ρ σ₁ []

  /-- Error propagation from {name}`rd` on initializer of {lit}`auto x = e`. -/
  | declAutoErrRd {entry : FunEntry} {ρ : Env} {σ σ₁ : Store} {x : String} {e : Expr} {r : Result} {ε : ErrKind} :
      EvalExpr ct φ Δ entry ρ σ e (.res r) σ₁ →
      rd σ₁ r = .err ε →
      EvalCmd ct φ Δ entry ρ σ (.declAuto x e) (.err ε) ρ σ₁ []

  /--
  $$`\dfrac{\rho, \sigma \vdash_{\Delta, F} e \Rightarrow \mathsf{lval}\,\ell, \sigma_1 \qquad \ell \in \mathrm{dom}(\sigma_1)}{\rho, \sigma \vdash_{\Delta, F} \tau\mathtt{\&}\ x = e \Rightarrow \mathsf{normal}, \rho[x \mapsto \ell], \sigma_1, []}\;\textsf{(E-Decl-Ref)}`
  -/
  | declRefOk {entry : FunEntry} {ρ : Env} {σ σ₁ : Store} {ty : Ty} {x : String} {e : Expr} {ℓ : Loc} :
      EvalExpr ct φ Δ entry ρ σ e (.res (.lval ℓ)) σ₁ →
      (Store.lookup σ₁ ℓ).isSome = true →
      EvalCmd ct φ Δ entry ρ σ (.declRef ty x e) .normal (ρ.extend x ℓ) σ₁ []

  /-- Error propagation from initializer of {lit}`τ& x = e`. -/
  | declRefErrE {entry : FunEntry} {ρ : Env} {σ σ₁ : Store} {ty : Ty} {x : String} {e : Expr} {ε : ErrKind} :
      EvalExpr ct φ Δ entry ρ σ e (.err ε) σ₁ →
      EvalCmd ct φ Δ entry ρ σ (.declRef ty x e) (.err ε) ρ σ₁ []

  /-- Trap on binding a reference declaration to a dangling location ({lit}`[basic.life]` ¶7). -/
  | declRefDangling {entry : FunEntry} {ρ : Env} {σ σ₁ : Store} {ty : Ty} {x : String} {e : Expr} {ℓ : Loc} :
      EvalExpr ct φ Δ entry ρ σ e (.res (.lval ℓ)) σ₁ →
      Store.lookup σ₁ ℓ = none →
      EvalCmd ct φ Δ entry ρ σ (.declRef ty x e) (.err .danglingRef) ρ σ₁ []

  /--
  $$`\dfrac{\begin{array}{c} \rho, \sigma \vdash_{\Delta, F} e_2 \Rightarrow r_2, \sigma_1 \qquad \mathrm{rd}(\sigma_1, r_2) = v \\ \rho, \sigma_1 \vdash_{\Delta, F} e_1 \Rightarrow \mathsf{lval}\,\ell, \sigma_2 \qquad \sigma_2(\ell) \in \{\mathsf{val}\,v', \bot\} \end{array}}{\rho, \sigma \vdash_{\Delta, F} e_1 = e_2 \Rightarrow \mathsf{normal}, \rho, \sigma_2[\ell \mapsto \mathsf{val}\,v], []}\;\textsf{(E-Assign)}`
  -/
  | assignOk {entry : FunEntry} {ρ : Env} {σ σ₁ σ₂ : Store} {lhs rhs : Expr}
      {r₂ : Result} {v : Val} {ℓ : Loc} {sv : StoredVal} :
      EvalExpr ct φ Δ entry ρ σ rhs (.res r₂) σ₁ →
      rd σ₁ r₂ = .ok v →
      EvalExpr ct φ Δ entry ρ σ₁ lhs (.res (.lval ℓ)) σ₂ →
      Store.lookup σ₂ ℓ = some sv →
      sv.isValOrUninit = true →
      EvalCmd ct φ Δ entry ρ σ (.assign lhs rhs) .normal ρ (Store.update σ₂ ℓ (.val v)) []

  /-- Error propagation from right-hand side of assignment ({lit}`[expr.ass]` ¶1). -/
  | assignErrRhs {entry : FunEntry} {ρ : Env} {σ σ₁ : Store} {lhs rhs : Expr} {ε : ErrKind} :
      EvalExpr ct φ Δ entry ρ σ rhs (.err ε) σ₁ →
      EvalCmd ct φ Δ entry ρ σ (.assign lhs rhs) (.err ε) ρ σ₁ []

  /-- Error propagation from {name}`rd` on right-hand side of assignment. -/
  | assignErrRdRhs {entry : FunEntry} {ρ : Env} {σ σ₁ : Store} {lhs rhs : Expr} {r₂ : Result} {ε : ErrKind} :
      EvalExpr ct φ Δ entry ρ σ rhs (.res r₂) σ₁ →
      rd σ₁ r₂ = .err ε →
      EvalCmd ct φ Δ entry ρ σ (.assign lhs rhs) (.err ε) ρ σ₁ []

  /-- Error propagation from left-hand side of assignment. -/
  | assignErrLhs {entry : FunEntry} {ρ : Env} {σ σ₁ σ₂ : Store} {lhs rhs : Expr} {r₂ : Result} {v : Val} {ε : ErrKind} :
      EvalExpr ct φ Δ entry ρ σ rhs (.res r₂) σ₁ →
      rd σ₁ r₂ = .ok v →
      EvalExpr ct φ Δ entry ρ σ₁ lhs (.err ε) σ₂ →
      EvalCmd ct φ Δ entry ρ σ (.assign lhs rhs) (.err ε) ρ σ₂ []

  /-- Trap on writing through a dangling lvalue. -/
  | assignDangling {entry : FunEntry} {ρ : Env} {σ σ₁ σ₂ : Store} {lhs rhs : Expr} {r₂ : Result} {v : Val} {ℓ : Loc} :
      EvalExpr ct φ Δ entry ρ σ rhs (.res r₂) σ₁ →
      rd σ₁ r₂ = .ok v →
      EvalExpr ct φ Δ entry ρ σ₁ lhs (.res (.lval ℓ)) σ₂ →
      Store.lookup σ₂ ℓ = none →
      EvalCmd ct φ Δ entry ρ σ (.assign lhs rhs) (.err .danglingLoc) ρ σ₂ []

  /--
  $$`\dfrac{\rho, \sigma \vdash_{\Delta, F} e \Rightarrow r, \sigma_1}{\rho, \sigma \vdash_{\Delta, F} e\mathtt{;} \Rightarrow \mathsf{normal}, \rho, \sigma_1, []}\;\textsf{(E-ExprStmt)}`
  -/
  | exprStmtOk {entry : FunEntry} {ρ : Env} {σ σ₁ : Store} {e : Expr} {r : Result} :
      EvalExpr ct φ Δ entry ρ σ e (.res r) σ₁ →
      EvalCmd ct φ Δ entry ρ σ (.exprStmt e) .normal ρ σ₁ []

  /-- Error propagation from expression statement. -/
  | exprStmtErr {entry : FunEntry} {ρ : Env} {σ σ₁ : Store} {e : Expr} {ε : ErrKind} :
      EvalExpr ct φ Δ entry ρ σ e (.err ε) σ₁ →
      EvalCmd ct φ Δ entry ρ σ (.exprStmt e) (.err ε) ρ σ₁ []

  /--
  $$`\dfrac{\rho, \sigma \vdash_{\Delta, F} e \Rightarrow r, \sigma_1 \qquad \mathrm{rd}(\sigma_1, r) = \mathsf{null}}{\rho, \sigma \vdash_{\Delta, F} (\mathtt{delete}\ e)^\iota \Rightarrow \mathsf{normal}, \rho, \sigma_1, []}\;\textsf{(E-Delete-Null)}`
  -/
  | deleteNull {entry : FunEntry} {ρ : Env} {σ σ₁ : Store} {e : Expr} {ι : Label} {r : Result} :
      EvalExpr ct φ Δ entry ρ σ e (.res r) σ₁ →
      rd σ₁ r = .ok .null →
      EvalCmd ct φ Δ entry ρ σ (.delete e ι) .normal ρ σ₁ []

  /--
  $$`\dfrac{\begin{array}{c} \rho, \sigma \vdash_{\Delta, F} e \Rightarrow r, \sigma_1 \qquad \mathrm{rd}(\sigma_1, r) = \mathsf{ptr}\,\ell \\ \sigma_1(\ell) = \mathsf{obj}\,D_0\,D\,\mathsf{live}\,\bar{g} \qquad \Delta(F, \iota) = \mathsf{deleteCls}(S) \qquad \mathrm{vdtor}(S) \lor D_0 = S \\ \sigma_2 = \sigma_1[\ell \mapsto \mathsf{obj}\,D_0\,D_0\,\mathsf{destroying}\,\bar{g}] \qquad \sigma_2 \vdash_\Delta \mathrm{dtors}(\mathrm{chain}(D_0), \ell) \Rightarrow r', \sigma_3 \end{array}}{\rho, \sigma \vdash_{\Delta, F} (\mathtt{delete}\ e)^\iota \Rightarrow \mathsf{normal}, \rho, \sigma_3 \setminus (\ell \mathbin{::} \mathrm{locs}(\bar{g})), []}\;\textsf{(E-Delete)}`
  -/
  | deleteOk {entry : FunEntry} {ρ : Env} {σ σ₁ σ₃ : Store} {e : Expr} {ι : Label}
      {r r' : Result} {ℓ : Loc} {D₀ D S : ClassKey} {fs : List (String × Loc)} :
      EvalExpr ct φ Δ entry ρ σ e (.res r) σ₁ →
      rd σ₁ r = .ok (.ptr ℓ) →
      Store.lookup σ₁ ℓ = some (.obj D₀ D .live fs) →
      Δ (entry.sig, ι) = some (.deleteCls S) →
      (ct.vdtor S = true ∨ D₀ = S) →
      RunDtors ct φ Δ (ct.chain D₀) ℓ (Store.update σ₁ ℓ (.obj D₀ D₀ .destroying fs)) (.res r') σ₃ →
      EvalCmd ct φ Δ entry ρ σ (.delete e ι) .normal ρ (Store.free σ₃ (ℓ :: fs.map Prod.snd)) []

  /-- Error propagation from a destructor body during {lit}`delete`. -/
  | deleteErrDtor {entry : FunEntry} {ρ : Env} {σ σ₁ σ₃ : Store} {e : Expr} {ι : Label}
      {r : Result} {ℓ : Loc} {D₀ D S : ClassKey} {fs : List (String × Loc)} {ε : ErrKind} :
      EvalExpr ct φ Δ entry ρ σ e (.res r) σ₁ →
      rd σ₁ r = .ok (.ptr ℓ) →
      Store.lookup σ₁ ℓ = some (.obj D₀ D .live fs) →
      Δ (entry.sig, ι) = some (.deleteCls S) →
      (ct.vdtor S = true ∨ D₀ = S) →
      RunDtors ct φ Δ (ct.chain D₀) ℓ (Store.update σ₁ ℓ (.obj D₀ D₀ .destroying fs)) (.err ε) σ₃ →
      EvalCmd ct φ Δ entry ρ σ (.delete e ι) (.err ε) ρ σ₃ []

  /-- Trap on deleting a derived object through a base pointer without a virtual destructor ({lit}`[expr.delete]` ¶3). -/
  | deleteNonVirtual {entry : FunEntry} {ρ : Env} {σ σ₁ : Store} {e : Expr} {ι : Label}
      {r : Result} {ℓ : Loc} {D₀ D S : ClassKey} {fs : List (String × Loc)} :
      EvalExpr ct φ Δ entry ρ σ e (.res r) σ₁ →
      rd σ₁ r = .ok (.ptr ℓ) →
      Store.lookup σ₁ ℓ = some (.obj D₀ D .live fs) →
      Δ (entry.sig, ι) = some (.deleteCls S) →
      ct.vdtor S = false →
      D₀ ≠ S →
      EvalCmd ct φ Δ entry ρ σ (.delete e ι) (.err .nonVirtualDelete) ρ σ₁ []

  /-- Trap on deleting an object currently under construction or destruction ({lit}`[basic.life]` ¶6). -/
  | deleteNotLive {entry : FunEntry} {ρ : Env} {σ σ₁ : Store} {e : Expr} {ι : Label}
      {r : Result} {ℓ : Loc} {D₀ D : ClassKey} {ph : Phase} {fs : List (String × Loc)} :
      EvalExpr ct φ Δ entry ρ σ e (.res r) σ₁ →
      rd σ₁ r = .ok (.ptr ℓ) →
      Store.lookup σ₁ ℓ = some (.obj D₀ D ph fs) →
      ph ≠ .live →
      EvalCmd ct φ Δ entry ρ σ (.delete e ι) (.err .notLiveObj) ρ σ₁ []

  /-- Trap on deleting a non-object location (such as an array, {lit}`[expr.delete]` ¶2). -/
  | deleteNonObj {entry : FunEntry} {ρ : Env} {σ σ₁ : Store} {e : Expr} {ι : Label}
      {r : Result} {ℓ : Loc} {sv : StoredVal} :
      EvalExpr ct φ Δ entry ρ σ e (.res r) σ₁ →
      rd σ₁ r = .ok (.ptr ℓ) →
      Store.lookup σ₁ ℓ = some sv →
      sv.isObj = false →
      EvalCmd ct φ Δ entry ρ σ (.delete e ι) (.err .deleteNonObj) ρ σ₁ []

  /-- Trap on double delete or deleting a dangling pointer. -/
  | deleteDangling {entry : FunEntry} {ρ : Env} {σ σ₁ : Store} {e : Expr} {ι : Label} {r : Result} {ℓ : Loc} :
      EvalExpr ct φ Δ entry ρ σ e (.res r) σ₁ →
      rd σ₁ r = .ok (.ptr ℓ) →
      Store.lookup σ₁ ℓ = none →
      EvalCmd ct φ Δ entry ρ σ (.delete e ι) (.err .danglingLoc) ρ σ₁ []

  /-- Error propagation from operand of {lit}`delete`. -/
  | deleteErrE {entry : FunEntry} {ρ : Env} {σ σ₁ : Store} {e : Expr} {ι : Label} {ε : ErrKind} :
      EvalExpr ct φ Δ entry ρ σ e (.err ε) σ₁ →
      EvalCmd ct φ Δ entry ρ σ (.delete e ι) (.err ε) ρ σ₁ []

  /-- Error propagation from {name}`rd` on operand of {lit}`delete`. -/
  | deleteErrRd {entry : FunEntry} {ρ : Env} {σ σ₁ : Store} {e : Expr} {ι : Label} {r : Result} {ε : ErrKind} :
      EvalExpr ct φ Δ entry ρ σ e (.res r) σ₁ →
      rd σ₁ r = .err ε →
      EvalCmd ct φ Δ entry ρ σ (.delete e ι) (.err ε) ρ σ₁ []

  /--
  $$`\dfrac{\rho, \sigma \vdash_{\Delta, F} e \Rightarrow r, \sigma_1 \qquad \mathrm{rd}(\sigma_1, r) = \mathsf{null}}{\rho, \sigma \vdash_{\Delta, F} \mathtt{delete[]}\ e \Rightarrow \mathsf{normal}, \rho, \sigma_1, []}\;\textsf{(E-DeleteArr-Null)}`
  -/
  | deleteArrNull {entry : FunEntry} {ρ : Env} {σ σ₁ : Store} {e : Expr} {r : Result} :
      EvalExpr ct φ Δ entry ρ σ e (.res r) σ₁ →
      rd σ₁ r = .ok .null →
      EvalCmd ct φ Δ entry ρ σ (.deleteArr e) .normal ρ σ₁ []

  /--
  $$`\dfrac{\rho, \sigma \vdash_{\Delta, F} e \Rightarrow r, \sigma_1 \qquad \mathrm{rd}(\sigma_1, r) = \mathsf{ptr}\,\ell \qquad \sigma_1(\ell) = \mathsf{arr}\,\bar{\ell}}{\rho, \sigma \vdash_{\Delta, F} \mathtt{delete[]}\ e \Rightarrow \mathsf{normal}, \rho, \sigma_1 \setminus (\ell \mathbin{::} \bar{\ell}), []}\;\textsf{(E-DeleteArr)}`
  -/
  | deleteArrOk {entry : FunEntry} {ρ : Env} {σ σ₁ : Store} {e : Expr} {r : Result} {ℓ : Loc} {elems : Array Loc} :
      EvalExpr ct φ Δ entry ρ σ e (.res r) σ₁ →
      rd σ₁ r = .ok (.ptr ℓ) →
      Store.lookup σ₁ ℓ = some (.arr elems) →
      EvalCmd ct φ Δ entry ρ σ (.deleteArr e) .normal ρ (Store.free σ₁ (ℓ :: elems.toList)) []

  /-- Trap on {lit}`delete[]` applied to a non-array location ({lit}`[expr.delete]` ¶2). -/
  | deleteArrNonArr {entry : FunEntry} {ρ : Env} {σ σ₁ : Store} {e : Expr} {r : Result} {ℓ : Loc} {sv : StoredVal} :
      EvalExpr ct φ Δ entry ρ σ e (.res r) σ₁ →
      rd σ₁ r = .ok (.ptr ℓ) →
      Store.lookup σ₁ ℓ = some sv →
      sv.isArr = false →
      EvalCmd ct φ Δ entry ρ σ (.deleteArr e) (.err .deleteArrNonArr) ρ σ₁ []

  /-- Trap on {lit}`delete[]` applied to a dangling pointer. -/
  | deleteArrDangling {entry : FunEntry} {ρ : Env} {σ σ₁ : Store} {e : Expr} {r : Result} {ℓ : Loc} :
      EvalExpr ct φ Δ entry ρ σ e (.res r) σ₁ →
      rd σ₁ r = .ok (.ptr ℓ) →
      Store.lookup σ₁ ℓ = none →
      EvalCmd ct φ Δ entry ρ σ (.deleteArr e) (.err .danglingLoc) ρ σ₁ []

  /-- Error propagation from operand of {lit}`delete[]`. -/
  | deleteArrErrE {entry : FunEntry} {ρ : Env} {σ σ₁ : Store} {e : Expr} {ε : ErrKind} :
      EvalExpr ct φ Δ entry ρ σ e (.err ε) σ₁ →
      EvalCmd ct φ Δ entry ρ σ (.deleteArr e) (.err ε) ρ σ₁ []

  /-- Error propagation from {name}`rd` on operand of {lit}`delete[]`. -/
  | deleteArrErrRd {entry : FunEntry} {ρ : Env} {σ σ₁ : Store} {e : Expr} {r : Result} {ε : ErrKind} :
      EvalExpr ct φ Δ entry ρ σ e (.res r) σ₁ →
      rd σ₁ r = .err ε →
      EvalCmd ct φ Δ entry ρ σ (.deleteArr e) (.err ε) ρ σ₁ []

/-- Sequential command list evaluation judgment
$`\rho, \sigma \vdash_{\Delta, F} \bar{c} \Rightarrow^* \mathit{ctrl}, \rho', \sigma', L`. -/
inductive EvalCmds (ct : ClassTable) (φ : FunTable) (Δ : Delta) :
    FunEntry → Env → Store → List Cmd → Ctrl → Env → Store → List Loc → Prop where

  /--
  $$`\dfrac{}{\rho, \sigma \vdash_{\Delta, F} [] \Rightarrow^* \mathsf{normal}, \rho, \sigma, []}\;\textsf{(E-Cmds-Nil)}`
  -/
  | nil {entry : FunEntry} {ρ : Env} {σ : Store} :
      EvalCmds ct φ Δ entry ρ σ [] .normal ρ σ []

  /--
  $$`\dfrac{\rho, \sigma \vdash_{\Delta, F} c \Rightarrow \mathsf{normal}, \rho_1, \sigma_1, L_1 \qquad \rho_1, \sigma_1 \vdash_{\Delta, F} \bar{c} \Rightarrow^* \mathit{ctrl}, \rho_2, \sigma_2, L_2}{\rho, \sigma \vdash_{\Delta, F} (c \mathbin{::} \bar{c}) \Rightarrow^* \mathit{ctrl}, \rho_2, \sigma_2, L_1 \mathbin{+\!+} L_2}\;\textsf{(E-Cmds-Cons)}`
  -/
  | consNormal {entry : FunEntry} {ρ ρ₁ ρ₂ : Env} {σ σ₁ σ₂ : Store} {c : Cmd} {cs : List Cmd}
      {L₁ L₂ : List Loc} {ctrl : Ctrl} :
      EvalCmd ct φ Δ entry ρ σ c .normal ρ₁ σ₁ L₁ →
      EvalCmds ct φ Δ entry ρ₁ σ₁ cs ctrl ρ₂ σ₂ L₂ →
      EvalCmds ct φ Δ entry ρ σ (c :: cs) ctrl ρ₂ σ₂ (L₁ ++ L₂)

  /-- Early return short-circuits remaining commands in a block, preserving $`L_1`. -/
  | consRet {entry : FunEntry} {ρ ρ₁ : Env} {σ σ₁ : Store} {c : Cmd} {cs : List Cmd}
      {r : Result} {L₁ : List Loc} :
      EvalCmd ct φ Δ entry ρ σ c (.ret r) ρ₁ σ₁ L₁ →
      EvalCmds ct φ Δ entry ρ σ (c :: cs) (.ret r) ρ₁ σ₁ L₁

  /-- Error short-circuits remaining commands in a block. -/
  | consErr {entry : FunEntry} {ρ ρ₁ : Env} {σ σ₁ : Store} {c : Cmd} {cs : List Cmd}
      {ε : ErrKind} {L₁ : List Loc} :
      EvalCmd ct φ Δ entry ρ σ c (.err ε) ρ₁ σ₁ L₁ →
      EvalCmds ct φ Δ entry ρ σ (c :: cs) (.err ε) ρ₁ σ₁ L₁

/-- Invocation judgment
$`\sigma \vdash_\Delta F(\ell_t?, \bar{a}) \Rightarrow o, \sigma'`. -/
inductive Invoke (ct : ClassTable) (φ : FunTable) (Δ : Delta) :
    Sig → Option Loc → List Result → Store → Outcome → Store → Prop where

  /--
  $$`\dfrac{\Phi(F) = E \qquad \mathrm{recvLive}(\sigma, \ell_t?) \qquad \mathrm{bind}(\ell_t?, \mathrm{params}(E), \bar{a}, \sigma) = (\rho, \sigma_0, L) \qquad \rho, \sigma_0 \vdash_{\Delta, E} \mathrm{body}(E) \Rightarrow^* \mathsf{ret}\,r, \rho', \sigma_1, L_{\mathrm{blk}}}{\sigma \vdash_\Delta F(\ell_t?, \bar{a}) \Rightarrow r, (\sigma_1 \setminus L_{\mathrm{blk}}) \setminus L}\;\textsf{(Invoke)}`
  -/
  | invokeRet {sig : Sig} {recv? : Option Loc} {args : List Result} {σ σ₀ σ₁ : Store}
      {fe : FunEntry} {ρ ρ' : Env} {L L_blk : List Loc} {r : Result} :
      φ.lookup sig = some fe →
      recvLive σ recv? →
      bind σ recv? fe.params args = some (ρ, σ₀, L) →
      EvalCmds ct φ Δ fe ρ σ₀ fe.body (.ret r) ρ' σ₁ L_blk →
      Invoke ct φ Δ sig recv? args σ (.res r) (Store.free (Store.free σ₁ L_blk) L)

  /--
  $$`\dfrac{\Phi(F) = E \qquad \mathrm{recvLive}(\sigma, \ell_t?) \qquad \mathrm{bind}(\ell_t?, \mathrm{params}(E), \bar{a}, \sigma) = (\rho, \sigma_0, L) \qquad \rho, \sigma_0 \vdash_{\Delta, E} \mathrm{body}(E) \Rightarrow^* \mathsf{normal}, \rho', \sigma_1, L_{\mathrm{blk}}}{\sigma \vdash_\Delta F(\ell_t?, \bar{a}) \Rightarrow \mathrm{end}(E), (\sigma_1 \setminus L_{\mathrm{blk}}) \setminus L}\;\textsf{(Invoke-End)}`
  -/
  | invokeEnd {sig : Sig} {recv? : Option Loc} {args : List Result} {σ σ₀ σ₁ : Store}
      {fe : FunEntry} {ρ ρ' : Env} {L L_blk : List Loc} :
      φ.lookup sig = some fe →
      recvLive σ recv? →
      bind σ recv? fe.params args = some (ρ, σ₀, L) →
      EvalCmds ct φ Δ fe ρ σ₀ fe.body .normal ρ' σ₁ L_blk →
      Invoke ct φ Δ sig recv? args σ (endResult fe) (Store.free (Store.free σ₁ L_blk) L)

  /-- Error propagation from the body of an invocation. -/
  | invokeErr {sig : Sig} {recv? : Option Loc} {args : List Result} {σ σ₀ σ₁ : Store}
      {fe : FunEntry} {ρ ρ' : Env} {L L_blk : List Loc} {ε : ErrKind} :
      φ.lookup sig = some fe →
      recvLive σ recv? →
      bind σ recv? fe.params args = some (ρ, σ₀, L) →
      EvalCmds ct φ Δ fe ρ σ₀ fe.body (.err ε) ρ' σ₁ L_blk →
      Invoke ct φ Δ sig recv? args σ (.err ε) σ₁

  /-- Trap when invoking a member on a non-object receiver ({lit}`[basic.life]` ¶6). -/
  | invokeNotObj {sig : Sig} {recv? : Option Loc} {args : List Result} {σ : Store} {fe : FunEntry} :
      φ.lookup sig = some fe →
      ¬ recvLive σ recv? →
      Invoke ct φ Δ sig recv? args σ (.err .notLiveObj) σ

/-- Base-to-derived constructor chain execution
$`\sigma \vdash_\Delta \mathrm{ctors}(\bar{C}, \bar{\upsilon}_D, \ell, \bar{a}) \Rightarrow o, \sigma'`. -/
inductive RunCtors (ct : ClassTable) (φ : FunTable) (Δ : Delta) :
    List ClassKey → List ParamTy → Loc → List Result → Store → Outcome → Store → Prop where

  /--
  $$`\dfrac{\sigma(\ell) = \mathsf{obj}\,D_0\,D'\,\mathsf{constructing}\,\bar{g} \qquad \sigma[\ell \mapsto \mathsf{obj}\,D_0\,C\,\mathsf{constructing}\,\bar{g}] \vdash_\Delta C\mathtt{{:}{:}}C(\bar{\upsilon}_D)(\ell, \bar{a}) \Rightarrow o, \sigma_2}{\sigma \vdash_\Delta \mathrm{ctors}([C], \bar{\upsilon}_D, \ell, \bar{a}) \Rightarrow o, \sigma_2}\;\textsf{(RunCtors-Last)}`
  -/
  | single {C D₀ D' : ClassKey} {dCtorPs : List ParamTy} {ℓ : Loc} {args : List Result}
      {σ σ₂ : Store} {fs : List (String × Loc)} {o : Outcome} :
      Store.lookup σ ℓ = some (.obj D₀ D' .constructing fs) →
      Invoke ct φ Δ (.ctor C dCtorPs) (some ℓ) args
        (Store.update σ ℓ (.obj D₀ C .constructing fs)) o σ₂ →
      RunCtors ct φ Δ [C] dCtorPs ℓ args σ o σ₂

  /--
  $$`\dfrac{\begin{array}{c} \sigma(\ell) = \mathsf{obj}\,D_0\,D'\,\mathsf{constructing}\,\bar{g} \\ \sigma[\ell \mapsto \mathsf{obj}\,D_0\,C\,\mathsf{constructing}\,\bar{g}] \vdash_\Delta C\mathtt{{:}{:}}C()(\ell, []) \Rightarrow r, \sigma_2 \\ \sigma_2 \vdash_\Delta \mathrm{ctors}(C' \mathbin{::} \bar{C}, \bar{\upsilon}_D, \ell, \bar{a}) \Rightarrow o, \sigma_3 \end{array}}{\sigma \vdash_\Delta \mathrm{ctors}(C \mathbin{::} C' \mathbin{::} \bar{C}, \bar{\upsilon}_D, \ell, \bar{a}) \Rightarrow o, \sigma_3}\;\textsf{(RunCtors-Cons)}`
  -/
  | consOk {C C' D₀ D' : ClassKey} {rest : List ClassKey} {dCtorPs : List ParamTy}
      {ℓ : Loc} {args : List Result} {σ σ₂ σ₃ : Store} {fs : List (String × Loc)}
      {r : Result} {o : Outcome} :
      Store.lookup σ ℓ = some (.obj D₀ D' .constructing fs) →
      Invoke ct φ Δ (.ctor C []) (some ℓ) []
        (Store.update σ ℓ (.obj D₀ C .constructing fs)) (.res r) σ₂ →
      RunCtors ct φ Δ (C' :: rest) dCtorPs ℓ args σ₂ o σ₃ →
      RunCtors ct φ Δ (C :: C' :: rest) dCtorPs ℓ args σ o σ₃

  /-- Error propagation from a base constructor in a constructor chain. -/
  | consErr {C C' D₀ D' : ClassKey} {rest : List ClassKey} {dCtorPs : List ParamTy}
      {ℓ : Loc} {args : List Result} {σ σ₂ : Store} {fs : List (String × Loc)} {ε : ErrKind} :
      Store.lookup σ ℓ = some (.obj D₀ D' .constructing fs) →
      Invoke ct φ Δ (.ctor C []) (some ℓ) []
        (Store.update σ ℓ (.obj D₀ C .constructing fs)) (.err ε) σ₂ →
      RunCtors ct φ Δ (C :: C' :: rest) dCtorPs ℓ args σ (.err ε) σ₂

/-- Derived-to-base destructor chain execution
$`\sigma \vdash_\Delta \mathrm{dtors}(\bar{C}, \ell) \Rightarrow o, \sigma'`. -/
inductive RunDtors (ct : ClassTable) (φ : FunTable) (Δ : Delta) :
    List ClassKey → Loc → Store → Outcome → Store → Prop where

  /--
  $$`\dfrac{}{\sigma \vdash_\Delta \mathrm{dtors}([], \ell) \Rightarrow \mathsf{val}\,\mathsf{unit}, \sigma}\;\textsf{(RunDtors-Nil)}`
  -/
  | nil {ℓ : Loc} {σ : Store} :
      RunDtors ct φ Δ [] ℓ σ (.res (.val .unit)) σ

  /--
  $$`\dfrac{\begin{array}{c} \sigma(\ell) = \mathsf{obj}\,D_0\,D'\,\mathsf{destroying}\,\bar{g} \\ \sigma[\ell \mapsto \mathsf{obj}\,D_0\,C\,\mathsf{destroying}\,\bar{g}] \vdash_\Delta C\mathtt{{:}{:}}{\sim}C()(\ell, []) \Rightarrow r, \sigma_2 \\ \sigma_2 \vdash_\Delta \mathrm{dtors}(\bar{C}, \ell) \Rightarrow o, \sigma_3 \end{array}}{\sigma \vdash_\Delta \mathrm{dtors}(C \mathbin{::} \bar{C}, \ell) \Rightarrow o, \sigma_3}\;\textsf{(RunDtors-Cons)}`
  -/
  | consOk {C D₀ D' : ClassKey} {rest : List ClassKey} {ℓ : Loc} {σ σ₂ σ₃ : Store}
      {fs : List (String × Loc)} {r : Result} {o : Outcome} :
      Store.lookup σ ℓ = some (.obj D₀ D' .destroying fs) →
      Invoke ct φ Δ (.dtor C) (some ℓ) []
        (Store.update σ ℓ (.obj D₀ C .destroying fs)) (.res r) σ₂ →
      RunDtors ct φ Δ rest ℓ σ₂ o σ₃ →
      RunDtors ct φ Δ (C :: rest) ℓ σ o σ₃

  /-- Error propagation from a destructor in a destructor chain. -/
  | consErr {C D₀ D' : ClassKey} {rest : List ClassKey} {ℓ : Loc} {σ σ₂ : Store}
      {fs : List (String × Loc)} {ε : ErrKind} :
      Store.lookup σ ℓ = some (.obj D₀ D' .destroying fs) →
      Invoke ct φ Δ (.dtor C) (some ℓ) []
        (Store.update σ ℓ (.obj D₀ C .destroying fs)) (.err ε) σ₂ →
      RunDtors ct φ Δ (C :: rest) ℓ σ (.err ε) σ₂

end

/-! ## Program evaluation judgment $`\vdash_B P \Downarrow o` -/

/-- Whole-program evaluation judgment $`\vdash_B P \Downarrow o` for Bare Core C++. -/
inductive ProgEval : Program → Outcome → Prop where
  /--
  $$`\dfrac{\vdash_B P \Rightarrow \Delta \qquad \mathrm{Inst}(P) = I \qquad \emptyset \vdash_\Delta \mathtt{main}() \Rightarrow o, \sigma}{\vdash_B P \Downarrow o}\;\textsf{(Run)}`
  -/
  | run {p : Program} {Δ : Delta} {insts : List ClassKey} {o : Outcome} {σ : Store} :
      Static.ProgCheck p Δ →
      computeInst p = some insts →
      Invoke (buildClassTable p insts) (buildFunTable p (buildClassTable p insts)) Δ
        (.fn "main" []) none [] Store.empty o σ →
      ProgEval p o

end CoreCpp.Bare.Dynamic
