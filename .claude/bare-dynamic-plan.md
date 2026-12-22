# Dynamic Semantics Plan (PR 3, branch `bare-dynamic`)

Implementation and verification plan for the dynamic semantics of Bare Core C++ (`B`) and surface Core C++, fulfilling PR 3 of `.claude/bare-core-cpp.md` and mirroring the architecture of PR 2 (`CoreCpp/Bare/Static.lean` through `CoreCpp/CheckCorrect.lean`).

## 1. Design Invariants

* **Zero typing premises in dynamic rules.** Dynamic judgments read only `𝒞(P)`, `Φ(P)` and `Δ` (from `⊢_B P' ⇒ Δ` in rule `Run`), never typing judgments.
* **Zero modifications to PR 1/PR 2 AST and static proof modules.** `CoreCpp.Bare.Syntax`, `CoreCpp.Bare.Program`, `CoreCpp.Bare.Static*`, and `CoreCpp.Bare.Check*` stay untouched. Source origins for tracing are recorded in a side table returned by `Transform.transformWithOrigins`, with `Transform.transform` preserved identically.
* **Deterministic fresh allocation without reuse (`Array`-backed `Store`).** `Store` is `Array (Option StoredVal)` where `nextLoc = σ.size`. Allocation pushes `some sv` at index `σ.size`; deallocation sets freed indices to `none` without shrinking the array. This gives O(1) lookup, update, allocation, and no-op `free []`, guarantees no location reuse, makes store well-formedness hold by construction, and yields exact equality in determinism and completeness proofs (no location-renaming quotient).
* **Exact natural semantics with explicit `err` propagation.** Runtime traps (null dereference, empty array dereference, out of bounds, division/remainder by zero, 32-bit signed overflow, indeterminate read, dangling location/reference, double delete, delete during construction/destruction, non-virtual base delete, member access outside active cdtor chain, missing return in non-void function, negative array size) are outcomes `err ε`, distinct from `stuck` (missing rule, ruled out by Type Soundness).
* **Verso documentation.** Every relational and proof module uses `set_option doc.verso true` with natural-semantics KaTeX rules and proof docstrings matching PR 2. Note: `docs/` (Verso Blueprint site) is not present on this branch; blueprint chapter updates stay deferred to the blueprint branch.

## 2. Module Architecture

### Bare layer (`CoreCpp/Bare/`)

| Module | Role |
|---|---|
| `CoreCpp/Bare/Dynamic.lean` | Semantic domains (`Loc`, `Val`, `Phase`, `StoredVal`, `Result`, `ErrKind`, `Outcome`, `ArgsOutcome`, `Ctrl`, `Env`, `Store`), auxiliary operations (`rd`, `evalUnOp`, `evalBinOp`, `initValToVal`, `bind`, `endResult`), and inductive judgments `EvalExpr`, `EvalArgs`, `EvalCmd`, `EvalCmds`, `Invoke`, `RunCtors`, `RunDtors`, `ProgEval` |
| `CoreCpp/Bare/DynamicDeterminism.lean` | Determinism theorems for every dynamic judgment up to exact equality, plus `Δ`-extensionality, culminating in `progEval_det` (`⊢_B P' ⇓ o₁ → ⊢_B P' ⇓ o₂ → o₁ = o₂`) |
| `CoreCpp/Bare/Eval.lean` | Fuel-indexed executable evaluator (`evalExpr`, `evalArgs`, `evalCmd`, `evalCmds`, `evalWhile`, `runCtors`, `runDtors`, `invoke`, `evalProgram`) using 3-tuple termination `(fuel, tag, sub)`, `HashMap`-cached `fastDelta`, and C++17 comparison diagnostics on `err ε` |
| `CoreCpp/Bare/EvalSound.lean` | Soundness: `evalProgram fuel p' = .ok o → ProgEval p' o` |
| `CoreCpp/Bare/EvalComplete.lean` | Fuel monotonicity and completeness: `ProgEval p' o → ∃ fuel, evalProgram fuel p' = .ok o` |
| `CoreCpp/Bare/TypeSoundness.lean` | Store/environment typing invariants, static helper lemmas, mutual non-live object preservation, and never-stuck theorem: `ProgCheck p' Δ → ∀ fuel, evalProgram fuel p' ≠ .stuck msg` (and `main()` yields `.int` on value completion) |
| `CoreCpp/Bare/EvalCorrect.lean` | Commuting preservation diagram packaging `sound`, `complete`, `det`, `type_soundness`, `eval_iff_progEval` |
| `CoreCpp/Bare/TraceAdmissible.lean` | Admissibility proofs in `CoreCpp.Bare.Dynamic` for every normal and error source-form trace rule (`If` without `else`, `For`, `Arrow`, `Member`) |
| `CoreCpp/Bare/Trace.lean` | Tracing evaluator, `Sig → BodyKey` alignment map, recursive `(AstPath, OriginTable)`-aware source printer, and board-style derivation renderer |

### Surface layer (`CoreCpp/`)

| Module | Role |
|---|---|
| `CoreCpp/Transform.lean` | Add `BodyKey`, `AstPath`, `Origin`, `OriginTable`, and `transformWithOrigins` alongside existing `transform` (proved equal to `Prod.fst`) |
| `CoreCpp/Dynamic.lean` | Surface judgment `CoreCpp.Dynamic.ProgEval` (`Core-Run`: `transform p = .ok p' ∧ Bare.Dynamic.ProgEval p' o`) |
| `CoreCpp/DynamicDeterminism.lean` | Surface `progEval_det` |
| `CoreCpp/Eval.lean` | `eval (fuel : Nat) (p : Program)`, `evalSource (fuel : Nat) (src : String)` |
| `CoreCpp/EvalSound.lean` | Surface soundness |
| `CoreCpp/EvalComplete.lean` | Surface completeness |
| `CoreCpp/TypeSoundness.lean` | Surface type soundness |
| `CoreCpp/EvalCorrect.lean` | Full commuting preservation diagram between `CoreCpp.Eval`, `CoreCpp.Dynamic`, `CoreCpp.Bare.Eval`, and `CoreCpp.Bare.Dynamic` |
| `CoreCpp/Trace.lean` | `traceSource` wiring parser, `transformWithOrigins`, `Check`, and `Bare.Trace` |

## 3. Semantic Domains (`CoreCpp/Bare/Dynamic.lean`)

```lean
abbrev Loc := Nat

inductive Val where
  | int (n : Int)
  | bool (b : Bool)
  | null
  | unit
  | ptr (loc : Loc)
  deriving Repr, BEq, DecidableEq, Inhabited

inductive Phase where
  | constructing
  | live
  | destroying
  deriving Repr, BEq, DecidableEq, Inhabited

inductive StoredVal where
  | val (v : Val)
  | uninit                                              -- ⊥
  | obj (completeCls curCls : ClassKey) (phase : Phase) (fields : List (String × Loc))
  | arr (elems : Array Loc)
  deriving Repr, BEq, DecidableEq, Inhabited

inductive Result where
  | val (v : Val)
  | lval (loc : Loc)
  deriving Repr, BEq, DecidableEq, Inhabited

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

inductive Outcome where
  | res (r : Result)
  | err (e : ErrKind)
  deriving Repr, BEq, DecidableEq, Inhabited

inductive ArgsOutcome where
  | ok (args : List Result)
  | err (e : ErrKind)
  deriving Repr, BEq, DecidableEq, Inhabited

inductive Ctrl where
  | normal
  | ret (r : Result)
  | err (e : ErrKind)
  deriving Repr, BEq, DecidableEq, Inhabited

structure Env where
  vars    : List (String × Loc) := []
  thisLoc : Option Loc := none
  deriving Repr, BEq, DecidableEq, Inhabited

abbrev Store := Array (Option StoredVal)
```

Key design choices in domains:
* **`Env.thisLoc` separated from `Env.vars`:** prevents any raw `Bare.Program` variable named `"this"` from shadowing `this`, eliminating a raw-AST hazard in `TypeSoundness`.
* **`Store` operations over `Array (Option StoredVal)`:**
  * `Store.empty : Store := #[]`
  * `Store.lookup (σ : Store) (ℓ : Loc) : Option StoredVal := (σ[ℓ]?).join`
  * `Store.alloc (σ : Store) (sv : StoredVal) : Loc × Store := (σ.size, σ.push (some sv))`
  * `Store.update (σ : Store) (ℓ : Loc) (sv : StoredVal) : Store := σ.setIfInBounds ℓ (some sv)`
  * `Store.free (σ : Store) (ls : List Loc) : Store := ls.foldl (fun s ℓ => s.setIfInBounds ℓ none) σ`
  * Built-in invariants from `Array`: `Store.lookup σ ℓ = some sv → ℓ < σ.size`; `Store.alloc` strictly grows `σ.size` and never touches indices `< σ.size`; `Store.free` and `Store.update` preserve `σ.size` and touch only listed/target indices; `Store.free σ [] = σ` in O(1).
  * `@[simp]` wrapper lemmas (`lookup_empty`, `lookup_alloc_eq`, `lookup_alloc_ne`, `lookup_update_eq`, `lookup_update_ne`, `lookup_free_mem`, `lookup_free_not_mem`, `size_alloc`, `size_update`, `size_free`) keep downstream proofs rewriting through the `Store` API without touching `Array` internals.
* **Auxiliary operations:**
  * `RdRes := ok (v : Val) | err (e : ErrKind) | stuck`:
    * `rd σ (.val v) = .ok v`
    * `rd σ (.lval ℓ)`: `.ok v` when `Store.lookup σ ℓ = some (.val v)`, `.err .uninitRead` when `some .uninit`, `.err .danglingLoc` when `none`, `.stuck` when `some (.obj ..)` or `some (.arr ..)`.
  * `evalUnOp`: `-n` checks `int32Min ≤ -n ≤ int32Max` (overflow on `-(-2³¹)` → `.err .overflow`), `!b` returns `(!b)`.
  * `evalBinOp`: arithmetic checks 32-bit signed range; `/` and `%` check `b ≠ 0` (`.err .divByZero`) and `¬(a = int32Min ∧ b = -1)` (`.err .overflow`) using `Int.tdiv`/`Int.tmod`; `<, <=, >, >=` compare `int`; `==, !=` compare values directly (`int`, `bool`, `null`, `ptr` — no liveness check on `ptr` equality).
  * `initValToVal : InitVal → Val` maps `.zero ↦ .int 0`, `.fals ↦ .bool false`, `.null ↦ .null`.
  * `bind σ recv? params args`: allocates `thisLoc` holding `.val (.ptr ℓₜ)` when `recv? = some ℓₜ`, binds `τ& x` directly to `ℓᵢ` (from `.lval ℓᵢ`), allocates a fresh cell holding `.val vᵢ` for `τ x` (from `.val vᵢ`), returning `Option (Env × Store × List Loc)` (`none` on length/category mismatch, ruled out by `TypeSoundness`), where `L` lists all newly allocated locations (`thisLoc` + value params).
  * `endResult F`: `.res (.val (.int 0))` for `F.sig = .fn "main" []`, `.res (.val .unit)` for `F.ret = ⟨.void, false⟩`, `.err .missingReturn` otherwise.
  * `hasObj σ ℓ`: `∃ D₀ D ph fs, Store.lookup σ ℓ = some (.obj D₀ D ph fs)` (named `hasObj` rather than `live` so it is never confused with `Phase.live`).

## 4. Relational Dynamic Judgments (`CoreCpp/Bare/Dynamic.lean`)

All judgments are parameterized by `(ct : ClassTable) (φ : FunTable) (Δ : Delta)` and mutually inductive:

1. **`EvalExpr entry ρ σ e o σ'`** (`ρ, σ ⊢_{Δ, F} e ⇒ o, σ'`):
   * Literals (`intLit z` → `.res (.val (.int (Int.ofNat z)))`, `boolLit b`, `nullptr`), `var` (`ρ.lookup x = some ℓ` → `.res (.lval ℓ)`), `this` (`ρ.thisLoc = some ℓ` → `rd σ (.lval ℓ)` yielding `.res (.val v)` or `.err ε`).
   * `unop`: evaluates `e`, applies `rd`, applies `evalUnOp` (+ error propagation from `e`, `rd`, `evalUnOp`).
   * `binop`: dispatches on `Δ (entry.sig, ι)`:
     * `.builtinOp op`: left-to-right `e₁`, `rd`, `e₂`, `rd`, `evalBinOp` (+ error propagation at each step).
     * `.opMember sig`: evaluates `e₁ ⇒ .res (.lval ℓ), σ₀`, looks up `φ.lookup sig = some fe` with single parameter `[p]` (`sig = .method S (.op op) ps`), evaluates `e₂` directly via `EvalExpr` and adapts it according to `p.pty.byRef` (`rd` for value param, `(Store.lookup σ₁ ℓ₂).isSome` for ref param, matching `EvalArgs` on a singleton without constructing `[e₂]`), checks `Store.lookup σ₁ ℓ = some (.obj D₀ D ph ḡ)` and `S ∈ ct.chain D`, invokes `sig` on `(some ℓ, [a])` (+ error propagation and `.notLiveObj`/`.cdtorAccess` traps).
   * `and` / `or`: left-to-right with short-circuit (`false` for `&&`, `true` for `||`), applying `rd` to each evaluated operand (+ error propagation).
   * `cond`: evaluates `c` and `rd` to `bool b`, evaluates chosen branch `e_b ⇒ .res r, σ₂`, then inspects `Δ (entry.sig, ι)`: `.condCat .lv` returns `.res r`; `.condCat .pr` applies `rd σ₂ r` (+ error propagation).
   * `call`: reads `Δ (entry.sig, ι) = some (.fnCall sig)`, looks up `φ.lookup sig = some fe`, evaluates `es` via `EvalArgs` against `fe.params`, invokes `sig` on `(none, ā)` (+ error propagation).
   * `methodCall`: evaluates `recv ⇒ .res (.lval ℓ), σ₀`, reads `Δ (entry.sig, ι)` (`.methodStatic sig` or `.methodVirtual sig`, with `sig = .method S (.ident m) ps`), looks up `φ.lookup sig = some fe` for parameter list `fe.params`, evaluates `args` via `EvalArgs` to `ā, σ₁`, inspects `Store.lookup σ₁ ℓ`:
     * Not an object → `.err .notLiveObj`.
     * `some (.obj D₀ D ph ḡ)` with `S ∉ ct.chain D` → `.err .cdtorAccess`.
     * `S ∈ ct.chain D`: invokes `sig` (static) or `ct.finalOverrider D (.ident m) ps` (virtual) on `(some ℓ, ā)`.
   * `field`: evaluates `e ⇒ .res (.lval ℓ), σ₁`; checks `Store.lookup σ₁ ℓ`:
     * Not an object → `.err .notLiveObj`.
     * `some (.obj D₀ D ph ḡ)` with `g` not in `(ct.fields D).map (·.1.name)` → `.err .cdtorAccess`.
     * `g` in `(ct.fields D).map (·.1.name)` and `ḡ.lookup g = some ℓ_g` → `.res (.lval ℓ_g)`.
   * `deref`: evaluates `e`, applies `rd`:
     * `.null` → `.err .nullDeref`.
     * `.ptr ℓ` inspects `Store.lookup σ₁ ℓ`:
       * `some (.obj ..)` → `.res (.lval ℓ)`
       * `some (.arr elems)` with `elems[0]? = some ℓ₀` → `.res (.lval ℓ₀)`
       * `some (.arr elems)` with `elems.isEmpty` → `.err .emptyArrayDeref`
       * `none` → `.err .danglingLoc`
   * `index`: dispatches on `Δ (entry.sig, ι)`:
     * `.builtinSub`: evaluates `e₁`, applies `rd` to `v₁`, evaluates `e₂`, applies `rd` to `.int i`, checks:
       * `v₁ = .null` → `.err .nullDeref`
       * `v₁ = .ptr ℓ` with `Store.lookup σ₂ ℓ = none` → `.err .danglingLoc`
       * `v₁ = .ptr ℓ` with `Store.lookup σ₂ ℓ = some (.arr elems)`: if `0 ≤ i ∧ i.toNat < elems.size` → `.res (.lval elems[i.toNat])`, else `.err .outOfBounds`.
     * `.subMember sig`: evaluates `e₁ ⇒ .res (.lval ℓ), σ₀`, looks up `φ.lookup sig = some fe` with single parameter `[p]` (`sig = .method S .index ps`), evaluates `e₂` directly via `EvalExpr` and adapts according to `p.pty.byRef`, checks `Store.lookup σ₁ ℓ = some (.obj D₀ D ph ḡ)` and `S ∈ ct.chain D`, invokes `sig` on `(some ℓ, [a])`.
   * `newObj`: reads `Δ (entry.sig, ι) = some (.newObj D)`, reads `ct.effectiveCtor D = some ctor`, evaluates `args` via `EvalArgs` against `ctor.params` to `ā, σ₁`, allocates fields of `ct.init D` (`.val (initValToVal iv)` for `some iv`, `.uninit` for `none`) and object location `ℓ` holding `.obj D C₁ .constructing ḡ` (where `(ct.chain D).reverse = C₁ :: _`), runs `RunCtors (ct.chain D).reverse ctor.paramTys ℓ ā`, and on `.res _` updates `Store.update σ₂ ℓ (.obj D D .live ḡ)` and returns `.res (.val (.ptr ℓ))` (propagating `.err ε` on error).
   * `newArr`: reads `Δ (entry.sig, ι) = some (.newArr iv)`, evaluates `size`, applies `rd` to `.int z`; if `z < 0` → `.err .negativeArraySize`; else allocates `z.toNat` cells holding `.val (initValToVal iv)` into `elems : Array Loc` and one array cell `ℓ` holding `.arr elems`, returns `.res (.val (.ptr ℓ))`.

2. **`EvalArgs entry ρ σ es ps ao σ'`** (`ρ, σ ⊢_{Δ, F} ē : π̄ ⇒ ā, σ'`):
   * `nil`: `[] : [] ⇒ .ok [], σ`.
   * `consVal` (`p.pty.byRef = false`): `e ⇒ .res r, σ₁`, `rd σ₁ r = .ok v`, `es : ps ⇒ .ok rest, σ₂` → `.ok (.val v :: rest), σ₂` (+ error propagation from `e`, `rd`, `es`).
   * `consRef` (`p.pty.byRef = true`): `e ⇒ .res (.lval ℓ), σ₁`, `(Store.lookup σ₁ ℓ).isSome = true`, `es : ps ⇒ .ok rest, σ₂` → `.ok (.lval ℓ :: rest), σ₂` (+ `.err .danglingRef` when `Store.lookup σ₁ ℓ = none`, plus error propagation from `e`, `es`).

3. **`EvalCmd entry ρ σ c ctrl ρ' σ' L`** and **`EvalCmds entry ρ σ cs ctrl ρ' σ' L`**:
   * `EvalCmds` constructors (exact `L_blk` accounting):
     * `nil`: `[] ⇒ .normal, ρ, σ, []`.
     * `consNormal`: `c ⇒ .normal, ρ₁, σ₁, L₁` and `cs ⇒ ctrl, ρ₂, σ₂, L₂` → `c :: cs ⇒ ctrl, ρ₂, σ₂, L₁ ++ L₂` (accumulates `L₁` even when `cs` yields `.ret r` or `.err ε`).
     * `consRet`: `c ⇒ .ret r, ρ₁, σ₁, L₁` → `c :: cs ⇒ .ret r, ρ₁, σ₁, L₁` (short-circuits `cs`, preserving `L₁`).
     * `consErr`: `c ⇒ .err ε, ρ₁, σ₁, L₁` → `c :: cs ⇒ .err ε, ρ₁, σ₁, L₁` (short-circuits `cs`).
   * `EvalCmd` rules:
     * `block cs`: evaluates `EvalCmds ρ σ cs ctrl ρ₁ σ₁ L_blk`; on `.normal` or `.ret r`, returns `ctrl, ρ, Store.free σ₁ L_blk, []`; on `.err ε`, returns `.err ε, ρ, σ₁, []`.
     * `ite c t e`: evaluates `c` and `rd` to `.bool b`, runs chosen branch (`t` or `e`) via `EvalCmds` as a block (restoring `ρ` and freeing branch `L_blk` on `.normal`/`.ret`, leaving `σ₁` on `.err`).
     * `while c body`: evaluates `c` and `rd` to `.bool b`; on `false`, yields `.normal, ρ, σ₁, []`; on `true`, runs `body` via `EvalCmds` as a block (freeing its `L_blk` on `.normal`/`.ret`): if `.normal`, repeats `while c body` in `ρ, σ₂`; if `.ret r` or `.err ε`, stops and propagates.
     * `retVoid`: requires `entry.ret = ⟨.void, false⟩`, yields `.ret (.val .unit), ρ, σ, []`.
     * `ret e`: inspects `entry.ret`:
       * `byRef = false`: evaluates `e ⇒ .res r, σ₁`, applies `rd σ₁ r = .ok v` (or propagates `.err ε`), yields `.ret (.val v), ρ, σ₁, []` (uniformly covers value returns and `void`-expression returns).
       * `byRef = true`: evaluates `e ⇒ .res (.lval ℓ), σ₁`, checks `(Store.lookup σ₁ ℓ).isSome = true` (else `.err .danglingRef`), yields `.ret (.lval ℓ), ρ, σ₁, []`.
     * `decl _ x e` / `declAuto x e`: evaluates `e ⇒ .res r, σ₁`, applies `rd σ₁ r = .ok v`, allocates `(ℓ, σ₂) = Store.alloc σ₁ (.val v)`, yields `.normal, ρ.extend x ℓ, σ₂, [ℓ]`.
     * `declRef _ x e`: evaluates `e ⇒ .res (.lval ℓ), σ₁`, checks `(Store.lookup σ₁ ℓ).isSome = true` (else `.err .danglingRef`), yields `.normal, ρ.extend x ℓ, σ₁, []`.
     * `assign lhs rhs`: evaluates `rhs ⇒ .res r₂, σ₁`, applies `rd σ₁ r₂ = .ok v`, evaluates `lhs ⇒ .res (.lval ℓ), σ₂`, checks `Store.lookup σ₂ ℓ`: `some (.val _)` or `some .uninit` → `Store.update σ₂ ℓ (.val v)` and `.normal, ρ, σ₃, []`; `none` → `.err .danglingLoc`.
     * `exprStmt e`: evaluates `e ⇒ .res r, σ₁` (no `rd`), yields `.normal, ρ, σ₁, []` (propagating `.err ε`).
     * `delete e ι`: evaluates `e`, applies `rd`:
       * `.null` → `.normal, ρ, σ₁, []`.
       * `.ptr ℓ` → inspects `Store.lookup σ₁ ℓ`:
         * `none` → `.err .danglingLoc`
         * `some (.arr _)` | `some (.val _)` | `some .uninit` → `.err .deleteNonObj`
         * `some (.obj _ _ .constructing _)` | `some (.obj _ _ .destroying _)` → `.err .notLiveObj`
         * `some (.obj D₀ _ .live ḡ)`: reads `Δ (entry.sig, ι) = some (.deleteCls S)`; if `ct.vdtor S = false ∧ D₀ ≠ S` → `.err .nonVirtualDelete`; else sets `σ₂ = Store.update σ₁ ℓ (.obj D₀ D₀ .destroying ḡ)`, runs `RunDtors (ct.chain D₀) ℓ σ₂ o σ₃`, and on `o = .res _` frees `ℓ :: ḡ.map Prod.snd` (propagating `.err ε`).
     * `deleteArr e`: evaluates `e`, applies `rd`:
       * `.null` → `.normal, ρ, σ₁, []`.
       * `.ptr ℓ` → inspects `Store.lookup σ₁ ℓ`: `none` → `.err .danglingLoc`; `some (.arr elems)` → frees `ℓ :: elems.toList`; any other `some _` → `.err .deleteArrNonArr`.

4. **`Invoke sig recv? ā σ o σ'`** (`σ ⊢_Δ F(ℓₜ?, ā) ⇒ o, σ'`):
   * Looks up `φ.lookup sig = some fe`.
   * Checks `recv? = none ∨ (∃ ℓₜ, recv? = some ℓₜ ∧ hasObj σ ℓₜ)` (else `.err .notLiveObj`).
   * Calls `bind σ recv? fe.params ā = some (ρ, σ₀, L)`.
   * Evaluates `EvalCmds fe ρ σ₀ fe.body ctrl ρ' σ₁ L_blk`:
     * `ctrl = .ret r` → `.res r, Store.free (Store.free σ₁ L_blk) L`
     * `ctrl = .normal` → `endResult fe, Store.free (Store.free σ₁ L_blk) L`
     * `ctrl = .err ε` → `.err ε, σ₁`

5. **`RunCtors clsList dCtorPs ℓ ā σ o σ'`** and **`RunDtors clsList ℓ σ o σ'`**:
   * `RunCtors`: pattern-matches `clsList`:
     * `[C]`: requires `Store.lookup σ ℓ = some (.obj D₀ _ .constructing ḡ)`, updates `σ₁ = Store.update σ ℓ (.obj D₀ C .constructing ḡ)`, invokes `.ctor C dCtorPs` on `(some ℓ, ā)` → `o, σ₂`.
     * `C :: C' :: rest`: updates `σ₁ = Store.update σ ℓ (.obj D₀ C .constructing ḡ)`, invokes `.ctor C []` on `(some ℓ, [])`; on `.res _`, recurses on `RunCtors (C' :: rest) dCtorPs ℓ ā`; on `.err ε`, stops and propagates `.err ε`.
   * `RunDtors`: pattern-matches `clsList`:
     * `[]`: yields `.res (.val .unit), σ`.
     * `C :: rest`: requires `Store.lookup σ ℓ = some (.obj D₀ _ .destroying ḡ)`, updates `σ₁ = Store.update σ ℓ (.obj D₀ C .destroying ḡ)`, invokes `.dtor C` on `(some ℓ, [])`; on `.res _`, recurses on `RunDtors rest ℓ`; on `.err ε`, stops and propagates `.err ε`.

6. **`ProgEval p o`** (`⊢_B P ⇓ o`):
   * Rule `Run`: `Static.ProgCheck p Δ` and `Invoke ct φ Δ (.fn "main" []) none [] Store.empty o σ'`.

## 5. Executable Evaluator (`CoreCpp/Bare/Eval.lean`)

* **Verified 3-tuple termination measure `(fuel, tag, sub)`:**
  * `evalExpr fuel ... e`: `(fuel, 1, sizeOf e)`
  * `evalArgs fuel ... es`: `(fuel, 1, sizeOf es)`
  * `evalCmd fuel ... c`: `(fuel, 1, sizeOf c)`
  * `evalCmds fuel ... cs`: `(fuel, 1, sizeOf cs)`
  * `evalWhile fuel ... c body`: `(fuel, 1, sizeOf c + sizeOf body)`
    * Called from `evalCmd (.while c body)` (`sizeOf c + sizeOf body < 1 + sizeOf c + sizeOf body`).
    * Calls `evalExpr fuel c` (`sizeOf c < sizeOf c + sizeOf body`) and `evalCmds fuel body` (`sizeOf body < sizeOf c + sizeOf body`).
    * Tail-calls `evalWhile fuel' ... c body` on `fuel = fuel' + 1` (and returns `.outOfFuel` on `fuel = 0`), compiling to an O(1)-stack loop in Lean 4.
  * `runCtors fuel ... clsList` / `runDtors fuel ... clsList`: `(fuel, 0, clsList.length + 1)` (tag `0 < 1` from `evalExpr`/`evalCmd`, strictly smaller `clsList.length` on recursion, `0 < clsList.length + 1` when calling `invoke`).
  * `invoke fuel ...`: `(fuel, 0, 0)` (on `0` returns `.outOfFuel`; on `fuel' + 1` calls `evalCmds fuel' fe.body`, strictly decreasing `fuel`).
  * For `.opMember` and `.subMember`, `evalExpr` evaluates the single RHS/index `e₂` directly (no `[e₂]` allocation, avoiding the `sizeOf [e₂]` trap).
  * Complexity check: `fib(25)` completes with `fuel ≥ 30` (recursion depth 26), `primes.cpp` completes with `fuel ≥ 25_000` (outer loop 20,000 + inner loop 142). Default CLI fuel: `10_000_000`.
  * **Docstring requirement:** The Verso module/function docstrings in `CoreCpp/Bare/Eval.lean` (and the corresponding induction docstrings in `EvalSound.lean` and `EvalComplete.lean`) must explain the lexicographic 3-tuple termination measure `(fuel, tag, sub)`—what each component measures, why `fuel` is spent only on calls (`invoke`) and loop iterations (`evalWhile`), why `sub` avoids burning fuel on structural steps, and why `tag` (`1` vs `0`) orders AST-to-lifecycle handoffs (`runCtors`/`runDtors`/`invoke`) whose structural sizes are incomparable.
* **O(1) `Δ` cache (`fastDelta`):**
  * Define `Hashable` instances (plus `LawfulHashable` via existing `LawfulBEq` from `DecidableEq`) for `QualName`, `Ty`, `ClassKey`, `ParamTy`, `BinOp`, `MethodName`, `Sig` locally in `CoreCpp/Bare/Eval.lean` (no edits to `Syntax.lean`).
  * `fastDelta φ Δ` populates a `Std.HashMap (Sig × Label) Res` once from `labelsOf φ` and looks up `hm[k]?`, falling back to `Δ k` on miss.
  * Prove `fastDelta_eq (φ : FunTable) (Δ : Delta) (k : Sig × Label) : fastDelta φ Δ k = Δ k` directly via `Std.HashMap.getElem?_insert` foldl invariant (`hm[k]? = some v → Δ k = some v`), making soundness and completeness transparent.
* **Result types:**
  ```lean
  inductive EvalRes (α : Type) where
    | done (a : α)
    | outOfFuel
    | stuck (msg : String)

  inductive ProgEvalRes where
    | ok (o : Outcome)
    | staticError (msg : String)
    | outOfFuel
    | stuck (msg : String)
  ```
* **Program entry point:** `evalProgram fuel p` runs `Bare.Check.check p`; on `.ok Δ`, builds `insts`, `ct`, `φ`, `Δ_fast := fastDelta φ Δ`, and runs `invoke fuel ct φ Δ_fast (.fn "main" []) none [] Store.empty`.
* **Runtime diagnostics:** `ErrKind.describe : ErrKind → String` explains each runtime `err ε`, explicitly stating whether C++17 leaves the behavior undefined (or throws `std::bad_array_new_length` for negative dynamic array size) and why Core C++ traps it with `err` (exit code 134).

## 6. Proof Strategy

### 6.1 Determinism (`CoreCpp/Bare/DynamicDeterminism.lean`)
* Mutual induction on the first derivation (`EvalExpr`, `EvalArgs`, `EvalCmd`, `EvalCmds`, `Invoke`, `RunCtors`, `RunDtors`), inverting the second derivation.
* Prove `Δ`-extensionality (`(∀ k, Δ₁ k = Δ₂ k) → EvalExpr ... Δ₁ ... → EvalExpr ... Δ₂ ...`, etc.) alongside determinism.
* Because `Store.alloc` deterministically uses `σ.size`, every judgment yields exact equality (`o₁ = o₂ ∧ σ₁ = σ₂`).
* `progEval_det` uses `StaticDeterminism.progCheck_det` + `Δ`-extensionality + `invoke_det`.

### 6.2 Soundness (`CoreCpp/Bare/EvalSound.lean`)
* Mutual well-founded induction on `(fuel, tag, sub)` matching `Eval.lean`.
* Every `.done` branch directly constructs the matching constructor of `Dynamic.lean`.
* `evalProgram_sound` combines `Bare.CheckSound.check_sound`, `fastDelta_eq` (via `Δ`-extensionality), and `invoke_sound`.

### 6.3 Completeness (`CoreCpp/Bare/EvalComplete.lean`)
* First prove **fuel monotonicity** (`fuel₁ ≤ fuel₂ → eval fuel₁ = .done r → eval fuel₂ = .done r`) by mutual induction on `(fuel₁, tag, sub)`.
* Then prove **completeness** by mutual induction on the `Dynamic` derivation: sequential subderivations with fuels `f₁, f₂` combine via `max f₁ f₂`, and `while` / `invoke` add `+ 1`.
* `evalProgram_complete` combines `Bare.CheckComplete.check_complete`, `StaticDeterminism.progCheck_det`, `fastDelta_eq`, and `invoke_complete`.

### 6.4 Type Soundness (`CoreCpp/Bare/TypeSoundness.lean`)
Core theorem: if `ProgCheck p Δ`, then for every `fuel`, `evalProgram fuel p` never returns `.stuck _` (nor `.staticError _`), and if it returns `.ok (.res r)`, then `r = .val (.int n)` with `int32Min ≤ n ≤ int32Max`.

**Static/program helper lemmas (under `WellFormed p insts ct φ`, proved first):**
1. `ct_keys_nodup` & `phi_sigs_nodup`: `(ct.map (·.key)).Nodup` and `(φ.map (·.sig)).Nodup` (converting membership `ci ∈ ct` / `fe ∈ φ` to `ct.lookup` / `φ.lookup`).
2. `chain_trans`: `D ∈ ct.chain D₀ → B ∈ ct.chain D → B ∈ ct.chain D₀` (needed for derived-to-base `Converts`, `CompositePtr`, and `this` typing in `Invoke`).
3. `chain_head_eq` & `chain_bases_zero_arg_ctor`: for `ci ∈ ct`, `(ct.chain ci.key).head? = some ci.key`, so `(ct.chain ci.key).reverse` is non-empty with last element `ci.key` and every preceding element `b` having `ct.effectiveCtor b = some bc` with `bc.params = []`.
4. `ΓValid ct Γ` (`∀ x τ, Γ.lookup x = some τ → isValidTy ct τ = true`, implied by `EnvTyped` + `WellFormed.instArgsNoVoid`):
   * `class_ty_is_lval`: under `WellFormed` + `ΓValid ct Γ`, `HasType ... Γ e κ.toTy k → k = .lv`.
   * `void_ty_is_prval`: under `WellFormed` + `ΓValid ct Γ`, `HasType ... Γ e .void k → k = .pr`.
   * `lval_isValidTy`: under `WellFormed` + `ΓValid ct Γ`, `HasType ... Γ e τ .lv → isValidTy ct τ = true` (rules out `.void` and `.nullT` lvalues, e.g., in `T-Cond-Lval`).
5. `finalOverrider_ret_eq`: if `S ∈ ct.chain D` and `ct.virt S m ps = true`, then `ct.finalOverrider D m ps = some (.method D' m ps)` where `φ.lookup (.method D' m ps) = some fe'` with `fe'.ret = md.ret` and `fe'.params.map (·.pty) = ps`.
6. `field_unique_in_chain`: if `S ∈ ct.chain D`, `D ∈ ct.chain D₀`, and `ct.memberLookup κ g = some (.field S fi)`, then `g` appears uniquely in `ct.fields D₀` with field type `fi.ty`.

**Store and environment typing invariants:**
1. **Location Type Map `Σ : Loc → Option CellTy`** (monotonic: `Σ ⊑ Σ'`, with `∀ ℓ, (Σ ℓ).isSome → ℓ < σ.size`):
   ```lean
   inductive CellTy where
     | valCell (τ : Ty)        -- isValidValueTy ct τ = true
     | objCell (D₀ : ClassKey) -- (ct.lookup D₀).isSome
     | arrCell (τ : Ty)        -- isValidValueTy ct τ = true
   ```
   Freed locations keep their `Σ` entry even after `Store.free` sets `σ[ℓ] = none`, while `Store.alloc` only assigns `ℓ = σ.size` (outside `dom Σ`). Thus `ValHasType ct Σ v τ` and `ResHasType ct Σ r τ k` are unconditionally preserved under `Σ ⊑ Σ'`.
2. **`StoreTyped ct Σ σ`**:
   * `∀ ℓ, (Store.lookup σ ℓ).isSome → (Σ ℓ).isSome` and `∀ ℓ, (Σ ℓ).isSome → ℓ < σ.size`.
   * If `Store.lookup σ ℓ = some (.val v)`, then `∃ τ, Σ ℓ = some (.valCell τ) ∧ ValHasType ct Σ v τ`.
   * If `Store.lookup σ ℓ = some .uninit`, then `∃ τ, Σ ℓ = some (.valCell τ)`.
   * If `Store.lookup σ ℓ = some (.obj D₀ D ph ḡ)`, then `Σ ℓ = some (.objCell D₀)`, `D ∈ ct.chain D₀`, `ḡ` maps each field `(fi, _)` of `ct.fields D₀` to a location `ℓ_g` with `Σ ℓ_g = some (.valCell fi.ty)`.
   * If `Store.lookup σ ℓ = some (.arr elems)`, then `∃ τ, Σ ℓ = some (.arrCell τ) ∧ ∀ ℓᵢ ∈ elems, Σ ℓᵢ = some (.valCell τ)`.
3. **`ValHasType ct Σ v τ`**:
   * `.int n` : `.int` (with `int32Min ≤ n ≤ int32Max`)
   * `.bool b` : `.bool`
   * `.unit` : `.void`
   * `.null` : `.nullT` or `.ptr τ`
   * `.ptr ℓ` : `.ptr (.cls qn ts)` when `∃ D₀, Σ ℓ = some (.objCell D₀) ∧ ⟨qn, ts⟩ ∈ ct.chain D₀`
   * `.ptr ℓ` : `.ptr τ` (`isValidValueTy ct τ`) when `Σ ℓ = some (.arrCell τ)`
4. **`ResHasType ct Σ r τ k`**:
   * `k = .pr`: `r = .val v ∧ ValHasType ct Σ v τ`
   * `k = .lv`: `r = .lval ℓ` with `∃ D₀, Σ ℓ = some (.objCell D₀) ∧ κ ∈ ct.chain D₀` when `τ = κ.toTy`, or `Σ ℓ = some (.valCell τ)` when `isValidValueTy ct τ`.
5. **`EnvTyped ct Σ Γ ρ ownerCls`**:
   * Every `Γ.lookup x = some τ` has `ρ.lookup x = some ℓ` with `ResHasType ct Σ (.lval ℓ) τ .lv`.
   * If `ownerCls = some C`, then `ρ.thisLoc = some ℓₜ` with `Σ ℓₜ = some (.valCell (.ptr C.toTy))`. (Note: `ℓₜ ∈ dom σ` is **not** required, because `rd σ (.lval ℓₜ)` returns `.err .danglingLoc`, never `.stuck`, when `Store.lookup σ ℓₜ = none`, and `Σ ℓₜ = some (.valCell _)` rules out `.obj`/`.arr`.)
6. **Mutual Constructing/Destroying Object Preservation Invariant:**
   Because `CellTy` partitions `Loc` into disjoint `.valCell`, `.objCell`, and `.arrCell`, every `L_blk`, `L_params`, `deleteArr` free list, and `delete` field list contains only `.valCell`/`.arrCell` locations, and `delete` rejects any `.obj` with `ph ≠ .live`. The mutual induction therefore preserves:
   * For `evalExpr`, `evalArgs`, `evalCmd`, `evalCmds`, `evalWhile`, `invoke`: for every `ℓ` with `Store.lookup σ ℓ = some (.obj D₀ D ph ḡ)` and `ph ≠ .live`, `Store.lookup σ' ℓ = some (.obj D₀ D ph ḡ)` (including `curCls = D`, since `newObj` allocates fresh `ℓ_new ≥ σ.size` and `delete` only updates `.live` objects).
   * For `runCtors ... ℓ_t` and `runDtors ... ℓ_t`: for every `ℓ ≠ ℓ_t` with `ph ≠ .live`, `Store.lookup σ' ℓ = Store.lookup σ ℓ`; and at `ℓ_t`, `Store.lookup σ' ℓ_t = some (.obj D₀ _ ph ḡ)` (preserving `D₀`, `ph`, and `ḡ`).
   Hence `runCtors`, `runDtors`, and `newObj`'s final `.live` transition never get stuck!

## 7. Source-Form Tracing & Admissible Rules

### 7.1 Origins Side Table, Canonical `AstPath`, & `Sig → BodyKey` Alignment
* Define in `CoreCpp/Transform.lean`:
  ```lean
  inductive BodyKey where
    | fn (pos : Nat)
    | method (pos : Nat) (idx : Nat)
    | ctor (pos : Nat)
    | dtor (pos : Nat)
    deriving Repr, BEq, DecidableEq, Inhabited

  abbrev AstPath := List Nat

  inductive Origin where
    | ifNoElse
    | forOuter
    | forWhile
    | arrowField
    | arrowCall
    | memberField
    | memberCall
    | writtenTy (srcTy : CoreCpp.Ty)
    deriving Repr

  abbrev OriginTable := List ((BodyKey × AstPath) × Origin)
  ```
* **Canonical `AstPath` child indices** (shared identically by `Transform.transformWithOrigins`, the tracing evaluator, and `printSourceExpr`/`printSourceCmd`):
  * Body root commands `body[i]`: `[i]`
  * `Cmd.block cs`: `cs[i]` at `p ++ [i]`
  * `Cmd.ite c t e`: `c` at `p ++ [0]`, `t[i]` at `p ++ [1, i]`, `e[j]` at `p ++ [2, j]`
  * `Cmd.while c body`: `c` at `p ++ [0]`, `body[i]` at `p ++ [1, i]`
    * Consequently, a desugared `for (c₀; e; cₛ) { c̄ }` (`.block [init', .while c' [.block body', step']]`) at `p` places `forOuter` at `p`, `init'` at `p ++ [0]`, `forWhile` at `p ++ [1]`, `c'` at `p ++ [1, 0]`, `body'[i]` at `p ++ [1, 1, 0, i]`, and `step'` at `p ++ [1, 1, 1]`.
  * `Cmd.assign lhs rhs`: `lhs` at `p ++ [0]`, `rhs` at `p ++ [1]`
  * `Cmd.decl _ _ e`, `declRef _ _ e`, `declAuto _ e`, `ret e`, `exprStmt e`, `delete e _`, `deleteArr e`: `e` at `p ++ [0]` (with `writtenTy` recorded at `p` for `decl`/`declRef`)
  * `Expr.unop _ e`, `field e _`, `deref e`, `newArr _ e _`: `e` at `p ++ [0]` (with `writtenTy` recorded at `p` for `newArr`)
  * `Expr.binop _ l r _`, `and l r`, `or l r`, `index l r _`: `l` at `p ++ [0]`, `r` at `p ++ [1]`
  * `Expr.cond c t e _`: `c` at `p ++ [0]`, `t` at `p ++ [1]`, `e` at `p ++ [2]`
  * `Expr.call _ args _`, `newObj _ args _`: `args[i]` at `p ++ [i]` (with `writtenTy` recorded at `p` for `newObj`)
  * `Expr.methodCall recv _ args _`: `recv` at `p ++ [0]`, `args[i]` at `p ++ [1 + i]`
* `Transform.transformWithOrigins : CoreCpp.Program → Except String (Bare.Program × OriginTable)` tracks `declPos` in exact `flattenDecl` preorder (incrementing on `clsFwd`, `clsDef`, `tmplDef`, `fnDecl`, `fnDef`, skipping `.ns`) and a `.method`-only counter `methodIdx` inside each `clsDef`/`tmplDef`. Prove `transform p = (transformWithOrigins p).map Prod.fst`.
* In `CoreCpp/Bare/Trace.lean`, `buildBodyKeyMap (p : Bare.Program) (ct : ClassTable) : List (Sig × BodyKey)` walks `flattenProgram p` and `ct` in `buildFunTable` order, mapping each `Sig` (including all template specializations sharing `ci.pos` and `ci.methods.zipIdx`) to its `BodyKey`.

### 7.2 Admissible Rules (`CoreCpp/Bare/TraceAdmissible.lean`)
Prove as Lean theorems directly over `CoreCpp.Bare.Dynamic`:
* **`If` without `else`**: `admissible_if_no_else_true`, `admissible_if_no_else_false`, `admissible_if_no_else_err` (condition error).
* **`For` (`{ c₀; while (e) { { c̄ } cₛ; } }`)**:
  * `admissible_for_init` (covering `.normal`, `.ret r`, and `.err ε` from the loop, freeing `c₀`'s `L₀` on `.normal`/`.ret`)
  * `admissible_for_init_err` (error in `c₀`)
  * `admissible_for_true` (induction step on `while`, freeing `L_body` after `c̄` and `L_step` after `cₛ` — noting `L_step = []` for `ExprStatement` — before repeating)
  * `admissible_for_false` (`e ⇒ false`)
  * `admissible_for_ret` (early `return` in `c̄`, freeing `L_body`)
  * `admissible_for_cond_err`, `admissible_for_body_err`, `admissible_for_step_err`
* **`Arrow` (`(*e).g`, `(*e).m(ē)^ι`)**:
  * `admissible_arrow_field`, `admissible_arrow_field_err` (receiver error, null, dangling, cdtor)
  * `admissible_arrow_call`, `admissible_arrow_recv_err`, `admissible_arrow_args_err`, `admissible_arrow_call_err`
* **`Member` (`(*this).g`, `(*this).m(ē)^ι`)**:
  * `admissible_member_field`, `admissible_member_field_err` (`this` read/deref error, `.notLiveObj`, `.cdtorAccess`)
  * `admissible_member_call`, `admissible_member_call_this_err` (`this` read/deref error), `admissible_member_call_args_err` (argument error), `admissible_member_call_invoke_err` (post-args `.notLiveObj`/`.cdtorAccess`/invoke error)

### 7.3 Recursive Source Printer & Board Renderer (`CoreCpp/Bare/Trace.lean` & `CoreCpp/Trace.lean`)
* Recursive `(OriginTable, BodyKey, AstPath)`-aware printers `printSourceExpr` and `printSourceCmd` use the canonical `AstPath` table so every nested desugaring prints cleanly in source form with zero Bare syntax (`(*p).x`, `(*this).x`, `else { }`, desugared `while`, or synthetic leading `::`) leaking into trace output:
  * `arrowField` at `p`: descends to `p ++ [0, 0]` for `e` inside `.field (.deref e) g`, printing `e->g`.
  * `arrowCall` at `p`: descends to `p ++ [0, 0]` for `e` and `p ++ [1 + i]` for arguments, printing `e->m(ē)`.
  * `memberField` prints `g`; `memberCall` prints `m(ē)` recursing on `p ++ [1 + i]`.
  * `ifNoElse` prints `if (c) { t }`; `forOuter` prints `for (initInline; c; stepInline) { body }` (inline formatter omits trailing `;` on `init` and `step` so no double `;` appears); `forWhile` prints `for (; c; stepInline) { body }`.
  * `writtenTy` prints source-written `CoreCpp.Ty` in `newObj`, `newArr`, `decl`, `declRef`.
  * `Invoke` signatures and `Store` object class tags recursively format `Ty` / `ClassKey` / `QualName` without synthetic leading `::` (including inside template arguments and pointer types, e.g. `Box<Node*>` instead of `::Box< ::Node*>`).
* Tracing evaluator collapses desugared subtrees into the admissible rules above, and the board renderer formats premises over the inference line, conclusion beneath, rule name on the right, legend for `ρ`, `σ`, and long subjects, factoring wide subtrees as `𝒟ₖ`.

## 8. CLI, Examples, Scripts, and Tests

* **Restoring array examples (PR 3 deliverable in `.claude/bare-core-cpp.md`):**
  Restore the 7 former `std::vector` examples rewritten with Core C++ arrays (`new τ[e]()`, `delete[]`) under `examples/`:
  * `examples/vector_sum.cpp` (array sum)
  * `examples/out_of_bounds.cpp` (UB-trapped, exit code 134)
  * `examples/operator_index.cpp` (class with `operator[]` backed by array)
  * `examples/reference_field.cpp`
  * `examples/reference_param_field.cpp`
  * `examples/stack_adt.cpp` (array-backed stack)
  * `examples/template_stack.cpp` (templated array-backed stack)
  Update `tests/CheckTest.lean` (`expectedOkExamples`) to include all 7 new array examples.
* **`Main.lean`**:
  * `usage`: `"usage: corecpp [bare|check|run|trace] <file | ->"`
  * `run <file | ->`: parses, checks, runs with default fuel `10_000_000`. Returns `(Int.emod v 256).toNat.toUInt32` on `val (.int v)`, prints runtime diagnostic to stderr and returns `134` on `err ε`, prints static/lex/parse error to stderr and returns `1`, prints fuel diagnostic to stderr and returns `2`.
  * `trace <file | ->`: prints board-style derivation in source form to stdout, returning same exit codes as `run`.
* **`bin/compare-bare` and `bin/compare`**:
  * Update `bin/compare-bare` so that on the 6 UB-trapped examples (`null_dereference.cpp`, `division_by_zero.cpp`, `overflow.cpp`, `double_delete.cpp`, `delete_nonvirtual.cpp`, `out_of_bounds.cpp`), it runs `bin/corecpp bare` and compiles both source and bare with `g++ -std=c++17`, while skipping runtime exit-code execution (which is non-deterministic UB under `g++`).
  * Add `bin/compare`:
    * Compiles every normal example in `examples/*.cpp` with `g++ -std=c++17` and asserts exit code equals `bin/corecpp run`.
    * Verifies exit code `134` on the 6 UB-trapped examples.
    * Verifies exit code `1` on the 2 statically rejected examples (`type_error.cpp`, `overload_ambiguous.cpp`).
* **`tests/DynamicTest.lean` and `tests/TraceTest.lean`**:
  * Tests all 40 examples in `examples/*.cpp` (38 well-typed: 32 normal + 6 UB-trapped exit 134; 2 static rejections exit 1).
  * Targeted tests for every corner case: `new int[0]()` + `*p` + `p[0]` + `delete[] p`, negative dynamic array size, `INT32_MIN / -1`, `INT32_MIN % -1`, `-INT32_MIN`, indeterminate field read vs ref-binding to indeterminate field, dangling reference return + subsequent read/write/bind, virtual dispatch inside constructor and destructor (`[class.cdtor]` ¶4), accessing derived field/method during base constructor/destructor (`[class.cdtor]` ¶3), `delete this` during constructor/destructor, `delete` of receiver inside method call argument, `return;` inside constructor/destructor, `return voidExpr;`, missing return in non-void function, `(c ? a : b) = v` lvalue conditional, `e;` discarding indeterminate lvalue without `rd`, operator overloading + `operator[]`, templates with multiple specializations sharing labels, `fib.cpp` and `primes.cpp` correctness & runtime.
  * Kernel-checked `CoreCpp.Dynamic.ProgEval` derivations via `EvalSound`.
  * Trace tests asserting `If`, `For-Init`/`For-True`/`For-False`/`For-Ret`, `Arrow`/`ArrowCall`, `MemberField`/`MemberCall`, nested `for` + `->` + `writtenTy` printing, `BodyKey` alignment across template specializations, and absence of Bare artifacts (`(*this)`, `(*p)`, leading `::`, desugared `while` for `for`).

## 9. Implementation Milestones

1. **M1 — Relational semantics & determinism:** `CoreCpp/Bare/Dynamic.lean`, `CoreCpp/Bare/DynamicDeterminism.lean`.
2. **M2 — Executable evaluator, soundness & completeness:** `CoreCpp/Bare/Eval.lean`, `CoreCpp/Bare/EvalSound.lean`, `CoreCpp/Bare/EvalComplete.lean`.
3. **M3 — Type soundness & preservation diagrams:** `CoreCpp/Bare/TypeSoundness.lean`, `CoreCpp/Bare/EvalCorrect.lean`, surface `CoreCpp/Dynamic.lean` through `CoreCpp/EvalCorrect.lean`.
4. **M4 — Origins, admissible rules & board trace:** `Transform.transformWithOrigins`, `CoreCpp/Bare/TraceAdmissible.lean`, `CoreCpp/Bare/Trace.lean`, `CoreCpp/Trace.lean`.
5. **M5 — Array examples, CLI, scripts & full test suite:** restore 7 array examples, update `Main.lean`, `bin/compare-bare`, `bin/compare`, `tests/CheckTest.lean`, `tests/DynamicTest.lean`, `tests/TraceTest.lean`, `CoreCpp.lean` exports; verify `lake build`, all test suites, `bin/compare-bare`, and `bin/compare`.
