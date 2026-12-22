import CoreCpp.Bare.Dynamic

set_option doc.verso true

/-!
# Admissible source-level derivation rules over Bare Core C++

Proves that every surface Core C++ construct desugared by
{lit}`CoreCpp.Transform` ({lit}`if` without {lit}`else`, {lit}`for`,
{lit}`e->g`, {lit}`e->m(ē)`, implicit member field {lit}`g`, and implicit
member call {lit}`m(ē)`) admits direct source-level big-step rules derivable
within {lit}`CoreCpp.Bare.Dynamic`.

The source-form tracer ({lit}`CoreCpp.Bare.Trace`) collapses the desugared
subtrees using these proven admissible rules so every displayed rule step is
backed by a verified theorem over {name}`CoreCpp.Bare.Dynamic.EvalExpr`,
{name}`CoreCpp.Bare.Dynamic.EvalCmd`, and {name}`CoreCpp.Bare.Dynamic.EvalCmds`.
-/

namespace CoreCpp.Bare.TraceAdmissible

open CoreCpp.Bare
open CoreCpp.Bare.Dynamic

/-! ## {lit}`if` without {lit}`else` ({lit}`if (c) { t } else { }`) -/

/--
Admissible rule {lit}`If-True` for {lit}`if (c) { t }` without {lit}`else`:
when {lit}`c` evaluates to {lit}`true`, execute {lit}`t` and free its block
locals {lit}`L` on normal or return exit (propagating errors unchanged).
-/
theorem admissible_if_no_else_true
    {ct : ClassTable} {φ : FunTable} {Δ : Delta}
    {entry : FunEntry} {ρ ρ₂ : Env} {σ σ₁ σ₂ : Store}
    {c : Expr} {t : List Cmd} {rc : Result} {ctrl : Ctrl} {L : List Loc}
    (hc : EvalExpr ct φ Δ entry ρ σ c (.res rc) σ₁)
    (hrd : rd σ₁ rc = .ok (.bool true))
    (ht : EvalCmds ct φ Δ entry ρ σ₁ t ctrl ρ₂ σ₂ L) :
    EvalCmd ct φ Δ entry ρ σ (.ite c t []) ctrl ρ
      (match ctrl with | .err _ => σ₂ | _ => Store.free σ₂ L) [] := by
  cases ctrl with
  | normal => exact .iteNormal hc hrd (by simpa using ht)
  | ret r => exact .iteRet hc hrd (by simpa using ht)
  | err ε => exact .iteErrBranch hc hrd (by simpa using ht)

/--
Admissible rule {lit}`If-False` for {lit}`if (c) { t }` without {lit}`else`:
when {lit}`c` evaluates to {lit}`false`, the command completes normally with
unchanged store and environment.
-/
theorem admissible_if_no_else_false
    {ct : ClassTable} {φ : FunTable} {Δ : Delta}
    {entry : FunEntry} {ρ : Env} {σ σ₁ : Store}
    {c : Expr} {t : List Cmd} {rc : Result}
    (hc : EvalExpr ct φ Δ entry ρ σ c (.res rc) σ₁)
    (hrd : rd σ₁ rc = .ok (.bool false)) :
    EvalCmd ct φ Δ entry ρ σ (.ite c t []) .normal ρ σ₁ [] := by
  have h := EvalCmd.iteNormal (t := t) (e := []) hc hrd (by simp; exact EvalCmds.nil)
  simpa using h

/--
Admissible error rule {lit}`If-Err` for {lit}`if (c) { t }` when evaluating or
reading the condition traps with {lean}`ε`.
-/
theorem admissible_if_no_else_err
    {ct : ClassTable} {φ : FunTable} {Δ : Delta}
    {entry : FunEntry} {ρ : Env} {σ σ₁ : Store}
    {c : Expr} {t : List Cmd} {ε : ErrKind}
    (herr : EvalExpr ct φ Δ entry ρ σ c (.err ε) σ₁ ∨
            ∃ rc, EvalExpr ct φ Δ entry ρ σ c (.res rc) σ₁ ∧ rd σ₁ rc = .err ε) :
    EvalCmd ct φ Δ entry ρ σ (.ite c t []) (.err ε) ρ σ₁ [] := by
  rcases herr with he | ⟨rc, hc, hrd⟩
  · exact .iteErrC he
  · exact .iteErrRdC hc hrd

/-! ## `for` ({lit}`{ init; while (cond) { { body } step; } }`) -/

/--
Admissible rule {lit}`For-Init` covering normal exit, early return, and runtime
error from the loop after {lit}`init` finishes normally. Frees {lit}`init`'s
allocated locals {lit}`L₀` on normal and return exit.
-/
theorem admissible_for_init
    {ct : ClassTable} {φ : FunTable} {Δ : Delta}
    {entry : FunEntry} {ρ ρ₁ : Env} {σ σ₁ σ₂ : Store}
    {init step : Cmd} {cond : Expr} {body : List Cmd}
    {L₀ : List Loc} {ctrl : Ctrl}
    (hinit : EvalCmd ct φ Δ entry ρ σ init .normal ρ₁ σ₁ L₀)
    (hloop : EvalCmd ct φ Δ entry ρ₁ σ₁ (.while cond [.block body, step]) ctrl ρ₁ σ₂ []) :
    EvalCmd ct φ Δ entry ρ σ (.block [init, .while cond [.block body, step]]) ctrl ρ
      (match ctrl with | .err _ => σ₂ | _ => Store.free σ₂ L₀) [] := by
  cases ctrl with
  | normal =>
    have hcs : EvalCmds ct φ Δ entry ρ σ [init, .while cond [.block body, step]]
        .normal ρ₁ σ₂ (L₀ ++ ([] ++ [])) :=
      .consNormal hinit (.consNormal hloop .nil)
    simpa using EvalCmd.blockNormal hcs
  | ret r =>
    have hcs : EvalCmds ct φ Δ entry ρ σ [init, .while cond [.block body, step]]
        (.ret r) ρ₁ σ₂ (L₀ ++ []) :=
      .consNormal hinit (.consRet hloop)
    simpa using EvalCmd.blockRet hcs
  | err ε =>
    have hcs : EvalCmds ct φ Δ entry ρ σ [init, .while cond [.block body, step]]
        (.err ε) ρ₁ σ₂ (L₀ ++ []) :=
      .consNormal hinit (.consErr hloop)
    exact .blockErr hcs

/--
Admissible rule {lit}`For-Init-Err` when the initializer {lit}`init` traps with
{lean}`ε`.
-/
theorem admissible_for_init_err
    {ct : ClassTable} {φ : FunTable} {Δ : Delta}
    {entry : FunEntry} {ρ ρ₁ : Env} {σ σ₁ : Store}
    {init step : Cmd} {cond : Expr} {body : List Cmd}
    {ε : ErrKind} {L₀ : List Loc}
    (hinit : EvalCmd ct φ Δ entry ρ σ init (.err ε) ρ₁ σ₁ L₀) :
    EvalCmd ct φ Δ entry ρ σ (.block [init, .while cond [.block body, step]]) (.err ε) ρ σ₁ [] :=
  .blockErr (.consErr hinit)

/--
Admissible rule {lit}`For-True` for one continuing iteration of a {lit}`for`
loop: {lit}`cond` evaluates to {lit}`true`, {lit}`body` finishes normally (with
its locals {lit}`L_b` freed), {lit}`step` finishes normally (with its locals
{lit}`L_s` freed), and the remaining iterations produce {lean}`ctrl`.
-/
theorem admissible_for_true
    {ct : ClassTable} {φ : FunTable} {Δ : Delta}
    {entry : FunEntry} {ρ ρ₂ ρ₃ : Env} {σ σ₁ σ₂ σ₃ σ₄ : Store}
    {cond : Expr} {body : List Cmd} {step : Cmd}
    {rc : Result} {L_b L_s : List Loc} {ctrl : Ctrl}
    (hcond : EvalExpr ct φ Δ entry ρ σ cond (.res rc) σ₁)
    (hrd : rd σ₁ rc = .ok (.bool true))
    (hbody : EvalCmds ct φ Δ entry ρ σ₁ body .normal ρ₂ σ₂ L_b)
    (hstep : EvalCmd ct φ Δ entry ρ (Store.free σ₂ L_b) step .normal ρ₃ σ₃ L_s)
    (hnext : EvalCmd ct φ Δ entry ρ (Store.free σ₃ L_s)
      (.while cond [.block body, step]) ctrl ρ σ₄ []) :
    EvalCmd ct φ Δ entry ρ σ (.while cond [.block body, step]) ctrl ρ σ₄ [] := by
  have hiter : EvalCmds ct φ Δ entry ρ σ₁ [.block body, step] .normal ρ₃ σ₃ ([] ++ (L_s ++ [])) :=
    .consNormal (.blockNormal hbody) (.consNormal hstep .nil)
  have hiter' : EvalCmds ct φ Δ entry ρ σ₁ [.block body, step] .normal ρ₃ σ₃ L_s := by
    simpa using hiter
  exact .whileTrueNormal hcond hrd hiter' hnext

/--
Admissible rule {lit}`For-False` when the loop condition evaluates to
{lit}`false`.
-/
theorem admissible_for_false
    {ct : ClassTable} {φ : FunTable} {Δ : Delta}
    {entry : FunEntry} {ρ : Env} {σ σ₁ : Store}
    {cond : Expr} {body : List Cmd} {step : Cmd} {rc : Result}
    (hcond : EvalExpr ct φ Δ entry ρ σ cond (.res rc) σ₁)
    (hrd : rd σ₁ rc = .ok (.bool false)) :
    EvalCmd ct φ Δ entry ρ σ (.while cond [.block body, step]) .normal ρ σ₁ [] :=
  .whileFalse hcond hrd

/--
Admissible rule {lit}`For-Ret` when {lit}`cond` evaluates to {lit}`true` and
{lit}`body` executes an early {lit}`return`, freeing {lit}`body`'s locals
{lit}`L_b`.
-/
theorem admissible_for_ret
    {ct : ClassTable} {φ : FunTable} {Δ : Delta}
    {entry : FunEntry} {ρ ρ₂ : Env} {σ σ₁ σ₂ : Store}
    {cond : Expr} {body : List Cmd} {step : Cmd}
    {rc r : Result} {L_b : List Loc}
    (hcond : EvalExpr ct φ Δ entry ρ σ cond (.res rc) σ₁)
    (hrd : rd σ₁ rc = .ok (.bool true))
    (hbody : EvalCmds ct φ Δ entry ρ σ₁ body (.ret r) ρ₂ σ₂ L_b) :
    EvalCmd ct φ Δ entry ρ σ (.while cond [.block body, step]) (.ret r) ρ (Store.free σ₂ L_b) [] := by
  have h := EvalCmd.whileTrueRet (body := [.block body, step]) hcond hrd (.consRet (.blockRet hbody))
  simpa using h

/--
Admissible rule {lit}`For-Cond-Err` when evaluating or reading the {lit}`for`
condition traps with {lean}`ε`.
-/
theorem admissible_for_cond_err
    {ct : ClassTable} {φ : FunTable} {Δ : Delta}
    {entry : FunEntry} {ρ : Env} {σ σ₁ : Store}
    {cond : Expr} {body : List Cmd} {step : Cmd} {ε : ErrKind}
    (herr : EvalExpr ct φ Δ entry ρ σ cond (.err ε) σ₁ ∨
            ∃ rc, EvalExpr ct φ Δ entry ρ σ cond (.res rc) σ₁ ∧ rd σ₁ rc = .err ε) :
    EvalCmd ct φ Δ entry ρ σ (.while cond [.block body, step]) (.err ε) ρ σ₁ [] := by
  rcases herr with he | ⟨rc, hc, hrd⟩
  · exact .whileErrC he
  · exact .whileErrRdC hc hrd

/--
Admissible rule {lit}`For-Body-Err` when {lit}`cond` evaluates to {lit}`true`
and {lit}`body` traps with {lean}`ε`.
-/
theorem admissible_for_body_err
    {ct : ClassTable} {φ : FunTable} {Δ : Delta}
    {entry : FunEntry} {ρ ρ₂ : Env} {σ σ₁ σ₂ : Store}
    {cond : Expr} {body : List Cmd} {step : Cmd}
    {rc : Result} {ε : ErrKind} {L_b : List Loc}
    (hcond : EvalExpr ct φ Δ entry ρ σ cond (.res rc) σ₁)
    (hrd : rd σ₁ rc = .ok (.bool true))
    (hbody : EvalCmds ct φ Δ entry ρ σ₁ body (.err ε) ρ₂ σ₂ L_b) :
    EvalCmd ct φ Δ entry ρ σ (.while cond [.block body, step]) (.err ε) ρ σ₂ [] :=
  .whileTrueErr hcond hrd (.consErr (.blockErr hbody))

/--
Admissible rule {lit}`For-Step-Err` when {lit}`cond` evaluates to {lit}`true`,
{lit}`body` finishes normally, and {lit}`step` traps with {lean}`ε`.
-/
theorem admissible_for_step_err
    {ct : ClassTable} {φ : FunTable} {Δ : Delta}
    {entry : FunEntry} {ρ ρ₂ ρ₃ : Env} {σ σ₁ σ₂ σ₃ : Store}
    {cond : Expr} {body : List Cmd} {step : Cmd}
    {rc : Result} {ε : ErrKind} {L_b L_s : List Loc}
    (hcond : EvalExpr ct φ Δ entry ρ σ cond (.res rc) σ₁)
    (hrd : rd σ₁ rc = .ok (.bool true))
    (hbody : EvalCmds ct φ Δ entry ρ σ₁ body .normal ρ₂ σ₂ L_b)
    (hstep : EvalCmd ct φ Δ entry ρ (Store.free σ₂ L_b) step (.err ε) ρ₃ σ₃ L_s) :
    EvalCmd ct φ Δ entry ρ σ (.while cond [.block body, step]) (.err ε) ρ σ₃ [] :=
  .whileTrueErr hcond hrd (.consNormal (.blockNormal hbody) (.consErr hstep))

/-! ## Pointer arrow field access ({lit}`e->g`, desugared to {lit}`(*e).g`) -/

/--
Admissible rule {lit}`Arrow-Field` for {lit}`e->g`: evaluate pointer {lit}`e`,
read {lit}`ptr ℓ`, look up live object {lit}`obj D₀ D ph fs` at {lit}`ℓ`, check
that {lit}`g` belongs to {lit}`D`, and return {lit}`lval ℓ_g`.
-/
theorem admissible_arrow_field
    {ct : ClassTable} {φ : FunTable} {Δ : Delta}
    {entry : FunEntry} {ρ : Env} {σ σ₁ : Store}
    {e : Expr} {g : String} {r : Result} {ℓ ℓ_g : Loc}
    {D₀ D : ClassKey} {ph : Phase} {fs : List (String × Loc)}
    (he : EvalExpr ct φ Δ entry ρ σ e (.res r) σ₁)
    (hrd : rd σ₁ r = .ok (.ptr ℓ))
    (hlk : Store.lookup σ₁ ℓ = some (.obj D₀ D ph fs))
    (hmem : g ∈ (ct.fields D).map (·.1.name))
    (hfl : fieldLookup fs g = some ℓ_g) :
    EvalExpr ct φ Δ entry ρ σ (.field (.deref e) g) (.res (.lval ℓ_g)) σ₁ :=
  .fieldOk (.derefObj he hrd hlk) hlk hmem hfl

/--
Admissible error rule {lit}`Arrow-Field-Err` for {lit}`e->g`, covering receiver
evaluation error, {name}`rd` error, null pointer, dangling pointer, and
constructor/destructor subobject violation ({lit}`[class.cdtor]` ¶3).
-/
theorem admissible_arrow_field_err
    {ct : ClassTable} {φ : FunTable} {Δ : Delta}
    {entry : FunEntry} {ρ : Env} {σ σ₁ : Store}
    {e : Expr} {g : String} {ε : ErrKind}
    (herr :
      EvalExpr ct φ Δ entry ρ σ e (.err ε) σ₁ ∨
      (∃ r, EvalExpr ct φ Δ entry ρ σ e (.res r) σ₁ ∧ rd σ₁ r = .err ε) ∨
      (ε = .nullDeref ∧ ∃ r, EvalExpr ct φ Δ entry ρ σ e (.res r) σ₁ ∧ rd σ₁ r = .ok .null) ∨
      (ε = .danglingLoc ∧ ∃ r ℓ, EvalExpr ct φ Δ entry ρ σ e (.res r) σ₁ ∧
        rd σ₁ r = .ok (.ptr ℓ) ∧ Store.lookup σ₁ ℓ = none) ∨
      (ε = .cdtorAccess ∧ ∃ r ℓ D₀ D ph fs,
        EvalExpr ct φ Δ entry ρ σ e (.res r) σ₁ ∧ rd σ₁ r = .ok (.ptr ℓ) ∧
        Store.lookup σ₁ ℓ = some (.obj D₀ D ph fs) ∧ g ∉ (ct.fields D).map (·.1.name))) :
    EvalExpr ct φ Δ entry ρ σ (.field (.deref e) g) (.err ε) σ₁ := by
  rcases herr with he | ⟨r, he, hrd⟩ | ⟨rfl, r, he, hrd⟩ | ⟨rfl, r, ℓ, he, hrd, hnone⟩ |
    ⟨rfl, r, ℓ, D₀, D, ph, fs, he, hrd, hobj, hnot⟩
  · exact .fieldErrE (.derefErrE he)
  · exact .fieldErrE (.derefErrRd he hrd)
  · exact .fieldErrE (.derefNull he hrd)
  · exact .fieldErrE (.derefDangling he hrd hnone)
  · exact .fieldCdtor (.derefObj he hrd hobj) hobj hnot

/-! ## Pointer arrow method call ({lit}`e->m(ē)`, desugared to {lit}`(*e).m(ē)`) -/

/--
Admissible rule {lit}`Arrow-Call` for {lit}`e->m(ē)` covering both static and
virtual dispatch.
-/
theorem admissible_arrow_call
    {ct : ClassTable} {φ : FunTable} {Δ : Delta}
    {entry : FunEntry} {ρ : Env} {σ σ₀ σ₁ σ₂ : Store}
    {e : Expr} {m : String} {es : List Expr} {ι : Label}
    {res : Res} {sig targetSig : Sig} {S D₀ D D₀' D' : ClassKey}
    {mn : MethodName} {ps : List ParamTy} {isV : Bool} {fe : FunEntry}
    {r : Result} {ℓ : Loc} {ph ph' : Phase} {fs fs' : List (String × Loc)}
    {args : List Result} {o : Outcome}
    (hΔ : Δ (entry.sig, ι) = some res)
    (hdec : decodeMethodRes res = some (sig, S, mn, ps, isV))
    (hφ : φ.lookup sig = some fe)
    (he : EvalExpr ct φ Δ entry ρ σ e (.res r) σ₀)
    (hrd : rd σ₀ r = .ok (.ptr ℓ))
    (hlk₀ : Store.lookup σ₀ ℓ = some (.obj D₀ D ph fs))
    (hargs : EvalArgs ct φ Δ entry ρ σ₀ es fe.params (.ok args) σ₁)
    (hlk₁ : Store.lookup σ₁ ℓ = some (.obj D₀' D' ph' fs'))
    (hch : S ∈ ct.chain D')
    (htarget : (isV = false ∧ targetSig = sig) ∨
               (isV = true ∧ ct.finalOverrider D' mn ps = some targetSig))
    (hinv : Invoke ct φ Δ targetSig (some ℓ) args σ₁ o σ₂) :
    EvalExpr ct φ Δ entry ρ σ (.methodCall (.deref e) m es ι) o σ₂ := by
  have hderef : EvalExpr ct φ Δ entry ρ σ (.deref e) (.res (.lval ℓ)) σ₀ :=
    .derefObj he hrd hlk₀
  cases res with
  | methodStatic s =>
    cases s with
    | method S' mn' ps' =>
      simp only [decodeMethodRes, Option.some.injEq, Prod.mk.injEq] at hdec
      rcases hdec with ⟨rfl, rfl, rfl, rfl, rfl⟩
      rcases htarget with ⟨_, rfl⟩ | ⟨habs, _⟩
      · exact .methodCallStatic hΔ hφ hderef hargs hlk₁ hch hinv
      · cases habs
    | _ => simp [decodeMethodRes] at hdec
  | methodVirtual s =>
    cases s with
    | method S' mn' ps' =>
      simp only [decodeMethodRes, Option.some.injEq, Prod.mk.injEq] at hdec
      rcases hdec with ⟨rfl, rfl, rfl, rfl, rfl⟩
      rcases htarget with ⟨habs, _⟩ | ⟨_, hfo⟩
      · cases habs
      · exact .methodCallVirtual hΔ hφ hderef hargs hlk₁ hch hfo hinv
    | _ => simp [decodeMethodRes] at hdec
  | _ => simp [decodeMethodRes] at hdec

/-- Admissible error rule {lit}`Arrow-Call-Recv-Err` when receiver evaluation
or dereferencing traps. -/
theorem admissible_arrow_recv_err
    {ct : ClassTable} {φ : FunTable} {Δ : Delta}
    {entry : FunEntry} {ρ : Env} {σ σ₀ : Store}
    {e : Expr} {m : String} {es : List Expr} {ι : Label}
    {res : Res} {sig : Sig} {S : ClassKey} {mn : MethodName} {ps : List ParamTy}
    {isV : Bool} {fe : FunEntry} {ε : ErrKind}
    (hΔ : Δ (entry.sig, ι) = some res)
    (hdec : decodeMethodRes res = some (sig, S, mn, ps, isV))
    (hφ : φ.lookup sig = some fe)
    (herr :
      EvalExpr ct φ Δ entry ρ σ e (.err ε) σ₀ ∨
      (∃ r, EvalExpr ct φ Δ entry ρ σ e (.res r) σ₀ ∧ rd σ₀ r = .err ε) ∨
      (ε = .nullDeref ∧ ∃ r, EvalExpr ct φ Δ entry ρ σ e (.res r) σ₀ ∧ rd σ₀ r = .ok .null) ∨
      (ε = .danglingLoc ∧ ∃ r ℓ, EvalExpr ct φ Δ entry ρ σ e (.res r) σ₀ ∧
        rd σ₀ r = .ok (.ptr ℓ) ∧ Store.lookup σ₀ ℓ = none)) :
    EvalExpr ct φ Δ entry ρ σ (.methodCall (.deref e) m es ι) (.err ε) σ₀ := by
  rcases herr with he | ⟨r, he, hrd⟩ | ⟨rfl, r, he, hrd⟩ | ⟨rfl, r, ℓ, he, hrd, hnone⟩
  · exact .methodCallErrRecv hΔ hdec hφ (.derefErrE he)
  · exact .methodCallErrRecv hΔ hdec hφ (.derefErrRd he hrd)
  · exact .methodCallErrRecv hΔ hdec hφ (.derefNull he hrd)
  · exact .methodCallErrRecv hΔ hdec hφ (.derefDangling he hrd hnone)

/-- Admissible error rule {lit}`Arrow-Call-Args-Err` when argument evaluation
traps after dereferencing the receiver. -/
theorem admissible_arrow_args_err
    {ct : ClassTable} {φ : FunTable} {Δ : Delta}
    {entry : FunEntry} {ρ : Env} {σ σ₀ σ₁ : Store}
    {e : Expr} {m : String} {es : List Expr} {ι : Label}
    {res : Res} {sig : Sig} {S D₀ D : ClassKey} {mn : MethodName} {ps : List ParamTy}
    {isV : Bool} {fe : FunEntry} {r : Result} {ℓ : Loc} {ph : Phase}
    {fs : List (String × Loc)} {ε : ErrKind}
    (hΔ : Δ (entry.sig, ι) = some res)
    (hdec : decodeMethodRes res = some (sig, S, mn, ps, isV))
    (hφ : φ.lookup sig = some fe)
    (he : EvalExpr ct φ Δ entry ρ σ e (.res r) σ₀)
    (hrd : rd σ₀ r = .ok (.ptr ℓ))
    (hlk₀ : Store.lookup σ₀ ℓ = some (.obj D₀ D ph fs))
    (hargs : EvalArgs ct φ Δ entry ρ σ₀ es fe.params (.err ε) σ₁) :
    EvalExpr ct φ Δ entry ρ σ (.methodCall (.deref e) m es ι) (.err ε) σ₁ :=
  .methodCallErrArgs hΔ hdec hφ (.derefObj he hrd hlk₀) hargs

/-- Admissible error rule {lit}`Arrow-Call-Err` when post-argument receiver
liveness, cdtor chain membership, or the method invocation itself traps. -/
theorem admissible_arrow_call_err
    {ct : ClassTable} {φ : FunTable} {Δ : Delta}
    {entry : FunEntry} {ρ : Env} {σ σ₀ σ₁ : Store}
    {e : Expr} {m : String} {es : List Expr} {ι : Label}
    {res : Res} {sig : Sig} {S D₀ D : ClassKey} {mn : MethodName} {ps : List ParamTy}
    {isV : Bool} {fe : FunEntry} {r : Result} {ℓ : Loc} {ph : Phase}
    {fs : List (String × Loc)} {args : List Result} {ε : ErrKind}
    (hΔ : Δ (entry.sig, ι) = some res)
    (hdec : decodeMethodRes res = some (sig, S, mn, ps, isV))
    (hφ : φ.lookup sig = some fe)
    (he : EvalExpr ct φ Δ entry ρ σ e (.res r) σ₀)
    (hrd : rd σ₀ r = .ok (.ptr ℓ))
    (hlk₀ : Store.lookup σ₀ ℓ = some (.obj D₀ D ph fs))
    (hargs : EvalArgs ct φ Δ entry ρ σ₀ es fe.params (.ok args) σ₁)
    (herr :
      (ε = .notLiveObj ∧ ¬ hasObj σ₁ ℓ) ∨
      (ε = .cdtorAccess ∧ ∃ D₀' D' ph' fs',
        Store.lookup σ₁ ℓ = some (.obj D₀' D' ph' fs') ∧ S ∉ ct.chain D')) :
    EvalExpr ct φ Δ entry ρ σ (.methodCall (.deref e) m es ι) (.err ε) σ₁ := by
  have hderef : EvalExpr ct φ Δ entry ρ σ (.deref e) (.res (.lval ℓ)) σ₀ :=
    .derefObj he hrd hlk₀
  rcases herr with ⟨rfl, hnot⟩ | ⟨rfl, D₀', D', ph', fs', hlk₁, hnot⟩
  · exact .methodCallNotObj hΔ hdec hφ hderef hargs hnot
  · exact .methodCallCdtor hΔ hdec hφ hderef hargs hlk₁ hnot

/-! ## Implicit member field access ({lit}`g`, desugared to {lit}`(*this).g`) -/

/--
Admissible rule {lit}`Member-Field` for unqualified member field {lit}`g`: read
{lit}`this` from {lit}`ρ.thisLoc`, look up {lit}`obj D₀ D ph fs` at {lit}`ℓ`,
check {lit}`g ∈ fields(D)`, and return {lit}`lval ℓ_g`.
-/
theorem admissible_member_field
    {ct : ClassTable} {φ : FunTable} {Δ : Delta}
    {entry : FunEntry} {ρ : Env} {σ : Store}
    {g : String} {ℓₜ ℓ ℓ_g : Loc}
    {D₀ D : ClassKey} {ph : Phase} {fs : List (String × Loc)}
    (hth : ρ.thisLoc = some ℓₜ)
    (hrd : rd σ (.lval ℓₜ) = .ok (.ptr ℓ))
    (hlk : Store.lookup σ ℓ = some (.obj D₀ D ph fs))
    (hmem : g ∈ (ct.fields D).map (·.1.name))
    (hfl : fieldLookup fs g = some ℓ_g) :
    EvalExpr ct φ Δ entry ρ σ (.field (.deref .this) g) (.res (.lval ℓ_g)) σ :=
  admissible_arrow_field (.thisVal hth hrd) rfl hlk hmem hfl

/--
Admissible error rule {lit}`Member-Field-Err` for unqualified member field
{lit}`g`, covering {lit}`this` read error, dangling {lit}`this`, and
constructor/destructor subobject violation ({lit}`[class.cdtor]` ¶3).
-/
theorem admissible_member_field_err
    {ct : ClassTable} {φ : FunTable} {Δ : Delta}
    {entry : FunEntry} {ρ : Env} {σ : Store}
    {g : String} {ℓₜ : Loc} {ε : ErrKind}
    (hth : ρ.thisLoc = some ℓₜ)
    (herr :
      rd σ (.lval ℓₜ) = .err ε ∨
      (ε = .nullDeref ∧ rd σ (.lval ℓₜ) = .ok .null) ∨
      (ε = .danglingLoc ∧ ∃ ℓ, rd σ (.lval ℓₜ) = .ok (.ptr ℓ) ∧ Store.lookup σ ℓ = none) ∨
      (ε = .cdtorAccess ∧ ∃ ℓ D₀ D ph fs,
        rd σ (.lval ℓₜ) = .ok (.ptr ℓ) ∧ Store.lookup σ ℓ = some (.obj D₀ D ph fs) ∧
        g ∉ (ct.fields D).map (·.1.name))) :
    EvalExpr ct φ Δ entry ρ σ (.field (.deref .this) g) (.err ε) σ := by
  rcases herr with hrd | ⟨rfl, hrd⟩ | ⟨rfl, ℓ, hrd, hnone⟩ | ⟨rfl, ℓ, D₀, D, ph, fs, hrd, hobj, hnot⟩
  · exact .fieldErrE (.derefErrE (.thisErr hth hrd))
  · exact .fieldErrE (.derefNull (.thisVal hth hrd) rfl)
  · exact .fieldErrE (.derefDangling (.thisVal hth hrd) rfl hnone)
  · exact .fieldCdtor (.derefObj (.thisVal hth hrd) rfl hobj) hobj hnot

/-! ## Implicit member method call ({lit}`m(ē)`, desugared to {lit}`(*this).m(ē)`) -/

/--
Admissible rule {lit}`Member-Call` for unqualified member method call
{lit}`m(ē)` covering both static and virtual dispatch.
-/
theorem admissible_member_call
    {ct : ClassTable} {φ : FunTable} {Δ : Delta}
    {entry : FunEntry} {ρ : Env} {σ σ₁ σ₂ : Store}
    {m : String} {es : List Expr} {ι : Label}
    {res : Res} {sig targetSig : Sig} {S D₀ D D₀' D' : ClassKey}
    {mn : MethodName} {ps : List ParamTy} {isV : Bool} {fe : FunEntry}
    {ℓₜ ℓ : Loc} {ph ph' : Phase} {fs fs' : List (String × Loc)}
    {args : List Result} {o : Outcome}
    (hΔ : Δ (entry.sig, ι) = some res)
    (hdec : decodeMethodRes res = some (sig, S, mn, ps, isV))
    (hφ : φ.lookup sig = some fe)
    (hth : ρ.thisLoc = some ℓₜ)
    (hrd : rd σ (.lval ℓₜ) = .ok (.ptr ℓ))
    (hlk₀ : Store.lookup σ ℓ = some (.obj D₀ D ph fs))
    (hargs : EvalArgs ct φ Δ entry ρ σ es fe.params (.ok args) σ₁)
    (hlk₁ : Store.lookup σ₁ ℓ = some (.obj D₀' D' ph' fs'))
    (hch : S ∈ ct.chain D')
    (htarget : (isV = false ∧ targetSig = sig) ∨
               (isV = true ∧ ct.finalOverrider D' mn ps = some targetSig))
    (hinv : Invoke ct φ Δ targetSig (some ℓ) args σ₁ o σ₂) :
    EvalExpr ct φ Δ entry ρ σ (.methodCall (.deref .this) m es ι) o σ₂ :=
  admissible_arrow_call hΔ hdec hφ (.thisVal hth hrd) rfl hlk₀ hargs hlk₁ hch htarget hinv

/-- Admissible error rule {lit}`Member-Call-This-Err` when reading or
dereferencing {lit}`this` traps. -/
theorem admissible_member_call_this_err
    {ct : ClassTable} {φ : FunTable} {Δ : Delta}
    {entry : FunEntry} {ρ : Env} {σ : Store}
    {m : String} {es : List Expr} {ι : Label}
    {res : Res} {sig : Sig} {S : ClassKey} {mn : MethodName} {ps : List ParamTy}
    {isV : Bool} {fe : FunEntry} {ℓₜ : Loc} {ε : ErrKind}
    (hΔ : Δ (entry.sig, ι) = some res)
    (hdec : decodeMethodRes res = some (sig, S, mn, ps, isV))
    (hφ : φ.lookup sig = some fe)
    (hth : ρ.thisLoc = some ℓₜ)
    (herr :
      rd σ (.lval ℓₜ) = .err ε ∨
      (ε = .nullDeref ∧ rd σ (.lval ℓₜ) = .ok .null) ∨
      (ε = .danglingLoc ∧ ∃ ℓ, rd σ (.lval ℓₜ) = .ok (.ptr ℓ) ∧ Store.lookup σ ℓ = none)) :
    EvalExpr ct φ Δ entry ρ σ (.methodCall (.deref .this) m es ι) (.err ε) σ := by
  rcases herr with hrd | ⟨rfl, hrd⟩ | ⟨rfl, ℓ, hrd, hnone⟩
  · exact .methodCallErrRecv hΔ hdec hφ (.derefErrE (.thisErr hth hrd))
  · exact .methodCallErrRecv hΔ hdec hφ (.derefNull (.thisVal hth hrd) rfl)
  · exact .methodCallErrRecv hΔ hdec hφ (.derefDangling (.thisVal hth hrd) rfl hnone)

/-- Admissible error rule {lit}`Member-Call-Args-Err` when argument evaluation
traps in an unqualified member call. -/
theorem admissible_member_call_args_err
    {ct : ClassTable} {φ : FunTable} {Δ : Delta}
    {entry : FunEntry} {ρ : Env} {σ σ₁ : Store}
    {m : String} {es : List Expr} {ι : Label}
    {res : Res} {sig : Sig} {S D₀ D : ClassKey} {mn : MethodName} {ps : List ParamTy}
    {isV : Bool} {fe : FunEntry} {ℓₜ ℓ : Loc} {ph : Phase}
    {fs : List (String × Loc)} {ε : ErrKind}
    (hΔ : Δ (entry.sig, ι) = some res)
    (hdec : decodeMethodRes res = some (sig, S, mn, ps, isV))
    (hφ : φ.lookup sig = some fe)
    (hth : ρ.thisLoc = some ℓₜ)
    (hrd : rd σ (.lval ℓₜ) = .ok (.ptr ℓ))
    (hlk₀ : Store.lookup σ ℓ = some (.obj D₀ D ph fs))
    (hargs : EvalArgs ct φ Δ entry ρ σ es fe.params (.err ε) σ₁) :
    EvalExpr ct φ Δ entry ρ σ (.methodCall (.deref .this) m es ι) (.err ε) σ₁ :=
  admissible_arrow_args_err hΔ hdec hφ (.thisVal hth hrd) rfl hlk₀ hargs

/-- Admissible error rule {lit}`Member-Call-Invoke-Err` when post-argument
receiver liveness or cdtor chain membership traps in an unqualified member
call. -/
theorem admissible_member_call_invoke_err
    {ct : ClassTable} {φ : FunTable} {Δ : Delta}
    {entry : FunEntry} {ρ : Env} {σ σ₁ : Store}
    {m : String} {es : List Expr} {ι : Label}
    {res : Res} {sig : Sig} {S D₀ D : ClassKey} {mn : MethodName} {ps : List ParamTy}
    {isV : Bool} {fe : FunEntry} {ℓₜ ℓ : Loc} {ph : Phase}
    {fs : List (String × Loc)} {args : List Result} {ε : ErrKind}
    (hΔ : Δ (entry.sig, ι) = some res)
    (hdec : decodeMethodRes res = some (sig, S, mn, ps, isV))
    (hφ : φ.lookup sig = some fe)
    (hth : ρ.thisLoc = some ℓₜ)
    (hrd : rd σ (.lval ℓₜ) = .ok (.ptr ℓ))
    (hlk₀ : Store.lookup σ ℓ = some (.obj D₀ D ph fs))
    (hargs : EvalArgs ct φ Δ entry ρ σ es fe.params (.ok args) σ₁)
    (herr :
      (ε = .notLiveObj ∧ ¬ hasObj σ₁ ℓ) ∨
      (ε = .cdtorAccess ∧ ∃ D₀' D' ph' fs',
        Store.lookup σ₁ ℓ = some (.obj D₀' D' ph' fs') ∧ S ∉ ct.chain D')) :
    EvalExpr ct φ Δ entry ρ σ (.methodCall (.deref .this) m es ι) (.err ε) σ₁ :=
  admissible_arrow_call_err hΔ hdec hφ (.thisVal hth hrd) rfl hlk₀ hargs herr

end CoreCpp.Bare.TraceAdmissible
