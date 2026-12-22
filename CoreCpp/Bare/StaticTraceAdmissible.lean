import CoreCpp.Bare.Static

set_option doc.verso true

/-!
# Admissible source-level typing rules over Bare Core C++

Proves that every surface Core C++ construct desugared by
{lit}`CoreCpp.Transform` ({lit}`if` without {lit}`else`, {lit}`for`,
{lit}`e->g`, {lit}`e->m(ē)`, implicit member field {lit}`g`, and implicit
member call {lit}`m(ē)`) admits direct source-level typing rules derivable
within {lit}`CoreCpp.Bare.Static`.

The source-form static tracer ({lit}`CoreCpp.Bare.StaticTrace`) collapses the
desugared typing subtrees using these proven admissible rules so every
displayed static rule step is backed by a verified theorem over
{name}`CoreCpp.Bare.Static.HasType`, {name}`CoreCpp.Bare.Static.CmdCheck`, and
{name}`CoreCpp.Bare.Static.CmdsCheck`.
-/

namespace CoreCpp.Bare.StaticTraceAdmissible

open CoreCpp.Bare
open CoreCpp.Bare.Static

/-! ## {lit}`if` without {lit}`else` ({lit}`if (c) { t } else { }`) -/

/--
Admissible typing rule {lit}`T-If` for {lit}`if (c) { t }` without {lit}`else`:
the condition has type {lit}`bool` and the then-branch checks from $`\Gamma` to
$`\Gamma_1`, leaving $`\Gamma` unchanged on exit without a synthetic empty
{lit}`else` premise.
-/
theorem admissible_t_if_no_else
    {fp : FlatProgram} {ct : ClassTable} {Δ : Delta} {entry : FunEntry}
    {Γ Γ₁ : TyEnv} {c : Expr} {k : ValCat} {t : List Cmd}
    (hc : HasType fp ct Δ entry Γ c .bool k)
    (ht : CmdsCheck fp ct Δ entry Γ t Γ₁) :
    CmdCheck fp ct Δ entry Γ (.ite c t []) Γ :=
  .tIte Γ Γ₁ Γ c k t [] hc ht (.nil Γ)

/-! ## `for` ({lit}`{ init; while (cond) { { body } step; } }`) -/

/--
Admissible typing rule {lit}`T-For` for {lit}`for (init; cond; step) { body }`:
{lit}`init` extends $`\Gamma` to $`\Gamma_1`; {lit}`cond` checks as {lit}`bool`
in $`\Gamma_1`; {lit}`body` checks in $`\Gamma_1` (its local bindings do not
escape to {lit}`step`); {lit}`step` checks in $`\Gamma_1`; and the whole
{lit}`for` loop restores $`\Gamma`.
-/
theorem admissible_t_for
    {fp : FlatProgram} {ct : ClassTable} {Δ : Delta} {entry : FunEntry}
    {Γ Γ₁ Γ₂ Γ₃ : TyEnv} {init step : Cmd} {cond : Expr} {k : ValCat} {body : List Cmd}
    (hinit : CmdCheck fp ct Δ entry Γ init Γ₁)
    (hcond : HasType fp ct Δ entry Γ₁ cond .bool k)
    (hbody : CmdsCheck fp ct Δ entry Γ₁ body Γ₂)
    (hstep : CmdCheck fp ct Δ entry Γ₁ step Γ₃) :
    CmdCheck fp ct Δ entry Γ (.block [init, .while cond [.block body, step]]) Γ :=
  .tBlock Γ Γ₁ [init, .while cond [.block body, step]]
    (.cons Γ Γ₁ Γ₁ init [.while cond [.block body, step]] hinit
      (.cons Γ₁ Γ₁ Γ₁ (.while cond [.block body, step]) []
        (.tWhile Γ₁ Γ₃ cond k [.block body, step] hcond
          (.cons Γ₁ Γ₁ Γ₃ (.block body) [step]
            (.tBlock Γ₁ Γ₂ body hbody)
            (.cons Γ₁ Γ₃ Γ₃ step [] hstep (.nil Γ₃))))
        (.nil Γ₁)))

/-! ## Pointer arrow field access ({lit}`e->g`, desugared to {lit}`(*e).g`) -/

/--
Admissible typing rule {lit}`T-Arrow` for {lit}`e->g`: given a pointer
{lit}`e : κ*` to a valid complete class {lit}`κ` with accessible field {lit}`g`
of type {lit}`τ`, {lit}`e->g` is an lvalue of type {lit}`τ`.
-/
theorem admissible_t_arrow_field
    {fp : FlatProgram} {ct : ClassTable} {Δ : Delta} {entry : FunEntry}
    {Γ : TyEnv} {e : Expr} {κ S : ClassKey} {k : ValCat} {g : String} {fi : FieldInfo}
    (he : HasType fp ct Δ entry Γ e (.ptr κ.toTy) k)
    (hvalid : isValidTy ct κ.toTy = true)
    (hcomp : ct.complete κ entry.pos entry.ownerCls = true)
    (hlk : ct.memberLookup κ g = some (.field S fi))
    (hacc : Accessible entry.ownerCls S fi.vis) :
    HasType fp ct Δ entry Γ (.field (.deref e) g) fi.ty .lv :=
  .tField Γ (.deref e) κ S .lv g fi (.tDeref Γ e κ.toTy k he hvalid) hcomp hlk hacc

/-! ## Pointer arrow method call ({lit}`e->m(ē)`, desugared to {lit}`(*e).m(ē)`) -/

/--
Admissible typing rule {lit}`T-ArrowCall` for {lit}`e->m(ē)` covering both
static and virtual dispatch without an intermediate {lit}`T-Deref` step.
-/
theorem admissible_t_arrow_call
    {fp : FlatProgram} {ct : ClassTable} {Δ : Delta} {entry : FunEntry}
    {Γ : TyEnv} {e : Expr} {κ S : ClassKey} {k : ValCat} {m : String}
    {es : List Expr} {args : List (Ty × ValCat)} {ms : List MethodInfo}
    {md : MethodInfo} {ι : Label}
    (he : HasType fp ct Δ entry Γ e (.ptr κ.toTy) k)
    (hvalid : isValidTy ct κ.toTy = true)
    (hcomp : ct.complete κ entry.pos entry.ownerCls = true)
    (hargs : ExprsType fp ct Δ entry Γ es args)
    (hlk : ct.memberLookup κ m = some (.methods S ms))
    (hviab : UniqueViableMethod ct entry.pos entry.ownerCls ms args md)
    (hacc : Accessible entry.ownerCls S md.vis)
    (hΔ : Δ (entry.sig, ι) = some (if ct.virt S (.ident m) md.paramTys
      then .methodVirtual (.method S (.ident m) md.paramTys)
      else .methodStatic (.method S (.ident m) md.paramTys))) :
    HasType fp ct Δ entry Γ (.methodCall (.deref e) m es ι) md.ret.ty (ParamTy.valCat md.ret) :=
  .tMethodCall Γ (.deref e) κ S .lv m es args ms md ι
    (.tDeref Γ e κ.toTy k he hvalid) hcomp hargs hlk hviab hacc hΔ

/-! ## Implicit member field access ({lit}`g`, desugared to {lit}`(*this).g`) -/

/--
Admissible typing axiom {lit}`T-MemberField` for unqualified member field
{lit}`g` inside a member body of {lit}`C`.
-/
theorem admissible_t_member_field
    {fp : FlatProgram} {ct : ClassTable} {Δ : Delta} {entry : FunEntry}
    {Γ : TyEnv} {C S : ClassKey} {g : String} {fi : FieldInfo}
    (hown : entry.ownerCls = some C)
    (hvalid : isValidTy ct C.toTy = true)
    (hcomp : ct.complete C entry.pos (some C) = true)
    (hlk : ct.memberLookup C g = some (.field S fi))
    (hacc : Accessible (some C) S fi.vis) :
    HasType fp ct Δ entry Γ (.field (.deref .this) g) fi.ty .lv :=
  admissible_t_arrow_field (.tThis Γ C hown) hvalid (hown ▸ hcomp) hlk (hown ▸ hacc)

/-! ## Implicit member method call ({lit}`m(ē)`, desugared to {lit}`(*this).m(ē)`) -/

/--
Admissible typing rule {lit}`T-MemberCall` for unqualified member method call
{lit}`m(ē)` inside a member body of {lit}`C`, covering both static and virtual
dispatch.
-/
theorem admissible_t_member_call
    {fp : FlatProgram} {ct : ClassTable} {Δ : Delta} {entry : FunEntry}
    {Γ : TyEnv} {C S : ClassKey} {m : String} {es : List Expr}
    {args : List (Ty × ValCat)} {ms : List MethodInfo} {md : MethodInfo} {ι : Label}
    (hown : entry.ownerCls = some C)
    (hvalid : isValidTy ct C.toTy = true)
    (hcomp : ct.complete C entry.pos (some C) = true)
    (hargs : ExprsType fp ct Δ entry Γ es args)
    (hlk : ct.memberLookup C m = some (.methods S ms))
    (hviab : UniqueViableMethod ct entry.pos (some C) ms args md)
    (hacc : Accessible (some C) S md.vis)
    (hΔ : Δ (entry.sig, ι) = some (if ct.virt S (.ident m) md.paramTys
      then .methodVirtual (.method S (.ident m) md.paramTys)
      else .methodStatic (.method S (.ident m) md.paramTys))) :
    HasType fp ct Δ entry Γ (.methodCall (.deref .this) m es ι) md.ret.ty (ParamTy.valCat md.ret) :=
  admissible_t_arrow_call (.tThis Γ C hown) hvalid (hown ▸ hcomp) hargs hlk
    (hown ▸ hviab) (hown ▸ hacc) hΔ

end CoreCpp.Bare.StaticTraceAdmissible
