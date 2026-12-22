import CoreCpp.Bare.Dynamic
import CoreCpp.Bare.StaticDeterminism

set_option doc.verso true

/-!
# Determinism of Bare Core C++ dynamic semantics

Proves that every relational dynamic judgment of Bare Core C++
({lit}`CoreCpp.Bare.Dynamic`) is deterministic up to exact equality, because
{name}`CoreCpp.Bare.Dynamic.Store.alloc` deterministically chooses {lit}`σ.size`
and every pair of rules for the same syntactic construct has disjoint side
conditions.

## Properties

* Extensionality in $`\Delta` ({lit}`evalExpr_delta_ext`, {lit}`invoke_delta_ext`, ...).
* Mutual determinism for expressions, argument lists, commands, command lists,
  invocations, constructor chains and destructor chains ({lit}`evalExpr_det`,
  {lit}`evalArgs_det`, {lit}`evalCmd_det`, {lit}`evalCmds_det`,
  {lit}`invoke_det`, {lit}`runCtors_det`, {lit}`runDtors_det`).
* Whole-program determinism ({lit}`progEval_det`):
  $`\vdash_B P \Downarrow o_1 \to \vdash_B P \Downarrow o_2 \to o_1 = o_2`.
-/

namespace CoreCpp.Bare.DynamicDeterminism

open CoreCpp.Bare
open CoreCpp.Bare.Dynamic

/-! ## Extensionality in $`\Delta` -/

theorem evalExpr_delta_ext {ct : ClassTable} {φ : FunTable} {Δ₁ Δ₂ : Delta}
    (hΔ : ∀ k, Δ₁ k = Δ₂ k) {entry ρ σ e o σ'}
    (h : EvalExpr ct φ Δ₁ entry ρ σ e o σ') :
    EvalExpr ct φ Δ₂ entry ρ σ e o σ' := by
  have heq : Δ₁ = Δ₂ := funext hΔ
  subst heq
  exact h

theorem evalArgs_delta_ext {ct : ClassTable} {φ : FunTable} {Δ₁ Δ₂ : Delta}
    (hΔ : ∀ k, Δ₁ k = Δ₂ k) {entry ρ σ es ps ao σ'}
    (h : EvalArgs ct φ Δ₁ entry ρ σ es ps ao σ') :
    EvalArgs ct φ Δ₂ entry ρ σ es ps ao σ' := by
  have heq : Δ₁ = Δ₂ := funext hΔ
  subst heq
  exact h

theorem evalCmd_delta_ext {ct : ClassTable} {φ : FunTable} {Δ₁ Δ₂ : Delta}
    (hΔ : ∀ k, Δ₁ k = Δ₂ k) {entry ρ σ c ctrl ρ' σ' L}
    (h : EvalCmd ct φ Δ₁ entry ρ σ c ctrl ρ' σ' L) :
    EvalCmd ct φ Δ₂ entry ρ σ c ctrl ρ' σ' L := by
  have heq : Δ₁ = Δ₂ := funext hΔ
  subst heq
  exact h

theorem evalCmds_delta_ext {ct : ClassTable} {φ : FunTable} {Δ₁ Δ₂ : Delta}
    (hΔ : ∀ k, Δ₁ k = Δ₂ k) {entry ρ σ cs ctrl ρ' σ' L}
    (h : EvalCmds ct φ Δ₁ entry ρ σ cs ctrl ρ' σ' L) :
    EvalCmds ct φ Δ₂ entry ρ σ cs ctrl ρ' σ' L := by
  have heq : Δ₁ = Δ₂ := funext hΔ
  subst heq
  exact h

theorem invoke_delta_ext {ct : ClassTable} {φ : FunTable} {Δ₁ Δ₂ : Delta}
    (hΔ : ∀ k, Δ₁ k = Δ₂ k) {sig recv? args σ o σ'}
    (h : Invoke ct φ Δ₁ sig recv? args σ o σ') :
    Invoke ct φ Δ₂ sig recv? args σ o σ' := by
  have heq : Δ₁ = Δ₂ := funext hΔ
  subst heq
  exact h

theorem runCtors_delta_ext {ct : ClassTable} {φ : FunTable} {Δ₁ Δ₂ : Delta}
    (hΔ : ∀ k, Δ₁ k = Δ₂ k) {cs ps ℓ args σ o σ'}
    (h : RunCtors ct φ Δ₁ cs ps ℓ args σ o σ') :
    RunCtors ct φ Δ₂ cs ps ℓ args σ o σ' := by
  have heq : Δ₁ = Δ₂ := funext hΔ
  subst heq
  exact h

theorem runDtors_delta_ext {ct : ClassTable} {φ : FunTable} {Δ₁ Δ₂ : Delta}
    (hΔ : ∀ k, Δ₁ k = Δ₂ k) {cs ℓ σ o σ'}
    (h : RunDtors ct φ Δ₁ cs ℓ σ o σ') :
    RunDtors ct φ Δ₂ cs ℓ σ o σ' := by
  have heq : Δ₁ = Δ₂ := funext hΔ
  subst heq
  exact h

/-! ## Mutual determinism of dynamic judgments -/

set_option maxHeartbeats 2000000 in
mutual

/-- Determinism of expression evaluation {name}`CoreCpp.Bare.Dynamic.EvalExpr`. -/
theorem evalExpr_det {ct : ClassTable} {φ : FunTable} {Δ : Delta}
    {entry : FunEntry} {ρ : Env} {σ : Store} {e : Expr}
    {o₁ o₂ : Outcome} {σ₁ σ₂ : Store}
    (h₁ : EvalExpr ct φ Δ entry ρ σ e o₁ σ₁)
    (h₂ : EvalExpr ct φ Δ entry ρ σ e o₂ σ₂) :
    o₁ = o₂ ∧ σ₁ = σ₂ := by
  match h₁ with
  | .intLit =>
    match h₂ with | .intLit => exact ⟨rfl, rfl⟩
  | .boolLit =>
    match h₂ with | .boolLit => exact ⟨rfl, rfl⟩
  | .nullptr =>
    match h₂ with | .nullptr => exact ⟨rfl, rfl⟩
  | .var hl₁ =>
    match h₂ with | .var hl₂ => rw [hl₁] at hl₂; cases hl₂; exact ⟨rfl, rfl⟩
  | .thisVal ht₁ hrd₁ =>
    match h₂ with
    | .thisVal ht₂ hrd₂ => rw [ht₁] at ht₂; cases ht₂; rw [hrd₁] at hrd₂; cases hrd₂; exact ⟨rfl, rfl⟩
    | .thisErr ht₂ hrd₂ => rw [ht₁] at ht₂; cases ht₂; rw [hrd₁] at hrd₂; cases hrd₂
  | .thisErr ht₁ hrd₁ =>
    match h₂ with
    | .thisVal ht₂ hrd₂ => rw [ht₁] at ht₂; cases ht₂; rw [hrd₁] at hrd₂; cases hrd₂
    | .thisErr ht₂ hrd₂ => rw [ht₁] at ht₂; cases ht₂; rw [hrd₁] at hrd₂; cases hrd₂; exact ⟨rfl, rfl⟩
  | .unopVal he₁ hrd₁ hop₁ =>
    match h₂ with
    | .unopVal he₂ hrd₂ hop₂ =>
      obtain ⟨hre, hσ⟩ := evalExpr_det he₁ he₂; cases hre; subst hσ
      rw [hrd₁] at hrd₂; cases hrd₂; rw [hop₁] at hop₂; cases hop₂; exact ⟨rfl, rfl⟩
    | .unopErrE he₂ => obtain ⟨hre, _⟩ := evalExpr_det he₁ he₂; cases hre
    | .unopErrRd he₂ hrd₂ =>
      obtain ⟨hre, hσ⟩ := evalExpr_det he₁ he₂; cases hre; subst hσ; rw [hrd₁] at hrd₂; cases hrd₂
    | .unopErrOp he₂ hrd₂ hop₂ =>
      obtain ⟨hre, hσ⟩ := evalExpr_det he₁ he₂; cases hre; subst hσ
      rw [hrd₁] at hrd₂; cases hrd₂; rw [hop₁] at hop₂; cases hop₂
  | .unopErrE he₁ =>
    match h₂ with
    | .unopErrE he₂ => exact evalExpr_det he₁ he₂
    | .unopVal he₂ .. | .unopErrRd he₂ .. | .unopErrOp he₂ .. =>
      obtain ⟨hre, _⟩ := evalExpr_det he₁ he₂; cases hre
  | .unopErrRd he₁ hrd₁ =>
    match h₂ with
    | .unopErrRd he₂ hrd₂ =>
      obtain ⟨hre, hσ⟩ := evalExpr_det he₁ he₂; cases hre; subst hσ; rw [hrd₁] at hrd₂; cases hrd₂; exact ⟨rfl, rfl⟩
    | .unopErrE he₂ => obtain ⟨hre, _⟩ := evalExpr_det he₁ he₂; cases hre
    | .unopVal he₂ hrd₂ _ | .unopErrOp he₂ hrd₂ _ =>
      obtain ⟨hre, hσ⟩ := evalExpr_det he₁ he₂; cases hre; subst hσ; rw [hrd₁] at hrd₂; cases hrd₂
  | .unopErrOp he₁ hrd₁ hop₁ =>
    match h₂ with
    | .unopErrOp he₂ hrd₂ hop₂ =>
      obtain ⟨hre, hσ⟩ := evalExpr_det he₁ he₂; cases hre; subst hσ
      rw [hrd₁] at hrd₂; cases hrd₂; rw [hop₁] at hop₂; cases hop₂; exact ⟨rfl, rfl⟩
    | .unopErrE he₂ => obtain ⟨hre, _⟩ := evalExpr_det he₁ he₂; cases hre
    | .unopErrRd he₂ hrd₂ =>
      obtain ⟨hre, hσ⟩ := evalExpr_det he₁ he₂; cases hre; subst hσ; rw [hrd₁] at hrd₂; cases hrd₂
    | .unopVal he₂ hrd₂ hop₂ =>
      obtain ⟨hre, hσ⟩ := evalExpr_det he₁ he₂; cases hre; subst hσ
      rw [hrd₁] at hrd₂; cases hrd₂; rw [hop₁] at hop₂; cases hop₂
  | .binopBuiltinVal hΔ₁ he₁ hrd₁ he₂ hrd₂ hop₁ =>
    match h₂ with
    | .binopBuiltinVal hΔ₂ he₁' hrd₁' he₂' hrd₂' hop₂ =>
      rw [hΔ₁] at hΔ₂; cases hΔ₂
      obtain ⟨hr1, hσ1⟩ := evalExpr_det he₁ he₁'; cases hr1; subst hσ1
      rw [hrd₁] at hrd₁'; cases hrd₁'
      obtain ⟨hr2, hσ2⟩ := evalExpr_det he₂ he₂'; cases hr2; subst hσ2
      rw [hrd₂] at hrd₂'; cases hrd₂'
      rw [hop₁] at hop₂; cases hop₂; exact ⟨rfl, rfl⟩
    | .binopBuiltinErr1 _ he₁' => obtain ⟨hr1, _⟩ := evalExpr_det he₁ he₁'; cases hr1
    | .binopBuiltinErrRd1 _ he₁' hrd₁' =>
      obtain ⟨hr1, hσ1⟩ := evalExpr_det he₁ he₁'; cases hr1; subst hσ1; rw [hrd₁] at hrd₁'; cases hrd₁'
    | .binopBuiltinErr2 _ he₁' _ he₂' =>
      obtain ⟨hr1, hσ1⟩ := evalExpr_det he₁ he₁'; cases hr1; subst hσ1
      obtain ⟨hr2, _⟩ := evalExpr_det he₂ he₂'; cases hr2
    | .binopBuiltinErrRd2 _ he₁' _ he₂' hrd₂' =>
      obtain ⟨hr1, hσ1⟩ := evalExpr_det he₁ he₁'; cases hr1; subst hσ1
      obtain ⟨hr2, hσ2⟩ := evalExpr_det he₂ he₂'; cases hr2; subst hσ2; rw [hrd₂] at hrd₂'; cases hrd₂'
    | .binopBuiltinErrOp hΔ₂ he₁' hrd₁' he₂' hrd₂' hop₂ =>
      rw [hΔ₁] at hΔ₂; cases hΔ₂
      obtain ⟨hr1, hσ1⟩ := evalExpr_det he₁ he₁'; cases hr1; subst hσ1; rw [hrd₁] at hrd₁'; cases hrd₁'
      obtain ⟨hr2, hσ2⟩ := evalExpr_det he₂ he₂'; cases hr2; subst hσ2; rw [hrd₂] at hrd₂'; cases hrd₂'
      rw [hop₁] at hop₂; cases hop₂
    | .binopMemberOk hΔ₂ .. | .binopMemberErr1 hΔ₂ .. | .binopMemberErr2 hΔ₂ ..
    | .binopMemberErrArg hΔ₂ .. | .binopMemberNotObj hΔ₂ .. | .binopMemberCdtor hΔ₂ .. =>
      rw [hΔ₁] at hΔ₂; cases hΔ₂
  | .binopBuiltinErr1 hΔ₁ he₁ =>
    match h₂ with
    | .binopBuiltinErr1 _ he₁' => exact evalExpr_det he₁ he₁'
    | .binopBuiltinVal _ he₁' .. | .binopBuiltinErrRd1 _ he₁' .. | .binopBuiltinErr2 _ he₁' ..
    | .binopBuiltinErrRd2 _ he₁' .. | .binopBuiltinErrOp _ he₁' .. =>
      obtain ⟨hr1, _⟩ := evalExpr_det he₁ he₁'; cases hr1
    | .binopMemberOk hΔ₂ .. | .binopMemberErr1 hΔ₂ .. | .binopMemberErr2 hΔ₂ ..
    | .binopMemberErrArg hΔ₂ .. | .binopMemberNotObj hΔ₂ .. | .binopMemberCdtor hΔ₂ .. =>
      rw [hΔ₁] at hΔ₂; cases hΔ₂
  | .binopBuiltinErrRd1 hΔ₁ he₁ hrd₁ =>
    match h₂ with
    | .binopBuiltinErrRd1 _ he₁' hrd₁' =>
      obtain ⟨hr1, hσ1⟩ := evalExpr_det he₁ he₁'; cases hr1; subst hσ1; rw [hrd₁] at hrd₁'; cases hrd₁'; exact ⟨rfl, rfl⟩
    | .binopBuiltinErr1 _ he₁' => obtain ⟨hr1, _⟩ := evalExpr_det he₁ he₁'; cases hr1
    | .binopBuiltinVal _ he₁' hrd₁' .. | .binopBuiltinErr2 _ he₁' hrd₁' ..
    | .binopBuiltinErrRd2 _ he₁' hrd₁' .. | .binopBuiltinErrOp _ he₁' hrd₁' .. =>
      obtain ⟨hr1, hσ1⟩ := evalExpr_det he₁ he₁'; cases hr1; subst hσ1; rw [hrd₁] at hrd₁'; cases hrd₁'
    | .binopMemberOk hΔ₂ .. | .binopMemberErr1 hΔ₂ .. | .binopMemberErr2 hΔ₂ ..
    | .binopMemberErrArg hΔ₂ .. | .binopMemberNotObj hΔ₂ .. | .binopMemberCdtor hΔ₂ .. =>
      rw [hΔ₁] at hΔ₂; cases hΔ₂
  | .binopBuiltinErr2 hΔ₁ he₁ hrd₁ he₂ =>
    match h₂ with
    | .binopBuiltinErr2 _ he₁' _ he₂' =>
      obtain ⟨hr1, hσ1⟩ := evalExpr_det he₁ he₁'; cases hr1; subst hσ1; exact evalExpr_det he₂ he₂'
    | .binopBuiltinErr1 _ he₁' => obtain ⟨hr1, _⟩ := evalExpr_det he₁ he₁'; cases hr1
    | .binopBuiltinErrRd1 _ he₁' hrd₁' =>
      obtain ⟨hr1, hσ1⟩ := evalExpr_det he₁ he₁'; cases hr1; subst hσ1; rw [hrd₁] at hrd₁'; cases hrd₁'
    | .binopBuiltinVal _ he₁' _ he₂' .. | .binopBuiltinErrRd2 _ he₁' _ he₂' ..
    | .binopBuiltinErrOp _ he₁' _ he₂' .. =>
      obtain ⟨hr1, hσ1⟩ := evalExpr_det he₁ he₁'; cases hr1; subst hσ1
      obtain ⟨hr2, _⟩ := evalExpr_det he₂ he₂'; cases hr2
    | .binopMemberOk hΔ₂ .. | .binopMemberErr1 hΔ₂ .. | .binopMemberErr2 hΔ₂ ..
    | .binopMemberErrArg hΔ₂ .. | .binopMemberNotObj hΔ₂ .. | .binopMemberCdtor hΔ₂ .. =>
      rw [hΔ₁] at hΔ₂; cases hΔ₂
  | .binopBuiltinErrRd2 hΔ₁ he₁ hrd₁ he₂ hrd₂ =>
    match h₂ with
    | .binopBuiltinErrRd2 _ he₁' _ he₂' hrd₂' =>
      obtain ⟨hr1, hσ1⟩ := evalExpr_det he₁ he₁'; cases hr1; subst hσ1
      obtain ⟨hr2, hσ2⟩ := evalExpr_det he₂ he₂'; cases hr2; subst hσ2
      rw [hrd₂] at hrd₂'; cases hrd₂'; exact ⟨rfl, rfl⟩
    | .binopBuiltinErr1 _ he₁' => obtain ⟨hr1, _⟩ := evalExpr_det he₁ he₁'; cases hr1
    | .binopBuiltinErrRd1 _ he₁' hrd₁' =>
      obtain ⟨hr1, hσ1⟩ := evalExpr_det he₁ he₁'; cases hr1; subst hσ1; rw [hrd₁] at hrd₁'; cases hrd₁'
    | .binopBuiltinErr2 _ he₁' _ he₂' =>
      obtain ⟨hr1, hσ1⟩ := evalExpr_det he₁ he₁'; cases hr1; subst hσ1
      obtain ⟨hr2, _⟩ := evalExpr_det he₂ he₂'; cases hr2
    | .binopBuiltinVal _ he₁' _ he₂' hrd₂' _ | .binopBuiltinErrOp _ he₁' _ he₂' hrd₂' _ =>
      obtain ⟨hr1, hσ1⟩ := evalExpr_det he₁ he₁'; cases hr1; subst hσ1
      obtain ⟨hr2, hσ2⟩ := evalExpr_det he₂ he₂'; cases hr2; subst hσ2; rw [hrd₂] at hrd₂'; cases hrd₂'
    | .binopMemberOk hΔ₂ .. | .binopMemberErr1 hΔ₂ .. | .binopMemberErr2 hΔ₂ ..
    | .binopMemberErrArg hΔ₂ .. | .binopMemberNotObj hΔ₂ .. | .binopMemberCdtor hΔ₂ .. =>
      rw [hΔ₁] at hΔ₂; cases hΔ₂
  | .binopBuiltinErrOp hΔ₁ he₁ hrd₁ he₂ hrd₂ hop₁ =>
    match h₂ with
    | .binopBuiltinErrOp hΔ₂ he₁' hrd₁' he₂' hrd₂' hop₂ =>
      rw [hΔ₁] at hΔ₂; cases hΔ₂
      obtain ⟨hr1, hσ1⟩ := evalExpr_det he₁ he₁'; cases hr1; subst hσ1; rw [hrd₁] at hrd₁'; cases hrd₁'
      obtain ⟨hr2, hσ2⟩ := evalExpr_det he₂ he₂'; cases hr2; subst hσ2; rw [hrd₂] at hrd₂'; cases hrd₂'
      rw [hop₁] at hop₂; cases hop₂; exact ⟨rfl, rfl⟩
    | .binopBuiltinErr1 _ he₁' => obtain ⟨hr1, _⟩ := evalExpr_det he₁ he₁'; cases hr1
    | .binopBuiltinErrRd1 _ he₁' hrd₁' =>
      obtain ⟨hr1, hσ1⟩ := evalExpr_det he₁ he₁'; cases hr1; subst hσ1; rw [hrd₁] at hrd₁'; cases hrd₁'
    | .binopBuiltinErr2 _ he₁' _ he₂' =>
      obtain ⟨hr1, hσ1⟩ := evalExpr_det he₁ he₁'; cases hr1; subst hσ1
      obtain ⟨hr2, _⟩ := evalExpr_det he₂ he₂'; cases hr2
    | .binopBuiltinErrRd2 _ he₁' _ he₂' hrd₂' =>
      obtain ⟨hr1, hσ1⟩ := evalExpr_det he₁ he₁'; cases hr1; subst hσ1
      obtain ⟨hr2, hσ2⟩ := evalExpr_det he₂ he₂'; cases hr2; subst hσ2; rw [hrd₂] at hrd₂'; cases hrd₂'
    | .binopBuiltinVal hΔ₂ he₁' hrd₁' he₂' hrd₂' hop₂ =>
      rw [hΔ₁] at hΔ₂; cases hΔ₂
      obtain ⟨hr1, hσ1⟩ := evalExpr_det he₁ he₁'; cases hr1; subst hσ1; rw [hrd₁] at hrd₁'; cases hrd₁'
      obtain ⟨hr2, hσ2⟩ := evalExpr_det he₂ he₂'; cases hr2; subst hσ2; rw [hrd₂] at hrd₂'; cases hrd₂'
      rw [hop₁] at hop₂; cases hop₂
    | .binopMemberOk hΔ₂ .. | .binopMemberErr1 hΔ₂ .. | .binopMemberErr2 hΔ₂ ..
    | .binopMemberErrArg hΔ₂ .. | .binopMemberNotObj hΔ₂ .. | .binopMemberCdtor hΔ₂ .. =>
      rw [hΔ₁] at hΔ₂; cases hΔ₂
  | .binopMemberOk hΔ₁ hφ₁ hp₁ he₁ he₂ had₁ hobj₁ hch₁ hinv₁ =>
    match h₂ with
    | .binopMemberOk hΔ₂ hφ₂ hp₂ he₁' he₂' had₂ _ _ hinv₂ =>
      rw [hΔ₁] at hΔ₂; cases hΔ₂; rw [hφ₁] at hφ₂; cases hφ₂; rw [hp₁] at hp₂; cases hp₂
      obtain ⟨hr1, hσ0⟩ := evalExpr_det he₁ he₁'; cases hr1; subst hσ0
      obtain ⟨hr2, hσ1⟩ := evalExpr_det he₂ he₂'; cases hr2; subst hσ1
      rw [had₁] at had₂; cases had₂
      exact invoke_det hinv₁ hinv₂
    | .binopMemberErr1 _ _ _ he₁' => obtain ⟨hr1, _⟩ := evalExpr_det he₁ he₁'; cases hr1
    | .binopMemberErr2 _ _ _ he₁' he₂' =>
      obtain ⟨hr1, hσ0⟩ := evalExpr_det he₁ he₁'; cases hr1; subst hσ0
      obtain ⟨hr2, _⟩ := evalExpr_det he₂ he₂'; cases hr2
    | .binopMemberErrArg hΔ₂ hφ₂ hp₂ he₁' he₂' had₂ =>
      rw [hΔ₁] at hΔ₂; cases hΔ₂; rw [hφ₁] at hφ₂; cases hφ₂; rw [hp₁] at hp₂; cases hp₂
      obtain ⟨hr1, hσ0⟩ := evalExpr_det he₁ he₁'; cases hr1; subst hσ0
      obtain ⟨hr2, hσ1⟩ := evalExpr_det he₂ he₂'; cases hr2; subst hσ1; rw [had₁] at had₂; cases had₂
    | .binopMemberNotObj _ _ _ he₁' he₂' _ hnot =>
      obtain ⟨hr1, hσ0⟩ := evalExpr_det he₁ he₁'; cases hr1; subst hσ0
      obtain ⟨hr2, hσ1⟩ := evalExpr_det he₂ he₂'; cases hr2; subst hσ1
      exact absurd ⟨_, _, _, _, hobj₁⟩ hnot
    | .binopMemberCdtor hΔ₂ _ _ he₁' he₂' _ hobj₂ hnot =>
      rw [hΔ₁] at hΔ₂; cases hΔ₂
      obtain ⟨hr1, hσ0⟩ := evalExpr_det he₁ he₁'; cases hr1; subst hσ0
      obtain ⟨hr2, hσ1⟩ := evalExpr_det he₂ he₂'; cases hr2; subst hσ1
      rw [hobj₁] at hobj₂; cases hobj₂; exact absurd hch₁ hnot
    | .binopBuiltinVal hΔ₂ .. | .binopBuiltinErr1 hΔ₂ .. | .binopBuiltinErrRd1 hΔ₂ ..
    | .binopBuiltinErr2 hΔ₂ .. | .binopBuiltinErrRd2 hΔ₂ .. | .binopBuiltinErrOp hΔ₂ .. =>
      rw [hΔ₁] at hΔ₂; cases hΔ₂
  | .binopMemberErr1 hΔ₁ _ _ he₁ =>
    match h₂ with
    | .binopMemberErr1 _ _ _ he₁' => exact evalExpr_det he₁ he₁'
    | .binopMemberOk _ _ _ he₁' .. | .binopMemberErr2 _ _ _ he₁' .. | .binopMemberErrArg _ _ _ he₁' ..
    | .binopMemberNotObj _ _ _ he₁' .. | .binopMemberCdtor _ _ _ he₁' .. =>
      obtain ⟨hr1, _⟩ := evalExpr_det he₁ he₁'; cases hr1
    | .binopBuiltinVal hΔ₂ .. | .binopBuiltinErr1 hΔ₂ .. | .binopBuiltinErrRd1 hΔ₂ ..
    | .binopBuiltinErr2 hΔ₂ .. | .binopBuiltinErrRd2 hΔ₂ .. | .binopBuiltinErrOp hΔ₂ .. =>
      rw [hΔ₁] at hΔ₂; cases hΔ₂
  | .binopMemberErr2 hΔ₁ _ _ he₁ he₂ =>
    match h₂ with
    | .binopMemberErr2 _ _ _ he₁' he₂' =>
      obtain ⟨hr1, hσ0⟩ := evalExpr_det he₁ he₁'; cases hr1; subst hσ0; exact evalExpr_det he₂ he₂'
    | .binopMemberErr1 _ _ _ he₁' => obtain ⟨hr1, _⟩ := evalExpr_det he₁ he₁'; cases hr1
    | .binopMemberOk _ _ _ he₁' he₂' .. | .binopMemberErrArg _ _ _ he₁' he₂' ..
    | .binopMemberNotObj _ _ _ he₁' he₂' .. | .binopMemberCdtor _ _ _ he₁' he₂' .. =>
      obtain ⟨hr1, hσ0⟩ := evalExpr_det he₁ he₁'; cases hr1; subst hσ0
      obtain ⟨hr2, _⟩ := evalExpr_det he₂ he₂'; cases hr2
    | .binopBuiltinVal hΔ₂ .. | .binopBuiltinErr1 hΔ₂ .. | .binopBuiltinErrRd1 hΔ₂ ..
    | .binopBuiltinErr2 hΔ₂ .. | .binopBuiltinErrRd2 hΔ₂ .. | .binopBuiltinErrOp hΔ₂ .. =>
      rw [hΔ₁] at hΔ₂; cases hΔ₂
  | .binopMemberErrArg hΔ₁ hφ₁ hp₁ he₁ he₂ had₁ =>
    match h₂ with
    | .binopMemberErrArg hΔ₂ hφ₂ hp₂ he₁' he₂' had₂ =>
      rw [hΔ₁] at hΔ₂; cases hΔ₂; rw [hφ₁] at hφ₂; cases hφ₂; rw [hp₁] at hp₂; cases hp₂
      obtain ⟨hr1, hσ0⟩ := evalExpr_det he₁ he₁'; cases hr1; subst hσ0
      obtain ⟨hr2, hσ1⟩ := evalExpr_det he₂ he₂'; cases hr2; subst hσ1
      rw [had₁] at had₂; cases had₂; exact ⟨rfl, rfl⟩
    | .binopMemberErr1 _ _ _ he₁' => obtain ⟨hr1, _⟩ := evalExpr_det he₁ he₁'; cases hr1
    | .binopMemberErr2 _ _ _ he₁' he₂' =>
      obtain ⟨hr1, hσ0⟩ := evalExpr_det he₁ he₁'; cases hr1; subst hσ0
      obtain ⟨hr2, _⟩ := evalExpr_det he₂ he₂'; cases hr2
    | .binopMemberOk hΔ₂ hφ₂ hp₂ he₁' he₂' had₂ .. | .binopMemberNotObj hΔ₂ hφ₂ hp₂ he₁' he₂' had₂ ..
    | .binopMemberCdtor hΔ₂ hφ₂ hp₂ he₁' he₂' had₂ .. =>
      rw [hΔ₁] at hΔ₂; cases hΔ₂; rw [hφ₁] at hφ₂; cases hφ₂; rw [hp₁] at hp₂; cases hp₂
      obtain ⟨hr1, hσ0⟩ := evalExpr_det he₁ he₁'; cases hr1; subst hσ0
      obtain ⟨hr2, hσ1⟩ := evalExpr_det he₂ he₂'; cases hr2; subst hσ1; rw [had₁] at had₂; cases had₂
    | .binopBuiltinVal hΔ₂ .. | .binopBuiltinErr1 hΔ₂ .. | .binopBuiltinErrRd1 hΔ₂ ..
    | .binopBuiltinErr2 hΔ₂ .. | .binopBuiltinErrRd2 hΔ₂ .. | .binopBuiltinErrOp hΔ₂ .. =>
      rw [hΔ₁] at hΔ₂; cases hΔ₂
  | .binopMemberNotObj hΔ₁ hφ₁ hp₁ he₁ he₂ had₁ hnot₁ =>
    match h₂ with
    | .binopMemberNotObj _ _ _ he₁' he₂' _ _ =>
      obtain ⟨hr1, hσ0⟩ := evalExpr_det he₁ he₁'; cases hr1; subst hσ0
      obtain ⟨_, hσ1⟩ := evalExpr_det he₂ he₂'; exact ⟨rfl, hσ1⟩
    | .binopMemberErr1 _ _ _ he₁' => obtain ⟨hr1, _⟩ := evalExpr_det he₁ he₁'; cases hr1
    | .binopMemberErr2 _ _ _ he₁' he₂' =>
      obtain ⟨hr1, hσ0⟩ := evalExpr_det he₁ he₁'; cases hr1; subst hσ0
      obtain ⟨hr2, _⟩ := evalExpr_det he₂ he₂'; cases hr2
    | .binopMemberErrArg hΔ₂ hφ₂ hp₂ he₁' he₂' had₂ =>
      rw [hΔ₁] at hΔ₂; cases hΔ₂; rw [hφ₁] at hφ₂; cases hφ₂; rw [hp₁] at hp₂; cases hp₂
      obtain ⟨hr1, hσ0⟩ := evalExpr_det he₁ he₁'; cases hr1; subst hσ0
      obtain ⟨hr2, hσ1⟩ := evalExpr_det he₂ he₂'; cases hr2; subst hσ1; rw [had₁] at had₂; cases had₂
    | .binopMemberOk _ _ _ he₁' he₂' _ hobj₂ .. | .binopMemberCdtor _ _ _ he₁' he₂' _ hobj₂ .. =>
      obtain ⟨hr1, hσ0⟩ := evalExpr_det he₁ he₁'; cases hr1; subst hσ0
      obtain ⟨hr2, hσ1⟩ := evalExpr_det he₂ he₂'; cases hr2; subst hσ1
      exact absurd ⟨_, _, _, _, hobj₂⟩ hnot₁
    | .binopBuiltinVal hΔ₂ .. | .binopBuiltinErr1 hΔ₂ .. | .binopBuiltinErrRd1 hΔ₂ ..
    | .binopBuiltinErr2 hΔ₂ .. | .binopBuiltinErrRd2 hΔ₂ .. | .binopBuiltinErrOp hΔ₂ .. =>
      rw [hΔ₁] at hΔ₂; cases hΔ₂
  | .binopMemberCdtor hΔ₁ hφ₁ hp₁ he₁ he₂ had₁ hobj₁ hnot₁ =>
    match h₂ with
    | .binopMemberCdtor _ _ _ he₁' he₂' _ _ _ =>
      obtain ⟨hr1, hσ0⟩ := evalExpr_det he₁ he₁'; cases hr1; subst hσ0
      obtain ⟨_, hσ1⟩ := evalExpr_det he₂ he₂'; exact ⟨rfl, hσ1⟩
    | .binopMemberErr1 _ _ _ he₁' => obtain ⟨hr1, _⟩ := evalExpr_det he₁ he₁'; cases hr1
    | .binopMemberErr2 _ _ _ he₁' he₂' =>
      obtain ⟨hr1, hσ0⟩ := evalExpr_det he₁ he₁'; cases hr1; subst hσ0
      obtain ⟨hr2, _⟩ := evalExpr_det he₂ he₂'; cases hr2
    | .binopMemberErrArg hΔ₂ hφ₂ hp₂ he₁' he₂' had₂ =>
      rw [hΔ₁] at hΔ₂; cases hΔ₂; rw [hφ₁] at hφ₂; cases hφ₂; rw [hp₁] at hp₂; cases hp₂
      obtain ⟨hr1, hσ0⟩ := evalExpr_det he₁ he₁'; cases hr1; subst hσ0
      obtain ⟨hr2, hσ1⟩ := evalExpr_det he₂ he₂'; cases hr2; subst hσ1; rw [had₁] at had₂; cases had₂
    | .binopMemberNotObj _ _ _ he₁' he₂' _ hnot =>
      obtain ⟨hr1, hσ0⟩ := evalExpr_det he₁ he₁'; cases hr1; subst hσ0
      obtain ⟨hr2, hσ1⟩ := evalExpr_det he₂ he₂'; cases hr2; subst hσ1
      exact absurd ⟨_, _, _, _, hobj₁⟩ hnot
    | .binopMemberOk hΔ₂ _ _ he₁' he₂' _ hobj₂ hch₂ _ =>
      rw [hΔ₁] at hΔ₂; cases hΔ₂
      obtain ⟨hr1, hσ0⟩ := evalExpr_det he₁ he₁'; cases hr1; subst hσ0
      obtain ⟨hr2, hσ1⟩ := evalExpr_det he₂ he₂'; cases hr2; subst hσ1
      rw [hobj₁] at hobj₂; cases hobj₂; exact absurd hch₂ hnot₁
    | .binopBuiltinVal hΔ₂ .. | .binopBuiltinErr1 hΔ₂ .. | .binopBuiltinErrRd1 hΔ₂ ..
    | .binopBuiltinErr2 hΔ₂ .. | .binopBuiltinErrRd2 hΔ₂ .. | .binopBuiltinErrOp hΔ₂ .. =>
      rw [hΔ₁] at hΔ₂; cases hΔ₂
  | .andFalse he₁ hrd₁ =>
    match h₂ with
    | .andFalse he₁' _ => obtain ⟨_, hσ1⟩ := evalExpr_det he₁ he₁'; exact ⟨rfl, hσ1⟩
    | .andErr1 he₁' => obtain ⟨hr, _⟩ := evalExpr_det he₁ he₁'; cases hr
    | .andTrue he₁' hrd₁' .. | .andErrRd1 he₁' hrd₁' .. | .andErr2 he₁' hrd₁' .. | .andErrRd2 he₁' hrd₁' .. =>
      obtain ⟨hr, hσ1⟩ := evalExpr_det he₁ he₁'; cases hr; subst hσ1; rw [hrd₁] at hrd₁'; cases hrd₁'
  | .andTrue he₁ hrd₁ he₂ hrd₂ =>
    match h₂ with
    | .andTrue he₁' _ he₂' hrd₂' =>
      obtain ⟨hr1, hσ1⟩ := evalExpr_det he₁ he₁'; cases hr1; subst hσ1
      obtain ⟨hr2, hσ2⟩ := evalExpr_det he₂ he₂'; cases hr2; subst hσ2
      rw [hrd₂] at hrd₂'; cases hrd₂'; exact ⟨rfl, rfl⟩
    | .andErr1 he₁' => obtain ⟨hr, _⟩ := evalExpr_det he₁ he₁'; cases hr
    | .andFalse he₁' hrd₁' | .andErrRd1 he₁' hrd₁' =>
      obtain ⟨hr, hσ1⟩ := evalExpr_det he₁ he₁'; cases hr; subst hσ1; rw [hrd₁] at hrd₁'; cases hrd₁'
    | .andErr2 he₁' _ he₂' =>
      obtain ⟨hr1, hσ1⟩ := evalExpr_det he₁ he₁'; cases hr1; subst hσ1
      obtain ⟨hr2, _⟩ := evalExpr_det he₂ he₂'; cases hr2
    | .andErrRd2 he₁' _ he₂' hrd₂' =>
      obtain ⟨hr1, hσ1⟩ := evalExpr_det he₁ he₁'; cases hr1; subst hσ1
      obtain ⟨hr2, hσ2⟩ := evalExpr_det he₂ he₂'; cases hr2; subst hσ2; rw [hrd₂] at hrd₂'; cases hrd₂'
  | .andErr1 he₁ =>
    match h₂ with
    | .andErr1 he₁' => exact evalExpr_det he₁ he₁'
    | .andFalse he₁' .. | .andTrue he₁' .. | .andErrRd1 he₁' .. | .andErr2 he₁' .. | .andErrRd2 he₁' .. =>
      obtain ⟨hr, _⟩ := evalExpr_det he₁ he₁'; cases hr
  | .andErrRd1 he₁ hrd₁ =>
    match h₂ with
    | .andErrRd1 he₁' hrd₁' =>
      obtain ⟨hr, hσ1⟩ := evalExpr_det he₁ he₁'; cases hr; subst hσ1; rw [hrd₁] at hrd₁'; cases hrd₁'; exact ⟨rfl, rfl⟩
    | .andErr1 he₁' => obtain ⟨hr, _⟩ := evalExpr_det he₁ he₁'; cases hr
    | .andFalse he₁' hrd₁' .. | .andTrue he₁' hrd₁' .. | .andErr2 he₁' hrd₁' .. | .andErrRd2 he₁' hrd₁' .. =>
      obtain ⟨hr, hσ1⟩ := evalExpr_det he₁ he₁'; cases hr; subst hσ1; rw [hrd₁] at hrd₁'; cases hrd₁'
  | .andErr2 he₁ hrd₁ he₂ =>
    match h₂ with
    | .andErr2 he₁' _ he₂' =>
      obtain ⟨hr1, hσ1⟩ := evalExpr_det he₁ he₁'; cases hr1; subst hσ1; exact evalExpr_det he₂ he₂'
    | .andErr1 he₁' => obtain ⟨hr, _⟩ := evalExpr_det he₁ he₁'; cases hr
    | .andFalse he₁' hrd₁' | .andErrRd1 he₁' hrd₁' =>
      obtain ⟨hr, hσ1⟩ := evalExpr_det he₁ he₁'; cases hr; subst hσ1; rw [hrd₁] at hrd₁'; cases hrd₁'
    | .andTrue he₁' _ he₂' .. | .andErrRd2 he₁' _ he₂' .. =>
      obtain ⟨hr1, hσ1⟩ := evalExpr_det he₁ he₁'; cases hr1; subst hσ1
      obtain ⟨hr2, _⟩ := evalExpr_det he₂ he₂'; cases hr2
  | .andErrRd2 he₁ hrd₁ he₂ hrd₂ =>
    match h₂ with
    | .andErrRd2 he₁' _ he₂' hrd₂' =>
      obtain ⟨hr1, hσ1⟩ := evalExpr_det he₁ he₁'; cases hr1; subst hσ1
      obtain ⟨hr2, hσ2⟩ := evalExpr_det he₂ he₂'; cases hr2; subst hσ2
      rw [hrd₂] at hrd₂'; cases hrd₂'; exact ⟨rfl, rfl⟩
    | .andErr1 he₁' => obtain ⟨hr, _⟩ := evalExpr_det he₁ he₁'; cases hr
    | .andFalse he₁' hrd₁' | .andErrRd1 he₁' hrd₁' =>
      obtain ⟨hr, hσ1⟩ := evalExpr_det he₁ he₁'; cases hr; subst hσ1; rw [hrd₁] at hrd₁'; cases hrd₁'
    | .andErr2 he₁' _ he₂' =>
      obtain ⟨hr1, hσ1⟩ := evalExpr_det he₁ he₁'; cases hr1; subst hσ1
      obtain ⟨hr2, _⟩ := evalExpr_det he₂ he₂'; cases hr2
    | .andTrue he₁' _ he₂' hrd₂' =>
      obtain ⟨hr1, hσ1⟩ := evalExpr_det he₁ he₁'; cases hr1; subst hσ1
      obtain ⟨hr2, hσ2⟩ := evalExpr_det he₂ he₂'; cases hr2; subst hσ2; rw [hrd₂] at hrd₂'; cases hrd₂'
  | .orTrue he₁ hrd₁ =>
    match h₂ with
    | .orTrue he₁' _ => obtain ⟨_, hσ1⟩ := evalExpr_det he₁ he₁'; exact ⟨rfl, hσ1⟩
    | .orErr1 he₁' => obtain ⟨hr, _⟩ := evalExpr_det he₁ he₁'; cases hr
    | .orFalse he₁' hrd₁' .. | .orErrRd1 he₁' hrd₁' .. | .orErr2 he₁' hrd₁' .. | .orErrRd2 he₁' hrd₁' .. =>
      obtain ⟨hr, hσ1⟩ := evalExpr_det he₁ he₁'; cases hr; subst hσ1; rw [hrd₁] at hrd₁'; cases hrd₁'
  | .orFalse he₁ hrd₁ he₂ hrd₂ =>
    match h₂ with
    | .orFalse he₁' _ he₂' hrd₂' =>
      obtain ⟨hr1, hσ1⟩ := evalExpr_det he₁ he₁'; cases hr1; subst hσ1
      obtain ⟨hr2, hσ2⟩ := evalExpr_det he₂ he₂'; cases hr2; subst hσ2
      rw [hrd₂] at hrd₂'; cases hrd₂'; exact ⟨rfl, rfl⟩
    | .orErr1 he₁' => obtain ⟨hr, _⟩ := evalExpr_det he₁ he₁'; cases hr
    | .orTrue he₁' hrd₁' | .orErrRd1 he₁' hrd₁' =>
      obtain ⟨hr, hσ1⟩ := evalExpr_det he₁ he₁'; cases hr; subst hσ1; rw [hrd₁] at hrd₁'; cases hrd₁'
    | .orErr2 he₁' _ he₂' =>
      obtain ⟨hr1, hσ1⟩ := evalExpr_det he₁ he₁'; cases hr1; subst hσ1
      obtain ⟨hr2, _⟩ := evalExpr_det he₂ he₂'; cases hr2
    | .orErrRd2 he₁' _ he₂' hrd₂' =>
      obtain ⟨hr1, hσ1⟩ := evalExpr_det he₁ he₁'; cases hr1; subst hσ1
      obtain ⟨hr2, hσ2⟩ := evalExpr_det he₂ he₂'; cases hr2; subst hσ2; rw [hrd₂] at hrd₂'; cases hrd₂'
  | .orErr1 he₁ =>
    match h₂ with
    | .orErr1 he₁' => exact evalExpr_det he₁ he₁'
    | .orTrue he₁' .. | .orFalse he₁' .. | .orErrRd1 he₁' .. | .orErr2 he₁' .. | .orErrRd2 he₁' .. =>
      obtain ⟨hr, _⟩ := evalExpr_det he₁ he₁'; cases hr
  | .orErrRd1 he₁ hrd₁ =>
    match h₂ with
    | .orErrRd1 he₁' hrd₁' =>
      obtain ⟨hr, hσ1⟩ := evalExpr_det he₁ he₁'; cases hr; subst hσ1; rw [hrd₁] at hrd₁'; cases hrd₁'; exact ⟨rfl, rfl⟩
    | .orErr1 he₁' => obtain ⟨hr, _⟩ := evalExpr_det he₁ he₁'; cases hr
    | .orTrue he₁' hrd₁' .. | .orFalse he₁' hrd₁' .. | .orErr2 he₁' hrd₁' .. | .orErrRd2 he₁' hrd₁' .. =>
      obtain ⟨hr, hσ1⟩ := evalExpr_det he₁ he₁'; cases hr; subst hσ1; rw [hrd₁] at hrd₁'; cases hrd₁'
  | .orErr2 he₁ hrd₁ he₂ =>
    match h₂ with
    | .orErr2 he₁' _ he₂' =>
      obtain ⟨hr1, hσ1⟩ := evalExpr_det he₁ he₁'; cases hr1; subst hσ1; exact evalExpr_det he₂ he₂'
    | .orErr1 he₁' => obtain ⟨hr, _⟩ := evalExpr_det he₁ he₁'; cases hr
    | .orTrue he₁' hrd₁' | .orErrRd1 he₁' hrd₁' =>
      obtain ⟨hr, hσ1⟩ := evalExpr_det he₁ he₁'; cases hr; subst hσ1; rw [hrd₁] at hrd₁'; cases hrd₁'
    | .orFalse he₁' _ he₂' .. | .orErrRd2 he₁' _ he₂' .. =>
      obtain ⟨hr1, hσ1⟩ := evalExpr_det he₁ he₁'; cases hr1; subst hσ1
      obtain ⟨hr2, _⟩ := evalExpr_det he₂ he₂'; cases hr2
  | .orErrRd2 he₁ hrd₁ he₂ hrd₂ =>
    match h₂ with
    | .orErrRd2 he₁' _ he₂' hrd₂' =>
      obtain ⟨hr1, hσ1⟩ := evalExpr_det he₁ he₁'; cases hr1; subst hσ1
      obtain ⟨hr2, hσ2⟩ := evalExpr_det he₂ he₂'; cases hr2; subst hσ2
      rw [hrd₂] at hrd₂'; cases hrd₂'; exact ⟨rfl, rfl⟩
    | .orErr1 he₁' => obtain ⟨hr, _⟩ := evalExpr_det he₁ he₁'; cases hr
    | .orTrue he₁' hrd₁' | .orErrRd1 he₁' hrd₁' =>
      obtain ⟨hr, hσ1⟩ := evalExpr_det he₁ he₁'; cases hr; subst hσ1; rw [hrd₁] at hrd₁'; cases hrd₁'
    | .orErr2 he₁' _ he₂' =>
      obtain ⟨hr1, hσ1⟩ := evalExpr_det he₁ he₁'; cases hr1; subst hσ1
      obtain ⟨hr2, _⟩ := evalExpr_det he₂ he₂'; cases hr2
    | .orFalse he₁' _ he₂' hrd₂' =>
      obtain ⟨hr1, hσ1⟩ := evalExpr_det he₁ he₁'; cases hr1; subst hσ1
      obtain ⟨hr2, hσ2⟩ := evalExpr_det he₂ he₂'; cases hr2; subst hσ2; rw [hrd₂] at hrd₂'; cases hrd₂'
  | .condLval hc₁ hrdc₁ hb₁ hΔ₁ =>
    match h₂ with
    | .condLval hc₂ hrdc₂ hb₂ _ =>
      obtain ⟨hrc, hσ1⟩ := evalExpr_det hc₁ hc₂; cases hrc; subst hσ1
      rw [hrdc₁] at hrdc₂; cases hrdc₂
      exact evalExpr_det hb₁ hb₂
    | .condPrval _ _ _ hΔ₂ _ | .condErrRdBranch _ _ _ hΔ₂ _ => rw [hΔ₁] at hΔ₂; cases hΔ₂
    | .condErrC hc₂ => obtain ⟨hrc, _⟩ := evalExpr_det hc₁ hc₂; cases hrc
    | .condErrRdC hc₂ hrdc₂ =>
      obtain ⟨hrc, hσ1⟩ := evalExpr_det hc₁ hc₂; cases hrc; subst hσ1; rw [hrdc₁] at hrdc₂; cases hrdc₂
    | .condErrBranch hc₂ hrdc₂ hb₂ =>
      obtain ⟨hrc, hσ1⟩ := evalExpr_det hc₁ hc₂; cases hrc; subst hσ1; rw [hrdc₁] at hrdc₂; cases hrdc₂
      obtain ⟨hrb, _⟩ := evalExpr_det hb₁ hb₂; cases hrb
  | .condPrval hc₁ hrdc₁ hb₁ hΔ₁ hrdb₁ =>
    match h₂ with
    | .condPrval hc₂ hrdc₂ hb₂ _ hrdb₂ =>
      obtain ⟨hrc, hσ1⟩ := evalExpr_det hc₁ hc₂; cases hrc; subst hσ1; rw [hrdc₁] at hrdc₂; cases hrdc₂
      obtain ⟨hrb, hσ2⟩ := evalExpr_det hb₁ hb₂; cases hrb; subst hσ2
      rw [hrdb₁] at hrdb₂; cases hrdb₂; exact ⟨rfl, rfl⟩
    | .condLval _ _ _ hΔ₂ => rw [hΔ₁] at hΔ₂; cases hΔ₂
    | .condErrC hc₂ => obtain ⟨hrc, _⟩ := evalExpr_det hc₁ hc₂; cases hrc
    | .condErrRdC hc₂ hrdc₂ =>
      obtain ⟨hrc, hσ1⟩ := evalExpr_det hc₁ hc₂; cases hrc; subst hσ1; rw [hrdc₁] at hrdc₂; cases hrdc₂
    | .condErrBranch hc₂ hrdc₂ hb₂ =>
      obtain ⟨hrc, hσ1⟩ := evalExpr_det hc₁ hc₂; cases hrc; subst hσ1; rw [hrdc₁] at hrdc₂; cases hrdc₂
      obtain ⟨hrb, _⟩ := evalExpr_det hb₁ hb₂; cases hrb
    | .condErrRdBranch hc₂ hrdc₂ hb₂ _ hrdb₂ =>
      obtain ⟨hrc, hσ1⟩ := evalExpr_det hc₁ hc₂; cases hrc; subst hσ1; rw [hrdc₁] at hrdc₂; cases hrdc₂
      obtain ⟨hrb, hσ2⟩ := evalExpr_det hb₁ hb₂; cases hrb; subst hσ2; rw [hrdb₁] at hrdb₂; cases hrdb₂
  | .condErrC hc₁ =>
    match h₂ with
    | .condErrC hc₂ => exact evalExpr_det hc₁ hc₂
    | .condLval hc₂ .. | .condPrval hc₂ .. | .condErrRdC hc₂ ..
    | .condErrBranch hc₂ .. | .condErrRdBranch hc₂ .. => obtain ⟨hrc, _⟩ := evalExpr_det hc₁ hc₂; cases hrc
  | .condErrRdC hc₁ hrdc₁ =>
    match h₂ with
    | .condErrRdC hc₂ hrdc₂ =>
      obtain ⟨hrc, hσ1⟩ := evalExpr_det hc₁ hc₂; cases hrc; subst hσ1; rw [hrdc₁] at hrdc₂; cases hrdc₂; exact ⟨rfl, rfl⟩
    | .condErrC hc₂ => obtain ⟨hrc, _⟩ := evalExpr_det hc₁ hc₂; cases hrc
    | .condLval hc₂ hrdc₂ .. | .condPrval hc₂ hrdc₂ .. | .condErrBranch hc₂ hrdc₂ ..
    | .condErrRdBranch hc₂ hrdc₂ .. =>
      obtain ⟨hrc, hσ1⟩ := evalExpr_det hc₁ hc₂; cases hrc; subst hσ1; rw [hrdc₁] at hrdc₂; cases hrdc₂
  | .condErrBranch hc₁ hrdc₁ hb₁ =>
    match h₂ with
    | .condErrBranch hc₂ hrdc₂ hb₂ =>
      obtain ⟨hrc, hσ1⟩ := evalExpr_det hc₁ hc₂; cases hrc; subst hσ1; rw [hrdc₁] at hrdc₂; cases hrdc₂
      exact evalExpr_det hb₁ hb₂
    | .condErrC hc₂ => obtain ⟨hrc, _⟩ := evalExpr_det hc₁ hc₂; cases hrc
    | .condErrRdC hc₂ hrdc₂ =>
      obtain ⟨hrc, hσ1⟩ := evalExpr_det hc₁ hc₂; cases hrc; subst hσ1; rw [hrdc₁] at hrdc₂; cases hrdc₂
    | .condLval hc₂ hrdc₂ hb₂ .. | .condPrval hc₂ hrdc₂ hb₂ .. | .condErrRdBranch hc₂ hrdc₂ hb₂ .. =>
      obtain ⟨hrc, hσ1⟩ := evalExpr_det hc₁ hc₂; cases hrc; subst hσ1; rw [hrdc₁] at hrdc₂; cases hrdc₂
      obtain ⟨hrb, _⟩ := evalExpr_det hb₁ hb₂; cases hrb
  | .condErrRdBranch hc₁ hrdc₁ hb₁ hΔ₁ hrdb₁ =>
    match h₂ with
    | .condErrRdBranch hc₂ hrdc₂ hb₂ _ hrdb₂ =>
      obtain ⟨hrc, hσ1⟩ := evalExpr_det hc₁ hc₂; cases hrc; subst hσ1; rw [hrdc₁] at hrdc₂; cases hrdc₂
      obtain ⟨hrb, hσ2⟩ := evalExpr_det hb₁ hb₂; cases hrb; subst hσ2
      rw [hrdb₁] at hrdb₂; cases hrdb₂; exact ⟨rfl, rfl⟩
    | .condLval _ _ _ hΔ₂ => rw [hΔ₁] at hΔ₂; cases hΔ₂
    | .condErrC hc₂ => obtain ⟨hrc, _⟩ := evalExpr_det hc₁ hc₂; cases hrc
    | .condErrRdC hc₂ hrdc₂ =>
      obtain ⟨hrc, hσ1⟩ := evalExpr_det hc₁ hc₂; cases hrc; subst hσ1; rw [hrdc₁] at hrdc₂; cases hrdc₂
    | .condErrBranch hc₂ hrdc₂ hb₂ =>
      obtain ⟨hrc, hσ1⟩ := evalExpr_det hc₁ hc₂; cases hrc; subst hσ1; rw [hrdc₁] at hrdc₂; cases hrdc₂
      obtain ⟨hrb, _⟩ := evalExpr_det hb₁ hb₂; cases hrb
    | .condPrval hc₂ hrdc₂ hb₂ _ hrdb₂ =>
      obtain ⟨hrc, hσ1⟩ := evalExpr_det hc₁ hc₂; cases hrc; subst hσ1; rw [hrdc₁] at hrdc₂; cases hrdc₂
      obtain ⟨hrb, hσ2⟩ := evalExpr_det hb₁ hb₂; cases hrb; subst hσ2; rw [hrdb₁] at hrdb₂; cases hrdb₂
  | .callOk hΔ₁ hφ₁ ha₁ hinv₁ =>
    match h₂ with
    | .callOk hΔ₂ hφ₂ ha₂ hinv₂ =>
      rw [hΔ₁] at hΔ₂; cases hΔ₂; rw [hφ₁] at hφ₂; cases hφ₂
      obtain ⟨hra, hσ1⟩ := evalArgs_det ha₁ ha₂; cases hra; subst hσ1
      exact invoke_det hinv₁ hinv₂
    | .callErrArgs hΔ₂ hφ₂ ha₂ =>
      rw [hΔ₁] at hΔ₂; cases hΔ₂; rw [hφ₁] at hφ₂; cases hφ₂
      obtain ⟨hra, _⟩ := evalArgs_det ha₁ ha₂; cases hra
  | .callErrArgs hΔ₁ hφ₁ ha₁ =>
    match h₂ with
    | .callErrArgs hΔ₂ hφ₂ ha₂ =>
      rw [hΔ₁] at hΔ₂; cases hΔ₂; rw [hφ₁] at hφ₂; cases hφ₂
      obtain ⟨hra, hσ1⟩ := evalArgs_det ha₁ ha₂; cases hra; exact ⟨rfl, hσ1⟩
    | .callOk hΔ₂ hφ₂ ha₂ _ =>
      rw [hΔ₁] at hΔ₂; cases hΔ₂; rw [hφ₁] at hφ₂; cases hφ₂
      obtain ⟨hra, _⟩ := evalArgs_det ha₁ ha₂; cases hra
  | .methodCallStatic hΔ₁ hφ₁ hr₁ ha₁ hobj₁ hch₁ hinv₁ =>
    match h₂ with
    | .methodCallStatic hΔ₂ hφ₂ hr₂ ha₂ _ _ hinv₂ =>
      rw [hΔ₁] at hΔ₂; cases hΔ₂; rw [hφ₁] at hφ₂; cases hφ₂
      obtain ⟨hrr, hσ0⟩ := evalExpr_det hr₁ hr₂; cases hrr; subst hσ0
      obtain ⟨hra, hσ1⟩ := evalArgs_det ha₁ ha₂; cases hra; subst hσ1
      exact invoke_det hinv₁ hinv₂
    | .methodCallVirtual hΔ₂ .. => rw [hΔ₁] at hΔ₂; cases hΔ₂
    | .methodCallErrRecv _ _ _ hr₂ => obtain ⟨hrr, _⟩ := evalExpr_det hr₁ hr₂; cases hrr
    | .methodCallErrArgs hΔ₂ hdec₂ hφ₂ hr₂ ha₂ =>
      rw [hΔ₁] at hΔ₂; cases hΔ₂; simp [decodeMethodRes] at hdec₂
      rcases hdec₂ with ⟨rfl, rfl, rfl, rfl, rfl⟩; rw [hφ₁] at hφ₂; cases hφ₂
      obtain ⟨hrr, hσ0⟩ := evalExpr_det hr₁ hr₂; cases hrr; subst hσ0
      obtain ⟨hra, _⟩ := evalArgs_det ha₁ ha₂; cases hra
    | .methodCallNotObj hΔ₂ hdec₂ hφ₂ hr₂ ha₂ hnot =>
      rw [hΔ₁] at hΔ₂; cases hΔ₂; simp [decodeMethodRes] at hdec₂
      rcases hdec₂ with ⟨rfl, rfl, rfl, rfl, rfl⟩; rw [hφ₁] at hφ₂; cases hφ₂
      obtain ⟨hrr, hσ0⟩ := evalExpr_det hr₁ hr₂; cases hrr; subst hσ0
      obtain ⟨hra, hσ1⟩ := evalArgs_det ha₁ ha₂; cases hra; subst hσ1
      exact absurd ⟨_, _, _, _, hobj₁⟩ hnot
    | .methodCallCdtor hΔ₂ hdec₂ hφ₂ hr₂ ha₂ hobj₂ hnot =>
      rw [hΔ₁] at hΔ₂; cases hΔ₂; simp [decodeMethodRes] at hdec₂
      rcases hdec₂ with ⟨rfl, rfl, rfl, rfl, rfl⟩; rw [hφ₁] at hφ₂; cases hφ₂
      obtain ⟨hrr, hσ0⟩ := evalExpr_det hr₁ hr₂; cases hrr; subst hσ0
      obtain ⟨hra, hσ1⟩ := evalArgs_det ha₁ ha₂; cases hra; subst hσ1
      rw [hobj₁] at hobj₂; cases hobj₂; exact absurd hch₁ hnot
  | .methodCallVirtual hΔ₁ hφ₁ hr₁ ha₁ hobj₁ hch₁ hfo₁ hinv₁ =>
    match h₂ with
    | .methodCallVirtual hΔ₂ hφ₂ hr₂ ha₂ hobj₂ _ hfo₂ hinv₂ =>
      rw [hΔ₁] at hΔ₂; cases hΔ₂; rw [hφ₁] at hφ₂; cases hφ₂
      obtain ⟨hrr, hσ0⟩ := evalExpr_det hr₁ hr₂; cases hrr; subst hσ0
      obtain ⟨hra, hσ1⟩ := evalArgs_det ha₁ ha₂; cases hra; subst hσ1
      rw [hobj₁] at hobj₂; cases hobj₂; rw [hfo₁] at hfo₂; cases hfo₂
      exact invoke_det hinv₁ hinv₂
    | .methodCallStatic hΔ₂ .. => rw [hΔ₁] at hΔ₂; cases hΔ₂
    | .methodCallErrRecv _ _ _ hr₂ => obtain ⟨hrr, _⟩ := evalExpr_det hr₁ hr₂; cases hrr
    | .methodCallErrArgs hΔ₂ hdec₂ hφ₂ hr₂ ha₂ =>
      rw [hΔ₁] at hΔ₂; cases hΔ₂; simp [decodeMethodRes] at hdec₂
      rcases hdec₂ with ⟨rfl, rfl, rfl, rfl, rfl⟩; rw [hφ₁] at hφ₂; cases hφ₂
      obtain ⟨hrr, hσ0⟩ := evalExpr_det hr₁ hr₂; cases hrr; subst hσ0
      obtain ⟨hra, _⟩ := evalArgs_det ha₁ ha₂; cases hra
    | .methodCallNotObj hΔ₂ hdec₂ hφ₂ hr₂ ha₂ hnot =>
      rw [hΔ₁] at hΔ₂; cases hΔ₂; simp [decodeMethodRes] at hdec₂
      rcases hdec₂ with ⟨rfl, rfl, rfl, rfl, rfl⟩; rw [hφ₁] at hφ₂; cases hφ₂
      obtain ⟨hrr, hσ0⟩ := evalExpr_det hr₁ hr₂; cases hrr; subst hσ0
      obtain ⟨hra, hσ1⟩ := evalArgs_det ha₁ ha₂; cases hra; subst hσ1
      exact absurd ⟨_, _, _, _, hobj₁⟩ hnot
    | .methodCallCdtor hΔ₂ hdec₂ hφ₂ hr₂ ha₂ hobj₂ hnot =>
      rw [hΔ₁] at hΔ₂; cases hΔ₂; simp [decodeMethodRes] at hdec₂
      rcases hdec₂ with ⟨rfl, rfl, rfl, rfl, rfl⟩; rw [hφ₁] at hφ₂; cases hφ₂
      obtain ⟨hrr, hσ0⟩ := evalExpr_det hr₁ hr₂; cases hrr; subst hσ0
      obtain ⟨hra, hσ1⟩ := evalArgs_det ha₁ ha₂; cases hra; subst hσ1
      rw [hobj₁] at hobj₂; cases hobj₂; exact absurd hch₁ hnot
  | .methodCallErrRecv _ _ _ hr₁ =>
    match h₂ with
    | .methodCallErrRecv _ _ _ hr₂ => exact evalExpr_det hr₁ hr₂
    | .methodCallStatic _ _ hr₂ .. | .methodCallVirtual _ _ hr₂ ..
    | .methodCallErrArgs _ _ _ hr₂ .. | .methodCallNotObj _ _ _ hr₂ ..
    | .methodCallCdtor _ _ _ hr₂ .. => obtain ⟨hrr, _⟩ := evalExpr_det hr₁ hr₂; cases hrr
  | .methodCallErrArgs hΔ₁ hdec₁ hφ₁ hr₁ ha₁ =>
    match h₂ with
    | .methodCallErrArgs hΔ₂ hdec₂ hφ₂ hr₂ ha₂ =>
      rw [hΔ₁] at hΔ₂; cases hΔ₂; rw [hdec₁] at hdec₂; cases hdec₂; rw [hφ₁] at hφ₂; cases hφ₂
      obtain ⟨hrr, hσ0⟩ := evalExpr_det hr₁ hr₂; cases hrr; subst hσ0
      obtain ⟨hra, hσ1⟩ := evalArgs_det ha₁ ha₂; cases hra; exact ⟨rfl, hσ1⟩
    | .methodCallErrRecv _ _ _ hr₂ => obtain ⟨hrr, _⟩ := evalExpr_det hr₁ hr₂; cases hrr
    | .methodCallStatic hΔ₂ hφ₂ hr₂ ha₂ .. =>
      rw [hΔ₂] at hΔ₁; cases hΔ₁; simp [decodeMethodRes] at hdec₁
      rcases hdec₁ with ⟨rfl, rfl, rfl, rfl, rfl⟩; rw [hφ₁] at hφ₂; cases hφ₂
      obtain ⟨hrr, hσ0⟩ := evalExpr_det hr₁ hr₂; cases hrr; subst hσ0
      obtain ⟨hra, _⟩ := evalArgs_det ha₁ ha₂; cases hra
    | .methodCallVirtual hΔ₂ hφ₂ hr₂ ha₂ .. =>
      rw [hΔ₂] at hΔ₁; cases hΔ₁; simp [decodeMethodRes] at hdec₁
      rcases hdec₁ with ⟨rfl, rfl, rfl, rfl, rfl⟩; rw [hφ₁] at hφ₂; cases hφ₂
      obtain ⟨hrr, hσ0⟩ := evalExpr_det hr₁ hr₂; cases hrr; subst hσ0
      obtain ⟨hra, _⟩ := evalArgs_det ha₁ ha₂; cases hra
    | .methodCallNotObj hΔ₂ hdec₂ hφ₂ hr₂ ha₂ _ | .methodCallCdtor hΔ₂ hdec₂ hφ₂ hr₂ ha₂ .. =>
      rw [hΔ₁] at hΔ₂; cases hΔ₂; rw [hdec₁] at hdec₂; cases hdec₂; rw [hφ₁] at hφ₂; cases hφ₂
      obtain ⟨hrr, hσ0⟩ := evalExpr_det hr₁ hr₂; cases hrr; subst hσ0
      obtain ⟨hra, _⟩ := evalArgs_det ha₁ ha₂; cases hra
  | .methodCallNotObj hΔ₁ hdec₁ hφ₁ hr₁ ha₁ hnot₁ =>
    match h₂ with
    | .methodCallNotObj hΔ₂ hdec₂ hφ₂ hr₂ ha₂ _ =>
      rw [hΔ₁] at hΔ₂; cases hΔ₂; rw [hdec₁] at hdec₂; cases hdec₂; rw [hφ₁] at hφ₂; cases hφ₂
      obtain ⟨hrr, hσ0⟩ := evalExpr_det hr₁ hr₂; cases hrr; subst hσ0
      obtain ⟨hra, hσ1⟩ := evalArgs_det ha₁ ha₂; cases hra; exact ⟨rfl, hσ1⟩
    | .methodCallErrRecv _ _ _ hr₂ => obtain ⟨hrr, _⟩ := evalExpr_det hr₁ hr₂; cases hrr
    | .methodCallErrArgs hΔ₂ hdec₂ hφ₂ hr₂ ha₂ =>
      rw [hΔ₁] at hΔ₂; cases hΔ₂; rw [hdec₁] at hdec₂; cases hdec₂; rw [hφ₁] at hφ₂; cases hφ₂
      obtain ⟨hrr, hσ0⟩ := evalExpr_det hr₁ hr₂; cases hrr; subst hσ0
      obtain ⟨hra, _⟩ := evalArgs_det ha₁ ha₂; cases hra
    | .methodCallStatic hΔ₂ hφ₂ hr₂ ha₂ hobj₂ .. =>
      rw [hΔ₂] at hΔ₁; cases hΔ₁; simp [decodeMethodRes] at hdec₁
      rcases hdec₁ with ⟨rfl, rfl, rfl, rfl, rfl⟩; rw [hφ₁] at hφ₂; cases hφ₂
      obtain ⟨hrr, hσ0⟩ := evalExpr_det hr₁ hr₂; cases hrr; subst hσ0
      obtain ⟨hra, hσ1⟩ := evalArgs_det ha₁ ha₂; cases hra; subst hσ1
      exact absurd ⟨_, _, _, _, hobj₂⟩ hnot₁
    | .methodCallVirtual hΔ₂ hφ₂ hr₂ ha₂ hobj₂ .. =>
      rw [hΔ₂] at hΔ₁; cases hΔ₁; simp [decodeMethodRes] at hdec₁
      rcases hdec₁ with ⟨rfl, rfl, rfl, rfl, rfl⟩; rw [hφ₁] at hφ₂; cases hφ₂
      obtain ⟨hrr, hσ0⟩ := evalExpr_det hr₁ hr₂; cases hrr; subst hσ0
      obtain ⟨hra, hσ1⟩ := evalArgs_det ha₁ ha₂; cases hra; subst hσ1
      exact absurd ⟨_, _, _, _, hobj₂⟩ hnot₁
    | .methodCallCdtor hΔ₂ hdec₂ hφ₂ hr₂ ha₂ hobj₂ _ =>
      rw [hΔ₁] at hΔ₂; cases hΔ₂; rw [hdec₁] at hdec₂; cases hdec₂; rw [hφ₁] at hφ₂; cases hφ₂
      obtain ⟨hrr, hσ0⟩ := evalExpr_det hr₁ hr₂; cases hrr; subst hσ0
      obtain ⟨hra, hσ1⟩ := evalArgs_det ha₁ ha₂; cases hra; subst hσ1
      exact absurd ⟨_, _, _, _, hobj₂⟩ hnot₁
  | .methodCallCdtor hΔ₁ hdec₁ hφ₁ hr₁ ha₁ hobj₁ hnot₁ =>
    match h₂ with
    | .methodCallCdtor hΔ₂ hdec₂ hφ₂ hr₂ ha₂ _ _ =>
      rw [hΔ₁] at hΔ₂; cases hΔ₂; rw [hdec₁] at hdec₂; cases hdec₂; rw [hφ₁] at hφ₂; cases hφ₂
      obtain ⟨hrr, hσ0⟩ := evalExpr_det hr₁ hr₂; cases hrr; subst hσ0
      obtain ⟨hra, hσ1⟩ := evalArgs_det ha₁ ha₂; cases hra; exact ⟨rfl, hσ1⟩
    | .methodCallErrRecv _ _ _ hr₂ => obtain ⟨hrr, _⟩ := evalExpr_det hr₁ hr₂; cases hrr
    | .methodCallErrArgs hΔ₂ hdec₂ hφ₂ hr₂ ha₂ =>
      rw [hΔ₁] at hΔ₂; cases hΔ₂; rw [hdec₁] at hdec₂; cases hdec₂; rw [hφ₁] at hφ₂; cases hφ₂
      obtain ⟨hrr, hσ0⟩ := evalExpr_det hr₁ hr₂; cases hrr; subst hσ0
      obtain ⟨hra, _⟩ := evalArgs_det ha₁ ha₂; cases hra
    | .methodCallNotObj hΔ₂ hdec₂ hφ₂ hr₂ ha₂ hnot =>
      rw [hΔ₁] at hΔ₂; cases hΔ₂; rw [hdec₁] at hdec₂; cases hdec₂; rw [hφ₁] at hφ₂; cases hφ₂
      obtain ⟨hrr, hσ0⟩ := evalExpr_det hr₁ hr₂; cases hrr; subst hσ0
      obtain ⟨hra, hσ1⟩ := evalArgs_det ha₁ ha₂; cases hra; subst hσ1
      exact absurd ⟨_, _, _, _, hobj₁⟩ hnot
    | .methodCallStatic hΔ₂ hφ₂ hr₂ ha₂ hobj₂ hch₂ _ =>
      rw [hΔ₂] at hΔ₁; cases hΔ₁; simp [decodeMethodRes] at hdec₁
      rcases hdec₁ with ⟨rfl, rfl, rfl, rfl, rfl⟩; rw [hφ₁] at hφ₂; cases hφ₂
      obtain ⟨hrr, hσ0⟩ := evalExpr_det hr₁ hr₂; cases hrr; subst hσ0
      obtain ⟨hra, hσ1⟩ := evalArgs_det ha₁ ha₂; cases hra; subst hσ1
      rw [hobj₁] at hobj₂; cases hobj₂; exact absurd hch₂ hnot₁
    | .methodCallVirtual hΔ₂ hφ₂ hr₂ ha₂ hobj₂ hch₂ _ _ =>
      rw [hΔ₂] at hΔ₁; cases hΔ₁; simp [decodeMethodRes] at hdec₁
      rcases hdec₁ with ⟨rfl, rfl, rfl, rfl, rfl⟩; rw [hφ₁] at hφ₂; cases hφ₂
      obtain ⟨hrr, hσ0⟩ := evalExpr_det hr₁ hr₂; cases hrr; subst hσ0
      obtain ⟨hra, hσ1⟩ := evalArgs_det ha₁ ha₂; cases hra; subst hσ1
      rw [hobj₁] at hobj₂; cases hobj₂; exact absurd hch₂ hnot₁
  | .fieldOk he₁ hobj₁ hmem₁ hfl₁ =>
    match h₂ with
    | .fieldOk he₂ hobj₂ _ hfl₂ =>
      obtain ⟨hr, hσ1⟩ := evalExpr_det he₁ he₂; cases hr; subst hσ1
      rw [hobj₁] at hobj₂; cases hobj₂; rw [hfl₁] at hfl₂; cases hfl₂; exact ⟨rfl, rfl⟩
    | .fieldErrE he₂ => obtain ⟨hr, _⟩ := evalExpr_det he₁ he₂; cases hr
    | .fieldNotObj he₂ hnot =>
      obtain ⟨hr, hσ1⟩ := evalExpr_det he₁ he₂; cases hr; subst hσ1
      exact absurd ⟨_, _, _, _, hobj₁⟩ hnot
    | .fieldCdtor he₂ hobj₂ hnot =>
      obtain ⟨hr, hσ1⟩ := evalExpr_det he₁ he₂; cases hr; subst hσ1
      rw [hobj₁] at hobj₂; cases hobj₂; exact absurd hmem₁ hnot
  | .fieldErrE he₁ =>
    match h₂ with
    | .fieldErrE he₂ => exact evalExpr_det he₁ he₂
    | .fieldOk he₂ .. | .fieldNotObj he₂ .. | .fieldCdtor he₂ .. =>
      obtain ⟨hr, _⟩ := evalExpr_det he₁ he₂; cases hr
  | .fieldNotObj he₁ hnot₁ =>
    match h₂ with
    | .fieldNotObj he₂ _ => obtain ⟨_, hσ1⟩ := evalExpr_det he₁ he₂; exact ⟨rfl, hσ1⟩
    | .fieldErrE he₂ => obtain ⟨hr, _⟩ := evalExpr_det he₁ he₂; cases hr
    | .fieldOk he₂ hobj₂ .. | .fieldCdtor he₂ hobj₂ .. =>
      obtain ⟨hr, hσ1⟩ := evalExpr_det he₁ he₂; cases hr; subst hσ1
      exact absurd ⟨_, _, _, _, hobj₂⟩ hnot₁
  | .fieldCdtor he₁ hobj₁ hnot₁ =>
    match h₂ with
    | .fieldCdtor he₂ _ _ => obtain ⟨_, hσ1⟩ := evalExpr_det he₁ he₂; exact ⟨rfl, hσ1⟩
    | .fieldErrE he₂ => obtain ⟨hr, _⟩ := evalExpr_det he₁ he₂; cases hr
    | .fieldNotObj he₂ hnot =>
      obtain ⟨hr, hσ1⟩ := evalExpr_det he₁ he₂; cases hr; subst hσ1
      exact absurd ⟨_, _, _, _, hobj₁⟩ hnot
    | .fieldOk he₂ hobj₂ hmem₂ _ =>
      obtain ⟨hr, hσ1⟩ := evalExpr_det he₁ he₂; cases hr; subst hσ1
      rw [hobj₁] at hobj₂; cases hobj₂; exact absurd hmem₂ hnot₁
  | .derefObj he₁ hrd₁ hobj₁ =>
    match h₂ with
    | .derefObj he₂ hrd₂ _ =>
      obtain ⟨hr, hσ1⟩ := evalExpr_det he₁ he₂; cases hr; subst hσ1
      rw [hrd₁] at hrd₂; cases hrd₂; exact ⟨rfl, rfl⟩
    | .derefErrE he₂ => obtain ⟨hr, _⟩ := evalExpr_det he₁ he₂; cases hr
    | .derefErrRd he₂ hrd₂ | .derefNull he₂ hrd₂ =>
      obtain ⟨hr, hσ1⟩ := evalExpr_det he₁ he₂; cases hr; subst hσ1; rw [hrd₁] at hrd₂; cases hrd₂
    | .derefArr he₂ hrd₂ hl₂ _ | .derefEmptyArr he₂ hrd₂ hl₂ _ | .derefDangling he₂ hrd₂ hl₂ =>
      obtain ⟨hr, hσ1⟩ := evalExpr_det he₁ he₂; cases hr; subst hσ1
      rw [hrd₁] at hrd₂; cases hrd₂; rw [hobj₁] at hl₂; cases hl₂
  | .derefArr he₁ hrd₁ harr₁ h0₁ =>
    match h₂ with
    | .derefArr he₂ hrd₂ harr₂ h0₂ =>
      obtain ⟨hr, hσ1⟩ := evalExpr_det he₁ he₂; cases hr; subst hσ1
      rw [hrd₁] at hrd₂; cases hrd₂; rw [harr₁] at harr₂; cases harr₂
      rw [h0₁] at h0₂; cases h0₂; exact ⟨rfl, rfl⟩
    | .derefErrE he₂ => obtain ⟨hr, _⟩ := evalExpr_det he₁ he₂; cases hr
    | .derefErrRd he₂ hrd₂ | .derefNull he₂ hrd₂ =>
      obtain ⟨hr, hσ1⟩ := evalExpr_det he₁ he₂; cases hr; subst hσ1; rw [hrd₁] at hrd₂; cases hrd₂
    | .derefObj he₂ hrd₂ hl₂ | .derefDangling he₂ hrd₂ hl₂ =>
      obtain ⟨hr, hσ1⟩ := evalExpr_det he₁ he₂; cases hr; subst hσ1
      rw [hrd₁] at hrd₂; cases hrd₂; rw [harr₁] at hl₂; cases hl₂
    | .derefEmptyArr he₂ hrd₂ harr₂ h0₂ =>
      obtain ⟨hr, hσ1⟩ := evalExpr_det he₁ he₂; cases hr; subst hσ1
      rw [hrd₁] at hrd₂; cases hrd₂; rw [harr₁] at harr₂; cases harr₂; rw [h0₁] at h0₂; cases h0₂
  | .derefEmptyArr he₁ hrd₁ harr₁ h0₁ =>
    match h₂ with
    | .derefEmptyArr he₂ _ _ _ => obtain ⟨_, hσ1⟩ := evalExpr_det he₁ he₂; exact ⟨rfl, hσ1⟩
    | .derefErrE he₂ => obtain ⟨hr, _⟩ := evalExpr_det he₁ he₂; cases hr
    | .derefErrRd he₂ hrd₂ | .derefNull he₂ hrd₂ =>
      obtain ⟨hr, hσ1⟩ := evalExpr_det he₁ he₂; cases hr; subst hσ1; rw [hrd₁] at hrd₂; cases hrd₂
    | .derefObj he₂ hrd₂ hl₂ | .derefDangling he₂ hrd₂ hl₂ =>
      obtain ⟨hr, hσ1⟩ := evalExpr_det he₁ he₂; cases hr; subst hσ1
      rw [hrd₁] at hrd₂; cases hrd₂; rw [harr₁] at hl₂; cases hl₂
    | .derefArr he₂ hrd₂ harr₂ h0₂ =>
      obtain ⟨hr, hσ1⟩ := evalExpr_det he₁ he₂; cases hr; subst hσ1
      rw [hrd₁] at hrd₂; cases hrd₂; rw [harr₁] at harr₂; cases harr₂; rw [h0₁] at h0₂; cases h0₂
  | .derefNull he₁ hrd₁ =>
    match h₂ with
    | .derefNull he₂ _ => obtain ⟨_, hσ1⟩ := evalExpr_det he₁ he₂; exact ⟨rfl, hσ1⟩
    | .derefErrE he₂ => obtain ⟨hr, _⟩ := evalExpr_det he₁ he₂; cases hr
    | .derefObj he₂ hrd₂ .. | .derefArr he₂ hrd₂ .. | .derefEmptyArr he₂ hrd₂ ..
    | .derefDangling he₂ hrd₂ .. | .derefErrRd he₂ hrd₂ =>
      obtain ⟨hr, hσ1⟩ := evalExpr_det he₁ he₂; cases hr; subst hσ1; rw [hrd₁] at hrd₂; cases hrd₂
  | .derefDangling he₁ hrd₁ hl₁ =>
    match h₂ with
    | .derefDangling he₂ _ _ => obtain ⟨_, hσ1⟩ := evalExpr_det he₁ he₂; exact ⟨rfl, hσ1⟩
    | .derefErrE he₂ => obtain ⟨hr, _⟩ := evalExpr_det he₁ he₂; cases hr
    | .derefErrRd he₂ hrd₂ | .derefNull he₂ hrd₂ =>
      obtain ⟨hr, hσ1⟩ := evalExpr_det he₁ he₂; cases hr; subst hσ1; rw [hrd₁] at hrd₂; cases hrd₂
    | .derefObj he₂ hrd₂ hl₂ | .derefArr he₂ hrd₂ hl₂ _ | .derefEmptyArr he₂ hrd₂ hl₂ _ =>
      obtain ⟨hr, hσ1⟩ := evalExpr_det he₁ he₂; cases hr; subst hσ1
      rw [hrd₁] at hrd₂; cases hrd₂; rw [hl₁] at hl₂; cases hl₂
  | .derefErrE he₁ =>
    match h₂ with
    | .derefErrE he₂ => exact evalExpr_det he₁ he₂
    | .derefObj he₂ .. | .derefArr he₂ .. | .derefEmptyArr he₂ ..
    | .derefNull he₂ .. | .derefDangling he₂ .. | .derefErrRd he₂ .. =>
      obtain ⟨hr, _⟩ := evalExpr_det he₁ he₂; cases hr
  | .derefErrRd he₁ hrd₁ =>
    match h₂ with
    | .derefErrRd he₂ hrd₂ =>
      obtain ⟨hr, hσ1⟩ := evalExpr_det he₁ he₂; cases hr; subst hσ1; rw [hrd₁] at hrd₂; cases hrd₂; exact ⟨rfl, rfl⟩
    | .derefErrE he₂ => obtain ⟨hr, _⟩ := evalExpr_det he₁ he₂; cases hr
    | .derefObj he₂ hrd₂ .. | .derefArr he₂ hrd₂ .. | .derefEmptyArr he₂ hrd₂ ..
    | .derefNull he₂ hrd₂ .. | .derefDangling he₂ hrd₂ .. =>
      obtain ⟨hr, hσ1⟩ := evalExpr_det he₁ he₂; cases hr; subst hσ1; rw [hrd₁] at hrd₂; cases hrd₂
  | .indexBuiltinOk hlo hhi hΔ₁ he₁ hrd₁ he₂ hrd₂ harr₁ =>
    match h₂ with
    | .indexBuiltinOk _ _ _ he₁' hrd₁' he₂' hrd₂' harr₂ =>
      obtain ⟨hr1, hσ1⟩ := evalExpr_det he₁ he₁'; cases hr1; subst hσ1; rw [hrd₁] at hrd₁'; cases hrd₁'
      obtain ⟨hr2, hσ2⟩ := evalExpr_det he₂ he₂'; cases hr2; subst hσ2; rw [hrd₂] at hrd₂'; cases hrd₂'
      rw [harr₁] at harr₂; cases harr₂; exact ⟨rfl, rfl⟩
    | .indexBuiltinOOB _ he₁' hrd₁' he₂' hrd₂' harr₂ hnot =>
      obtain ⟨hr1, hσ1⟩ := evalExpr_det he₁ he₁'; cases hr1; subst hσ1; rw [hrd₁] at hrd₁'; cases hrd₁'
      obtain ⟨hr2, hσ2⟩ := evalExpr_det he₂ he₂'; cases hr2; subst hσ2; rw [hrd₂] at hrd₂'; cases hrd₂'
      rw [harr₁] at harr₂; cases harr₂; exact absurd ⟨hlo, hhi⟩ hnot
    | .indexBuiltinNull _ he₁' hrd₁' .. =>
      obtain ⟨hr1, hσ1⟩ := evalExpr_det he₁ he₁'; cases hr1; subst hσ1; rw [hrd₁] at hrd₁'; cases hrd₁'
    | .indexBuiltinDangling _ he₁' hrd₁' he₂' _ hl₂ =>
      obtain ⟨hr1, hσ1⟩ := evalExpr_det he₁ he₁'; cases hr1; subst hσ1; rw [hrd₁] at hrd₁'; cases hrd₁'
      obtain ⟨hr2, hσ2⟩ := evalExpr_det he₂ he₂'; cases hr2; subst hσ2; rw [harr₁] at hl₂; cases hl₂
    | .indexBuiltinErr1 _ he₁' => obtain ⟨hr1, _⟩ := evalExpr_det he₁ he₁'; cases hr1
    | .indexBuiltinErrRd1 _ he₁' hrd₁' =>
      obtain ⟨hr1, hσ1⟩ := evalExpr_det he₁ he₁'; cases hr1; subst hσ1; rw [hrd₁] at hrd₁'; cases hrd₁'
    | .indexBuiltinErr2 _ he₁' _ he₂' =>
      obtain ⟨hr1, hσ1⟩ := evalExpr_det he₁ he₁'; cases hr1; subst hσ1
      obtain ⟨hr2, _⟩ := evalExpr_det he₂ he₂'; cases hr2
    | .indexBuiltinErrRd2 _ he₁' _ he₂' hrd₂' =>
      obtain ⟨hr1, hσ1⟩ := evalExpr_det he₁ he₁'; cases hr1; subst hσ1
      obtain ⟨hr2, hσ2⟩ := evalExpr_det he₂ he₂'; cases hr2; subst hσ2; rw [hrd₂] at hrd₂'; cases hrd₂'
    | .indexMemberOk hΔ₂ .. | .indexMemberErr1 hΔ₂ .. | .indexMemberErr2 hΔ₂ ..
    | .indexMemberErrArg hΔ₂ .. | .indexMemberNotObj hΔ₂ .. | .indexMemberCdtor hΔ₂ .. =>
      rw [hΔ₁] at hΔ₂; cases hΔ₂
  | .indexBuiltinOOB hΔ₁ he₁ hrd₁ he₂ hrd₂ harr₁ hnot₁ =>
    match h₂ with
    | .indexBuiltinOOB _ he₁' _ he₂' _ _ _ =>
      obtain ⟨hr1, hσ1⟩ := evalExpr_det he₁ he₁'; cases hr1; subst hσ1
      obtain ⟨_, hσ2⟩ := evalExpr_det he₂ he₂'; exact ⟨rfl, hσ2⟩
    | .indexBuiltinOk hlo hhi _ he₁' hrd₁' he₂' hrd₂' harr₂ =>
      obtain ⟨hr1, hσ1⟩ := evalExpr_det he₁ he₁'; cases hr1; subst hσ1; rw [hrd₁] at hrd₁'; cases hrd₁'
      obtain ⟨hr2, hσ2⟩ := evalExpr_det he₂ he₂'; cases hr2; subst hσ2; rw [hrd₂] at hrd₂'; cases hrd₂'
      rw [harr₁] at harr₂; cases harr₂; exact absurd ⟨hlo, hhi⟩ hnot₁
    | .indexBuiltinNull _ he₁' hrd₁' .. =>
      obtain ⟨hr1, hσ1⟩ := evalExpr_det he₁ he₁'; cases hr1; subst hσ1; rw [hrd₁] at hrd₁'; cases hrd₁'
    | .indexBuiltinDangling _ he₁' hrd₁' he₂' _ hl₂ =>
      obtain ⟨hr1, hσ1⟩ := evalExpr_det he₁ he₁'; cases hr1; subst hσ1; rw [hrd₁] at hrd₁'; cases hrd₁'
      obtain ⟨hr2, hσ2⟩ := evalExpr_det he₂ he₂'; cases hr2; subst hσ2; rw [harr₁] at hl₂; cases hl₂
    | .indexBuiltinErr1 _ he₁' => obtain ⟨hr1, _⟩ := evalExpr_det he₁ he₁'; cases hr1
    | .indexBuiltinErrRd1 _ he₁' hrd₁' =>
      obtain ⟨hr1, hσ1⟩ := evalExpr_det he₁ he₁'; cases hr1; subst hσ1; rw [hrd₁] at hrd₁'; cases hrd₁'
    | .indexBuiltinErr2 _ he₁' _ he₂' =>
      obtain ⟨hr1, hσ1⟩ := evalExpr_det he₁ he₁'; cases hr1; subst hσ1
      obtain ⟨hr2, _⟩ := evalExpr_det he₂ he₂'; cases hr2
    | .indexBuiltinErrRd2 _ he₁' _ he₂' hrd₂' =>
      obtain ⟨hr1, hσ1⟩ := evalExpr_det he₁ he₁'; cases hr1; subst hσ1
      obtain ⟨hr2, hσ2⟩ := evalExpr_det he₂ he₂'; cases hr2; subst hσ2; rw [hrd₂] at hrd₂'; cases hrd₂'
    | .indexMemberOk hΔ₂ .. | .indexMemberErr1 hΔ₂ .. | .indexMemberErr2 hΔ₂ ..
    | .indexMemberErrArg hΔ₂ .. | .indexMemberNotObj hΔ₂ .. | .indexMemberCdtor hΔ₂ .. =>
      rw [hΔ₁] at hΔ₂; cases hΔ₂
  | .indexBuiltinNull hΔ₁ he₁ hrd₁ he₂ hrd₂ =>
    match h₂ with
    | .indexBuiltinNull _ he₁' _ he₂' _ =>
      obtain ⟨hr1, hσ1⟩ := evalExpr_det he₁ he₁'; cases hr1; subst hσ1
      obtain ⟨_, hσ2⟩ := evalExpr_det he₂ he₂'; exact ⟨rfl, hσ2⟩
    | .indexBuiltinOk _ _ _ he₁' hrd₁' .. | .indexBuiltinOOB _ he₁' hrd₁' ..
    | .indexBuiltinDangling _ he₁' hrd₁' .. | .indexBuiltinErrRd1 _ he₁' hrd₁' =>
      obtain ⟨hr1, hσ1⟩ := evalExpr_det he₁ he₁'; cases hr1; subst hσ1; rw [hrd₁] at hrd₁'; cases hrd₁'
    | .indexBuiltinErr1 _ he₁' => obtain ⟨hr1, _⟩ := evalExpr_det he₁ he₁'; cases hr1
    | .indexBuiltinErr2 _ he₁' _ he₂' =>
      obtain ⟨hr1, hσ1⟩ := evalExpr_det he₁ he₁'; cases hr1; subst hσ1
      obtain ⟨hr2, _⟩ := evalExpr_det he₂ he₂'; cases hr2
    | .indexBuiltinErrRd2 _ he₁' _ he₂' hrd₂' =>
      obtain ⟨hr1, hσ1⟩ := evalExpr_det he₁ he₁'; cases hr1; subst hσ1
      obtain ⟨hr2, hσ2⟩ := evalExpr_det he₂ he₂'; cases hr2; subst hσ2; rw [hrd₂] at hrd₂'; cases hrd₂'
    | .indexMemberOk hΔ₂ .. | .indexMemberErr1 hΔ₂ .. | .indexMemberErr2 hΔ₂ ..
    | .indexMemberErrArg hΔ₂ .. | .indexMemberNotObj hΔ₂ .. | .indexMemberCdtor hΔ₂ .. =>
      rw [hΔ₁] at hΔ₂; cases hΔ₂
  | .indexBuiltinDangling hΔ₁ he₁ hrd₁ he₂ hrd₂ hl₁ =>
    match h₂ with
    | .indexBuiltinDangling _ he₁' _ he₂' _ _ =>
      obtain ⟨hr1, hσ1⟩ := evalExpr_det he₁ he₁'; cases hr1; subst hσ1
      obtain ⟨_, hσ2⟩ := evalExpr_det he₂ he₂'; exact ⟨rfl, hσ2⟩
    | .indexBuiltinOk _ _ _ he₁' hrd₁' he₂' _ hl₂ | .indexBuiltinOOB _ he₁' hrd₁' he₂' _ hl₂ _ =>
      obtain ⟨hr1, hσ1⟩ := evalExpr_det he₁ he₁'; cases hr1; subst hσ1; rw [hrd₁] at hrd₁'; cases hrd₁'
      obtain ⟨hr2, hσ2⟩ := evalExpr_det he₂ he₂'; cases hr2; subst hσ2; rw [hl₁] at hl₂; cases hl₂
    | .indexBuiltinNull _ he₁' hrd₁' .. | .indexBuiltinErrRd1 _ he₁' hrd₁' =>
      obtain ⟨hr1, hσ1⟩ := evalExpr_det he₁ he₁'; cases hr1; subst hσ1; rw [hrd₁] at hrd₁'; cases hrd₁'
    | .indexBuiltinErr1 _ he₁' => obtain ⟨hr1, _⟩ := evalExpr_det he₁ he₁'; cases hr1
    | .indexBuiltinErr2 _ he₁' _ he₂' =>
      obtain ⟨hr1, hσ1⟩ := evalExpr_det he₁ he₁'; cases hr1; subst hσ1
      obtain ⟨hr2, _⟩ := evalExpr_det he₂ he₂'; cases hr2
    | .indexBuiltinErrRd2 _ he₁' _ he₂' hrd₂' =>
      obtain ⟨hr1, hσ1⟩ := evalExpr_det he₁ he₁'; cases hr1; subst hσ1
      obtain ⟨hr2, hσ2⟩ := evalExpr_det he₂ he₂'; cases hr2; subst hσ2; rw [hrd₂] at hrd₂'; cases hrd₂'
    | .indexMemberOk hΔ₂ .. | .indexMemberErr1 hΔ₂ .. | .indexMemberErr2 hΔ₂ ..
    | .indexMemberErrArg hΔ₂ .. | .indexMemberNotObj hΔ₂ .. | .indexMemberCdtor hΔ₂ .. =>
      rw [hΔ₁] at hΔ₂; cases hΔ₂
  | .indexBuiltinErr1 hΔ₁ he₁ =>
    match h₂ with
    | .indexBuiltinErr1 _ he₁' => exact evalExpr_det he₁ he₁'
    | .indexBuiltinOk _ _ _ he₁' .. | .indexBuiltinOOB _ he₁' .. | .indexBuiltinNull _ he₁' ..
    | .indexBuiltinDangling _ he₁' .. | .indexBuiltinErrRd1 _ he₁' .. | .indexBuiltinErr2 _ he₁' ..
    | .indexBuiltinErrRd2 _ he₁' .. => obtain ⟨hr1, _⟩ := evalExpr_det he₁ he₁'; cases hr1
    | .indexMemberOk hΔ₂ .. | .indexMemberErr1 hΔ₂ .. | .indexMemberErr2 hΔ₂ ..
    | .indexMemberErrArg hΔ₂ .. | .indexMemberNotObj hΔ₂ .. | .indexMemberCdtor hΔ₂ .. =>
      rw [hΔ₁] at hΔ₂; cases hΔ₂
  | .indexBuiltinErrRd1 hΔ₁ he₁ hrd₁ =>
    match h₂ with
    | .indexBuiltinErrRd1 _ he₁' hrd₁' =>
      obtain ⟨hr1, hσ1⟩ := evalExpr_det he₁ he₁'; cases hr1; subst hσ1; rw [hrd₁] at hrd₁'; cases hrd₁'; exact ⟨rfl, rfl⟩
    | .indexBuiltinErr1 _ he₁' => obtain ⟨hr1, _⟩ := evalExpr_det he₁ he₁'; cases hr1
    | .indexBuiltinOk _ _ _ he₁' hrd₁' .. | .indexBuiltinOOB _ he₁' hrd₁' .. | .indexBuiltinNull _ he₁' hrd₁' ..
    | .indexBuiltinDangling _ he₁' hrd₁' .. | .indexBuiltinErr2 _ he₁' hrd₁' .. | .indexBuiltinErrRd2 _ he₁' hrd₁' .. =>
      obtain ⟨hr1, hσ1⟩ := evalExpr_det he₁ he₁'; cases hr1; subst hσ1; rw [hrd₁] at hrd₁'; cases hrd₁'
    | .indexMemberOk hΔ₂ .. | .indexMemberErr1 hΔ₂ .. | .indexMemberErr2 hΔ₂ ..
    | .indexMemberErrArg hΔ₂ .. | .indexMemberNotObj hΔ₂ .. | .indexMemberCdtor hΔ₂ .. =>
      rw [hΔ₁] at hΔ₂; cases hΔ₂
  | .indexBuiltinErr2 hΔ₁ he₁ hrd₁ he₂ =>
    match h₂ with
    | .indexBuiltinErr2 _ he₁' _ he₂' =>
      obtain ⟨hr1, hσ1⟩ := evalExpr_det he₁ he₁'; cases hr1; subst hσ1; exact evalExpr_det he₂ he₂'
    | .indexBuiltinErr1 _ he₁' => obtain ⟨hr1, _⟩ := evalExpr_det he₁ he₁'; cases hr1
    | .indexBuiltinErrRd1 _ he₁' hrd₁' =>
      obtain ⟨hr1, hσ1⟩ := evalExpr_det he₁ he₁'; cases hr1; subst hσ1; rw [hrd₁] at hrd₁'; cases hrd₁'
    | .indexBuiltinOk _ _ _ he₁' _ he₂' .. | .indexBuiltinOOB _ he₁' _ he₂' .. | .indexBuiltinNull _ he₁' _ he₂' ..
    | .indexBuiltinDangling _ he₁' _ he₂' .. | .indexBuiltinErrRd2 _ he₁' _ he₂' .. =>
      obtain ⟨hr1, hσ1⟩ := evalExpr_det he₁ he₁'; cases hr1; subst hσ1
      obtain ⟨hr2, _⟩ := evalExpr_det he₂ he₂'; cases hr2
    | .indexMemberOk hΔ₂ .. | .indexMemberErr1 hΔ₂ .. | .indexMemberErr2 hΔ₂ ..
    | .indexMemberErrArg hΔ₂ .. | .indexMemberNotObj hΔ₂ .. | .indexMemberCdtor hΔ₂ .. =>
      rw [hΔ₁] at hΔ₂; cases hΔ₂
  | .indexBuiltinErrRd2 hΔ₁ he₁ hrd₁ he₂ hrd₂ =>
    match h₂ with
    | .indexBuiltinErrRd2 _ he₁' _ he₂' hrd₂' =>
      obtain ⟨hr1, hσ1⟩ := evalExpr_det he₁ he₁'; cases hr1; subst hσ1
      obtain ⟨hr2, hσ2⟩ := evalExpr_det he₂ he₂'; cases hr2; subst hσ2
      rw [hrd₂] at hrd₂'; cases hrd₂'; exact ⟨rfl, rfl⟩
    | .indexBuiltinErr1 _ he₁' => obtain ⟨hr1, _⟩ := evalExpr_det he₁ he₁'; cases hr1
    | .indexBuiltinErrRd1 _ he₁' hrd₁' =>
      obtain ⟨hr1, hσ1⟩ := evalExpr_det he₁ he₁'; cases hr1; subst hσ1; rw [hrd₁] at hrd₁'; cases hrd₁'
    | .indexBuiltinErr2 _ he₁' _ he₂' =>
      obtain ⟨hr1, hσ1⟩ := evalExpr_det he₁ he₁'; cases hr1; subst hσ1
      obtain ⟨hr2, _⟩ := evalExpr_det he₂ he₂'; cases hr2
    | .indexBuiltinOk _ _ _ he₁' _ he₂' hrd₂' _ | .indexBuiltinOOB _ he₁' _ he₂' hrd₂' ..
    | .indexBuiltinNull _ he₁' _ he₂' hrd₂' | .indexBuiltinDangling _ he₁' _ he₂' hrd₂' _ =>
      obtain ⟨hr1, hσ1⟩ := evalExpr_det he₁ he₁'; cases hr1; subst hσ1
      obtain ⟨hr2, hσ2⟩ := evalExpr_det he₂ he₂'; cases hr2; subst hσ2; rw [hrd₂] at hrd₂'; cases hrd₂'
    | .indexMemberOk hΔ₂ .. | .indexMemberErr1 hΔ₂ .. | .indexMemberErr2 hΔ₂ ..
    | .indexMemberErrArg hΔ₂ .. | .indexMemberNotObj hΔ₂ .. | .indexMemberCdtor hΔ₂ .. =>
      rw [hΔ₁] at hΔ₂; cases hΔ₂
  | .indexMemberOk hΔ₁ hφ₁ hp₁ he₁ he₂ had₁ hobj₁ hch₁ hinv₁ =>
    match h₂ with
    | .indexMemberOk hΔ₂ hφ₂ hp₂ he₁' he₂' had₂ _ _ hinv₂ =>
      rw [hΔ₁] at hΔ₂; cases hΔ₂; rw [hφ₁] at hφ₂; cases hφ₂; rw [hp₁] at hp₂; cases hp₂
      obtain ⟨hr1, hσ0⟩ := evalExpr_det he₁ he₁'; cases hr1; subst hσ0
      obtain ⟨hr2, hσ1⟩ := evalExpr_det he₂ he₂'; cases hr2; subst hσ1
      rw [had₁] at had₂; cases had₂
      exact invoke_det hinv₁ hinv₂
    | .indexMemberErr1 _ _ _ he₁' => obtain ⟨hr1, _⟩ := evalExpr_det he₁ he₁'; cases hr1
    | .indexMemberErr2 _ _ _ he₁' he₂' =>
      obtain ⟨hr1, hσ0⟩ := evalExpr_det he₁ he₁'; cases hr1; subst hσ0
      obtain ⟨hr2, _⟩ := evalExpr_det he₂ he₂'; cases hr2
    | .indexMemberErrArg hΔ₂ hφ₂ hp₂ he₁' he₂' had₂ =>
      rw [hΔ₁] at hΔ₂; cases hΔ₂; rw [hφ₁] at hφ₂; cases hφ₂; rw [hp₁] at hp₂; cases hp₂
      obtain ⟨hr1, hσ0⟩ := evalExpr_det he₁ he₁'; cases hr1; subst hσ0
      obtain ⟨hr2, hσ1⟩ := evalExpr_det he₂ he₂'; cases hr2; subst hσ1; rw [had₁] at had₂; cases had₂
    | .indexMemberNotObj _ _ _ he₁' he₂' _ hnot =>
      obtain ⟨hr1, hσ0⟩ := evalExpr_det he₁ he₁'; cases hr1; subst hσ0
      obtain ⟨hr2, hσ1⟩ := evalExpr_det he₂ he₂'; cases hr2; subst hσ1
      exact absurd ⟨_, _, _, _, hobj₁⟩ hnot
    | .indexMemberCdtor hΔ₂ _ _ he₁' he₂' _ hobj₂ hnot =>
      rw [hΔ₁] at hΔ₂; cases hΔ₂
      obtain ⟨hr1, hσ0⟩ := evalExpr_det he₁ he₁'; cases hr1; subst hσ0
      obtain ⟨hr2, hσ1⟩ := evalExpr_det he₂ he₂'; cases hr2; subst hσ1
      rw [hobj₁] at hobj₂; cases hobj₂; exact absurd hch₁ hnot
    | .indexBuiltinOk _ _ hΔ₂ .. | .indexBuiltinOOB hΔ₂ .. | .indexBuiltinNull hΔ₂ ..
    | .indexBuiltinDangling hΔ₂ .. | .indexBuiltinErr1 hΔ₂ .. | .indexBuiltinErrRd1 hΔ₂ ..
    | .indexBuiltinErr2 hΔ₂ .. | .indexBuiltinErrRd2 hΔ₂ .. => rw [hΔ₁] at hΔ₂; cases hΔ₂
  | .indexMemberErr1 hΔ₁ _ _ he₁ =>
    match h₂ with
    | .indexMemberErr1 _ _ _ he₁' => exact evalExpr_det he₁ he₁'
    | .indexMemberOk _ _ _ he₁' .. | .indexMemberErr2 _ _ _ he₁' .. | .indexMemberErrArg _ _ _ he₁' ..
    | .indexMemberNotObj _ _ _ he₁' .. | .indexMemberCdtor _ _ _ he₁' .. =>
      obtain ⟨hr1, _⟩ := evalExpr_det he₁ he₁'; cases hr1
    | .indexBuiltinOk _ _ hΔ₂ .. | .indexBuiltinOOB hΔ₂ .. | .indexBuiltinNull hΔ₂ ..
    | .indexBuiltinDangling hΔ₂ .. | .indexBuiltinErr1 hΔ₂ .. | .indexBuiltinErrRd1 hΔ₂ ..
    | .indexBuiltinErr2 hΔ₂ .. | .indexBuiltinErrRd2 hΔ₂ .. => rw [hΔ₁] at hΔ₂; cases hΔ₂
  | .indexMemberErr2 hΔ₁ _ _ he₁ he₂ =>
    match h₂ with
    | .indexMemberErr2 _ _ _ he₁' he₂' =>
      obtain ⟨hr1, hσ0⟩ := evalExpr_det he₁ he₁'; cases hr1; subst hσ0; exact evalExpr_det he₂ he₂'
    | .indexMemberErr1 _ _ _ he₁' => obtain ⟨hr1, _⟩ := evalExpr_det he₁ he₁'; cases hr1
    | .indexMemberOk _ _ _ he₁' he₂' .. | .indexMemberErrArg _ _ _ he₁' he₂' ..
    | .indexMemberNotObj _ _ _ he₁' he₂' .. | .indexMemberCdtor _ _ _ he₁' he₂' .. =>
      obtain ⟨hr1, hσ0⟩ := evalExpr_det he₁ he₁'; cases hr1; subst hσ0
      obtain ⟨hr2, _⟩ := evalExpr_det he₂ he₂'; cases hr2
    | .indexBuiltinOk _ _ hΔ₂ .. | .indexBuiltinOOB hΔ₂ .. | .indexBuiltinNull hΔ₂ ..
    | .indexBuiltinDangling hΔ₂ .. | .indexBuiltinErr1 hΔ₂ .. | .indexBuiltinErrRd1 hΔ₂ ..
    | .indexBuiltinErr2 hΔ₂ .. | .indexBuiltinErrRd2 hΔ₂ .. => rw [hΔ₁] at hΔ₂; cases hΔ₂
  | .indexMemberErrArg hΔ₁ hφ₁ hp₁ he₁ he₂ had₁ =>
    match h₂ with
    | .indexMemberErrArg hΔ₂ hφ₂ hp₂ he₁' he₂' had₂ =>
      rw [hΔ₁] at hΔ₂; cases hΔ₂; rw [hφ₁] at hφ₂; cases hφ₂; rw [hp₁] at hp₂; cases hp₂
      obtain ⟨hr1, hσ0⟩ := evalExpr_det he₁ he₁'; cases hr1; subst hσ0
      obtain ⟨hr2, hσ1⟩ := evalExpr_det he₂ he₂'; cases hr2; subst hσ1
      rw [had₁] at had₂; cases had₂; exact ⟨rfl, rfl⟩
    | .indexMemberErr1 _ _ _ he₁' => obtain ⟨hr1, _⟩ := evalExpr_det he₁ he₁'; cases hr1
    | .indexMemberErr2 _ _ _ he₁' he₂' =>
      obtain ⟨hr1, hσ0⟩ := evalExpr_det he₁ he₁'; cases hr1; subst hσ0
      obtain ⟨hr2, _⟩ := evalExpr_det he₂ he₂'; cases hr2
    | .indexMemberOk hΔ₂ hφ₂ hp₂ he₁' he₂' had₂ .. | .indexMemberNotObj hΔ₂ hφ₂ hp₂ he₁' he₂' had₂ ..
    | .indexMemberCdtor hΔ₂ hφ₂ hp₂ he₁' he₂' had₂ .. =>
      rw [hΔ₁] at hΔ₂; cases hΔ₂; rw [hφ₁] at hφ₂; cases hφ₂; rw [hp₁] at hp₂; cases hp₂
      obtain ⟨hr1, hσ0⟩ := evalExpr_det he₁ he₁'; cases hr1; subst hσ0
      obtain ⟨hr2, hσ1⟩ := evalExpr_det he₂ he₂'; cases hr2; subst hσ1; rw [had₁] at had₂; cases had₂
    | .indexBuiltinOk _ _ hΔ₂ .. | .indexBuiltinOOB hΔ₂ .. | .indexBuiltinNull hΔ₂ ..
    | .indexBuiltinDangling hΔ₂ .. | .indexBuiltinErr1 hΔ₂ .. | .indexBuiltinErrRd1 hΔ₂ ..
    | .indexBuiltinErr2 hΔ₂ .. | .indexBuiltinErrRd2 hΔ₂ .. => rw [hΔ₁] at hΔ₂; cases hΔ₂
  | .indexMemberNotObj hΔ₁ hφ₁ hp₁ he₁ he₂ had₁ hnot₁ =>
    match h₂ with
    | .indexMemberNotObj _ _ _ he₁' he₂' _ _ =>
      obtain ⟨hr1, hσ0⟩ := evalExpr_det he₁ he₁'; cases hr1; subst hσ0
      obtain ⟨_, hσ1⟩ := evalExpr_det he₂ he₂'; exact ⟨rfl, hσ1⟩
    | .indexMemberErr1 _ _ _ he₁' => obtain ⟨hr1, _⟩ := evalExpr_det he₁ he₁'; cases hr1
    | .indexMemberErr2 _ _ _ he₁' he₂' =>
      obtain ⟨hr1, hσ0⟩ := evalExpr_det he₁ he₁'; cases hr1; subst hσ0
      obtain ⟨hr2, _⟩ := evalExpr_det he₂ he₂'; cases hr2
    | .indexMemberErrArg hΔ₂ hφ₂ hp₂ he₁' he₂' had₂ =>
      rw [hΔ₁] at hΔ₂; cases hΔ₂; rw [hφ₁] at hφ₂; cases hφ₂; rw [hp₁] at hp₂; cases hp₂
      obtain ⟨hr1, hσ0⟩ := evalExpr_det he₁ he₁'; cases hr1; subst hσ0
      obtain ⟨hr2, hσ1⟩ := evalExpr_det he₂ he₂'; cases hr2; subst hσ1; rw [had₁] at had₂; cases had₂
    | .indexMemberOk _ _ _ he₁' he₂' _ hobj₂ .. | .indexMemberCdtor _ _ _ he₁' he₂' _ hobj₂ .. =>
      obtain ⟨hr1, hσ0⟩ := evalExpr_det he₁ he₁'; cases hr1; subst hσ0
      obtain ⟨hr2, hσ1⟩ := evalExpr_det he₂ he₂'; cases hr2; subst hσ1
      exact absurd ⟨_, _, _, _, hobj₂⟩ hnot₁
    | .indexBuiltinOk _ _ hΔ₂ .. | .indexBuiltinOOB hΔ₂ .. | .indexBuiltinNull hΔ₂ ..
    | .indexBuiltinDangling hΔ₂ .. | .indexBuiltinErr1 hΔ₂ .. | .indexBuiltinErrRd1 hΔ₂ ..
    | .indexBuiltinErr2 hΔ₂ .. | .indexBuiltinErrRd2 hΔ₂ .. => rw [hΔ₁] at hΔ₂; cases hΔ₂
  | .indexMemberCdtor hΔ₁ hφ₁ hp₁ he₁ he₂ had₁ hobj₁ hnot₁ =>
    match h₂ with
    | .indexMemberCdtor _ _ _ he₁' he₂' _ _ _ =>
      obtain ⟨hr1, hσ0⟩ := evalExpr_det he₁ he₁'; cases hr1; subst hσ0
      obtain ⟨_, hσ1⟩ := evalExpr_det he₂ he₂'; exact ⟨rfl, hσ1⟩
    | .indexMemberErr1 _ _ _ he₁' => obtain ⟨hr1, _⟩ := evalExpr_det he₁ he₁'; cases hr1
    | .indexMemberErr2 _ _ _ he₁' he₂' =>
      obtain ⟨hr1, hσ0⟩ := evalExpr_det he₁ he₁'; cases hr1; subst hσ0
      obtain ⟨hr2, _⟩ := evalExpr_det he₂ he₂'; cases hr2
    | .indexMemberErrArg hΔ₂ hφ₂ hp₂ he₁' he₂' had₂ =>
      rw [hΔ₁] at hΔ₂; cases hΔ₂; rw [hφ₁] at hφ₂; cases hφ₂; rw [hp₁] at hp₂; cases hp₂
      obtain ⟨hr1, hσ0⟩ := evalExpr_det he₁ he₁'; cases hr1; subst hσ0
      obtain ⟨hr2, hσ1⟩ := evalExpr_det he₂ he₂'; cases hr2; subst hσ1; rw [had₁] at had₂; cases had₂
    | .indexMemberNotObj _ _ _ he₁' he₂' _ hnot =>
      obtain ⟨hr1, hσ0⟩ := evalExpr_det he₁ he₁'; cases hr1; subst hσ0
      obtain ⟨hr2, hσ1⟩ := evalExpr_det he₂ he₂'; cases hr2; subst hσ1
      exact absurd ⟨_, _, _, _, hobj₁⟩ hnot
    | .indexMemberOk hΔ₂ _ _ he₁' he₂' _ hobj₂ hch₂ _ =>
      rw [hΔ₁] at hΔ₂; cases hΔ₂
      obtain ⟨hr1, hσ0⟩ := evalExpr_det he₁ he₁'; cases hr1; subst hσ0
      obtain ⟨hr2, hσ1⟩ := evalExpr_det he₂ he₂'; cases hr2; subst hσ1
      rw [hobj₁] at hobj₂; cases hobj₂; exact absurd hch₂ hnot₁
    | .indexBuiltinOk _ _ hΔ₂ .. | .indexBuiltinOOB hΔ₂ .. | .indexBuiltinNull hΔ₂ ..
    | .indexBuiltinDangling hΔ₂ .. | .indexBuiltinErr1 hΔ₂ .. | .indexBuiltinErrRd1 hΔ₂ ..
    | .indexBuiltinErr2 hΔ₂ .. | .indexBuiltinErrRd2 hΔ₂ .. => rw [hΔ₁] at hΔ₂; cases hΔ₂
  | .newObjOk hΔ₁ hc₁ ha₁ hch₁ haf₁ hal₁ hrc₁ =>
    match h₂ with
    | .newObjOk hΔ₂ hc₂ ha₂ hch₂ haf₂ hal₂ hrc₂ =>
      rw [hΔ₁] at hΔ₂; cases hΔ₂; rw [hc₁] at hc₂; cases hc₂
      obtain ⟨hra, hσ1⟩ := evalArgs_det ha₁ ha₂; cases hra; subst hσ1
      rw [hch₁] at hch₂; cases hch₂; rw [haf₁] at haf₂; cases haf₂; rw [hal₁] at hal₂; cases hal₂
      obtain ⟨_, hσ4⟩ := runCtors_det hrc₁ hrc₂; subst hσ4; exact ⟨rfl, rfl⟩
    | .newObjErrArgs hΔ₂ hc₂ ha₂ =>
      rw [hΔ₁] at hΔ₂; cases hΔ₂; rw [hc₁] at hc₂; cases hc₂
      obtain ⟨hra, _⟩ := evalArgs_det ha₁ ha₂; cases hra
    | .newObjErrCtor hΔ₂ hc₂ ha₂ hch₂ haf₂ hal₂ hrc₂ =>
      rw [hΔ₁] at hΔ₂; cases hΔ₂; rw [hc₁] at hc₂; cases hc₂
      obtain ⟨hra, hσ1⟩ := evalArgs_det ha₁ ha₂; cases hra; subst hσ1
      rw [hch₁] at hch₂; cases hch₂; rw [haf₁] at haf₂; cases haf₂; rw [hal₁] at hal₂; cases hal₂
      obtain ⟨hro, _⟩ := runCtors_det hrc₁ hrc₂; cases hro
  | .newObjErrArgs hΔ₁ hc₁ ha₁ =>
    match h₂ with
    | .newObjErrArgs hΔ₂ hc₂ ha₂ =>
      rw [hΔ₁] at hΔ₂; cases hΔ₂; rw [hc₁] at hc₂; cases hc₂
      obtain ⟨hra, hσ1⟩ := evalArgs_det ha₁ ha₂; cases hra; exact ⟨rfl, hσ1⟩
    | .newObjOk hΔ₂ hc₂ ha₂ .. | .newObjErrCtor hΔ₂ hc₂ ha₂ .. =>
      rw [hΔ₁] at hΔ₂; cases hΔ₂; rw [hc₁] at hc₂; cases hc₂
      obtain ⟨hra, _⟩ := evalArgs_det ha₁ ha₂; cases hra
  | .newObjErrCtor hΔ₁ hc₁ ha₁ hch₁ haf₁ hal₁ hrc₁ =>
    match h₂ with
    | .newObjErrCtor hΔ₂ hc₂ ha₂ hch₂ haf₂ hal₂ hrc₂ =>
      rw [hΔ₁] at hΔ₂; cases hΔ₂; rw [hc₁] at hc₂; cases hc₂
      obtain ⟨hra, hσ1⟩ := evalArgs_det ha₁ ha₂; cases hra; subst hσ1
      rw [hch₁] at hch₂; cases hch₂; rw [haf₁] at haf₂; cases haf₂; rw [hal₁] at hal₂; cases hal₂
      exact runCtors_det hrc₁ hrc₂
    | .newObjErrArgs hΔ₂ hc₂ ha₂ =>
      rw [hΔ₁] at hΔ₂; cases hΔ₂; rw [hc₁] at hc₂; cases hc₂
      obtain ⟨hra, _⟩ := evalArgs_det ha₁ ha₂; cases hra
    | .newObjOk hΔ₂ hc₂ ha₂ hch₂ haf₂ hal₂ hrc₂ =>
      rw [hΔ₁] at hΔ₂; cases hΔ₂; rw [hc₁] at hc₂; cases hc₂
      obtain ⟨hra, hσ1⟩ := evalArgs_det ha₁ ha₂; cases hra; subst hσ1
      rw [hch₁] at hch₂; cases hch₂; rw [haf₁] at haf₂; cases haf₂; rw [hal₁] at hal₂; cases hal₂
      obtain ⟨hro, _⟩ := runCtors_det hrc₁ hrc₂; cases hro
  | .newArrOk hΔ₁ he₁ hrd₁ hge₁ hae₁ hal₁ =>
    match h₂ with
    | .newArrOk hΔ₂ he₂ hrd₂ _ hae₂ hal₂ =>
      rw [hΔ₁] at hΔ₂; cases hΔ₂
      obtain ⟨hr, hσ1⟩ := evalExpr_det he₁ he₂; cases hr; subst hσ1
      rw [hrd₁] at hrd₂; cases hrd₂; rw [hae₁] at hae₂; cases hae₂; rw [hal₁] at hal₂; cases hal₂
      exact ⟨rfl, rfl⟩
    | .newArrNeg _ he₂ hrd₂ hlt₂ =>
      obtain ⟨hr, hσ1⟩ := evalExpr_det he₁ he₂; cases hr; subst hσ1; rw [hrd₁] at hrd₂; cases hrd₂; omega
    | .newArrErrE _ he₂ => obtain ⟨hr, _⟩ := evalExpr_det he₁ he₂; cases hr
    | .newArrErrRd _ he₂ hrd₂ =>
      obtain ⟨hr, hσ1⟩ := evalExpr_det he₁ he₂; cases hr; subst hσ1; rw [hrd₁] at hrd₂; cases hrd₂
  | .newArrNeg _ he₁ hrd₁ hlt₁ =>
    match h₂ with
    | .newArrNeg _ he₂ _ _ => obtain ⟨_, hσ1⟩ := evalExpr_det he₁ he₂; exact ⟨rfl, hσ1⟩
    | .newArrOk _ he₂ hrd₂ hge₂ .. =>
      obtain ⟨hr, hσ1⟩ := evalExpr_det he₁ he₂; cases hr; subst hσ1; rw [hrd₁] at hrd₂; cases hrd₂; omega
    | .newArrErrE _ he₂ => obtain ⟨hr, _⟩ := evalExpr_det he₁ he₂; cases hr
    | .newArrErrRd _ he₂ hrd₂ =>
      obtain ⟨hr, hσ1⟩ := evalExpr_det he₁ he₂; cases hr; subst hσ1; rw [hrd₁] at hrd₂; cases hrd₂
  | .newArrErrE _ he₁ =>
    match h₂ with
    | .newArrErrE _ he₂ => exact evalExpr_det he₁ he₂
    | .newArrOk _ he₂ .. | .newArrNeg _ he₂ .. | .newArrErrRd _ he₂ .. =>
      obtain ⟨hr, _⟩ := evalExpr_det he₁ he₂; cases hr
  | .newArrErrRd _ he₁ hrd₁ =>
    match h₂ with
    | .newArrErrRd _ he₂ hrd₂ =>
      obtain ⟨hr, hσ1⟩ := evalExpr_det he₁ he₂; cases hr; subst hσ1; rw [hrd₁] at hrd₂; cases hrd₂; exact ⟨rfl, rfl⟩
    | .newArrErrE _ he₂ => obtain ⟨hr, _⟩ := evalExpr_det he₁ he₂; cases hr
    | .newArrOk _ he₂ hrd₂ .. | .newArrNeg _ he₂ hrd₂ .. =>
      obtain ⟨hr, hσ1⟩ := evalExpr_det he₁ he₂; cases hr; subst hσ1; rw [hrd₁] at hrd₂; cases hrd₂
termination_by structural h₁

/-- Determinism of argument list evaluation {name}`CoreCpp.Bare.Dynamic.EvalArgs`. -/
theorem evalArgs_det {ct : ClassTable} {φ : FunTable} {Δ : Delta}
    {entry : FunEntry} {ρ : Env} {σ : Store} {es : List Expr} {ps : List Param}
    {ao₁ ao₂ : ArgsOutcome} {σ₁ σ₂ : Store}
    (h₁ : EvalArgs ct φ Δ entry ρ σ es ps ao₁ σ₁)
    (h₂ : EvalArgs ct φ Δ entry ρ σ es ps ao₂ σ₂) :
    ao₁ = ao₂ ∧ σ₁ = σ₂ := by
  match h₁ with
  | .nil => match h₂ with | .nil => exact ⟨rfl, rfl⟩
  | .consOk he₁ had₁ hr₁ =>
    match h₂ with
    | .consOk he₂ had₂ hr₂ =>
      obtain ⟨hre, hσ1⟩ := evalExpr_det he₁ he₂; cases hre; subst hσ1
      rw [had₁] at had₂; cases had₂
      obtain ⟨hrr, hσ2⟩ := evalArgs_det hr₁ hr₂; cases hrr; exact ⟨rfl, hσ2⟩
    | .consErrE he₂ => obtain ⟨hre, _⟩ := evalExpr_det he₁ he₂; cases hre
    | .consErrAdapt he₂ had₂ =>
      obtain ⟨hre, hσ1⟩ := evalExpr_det he₁ he₂; cases hre; subst hσ1; rw [had₁] at had₂; cases had₂
    | .consErrRest he₂ had₂ hr₂ =>
      obtain ⟨hre, hσ1⟩ := evalExpr_det he₁ he₂; cases hre; subst hσ1; rw [had₁] at had₂; cases had₂
      obtain ⟨hrr, _⟩ := evalArgs_det hr₁ hr₂; cases hrr
  | .consErrE he₁ =>
    match h₂ with
    | .consErrE he₂ =>
      obtain ⟨hre, hσ1⟩ := evalExpr_det he₁ he₂; cases hre; exact ⟨rfl, hσ1⟩
    | .consOk he₂ .. | .consErrAdapt he₂ .. | .consErrRest he₂ .. =>
      obtain ⟨hre, _⟩ := evalExpr_det he₁ he₂; cases hre
  | .consErrAdapt he₁ had₁ =>
    match h₂ with
    | .consErrAdapt he₂ had₂ =>
      obtain ⟨hre, hσ1⟩ := evalExpr_det he₁ he₂; cases hre; subst hσ1; rw [had₁] at had₂; cases had₂; exact ⟨rfl, rfl⟩
    | .consErrE he₂ => obtain ⟨hre, _⟩ := evalExpr_det he₁ he₂; cases hre
    | .consOk he₂ had₂ .. | .consErrRest he₂ had₂ .. =>
      obtain ⟨hre, hσ1⟩ := evalExpr_det he₁ he₂; cases hre; subst hσ1; rw [had₁] at had₂; cases had₂
  | .consErrRest he₁ had₁ hr₁ =>
    match h₂ with
    | .consErrRest he₂ had₂ hr₂ =>
      obtain ⟨hre, hσ1⟩ := evalExpr_det he₁ he₂; cases hre; subst hσ1; rw [had₁] at had₂; cases had₂
      exact evalArgs_det hr₁ hr₂
    | .consErrE he₂ => obtain ⟨hre, _⟩ := evalExpr_det he₁ he₂; cases hre
    | .consErrAdapt he₂ had₂ =>
      obtain ⟨hre, hσ1⟩ := evalExpr_det he₁ he₂; cases hre; subst hσ1; rw [had₁] at had₂; cases had₂
    | .consOk he₂ had₂ hr₂ =>
      obtain ⟨hre, hσ1⟩ := evalExpr_det he₁ he₂; cases hre; subst hσ1; rw [had₁] at had₂; cases had₂
      obtain ⟨hrr, _⟩ := evalArgs_det hr₁ hr₂; cases hrr
termination_by structural h₁

/-- Determinism of command evaluation {name}`CoreCpp.Bare.Dynamic.EvalCmd`. -/
theorem evalCmd_det {ct : ClassTable} {φ : FunTable} {Δ : Delta}
    {entry : FunEntry} {ρ : Env} {σ : Store} {c : Cmd}
    {ctrl₁ ctrl₂ : Ctrl} {ρ₁ ρ₂ : Env} {σ₁ σ₂ : Store} {L₁ L₂ : List Loc}
    (h₁ : EvalCmd ct φ Δ entry ρ σ c ctrl₁ ρ₁ σ₁ L₁)
    (h₂ : EvalCmd ct φ Δ entry ρ σ c ctrl₂ ρ₂ σ₂ L₂) :
    ctrl₁ = ctrl₂ ∧ ρ₁ = ρ₂ ∧ σ₁ = σ₂ ∧ L₁ = L₂ := by
  match h₁ with
  | .blockNormal hcs₁ =>
    match h₂ with
    | .blockNormal hcs₂ =>
      obtain ⟨_, _, hσ, hL⟩ := evalCmds_det hcs₁ hcs₂; subst hσ; subst hL; exact ⟨rfl, rfl, rfl, rfl⟩
    | .blockRet hcs₂ | .blockErr hcs₂ => obtain ⟨hc, _, _, _⟩ := evalCmds_det hcs₁ hcs₂; cases hc
  | .blockRet hcs₁ =>
    match h₂ with
    | .blockRet hcs₂ =>
      obtain ⟨hc, _, hσ, hL⟩ := evalCmds_det hcs₁ hcs₂; cases hc; subst hσ; subst hL; exact ⟨rfl, rfl, rfl, rfl⟩
    | .blockNormal hcs₂ | .blockErr hcs₂ => obtain ⟨hc, _, _, _⟩ := evalCmds_det hcs₁ hcs₂; cases hc
  | .blockErr hcs₁ =>
    match h₂ with
    | .blockErr hcs₂ =>
      obtain ⟨hc, _, hσ, _⟩ := evalCmds_det hcs₁ hcs₂; cases hc; subst hσ; exact ⟨rfl, rfl, rfl, rfl⟩
    | .blockNormal hcs₂ | .blockRet hcs₂ => obtain ⟨hc, _, _, _⟩ := evalCmds_det hcs₁ hcs₂; cases hc
  | .iteNormal hc₁ hrd₁ hb₁ =>
    match h₂ with
    | .iteNormal hc₂ hrd₂ hb₂ =>
      obtain ⟨hr, hσ1⟩ := evalExpr_det hc₁ hc₂; cases hr; subst hσ1; rw [hrd₁] at hrd₂; cases hrd₂
      obtain ⟨_, _, hσ2, hL⟩ := evalCmds_det hb₁ hb₂; subst hσ2; subst hL; exact ⟨rfl, rfl, rfl, rfl⟩
    | .iteRet hc₂ hrd₂ hb₂ | .iteErrBranch hc₂ hrd₂ hb₂ =>
      obtain ⟨hr, hσ1⟩ := evalExpr_det hc₁ hc₂; cases hr; subst hσ1; rw [hrd₁] at hrd₂; cases hrd₂
      obtain ⟨hc, _, _, _⟩ := evalCmds_det hb₁ hb₂; cases hc
    | .iteErrC hc₂ => obtain ⟨hr, _⟩ := evalExpr_det hc₁ hc₂; cases hr
    | .iteErrRdC hc₂ hrd₂ =>
      obtain ⟨hr, hσ1⟩ := evalExpr_det hc₁ hc₂; cases hr; subst hσ1; rw [hrd₁] at hrd₂; cases hrd₂
  | .iteRet hc₁ hrd₁ hb₁ =>
    match h₂ with
    | .iteRet hc₂ hrd₂ hb₂ =>
      obtain ⟨hr, hσ1⟩ := evalExpr_det hc₁ hc₂; cases hr; subst hσ1; rw [hrd₁] at hrd₂; cases hrd₂
      obtain ⟨hc, _, hσ2, hL⟩ := evalCmds_det hb₁ hb₂; cases hc; subst hσ2; subst hL; exact ⟨rfl, rfl, rfl, rfl⟩
    | .iteNormal hc₂ hrd₂ hb₂ | .iteErrBranch hc₂ hrd₂ hb₂ =>
      obtain ⟨hr, hσ1⟩ := evalExpr_det hc₁ hc₂; cases hr; subst hσ1; rw [hrd₁] at hrd₂; cases hrd₂
      obtain ⟨hc, _, _, _⟩ := evalCmds_det hb₁ hb₂; cases hc
    | .iteErrC hc₂ => obtain ⟨hr, _⟩ := evalExpr_det hc₁ hc₂; cases hr
    | .iteErrRdC hc₂ hrd₂ =>
      obtain ⟨hr, hσ1⟩ := evalExpr_det hc₁ hc₂; cases hr; subst hσ1; rw [hrd₁] at hrd₂; cases hrd₂
  | .iteErrBranch hc₁ hrd₁ hb₁ =>
    match h₂ with
    | .iteErrBranch hc₂ hrd₂ hb₂ =>
      obtain ⟨hr, hσ1⟩ := evalExpr_det hc₁ hc₂; cases hr; subst hσ1; rw [hrd₁] at hrd₂; cases hrd₂
      obtain ⟨hc, _, hσ2, _⟩ := evalCmds_det hb₁ hb₂; cases hc; subst hσ2; exact ⟨rfl, rfl, rfl, rfl⟩
    | .iteNormal hc₂ hrd₂ hb₂ | .iteRet hc₂ hrd₂ hb₂ =>
      obtain ⟨hr, hσ1⟩ := evalExpr_det hc₁ hc₂; cases hr; subst hσ1; rw [hrd₁] at hrd₂; cases hrd₂
      obtain ⟨hc, _, _, _⟩ := evalCmds_det hb₁ hb₂; cases hc
    | .iteErrC hc₂ => obtain ⟨hr, _⟩ := evalExpr_det hc₁ hc₂; cases hr
    | .iteErrRdC hc₂ hrd₂ =>
      obtain ⟨hr, hσ1⟩ := evalExpr_det hc₁ hc₂; cases hr; subst hσ1; rw [hrd₁] at hrd₂; cases hrd₂
  | .iteErrC hc₁ =>
    match h₂ with
    | .iteErrC hc₂ =>
      obtain ⟨hr, hσ1⟩ := evalExpr_det hc₁ hc₂; cases hr; subst hσ1; exact ⟨rfl, rfl, rfl, rfl⟩
    | .iteNormal hc₂ .. | .iteRet hc₂ .. | .iteErrBranch hc₂ .. | .iteErrRdC hc₂ .. =>
      obtain ⟨hr, _⟩ := evalExpr_det hc₁ hc₂; cases hr
  | .iteErrRdC hc₁ hrd₁ =>
    match h₂ with
    | .iteErrRdC hc₂ hrd₂ =>
      obtain ⟨hr, hσ1⟩ := evalExpr_det hc₁ hc₂; cases hr; subst hσ1; rw [hrd₁] at hrd₂; cases hrd₂
      exact ⟨rfl, rfl, rfl, rfl⟩
    | .iteErrC hc₂ => obtain ⟨hr, _⟩ := evalExpr_det hc₁ hc₂; cases hr
    | .iteNormal hc₂ hrd₂ .. | .iteRet hc₂ hrd₂ .. | .iteErrBranch hc₂ hrd₂ .. =>
      obtain ⟨hr, hσ1⟩ := evalExpr_det hc₁ hc₂; cases hr; subst hσ1; rw [hrd₁] at hrd₂; cases hrd₂
  | .whileFalse hc₁ hrd₁ =>
    match h₂ with
    | .whileFalse hc₂ _ => obtain ⟨_, hσ1⟩ := evalExpr_det hc₁ hc₂; subst hσ1; exact ⟨rfl, rfl, rfl, rfl⟩
    | .whileErrC hc₂ => obtain ⟨hr, _⟩ := evalExpr_det hc₁ hc₂; cases hr
    | .whileTrueNormal hc₂ hrd₂ .. | .whileTrueRet hc₂ hrd₂ .. | .whileTrueErr hc₂ hrd₂ ..
    | .whileErrRdC hc₂ hrd₂ =>
      obtain ⟨hr, hσ1⟩ := evalExpr_det hc₁ hc₂; cases hr; subst hσ1; rw [hrd₁] at hrd₂; cases hrd₂
  | .whileTrueNormal hc₁ hrd₁ hb₁ hw₁ =>
    match h₂ with
    | .whileTrueNormal hc₂ _ hb₂ hw₂ =>
      obtain ⟨hr, hσ1⟩ := evalExpr_det hc₁ hc₂; cases hr; subst hσ1
      obtain ⟨_, _, hσ2, hL⟩ := evalCmds_det hb₁ hb₂; subst hσ2; subst hL
      exact evalCmd_det hw₁ hw₂
    | .whileFalse hc₂ hrd₂ | .whileErrRdC hc₂ hrd₂ =>
      obtain ⟨hr, hσ1⟩ := evalExpr_det hc₁ hc₂; cases hr; subst hσ1; rw [hrd₁] at hrd₂; cases hrd₂
    | .whileErrC hc₂ => obtain ⟨hr, _⟩ := evalExpr_det hc₁ hc₂; cases hr
    | .whileTrueRet hc₂ _ hb₂ | .whileTrueErr hc₂ _ hb₂ =>
      obtain ⟨hr, hσ1⟩ := evalExpr_det hc₁ hc₂; cases hr; subst hσ1
      obtain ⟨hc, _, _, _⟩ := evalCmds_det hb₁ hb₂; cases hc
  | .whileTrueRet hc₁ hrd₁ hb₁ =>
    match h₂ with
    | .whileTrueRet hc₂ _ hb₂ =>
      obtain ⟨hr, hσ1⟩ := evalExpr_det hc₁ hc₂; cases hr; subst hσ1
      obtain ⟨hc, _, hσ2, hL⟩ := evalCmds_det hb₁ hb₂; cases hc; subst hσ2; subst hL
      exact ⟨rfl, rfl, rfl, rfl⟩
    | .whileFalse hc₂ hrd₂ | .whileErrRdC hc₂ hrd₂ =>
      obtain ⟨hr, hσ1⟩ := evalExpr_det hc₁ hc₂; cases hr; subst hσ1; rw [hrd₁] at hrd₂; cases hrd₂
    | .whileErrC hc₂ => obtain ⟨hr, _⟩ := evalExpr_det hc₁ hc₂; cases hr
    | .whileTrueNormal hc₂ _ hb₂ _ | .whileTrueErr hc₂ _ hb₂ =>
      obtain ⟨hr, hσ1⟩ := evalExpr_det hc₁ hc₂; cases hr; subst hσ1
      obtain ⟨hc, _, _, _⟩ := evalCmds_det hb₁ hb₂; cases hc
  | .whileTrueErr hc₁ hrd₁ hb₁ =>
    match h₂ with
    | .whileTrueErr hc₂ _ hb₂ =>
      obtain ⟨hr, hσ1⟩ := evalExpr_det hc₁ hc₂; cases hr; subst hσ1
      obtain ⟨hc, _, hσ2, _⟩ := evalCmds_det hb₁ hb₂; cases hc; subst hσ2; exact ⟨rfl, rfl, rfl, rfl⟩
    | .whileFalse hc₂ hrd₂ | .whileErrRdC hc₂ hrd₂ =>
      obtain ⟨hr, hσ1⟩ := evalExpr_det hc₁ hc₂; cases hr; subst hσ1; rw [hrd₁] at hrd₂; cases hrd₂
    | .whileErrC hc₂ => obtain ⟨hr, _⟩ := evalExpr_det hc₁ hc₂; cases hr
    | .whileTrueNormal hc₂ _ hb₂ _ | .whileTrueRet hc₂ _ hb₂ =>
      obtain ⟨hr, hσ1⟩ := evalExpr_det hc₁ hc₂; cases hr; subst hσ1
      obtain ⟨hc, _, _, _⟩ := evalCmds_det hb₁ hb₂; cases hc
  | .whileErrC hc₁ =>
    match h₂ with
    | .whileErrC hc₂ =>
      obtain ⟨hr, hσ1⟩ := evalExpr_det hc₁ hc₂; cases hr; subst hσ1; exact ⟨rfl, rfl, rfl, rfl⟩
    | .whileFalse hc₂ .. | .whileTrueNormal hc₂ .. | .whileTrueRet hc₂ ..
    | .whileTrueErr hc₂ .. | .whileErrRdC hc₂ .. => obtain ⟨hr, _⟩ := evalExpr_det hc₁ hc₂; cases hr
  | .whileErrRdC hc₁ hrd₁ =>
    match h₂ with
    | .whileErrRdC hc₂ hrd₂ =>
      obtain ⟨hr, hσ1⟩ := evalExpr_det hc₁ hc₂; cases hr; subst hσ1; rw [hrd₁] at hrd₂; cases hrd₂
      exact ⟨rfl, rfl, rfl, rfl⟩
    | .whileErrC hc₂ => obtain ⟨hr, _⟩ := evalExpr_det hc₁ hc₂; cases hr
    | .whileFalse hc₂ hrd₂ .. | .whileTrueNormal hc₂ hrd₂ .. | .whileTrueRet hc₂ hrd₂ ..
    | .whileTrueErr hc₂ hrd₂ .. =>
      obtain ⟨hr, hσ1⟩ := evalExpr_det hc₁ hc₂; cases hr; subst hσ1; rw [hrd₁] at hrd₂; cases hrd₂
  | .retVoid _ => match h₂ with | .retVoid _ => exact ⟨rfl, rfl, rfl, rfl⟩
  | .retValOk hbr₁ he₁ hrd₁ =>
    match h₂ with
    | .retValOk _ he₂ hrd₂ =>
      obtain ⟨hr, hσ1⟩ := evalExpr_det he₁ he₂; cases hr; subst hσ1; rw [hrd₁] at hrd₂; cases hrd₂
      exact ⟨rfl, rfl, rfl, rfl⟩
    | .retValErrE _ he₂ => obtain ⟨hr, _⟩ := evalExpr_det he₁ he₂; cases hr
    | .retValErrRd _ he₂ hrd₂ =>
      obtain ⟨hr, hσ1⟩ := evalExpr_det he₁ he₂; cases hr; subst hσ1; rw [hrd₁] at hrd₂; cases hrd₂
    | .retRefOk hbr₂ .. | .retRefErrE hbr₂ .. | .retRefDangling hbr₂ .. => rw [hbr₁] at hbr₂; cases hbr₂
  | .retValErrE hbr₁ he₁ =>
    match h₂ with
    | .retValErrE _ he₂ =>
      obtain ⟨hr, hσ1⟩ := evalExpr_det he₁ he₂; cases hr; subst hσ1; exact ⟨rfl, rfl, rfl, rfl⟩
    | .retValOk _ he₂ .. | .retValErrRd _ he₂ .. => obtain ⟨hr, _⟩ := evalExpr_det he₁ he₂; cases hr
    | .retRefOk hbr₂ .. | .retRefErrE hbr₂ .. | .retRefDangling hbr₂ .. => rw [hbr₁] at hbr₂; cases hbr₂
  | .retValErrRd hbr₁ he₁ hrd₁ =>
    match h₂ with
    | .retValErrRd _ he₂ hrd₂ =>
      obtain ⟨hr, hσ1⟩ := evalExpr_det he₁ he₂; cases hr; subst hσ1; rw [hrd₁] at hrd₂; cases hrd₂
      exact ⟨rfl, rfl, rfl, rfl⟩
    | .retValErrE _ he₂ => obtain ⟨hr, _⟩ := evalExpr_det he₁ he₂; cases hr
    | .retValOk _ he₂ hrd₂ =>
      obtain ⟨hr, hσ1⟩ := evalExpr_det he₁ he₂; cases hr; subst hσ1; rw [hrd₁] at hrd₂; cases hrd₂
    | .retRefOk hbr₂ .. | .retRefErrE hbr₂ .. | .retRefDangling hbr₂ .. => rw [hbr₁] at hbr₂; cases hbr₂
  | .retRefOk hbr₁ he₁ hlive₁ =>
    match h₂ with
    | .retRefOk _ he₂ _ =>
      obtain ⟨hr, hσ1⟩ := evalExpr_det he₁ he₂; cases hr; subst hσ1; exact ⟨rfl, rfl, rfl, rfl⟩
    | .retRefErrE _ he₂ => obtain ⟨hr, _⟩ := evalExpr_det he₁ he₂; cases hr
    | .retRefDangling _ he₂ hl₂ =>
      obtain ⟨hr, hσ1⟩ := evalExpr_det he₁ he₂; cases hr; subst hσ1; simp [hl₂] at hlive₁
    | .retValOk hbr₂ .. | .retValErrE hbr₂ .. | .retValErrRd hbr₂ .. => rw [hbr₁] at hbr₂; cases hbr₂
  | .retRefErrE hbr₁ he₁ =>
    match h₂ with
    | .retRefErrE _ he₂ =>
      obtain ⟨hr, hσ1⟩ := evalExpr_det he₁ he₂; cases hr; subst hσ1; exact ⟨rfl, rfl, rfl, rfl⟩
    | .retRefOk _ he₂ .. | .retRefDangling _ he₂ .. => obtain ⟨hr, _⟩ := evalExpr_det he₁ he₂; cases hr
    | .retValOk hbr₂ .. | .retValErrE hbr₂ .. | .retValErrRd hbr₂ .. => rw [hbr₁] at hbr₂; cases hbr₂
  | .retRefDangling hbr₁ he₁ hl₁ =>
    match h₂ with
    | .retRefDangling _ he₂ _ => obtain ⟨_, hσ1⟩ := evalExpr_det he₁ he₂; subst hσ1; exact ⟨rfl, rfl, rfl, rfl⟩
    | .retRefErrE _ he₂ => obtain ⟨hr, _⟩ := evalExpr_det he₁ he₂; cases hr
    | .retRefOk _ he₂ hlive₂ =>
      obtain ⟨hr, hσ1⟩ := evalExpr_det he₁ he₂; cases hr; subst hσ1; simp [hl₁] at hlive₂
    | .retValOk hbr₂ .. | .retValErrE hbr₂ .. | .retValErrRd hbr₂ .. => rw [hbr₁] at hbr₂; cases hbr₂
  | .declOk he₁ hrd₁ hal₁ =>
    match h₂ with
    | .declOk he₂ hrd₂ hal₂ =>
      obtain ⟨hr, hσ1⟩ := evalExpr_det he₁ he₂; cases hr; subst hσ1
      rw [hrd₁] at hrd₂; cases hrd₂; rw [hal₁] at hal₂; cases hal₂; exact ⟨rfl, rfl, rfl, rfl⟩
    | .declErrE he₂ => obtain ⟨hr, _⟩ := evalExpr_det he₁ he₂; cases hr
    | .declErrRd he₂ hrd₂ =>
      obtain ⟨hr, hσ1⟩ := evalExpr_det he₁ he₂; cases hr; subst hσ1; rw [hrd₁] at hrd₂; cases hrd₂
  | .declErrE he₁ =>
    match h₂ with
    | .declErrE he₂ =>
      obtain ⟨hr, hσ1⟩ := evalExpr_det he₁ he₂; cases hr; subst hσ1; exact ⟨rfl, rfl, rfl, rfl⟩
    | .declOk he₂ .. | .declErrRd he₂ .. => obtain ⟨hr, _⟩ := evalExpr_det he₁ he₂; cases hr
  | .declErrRd he₁ hrd₁ =>
    match h₂ with
    | .declErrRd he₂ hrd₂ =>
      obtain ⟨hr, hσ1⟩ := evalExpr_det he₁ he₂; cases hr; subst hσ1; rw [hrd₁] at hrd₂; cases hrd₂
      exact ⟨rfl, rfl, rfl, rfl⟩
    | .declErrE he₂ => obtain ⟨hr, _⟩ := evalExpr_det he₁ he₂; cases hr
    | .declOk he₂ hrd₂ _ =>
      obtain ⟨hr, hσ1⟩ := evalExpr_det he₁ he₂; cases hr; subst hσ1; rw [hrd₁] at hrd₂; cases hrd₂
  | .declAutoOk he₁ hrd₁ hal₁ =>
    match h₂ with
    | .declAutoOk he₂ hrd₂ hal₂ =>
      obtain ⟨hr, hσ1⟩ := evalExpr_det he₁ he₂; cases hr; subst hσ1
      rw [hrd₁] at hrd₂; cases hrd₂; rw [hal₁] at hal₂; cases hal₂; exact ⟨rfl, rfl, rfl, rfl⟩
    | .declAutoErrE he₂ => obtain ⟨hr, _⟩ := evalExpr_det he₁ he₂; cases hr
    | .declAutoErrRd he₂ hrd₂ =>
      obtain ⟨hr, hσ1⟩ := evalExpr_det he₁ he₂; cases hr; subst hσ1; rw [hrd₁] at hrd₂; cases hrd₂
  | .declAutoErrE he₁ =>
    match h₂ with
    | .declAutoErrE he₂ =>
      obtain ⟨hr, hσ1⟩ := evalExpr_det he₁ he₂; cases hr; subst hσ1; exact ⟨rfl, rfl, rfl, rfl⟩
    | .declAutoOk he₂ .. | .declAutoErrRd he₂ .. => obtain ⟨hr, _⟩ := evalExpr_det he₁ he₂; cases hr
  | .declAutoErrRd he₁ hrd₁ =>
    match h₂ with
    | .declAutoErrRd he₂ hrd₂ =>
      obtain ⟨hr, hσ1⟩ := evalExpr_det he₁ he₂; cases hr; subst hσ1; rw [hrd₁] at hrd₂; cases hrd₂
      exact ⟨rfl, rfl, rfl, rfl⟩
    | .declAutoErrE he₂ => obtain ⟨hr, _⟩ := evalExpr_det he₁ he₂; cases hr
    | .declAutoOk he₂ hrd₂ _ =>
      obtain ⟨hr, hσ1⟩ := evalExpr_det he₁ he₂; cases hr; subst hσ1; rw [hrd₁] at hrd₂; cases hrd₂
  | .declRefOk he₁ hlive₁ =>
    match h₂ with
    | .declRefOk he₂ _ =>
      obtain ⟨hr, hσ1⟩ := evalExpr_det he₁ he₂; cases hr; subst hσ1; exact ⟨rfl, rfl, rfl, rfl⟩
    | .declRefErrE he₂ => obtain ⟨hr, _⟩ := evalExpr_det he₁ he₂; cases hr
    | .declRefDangling he₂ hl₂ =>
      obtain ⟨hr, hσ1⟩ := evalExpr_det he₁ he₂; cases hr; subst hσ1; simp [hl₂] at hlive₁
  | .declRefErrE he₁ =>
    match h₂ with
    | .declRefErrE he₂ =>
      obtain ⟨hr, hσ1⟩ := evalExpr_det he₁ he₂; cases hr; subst hσ1; exact ⟨rfl, rfl, rfl, rfl⟩
    | .declRefOk he₂ .. | .declRefDangling he₂ .. => obtain ⟨hr, _⟩ := evalExpr_det he₁ he₂; cases hr
  | .declRefDangling he₁ hl₁ =>
    match h₂ with
    | .declRefDangling he₂ _ => obtain ⟨_, hσ1⟩ := evalExpr_det he₁ he₂; subst hσ1; exact ⟨rfl, rfl, rfl, rfl⟩
    | .declRefErrE he₂ => obtain ⟨hr, _⟩ := evalExpr_det he₁ he₂; cases hr
    | .declRefOk he₂ hlive₂ =>
      obtain ⟨hr, hσ1⟩ := evalExpr_det he₁ he₂; cases hr; subst hσ1; simp [hl₁] at hlive₂
  | .assignOk hr₁ hrd₁ hl₁ hlk₁ _ =>
    match h₂ with
    | .assignOk hr₂ hrd₂ hl₂ _ _ =>
      obtain ⟨hrr, hσ1⟩ := evalExpr_det hr₁ hr₂; cases hrr; subst hσ1; rw [hrd₁] at hrd₂; cases hrd₂
      obtain ⟨hrl, hσ2⟩ := evalExpr_det hl₁ hl₂; cases hrl; subst hσ2; exact ⟨rfl, rfl, rfl, rfl⟩
    | .assignErrRhs hr₂ => obtain ⟨hrr, _⟩ := evalExpr_det hr₁ hr₂; cases hrr
    | .assignErrRdRhs hr₂ hrd₂ =>
      obtain ⟨hrr, hσ1⟩ := evalExpr_det hr₁ hr₂; cases hrr; subst hσ1; rw [hrd₁] at hrd₂; cases hrd₂
    | .assignErrLhs hr₂ _ hl₂ =>
      obtain ⟨hrr, hσ1⟩ := evalExpr_det hr₁ hr₂; cases hrr; subst hσ1
      obtain ⟨hrl, _⟩ := evalExpr_det hl₁ hl₂; cases hrl
    | .assignDangling hr₂ _ hl₂ hlk₂ =>
      obtain ⟨hrr, hσ1⟩ := evalExpr_det hr₁ hr₂; cases hrr; subst hσ1
      obtain ⟨hrl, hσ2⟩ := evalExpr_det hl₁ hl₂; cases hrl; subst hσ2; rw [hlk₁] at hlk₂; cases hlk₂
  | .assignErrRhs hr₁ =>
    match h₂ with
    | .assignErrRhs hr₂ =>
      obtain ⟨hrr, hσ1⟩ := evalExpr_det hr₁ hr₂; cases hrr; subst hσ1; exact ⟨rfl, rfl, rfl, rfl⟩
    | .assignOk hr₂ .. | .assignErrRdRhs hr₂ .. | .assignErrLhs hr₂ .. | .assignDangling hr₂ .. =>
      obtain ⟨hrr, _⟩ := evalExpr_det hr₁ hr₂; cases hrr
  | .assignErrRdRhs hr₁ hrd₁ =>
    match h₂ with
    | .assignErrRdRhs hr₂ hrd₂ =>
      obtain ⟨hrr, hσ1⟩ := evalExpr_det hr₁ hr₂; cases hrr; subst hσ1; rw [hrd₁] at hrd₂; cases hrd₂
      exact ⟨rfl, rfl, rfl, rfl⟩
    | .assignErrRhs hr₂ => obtain ⟨hrr, _⟩ := evalExpr_det hr₁ hr₂; cases hrr
    | .assignOk hr₂ hrd₂ .. | .assignErrLhs hr₂ hrd₂ .. | .assignDangling hr₂ hrd₂ .. =>
      obtain ⟨hrr, hσ1⟩ := evalExpr_det hr₁ hr₂; cases hrr; subst hσ1; rw [hrd₁] at hrd₂; cases hrd₂
  | .assignErrLhs hr₁ hrd₁ hl₁ =>
    match h₂ with
    | .assignErrLhs hr₂ _ hl₂ =>
      obtain ⟨hrr, hσ1⟩ := evalExpr_det hr₁ hr₂; cases hrr; subst hσ1
      obtain ⟨hrl, hσ2⟩ := evalExpr_det hl₁ hl₂; cases hrl; subst hσ2; exact ⟨rfl, rfl, rfl, rfl⟩
    | .assignErrRhs hr₂ => obtain ⟨hrr, _⟩ := evalExpr_det hr₁ hr₂; cases hrr
    | .assignErrRdRhs hr₂ hrd₂ =>
      obtain ⟨hrr, hσ1⟩ := evalExpr_det hr₁ hr₂; cases hrr; subst hσ1; rw [hrd₁] at hrd₂; cases hrd₂
    | .assignOk hr₂ _ hl₂ .. | .assignDangling hr₂ _ hl₂ .. =>
      obtain ⟨hrr, hσ1⟩ := evalExpr_det hr₁ hr₂; cases hrr; subst hσ1
      obtain ⟨hrl, _⟩ := evalExpr_det hl₁ hl₂; cases hrl
  | .assignDangling hr₁ hrd₁ hl₁ hlk₁ =>
    match h₂ with
    | .assignDangling hr₂ _ hl₂ _ =>
      obtain ⟨hrr, hσ1⟩ := evalExpr_det hr₁ hr₂; cases hrr; subst hσ1
      obtain ⟨_, hσ2⟩ := evalExpr_det hl₁ hl₂; subst hσ2; exact ⟨rfl, rfl, rfl, rfl⟩
    | .assignErrRhs hr₂ => obtain ⟨hrr, _⟩ := evalExpr_det hr₁ hr₂; cases hrr
    | .assignErrRdRhs hr₂ hrd₂ =>
      obtain ⟨hrr, hσ1⟩ := evalExpr_det hr₁ hr₂; cases hrr; subst hσ1; rw [hrd₁] at hrd₂; cases hrd₂
    | .assignErrLhs hr₂ _ hl₂ =>
      obtain ⟨hrr, hσ1⟩ := evalExpr_det hr₁ hr₂; cases hrr; subst hσ1
      obtain ⟨hrl, _⟩ := evalExpr_det hl₁ hl₂; cases hrl
    | .assignOk hr₂ _ hl₂ hlk₂ _ =>
      obtain ⟨hrr, hσ1⟩ := evalExpr_det hr₁ hr₂; cases hrr; subst hσ1
      obtain ⟨hrl, hσ2⟩ := evalExpr_det hl₁ hl₂; cases hrl; subst hσ2; rw [hlk₁] at hlk₂; cases hlk₂
  | .exprStmtOk he₁ =>
    match h₂ with
    | .exprStmtOk he₂ => obtain ⟨_, hσ1⟩ := evalExpr_det he₁ he₂; subst hσ1; exact ⟨rfl, rfl, rfl, rfl⟩
    | .exprStmtErr he₂ => obtain ⟨hr, _⟩ := evalExpr_det he₁ he₂; cases hr
  | .exprStmtErr he₁ =>
    match h₂ with
    | .exprStmtErr he₂ =>
      obtain ⟨hr, hσ1⟩ := evalExpr_det he₁ he₂; cases hr; subst hσ1; exact ⟨rfl, rfl, rfl, rfl⟩
    | .exprStmtOk he₂ => obtain ⟨hr, _⟩ := evalExpr_det he₁ he₂; cases hr
  | .deleteNull he₁ hrd₁ =>
    match h₂ with
    | .deleteNull he₂ _ => obtain ⟨_, hσ1⟩ := evalExpr_det he₁ he₂; subst hσ1; exact ⟨rfl, rfl, rfl, rfl⟩
    | .deleteErrE he₂ => obtain ⟨hr, _⟩ := evalExpr_det he₁ he₂; cases hr
    | .deleteOk he₂ hrd₂ .. | .deleteErrDtor he₂ hrd₂ .. | .deleteNonVirtual he₂ hrd₂ ..
    | .deleteNotLive he₂ hrd₂ .. | .deleteNonObj he₂ hrd₂ .. | .deleteDangling he₂ hrd₂ ..
    | .deleteErrRd he₂ hrd₂ =>
      obtain ⟨hr, hσ1⟩ := evalExpr_det he₁ he₂; cases hr; subst hσ1; rw [hrd₁] at hrd₂; cases hrd₂
  | .deleteOk he₁ hrd₁ hobj₁ hΔ₁ hvd₁ hdt₁ =>
    match h₂ with
    | .deleteOk he₂ hrd₂ hobj₂ _ _ hdt₂ =>
      obtain ⟨hr, hσ1⟩ := evalExpr_det he₁ he₂; cases hr; subst hσ1
      rw [hrd₁] at hrd₂; cases hrd₂; rw [hobj₁] at hobj₂; cases hobj₂
      obtain ⟨_, hσ3⟩ := runDtors_det hdt₁ hdt₂; subst hσ3; exact ⟨rfl, rfl, rfl, rfl⟩
    | .deleteErrDtor he₂ hrd₂ hobj₂ _ _ hdt₂ =>
      obtain ⟨hr, hσ1⟩ := evalExpr_det he₁ he₂; cases hr; subst hσ1
      rw [hrd₁] at hrd₂; cases hrd₂; rw [hobj₁] at hobj₂; cases hobj₂
      obtain ⟨hro, _⟩ := runDtors_det hdt₁ hdt₂; cases hro
    | .deleteNonVirtual he₂ hrd₂ hobj₂ hΔ₂ hvf hne =>
      obtain ⟨hr, hσ1⟩ := evalExpr_det he₁ he₂; cases hr; subst hσ1
      rw [hrd₁] at hrd₂; cases hrd₂; rw [hobj₁] at hobj₂; cases hobj₂; rw [hΔ₁] at hΔ₂; cases hΔ₂
      rcases hvd₁ with hvt | heq
      · rw [hvt] at hvf; cases hvf
      · exact absurd heq hne
    | .deleteNotLive he₂ hrd₂ hobj₂ hnl =>
      obtain ⟨hr, hσ1⟩ := evalExpr_det he₁ he₂; cases hr; subst hσ1
      rw [hrd₁] at hrd₂; cases hrd₂; rw [hobj₁] at hobj₂; cases hobj₂; exact absurd rfl hnl
    | .deleteNonObj he₂ hrd₂ hl₂ hno =>
      obtain ⟨hr, hσ1⟩ := evalExpr_det he₁ he₂; cases hr; subst hσ1
      rw [hrd₁] at hrd₂; cases hrd₂; rw [hobj₁] at hl₂; cases hl₂; simp [StoredVal.isObj] at hno
    | .deleteDangling he₂ hrd₂ hl₂ =>
      obtain ⟨hr, hσ1⟩ := evalExpr_det he₁ he₂; cases hr; subst hσ1
      rw [hrd₁] at hrd₂; cases hrd₂; rw [hobj₁] at hl₂; cases hl₂
    | .deleteNull he₂ hrd₂ | .deleteErrRd he₂ hrd₂ =>
      obtain ⟨hr, hσ1⟩ := evalExpr_det he₁ he₂; cases hr; subst hσ1; rw [hrd₁] at hrd₂; cases hrd₂
    | .deleteErrE he₂ => obtain ⟨hr, _⟩ := evalExpr_det he₁ he₂; cases hr
  | .deleteErrDtor he₁ hrd₁ hobj₁ hΔ₁ hvd₁ hdt₁ =>
    match h₂ with
    | .deleteErrDtor he₂ hrd₂ hobj₂ _ _ hdt₂ =>
      obtain ⟨hr, hσ1⟩ := evalExpr_det he₁ he₂; cases hr; subst hσ1
      rw [hrd₁] at hrd₂; cases hrd₂; rw [hobj₁] at hobj₂; cases hobj₂
      obtain ⟨hro, hσ3⟩ := runDtors_det hdt₁ hdt₂; cases hro; subst hσ3; exact ⟨rfl, rfl, rfl, rfl⟩
    | .deleteOk he₂ hrd₂ hobj₂ _ _ hdt₂ =>
      obtain ⟨hr, hσ1⟩ := evalExpr_det he₁ he₂; cases hr; subst hσ1
      rw [hrd₁] at hrd₂; cases hrd₂; rw [hobj₁] at hobj₂; cases hobj₂
      obtain ⟨hro, _⟩ := runDtors_det hdt₁ hdt₂; cases hro
    | .deleteNonVirtual he₂ hrd₂ hobj₂ hΔ₂ hvf hne =>
      obtain ⟨hr, hσ1⟩ := evalExpr_det he₁ he₂; cases hr; subst hσ1
      rw [hrd₁] at hrd₂; cases hrd₂; rw [hobj₁] at hobj₂; cases hobj₂; rw [hΔ₁] at hΔ₂; cases hΔ₂
      rcases hvd₁ with hvt | heq
      · rw [hvt] at hvf; cases hvf
      · exact absurd heq hne
    | .deleteNotLive he₂ hrd₂ hobj₂ hnl =>
      obtain ⟨hr, hσ1⟩ := evalExpr_det he₁ he₂; cases hr; subst hσ1
      rw [hrd₁] at hrd₂; cases hrd₂; rw [hobj₁] at hobj₂; cases hobj₂; exact absurd rfl hnl
    | .deleteNonObj he₂ hrd₂ hl₂ hno =>
      obtain ⟨hr, hσ1⟩ := evalExpr_det he₁ he₂; cases hr; subst hσ1
      rw [hrd₁] at hrd₂; cases hrd₂; rw [hobj₁] at hl₂; cases hl₂; simp [StoredVal.isObj] at hno
    | .deleteDangling he₂ hrd₂ hl₂ =>
      obtain ⟨hr, hσ1⟩ := evalExpr_det he₁ he₂; cases hr; subst hσ1
      rw [hrd₁] at hrd₂; cases hrd₂; rw [hobj₁] at hl₂; cases hl₂
    | .deleteNull he₂ hrd₂ | .deleteErrRd he₂ hrd₂ =>
      obtain ⟨hr, hσ1⟩ := evalExpr_det he₁ he₂; cases hr; subst hσ1; rw [hrd₁] at hrd₂; cases hrd₂
    | .deleteErrE he₂ => obtain ⟨hr, _⟩ := evalExpr_det he₁ he₂; cases hr
  | .deleteNonVirtual he₁ hrd₁ hobj₁ hΔ₁ hvf₁ hne₁ =>
    match h₂ with
    | .deleteNonVirtual he₂ _ _ _ _ _ => obtain ⟨_, hσ1⟩ := evalExpr_det he₁ he₂; subst hσ1; exact ⟨rfl, rfl, rfl, rfl⟩
    | .deleteOk he₂ hrd₂ hobj₂ hΔ₂ hvd₂ _ | .deleteErrDtor he₂ hrd₂ hobj₂ hΔ₂ hvd₂ _ =>
      obtain ⟨hr, hσ1⟩ := evalExpr_det he₁ he₂; cases hr; subst hσ1
      rw [hrd₁] at hrd₂; cases hrd₂; rw [hobj₁] at hobj₂; cases hobj₂; rw [hΔ₁] at hΔ₂; cases hΔ₂
      rcases hvd₂ with hvt | heq
      · rw [hvt] at hvf₁; cases hvf₁
      · exact absurd heq hne₁
    | .deleteNotLive he₂ hrd₂ hobj₂ hnl =>
      obtain ⟨hr, hσ1⟩ := evalExpr_det he₁ he₂; cases hr; subst hσ1
      rw [hrd₁] at hrd₂; cases hrd₂; rw [hobj₁] at hobj₂; cases hobj₂; exact absurd rfl hnl
    | .deleteNonObj he₂ hrd₂ hl₂ hno =>
      obtain ⟨hr, hσ1⟩ := evalExpr_det he₁ he₂; cases hr; subst hσ1
      rw [hrd₁] at hrd₂; cases hrd₂; rw [hobj₁] at hl₂; cases hl₂; simp [StoredVal.isObj] at hno
    | .deleteDangling he₂ hrd₂ hl₂ =>
      obtain ⟨hr, hσ1⟩ := evalExpr_det he₁ he₂; cases hr; subst hσ1
      rw [hrd₁] at hrd₂; cases hrd₂; rw [hobj₁] at hl₂; cases hl₂
    | .deleteNull he₂ hrd₂ | .deleteErrRd he₂ hrd₂ =>
      obtain ⟨hr, hσ1⟩ := evalExpr_det he₁ he₂; cases hr; subst hσ1; rw [hrd₁] at hrd₂; cases hrd₂
    | .deleteErrE he₂ => obtain ⟨hr, _⟩ := evalExpr_det he₁ he₂; cases hr
  | .deleteNotLive he₁ hrd₁ hobj₁ hnl₁ =>
    match h₂ with
    | .deleteNotLive he₂ _ _ _ => obtain ⟨_, hσ1⟩ := evalExpr_det he₁ he₂; subst hσ1; exact ⟨rfl, rfl, rfl, rfl⟩
    | .deleteOk he₂ hrd₂ hobj₂ .. | .deleteErrDtor he₂ hrd₂ hobj₂ .. | .deleteNonVirtual he₂ hrd₂ hobj₂ .. =>
      obtain ⟨hr, hσ1⟩ := evalExpr_det he₁ he₂; cases hr; subst hσ1
      rw [hrd₁] at hrd₂; cases hrd₂; rw [hobj₁] at hobj₂; cases hobj₂; exact absurd rfl hnl₁
    | .deleteNonObj he₂ hrd₂ hl₂ hno =>
      obtain ⟨hr, hσ1⟩ := evalExpr_det he₁ he₂; cases hr; subst hσ1
      rw [hrd₁] at hrd₂; cases hrd₂; rw [hobj₁] at hl₂; cases hl₂; simp [StoredVal.isObj] at hno
    | .deleteDangling he₂ hrd₂ hl₂ =>
      obtain ⟨hr, hσ1⟩ := evalExpr_det he₁ he₂; cases hr; subst hσ1
      rw [hrd₁] at hrd₂; cases hrd₂; rw [hobj₁] at hl₂; cases hl₂
    | .deleteNull he₂ hrd₂ | .deleteErrRd he₂ hrd₂ =>
      obtain ⟨hr, hσ1⟩ := evalExpr_det he₁ he₂; cases hr; subst hσ1; rw [hrd₁] at hrd₂; cases hrd₂
    | .deleteErrE he₂ => obtain ⟨hr, _⟩ := evalExpr_det he₁ he₂; cases hr
  | .deleteNonObj he₁ hrd₁ hl₁ hno₁ =>
    match h₂ with
    | .deleteNonObj he₂ _ _ _ => obtain ⟨_, hσ1⟩ := evalExpr_det he₁ he₂; subst hσ1; exact ⟨rfl, rfl, rfl, rfl⟩
    | .deleteOk he₂ hrd₂ hobj₂ .. | .deleteErrDtor he₂ hrd₂ hobj₂ ..
    | .deleteNonVirtual he₂ hrd₂ hobj₂ .. | .deleteNotLive he₂ hrd₂ hobj₂ .. =>
      obtain ⟨hr, hσ1⟩ := evalExpr_det he₁ he₂; cases hr; subst hσ1
      rw [hrd₁] at hrd₂; cases hrd₂; rw [hl₁] at hobj₂; cases hobj₂; simp [StoredVal.isObj] at hno₁
    | .deleteDangling he₂ hrd₂ hl₂ =>
      obtain ⟨hr, hσ1⟩ := evalExpr_det he₁ he₂; cases hr; subst hσ1
      rw [hrd₁] at hrd₂; cases hrd₂; rw [hl₁] at hl₂; cases hl₂
    | .deleteNull he₂ hrd₂ | .deleteErrRd he₂ hrd₂ =>
      obtain ⟨hr, hσ1⟩ := evalExpr_det he₁ he₂; cases hr; subst hσ1; rw [hrd₁] at hrd₂; cases hrd₂
    | .deleteErrE he₂ => obtain ⟨hr, _⟩ := evalExpr_det he₁ he₂; cases hr
  | .deleteDangling he₁ hrd₁ hl₁ =>
    match h₂ with
    | .deleteDangling he₂ _ _ => obtain ⟨_, hσ1⟩ := evalExpr_det he₁ he₂; subst hσ1; exact ⟨rfl, rfl, rfl, rfl⟩
    | .deleteOk he₂ hrd₂ hl₂ .. | .deleteErrDtor he₂ hrd₂ hl₂ .. | .deleteNonVirtual he₂ hrd₂ hl₂ ..
    | .deleteNotLive he₂ hrd₂ hl₂ .. | .deleteNonObj he₂ hrd₂ hl₂ _ =>
      obtain ⟨hr, hσ1⟩ := evalExpr_det he₁ he₂; cases hr; subst hσ1
      rw [hrd₁] at hrd₂; cases hrd₂; rw [hl₁] at hl₂; cases hl₂
    | .deleteNull he₂ hrd₂ | .deleteErrRd he₂ hrd₂ =>
      obtain ⟨hr, hσ1⟩ := evalExpr_det he₁ he₂; cases hr; subst hσ1; rw [hrd₁] at hrd₂; cases hrd₂
    | .deleteErrE he₂ => obtain ⟨hr, _⟩ := evalExpr_det he₁ he₂; cases hr
  | .deleteErrE he₁ =>
    match h₂ with
    | .deleteErrE he₂ =>
      obtain ⟨hr, hσ1⟩ := evalExpr_det he₁ he₂; cases hr; subst hσ1; exact ⟨rfl, rfl, rfl, rfl⟩
    | .deleteNull he₂ .. | .deleteOk he₂ .. | .deleteErrDtor he₂ .. | .deleteNonVirtual he₂ ..
    | .deleteNotLive he₂ .. | .deleteNonObj he₂ .. | .deleteDangling he₂ .. | .deleteErrRd he₂ .. =>
      obtain ⟨hr, _⟩ := evalExpr_det he₁ he₂; cases hr
  | .deleteErrRd he₁ hrd₁ =>
    match h₂ with
    | .deleteErrRd he₂ hrd₂ =>
      obtain ⟨hr, hσ1⟩ := evalExpr_det he₁ he₂; cases hr; subst hσ1; rw [hrd₁] at hrd₂; cases hrd₂
      exact ⟨rfl, rfl, rfl, rfl⟩
    | .deleteErrE he₂ => obtain ⟨hr, _⟩ := evalExpr_det he₁ he₂; cases hr
    | .deleteNull he₂ hrd₂ .. | .deleteOk he₂ hrd₂ .. | .deleteErrDtor he₂ hrd₂ ..
    | .deleteNonVirtual he₂ hrd₂ .. | .deleteNotLive he₂ hrd₂ .. | .deleteNonObj he₂ hrd₂ ..
    | .deleteDangling he₂ hrd₂ .. =>
      obtain ⟨hr, hσ1⟩ := evalExpr_det he₁ he₂; cases hr; subst hσ1; rw [hrd₁] at hrd₂; cases hrd₂
  | .deleteArrNull he₁ hrd₁ =>
    match h₂ with
    | .deleteArrNull he₂ _ => obtain ⟨_, hσ1⟩ := evalExpr_det he₁ he₂; subst hσ1; exact ⟨rfl, rfl, rfl, rfl⟩
    | .deleteArrErrE he₂ => obtain ⟨hr, _⟩ := evalExpr_det he₁ he₂; cases hr
    | .deleteArrOk he₂ hrd₂ .. | .deleteArrNonArr he₂ hrd₂ .. | .deleteArrDangling he₂ hrd₂ ..
    | .deleteArrErrRd he₂ hrd₂ =>
      obtain ⟨hr, hσ1⟩ := evalExpr_det he₁ he₂; cases hr; subst hσ1; rw [hrd₁] at hrd₂; cases hrd₂
  | .deleteArrOk he₁ hrd₁ harr₁ =>
    match h₂ with
    | .deleteArrOk he₂ hrd₂ harr₂ =>
      obtain ⟨hr, hσ1⟩ := evalExpr_det he₁ he₂; cases hr; subst hσ1
      rw [hrd₁] at hrd₂; cases hrd₂; rw [harr₁] at harr₂; cases harr₂; exact ⟨rfl, rfl, rfl, rfl⟩
    | .deleteArrNonArr he₂ hrd₂ hl₂ hna =>
      obtain ⟨hr, hσ1⟩ := evalExpr_det he₁ he₂; cases hr; subst hσ1
      rw [hrd₁] at hrd₂; cases hrd₂; rw [harr₁] at hl₂; cases hl₂; simp [StoredVal.isArr] at hna
    | .deleteArrDangling he₂ hrd₂ hl₂ =>
      obtain ⟨hr, hσ1⟩ := evalExpr_det he₁ he₂; cases hr; subst hσ1
      rw [hrd₁] at hrd₂; cases hrd₂; rw [harr₁] at hl₂; cases hl₂
    | .deleteArrNull he₂ hrd₂ | .deleteArrErrRd he₂ hrd₂ =>
      obtain ⟨hr, hσ1⟩ := evalExpr_det he₁ he₂; cases hr; subst hσ1; rw [hrd₁] at hrd₂; cases hrd₂
    | .deleteArrErrE he₂ => obtain ⟨hr, _⟩ := evalExpr_det he₁ he₂; cases hr
  | .deleteArrNonArr he₁ hrd₁ hl₁ hna₁ =>
    match h₂ with
    | .deleteArrNonArr he₂ _ _ _ => obtain ⟨_, hσ1⟩ := evalExpr_det he₁ he₂; subst hσ1; exact ⟨rfl, rfl, rfl, rfl⟩
    | .deleteArrOk he₂ hrd₂ harr₂ =>
      obtain ⟨hr, hσ1⟩ := evalExpr_det he₁ he₂; cases hr; subst hσ1
      rw [hrd₁] at hrd₂; cases hrd₂; rw [hl₁] at harr₂; cases harr₂; simp [StoredVal.isArr] at hna₁
    | .deleteArrDangling he₂ hrd₂ hl₂ =>
      obtain ⟨hr, hσ1⟩ := evalExpr_det he₁ he₂; cases hr; subst hσ1
      rw [hrd₁] at hrd₂; cases hrd₂; rw [hl₁] at hl₂; cases hl₂
    | .deleteArrNull he₂ hrd₂ | .deleteArrErrRd he₂ hrd₂ =>
      obtain ⟨hr, hσ1⟩ := evalExpr_det he₁ he₂; cases hr; subst hσ1; rw [hrd₁] at hrd₂; cases hrd₂
    | .deleteArrErrE he₂ => obtain ⟨hr, _⟩ := evalExpr_det he₁ he₂; cases hr
  | .deleteArrDangling he₁ hrd₁ hl₁ =>
    match h₂ with
    | .deleteArrDangling he₂ _ _ => obtain ⟨_, hσ1⟩ := evalExpr_det he₁ he₂; subst hσ1; exact ⟨rfl, rfl, rfl, rfl⟩
    | .deleteArrOk he₂ hrd₂ hl₂ | .deleteArrNonArr he₂ hrd₂ hl₂ _ =>
      obtain ⟨hr, hσ1⟩ := evalExpr_det he₁ he₂; cases hr; subst hσ1
      rw [hrd₁] at hrd₂; cases hrd₂; rw [hl₁] at hl₂; cases hl₂
    | .deleteArrNull he₂ hrd₂ | .deleteArrErrRd he₂ hrd₂ =>
      obtain ⟨hr, hσ1⟩ := evalExpr_det he₁ he₂; cases hr; subst hσ1; rw [hrd₁] at hrd₂; cases hrd₂
    | .deleteArrErrE he₂ => obtain ⟨hr, _⟩ := evalExpr_det he₁ he₂; cases hr
  | .deleteArrErrE he₁ =>
    match h₂ with
    | .deleteArrErrE he₂ =>
      obtain ⟨hr, hσ1⟩ := evalExpr_det he₁ he₂; cases hr; subst hσ1; exact ⟨rfl, rfl, rfl, rfl⟩
    | .deleteArrNull he₂ .. | .deleteArrOk he₂ .. | .deleteArrNonArr he₂ ..
    | .deleteArrDangling he₂ .. | .deleteArrErrRd he₂ .. => obtain ⟨hr, _⟩ := evalExpr_det he₁ he₂; cases hr
  | .deleteArrErrRd he₁ hrd₁ =>
    match h₂ with
    | .deleteArrErrRd he₂ hrd₂ =>
      obtain ⟨hr, hσ1⟩ := evalExpr_det he₁ he₂; cases hr; subst hσ1; rw [hrd₁] at hrd₂; cases hrd₂
      exact ⟨rfl, rfl, rfl, rfl⟩
    | .deleteArrErrE he₂ => obtain ⟨hr, _⟩ := evalExpr_det he₁ he₂; cases hr
    | .deleteArrNull he₂ hrd₂ .. | .deleteArrOk he₂ hrd₂ .. | .deleteArrNonArr he₂ hrd₂ ..
    | .deleteArrDangling he₂ hrd₂ .. =>
      obtain ⟨hr, hσ1⟩ := evalExpr_det he₁ he₂; cases hr; subst hσ1; rw [hrd₁] at hrd₂; cases hrd₂
termination_by structural h₁

/-- Determinism of command list evaluation {name}`CoreCpp.Bare.Dynamic.EvalCmds`. -/
theorem evalCmds_det {ct : ClassTable} {φ : FunTable} {Δ : Delta}
    {entry : FunEntry} {ρ : Env} {σ : Store} {cs : List Cmd}
    {ctrl₁ ctrl₂ : Ctrl} {ρ₁ ρ₂ : Env} {σ₁ σ₂ : Store} {L₁ L₂ : List Loc}
    (h₁ : EvalCmds ct φ Δ entry ρ σ cs ctrl₁ ρ₁ σ₁ L₁)
    (h₂ : EvalCmds ct φ Δ entry ρ σ cs ctrl₂ ρ₂ σ₂ L₂) :
    ctrl₁ = ctrl₂ ∧ ρ₁ = ρ₂ ∧ σ₁ = σ₂ ∧ L₁ = L₂ := by
  match h₁ with
  | .nil => match h₂ with | .nil => exact ⟨rfl, rfl, rfl, rfl⟩
  | .consNormal hc₁ hcs₁ =>
    match h₂ with
    | .consNormal hc₂ hcs₂ =>
      obtain ⟨_, hρ1, hσ1, hL1⟩ := evalCmd_det hc₁ hc₂; subst hρ1; subst hσ1; subst hL1
      obtain ⟨hctrl, hρ2, hσ2, hL2⟩ := evalCmds_det hcs₁ hcs₂
      subst hctrl; subst hρ2; subst hσ2; subst hL2; exact ⟨rfl, rfl, rfl, rfl⟩
    | .consRet hc₂ | .consErr hc₂ => obtain ⟨hctrl, _, _, _⟩ := evalCmd_det hc₁ hc₂; cases hctrl
  | .consRet hc₁ =>
    match h₂ with
    | .consRet hc₂ => exact evalCmd_det hc₁ hc₂
    | .consNormal hc₂ _ | .consErr hc₂ => obtain ⟨hctrl, _, _, _⟩ := evalCmd_det hc₁ hc₂; cases hctrl
  | .consErr hc₁ =>
    match h₂ with
    | .consErr hc₂ => exact evalCmd_det hc₁ hc₂
    | .consNormal hc₂ _ | .consRet hc₂ => obtain ⟨hctrl, _, _, _⟩ := evalCmd_det hc₁ hc₂; cases hctrl
termination_by structural h₁

/-- Determinism of invocation {name}`CoreCpp.Bare.Dynamic.Invoke`. -/
theorem invoke_det {ct : ClassTable} {φ : FunTable} {Δ : Delta}
    {sig : Sig} {recv? : Option Loc} {args : List Result} {σ : Store}
    {o₁ o₂ : Outcome} {σ₁ σ₂ : Store}
    (h₁ : Invoke ct φ Δ sig recv? args σ o₁ σ₁)
    (h₂ : Invoke ct φ Δ sig recv? args σ o₂ σ₂) :
    o₁ = o₂ ∧ σ₁ = σ₂ := by
  match h₁ with
  | .invokeRet hφ₁ hlive₁ hb₁ hcs₁ =>
    match h₂ with
    | .invokeRet hφ₂ _ hb₂ hcs₂ =>
      rw [hφ₁] at hφ₂; cases hφ₂; rw [hb₁] at hb₂; cases hb₂
      obtain ⟨hc, _, hσ, hL⟩ := evalCmds_det hcs₁ hcs₂; cases hc; subst hσ; subst hL; exact ⟨rfl, rfl⟩
    | .invokeEnd hφ₂ _ hb₂ hcs₂ | .invokeErr hφ₂ _ hb₂ hcs₂ =>
      rw [hφ₁] at hφ₂; cases hφ₂; rw [hb₁] at hb₂; cases hb₂
      obtain ⟨hc, _, _, _⟩ := evalCmds_det hcs₁ hcs₂; cases hc
    | .invokeNotObj _ hnot => exact absurd hlive₁ hnot
  | .invokeEnd hφ₁ hlive₁ hb₁ hcs₁ =>
    match h₂ with
    | .invokeEnd hφ₂ _ hb₂ hcs₂ =>
      rw [hφ₁] at hφ₂; cases hφ₂; rw [hb₁] at hb₂; cases hb₂
      obtain ⟨_, _, hσ, hL⟩ := evalCmds_det hcs₁ hcs₂; subst hσ; subst hL; exact ⟨rfl, rfl⟩
    | .invokeRet hφ₂ _ hb₂ hcs₂ | .invokeErr hφ₂ _ hb₂ hcs₂ =>
      rw [hφ₁] at hφ₂; cases hφ₂; rw [hb₁] at hb₂; cases hb₂
      obtain ⟨hc, _, _, _⟩ := evalCmds_det hcs₁ hcs₂; cases hc
    | .invokeNotObj _ hnot => exact absurd hlive₁ hnot
  | .invokeErr hφ₁ hlive₁ hb₁ hcs₁ =>
    match h₂ with
    | .invokeErr hφ₂ _ hb₂ hcs₂ =>
      rw [hφ₁] at hφ₂; cases hφ₂; rw [hb₁] at hb₂; cases hb₂
      obtain ⟨hc, _, hσ, _⟩ := evalCmds_det hcs₁ hcs₂; cases hc; subst hσ; exact ⟨rfl, rfl⟩
    | .invokeRet hφ₂ _ hb₂ hcs₂ | .invokeEnd hφ₂ _ hb₂ hcs₂ =>
      rw [hφ₁] at hφ₂; cases hφ₂; rw [hb₁] at hb₂; cases hb₂
      obtain ⟨hc, _, _, _⟩ := evalCmds_det hcs₁ hcs₂; cases hc
    | .invokeNotObj _ hnot => exact absurd hlive₁ hnot
  | .invokeNotObj _ hnot₁ =>
    match h₂ with
    | .invokeNotObj .. => exact ⟨rfl, rfl⟩
    | .invokeRet _ hlive₂ .. | .invokeEnd _ hlive₂ .. | .invokeErr _ hlive₂ .. =>
      exact absurd hlive₂ hnot₁
termination_by structural h₁

/-- Determinism of constructor chain execution {name}`CoreCpp.Bare.Dynamic.RunCtors`. -/
theorem runCtors_det {ct : ClassTable} {φ : FunTable} {Δ : Delta}
    {cs : List ClassKey} {dCtorPs : List ParamTy} {ℓ : Loc} {args : List Result} {σ : Store}
    {o₁ o₂ : Outcome} {σ₁ σ₂ : Store}
    (h₁ : RunCtors ct φ Δ cs dCtorPs ℓ args σ o₁ σ₁)
    (h₂ : RunCtors ct φ Δ cs dCtorPs ℓ args σ o₂ σ₂) :
    o₁ = o₂ ∧ σ₁ = σ₂ := by
  match h₁ with
  | .single hobj₁ hinv₁ =>
    match h₂ with
    | .single hobj₂ hinv₂ => rw [hobj₁] at hobj₂; cases hobj₂; exact invoke_det hinv₁ hinv₂
  | .consOk hobj₁ hinv₁ hrc₁ =>
    match h₂ with
    | .consOk hobj₂ hinv₂ hrc₂ =>
      rw [hobj₁] at hobj₂; cases hobj₂
      obtain ⟨_, hσ2⟩ := invoke_det hinv₁ hinv₂; subst hσ2; exact runCtors_det hrc₁ hrc₂
    | .consErr hobj₂ hinv₂ =>
      rw [hobj₁] at hobj₂; cases hobj₂; obtain ⟨ho, _⟩ := invoke_det hinv₁ hinv₂; cases ho
  | .consErr hobj₁ hinv₁ =>
    match h₂ with
    | .consErr hobj₂ hinv₂ => rw [hobj₁] at hobj₂; cases hobj₂; exact invoke_det hinv₁ hinv₂
    | .consOk hobj₂ hinv₂ _ =>
      rw [hobj₁] at hobj₂; cases hobj₂; obtain ⟨ho, _⟩ := invoke_det hinv₁ hinv₂; cases ho
termination_by structural h₁

/-- Determinism of destructor chain execution {name}`CoreCpp.Bare.Dynamic.RunDtors`. -/
theorem runDtors_det {ct : ClassTable} {φ : FunTable} {Δ : Delta}
    {cs : List ClassKey} {ℓ : Loc} {σ : Store}
    {o₁ o₂ : Outcome} {σ₁ σ₂ : Store}
    (h₁ : RunDtors ct φ Δ cs ℓ σ o₁ σ₁)
    (h₂ : RunDtors ct φ Δ cs ℓ σ o₂ σ₂) :
    o₁ = o₂ ∧ σ₁ = σ₂ := by
  match h₁ with
  | .nil => match h₂ with | .nil => exact ⟨rfl, rfl⟩
  | .consOk hobj₁ hinv₁ hrd₁ =>
    match h₂ with
    | .consOk hobj₂ hinv₂ hrd₂ =>
      rw [hobj₁] at hobj₂; cases hobj₂
      obtain ⟨_, hσ2⟩ := invoke_det hinv₁ hinv₂; subst hσ2; exact runDtors_det hrd₁ hrd₂
    | .consErr hobj₂ hinv₂ =>
      rw [hobj₁] at hobj₂; cases hobj₂; obtain ⟨ho, _⟩ := invoke_det hinv₁ hinv₂; cases ho
  | .consErr hobj₁ hinv₁ =>
    match h₂ with
    | .consErr hobj₂ hinv₂ => rw [hobj₁] at hobj₂; cases hobj₂; exact invoke_det hinv₁ hinv₂
    | .consOk hobj₂ hinv₂ _ =>
      rw [hobj₁] at hobj₂; cases hobj₂; obtain ⟨ho, _⟩ := invoke_det hinv₁ hinv₂; cases ho
termination_by structural h₁

end

/-! ## Whole-program determinism -/

/--
Determinism of Bare Core C++ program evaluation.

$$`\dfrac{\vdash_B P \Downarrow o_1 \qquad \vdash_B P \Downarrow o_2}{o_1 = o_2}\;\textsf{(Bare-Dyn-Det)}`

Proof. Invert both derivations of {lit}`Run`. By
{name}`CoreCpp.Bare.StaticDeterminism.progCheck_det`, the two static resolution
maps $`\Delta_1` and $`\Delta_2` agree pointwise, and {name}`computeInst` is a
function so both derivations share $`\mathrm{Inst}(P)`, $`\mathcal{C}(P)` and
$`\Phi(P)`. Transport the second {name}`CoreCpp.Bare.Dynamic.Invoke` derivation
via {name}`invoke_delta_ext` and apply {name}`invoke_det`.
-/
theorem progEval_det {p : Program} {o₁ o₂ : Outcome}
    (h₁ : ProgEval p o₁) (h₂ : ProgEval p o₂) : o₁ = o₂ := by
  match h₁, h₂ with
  | .run hchk₁ hinst₁ hinv₁, .run hchk₂ hinst₂ hinv₂ =>
    rw [hinst₁] at hinst₂
    cases hinst₂
    have hΔ := StaticDeterminism.progCheck_det hchk₁ hchk₂
    have hinv₂' := invoke_delta_ext (fun k => (hΔ k).symm) hinv₂
    exact (invoke_det hinv₁ hinv₂').1

end CoreCpp.Bare.DynamicDeterminism
