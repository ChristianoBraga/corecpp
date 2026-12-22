import CoreCpp.Bare.Eval
import CoreCpp.Bare.DynamicDeterminism
import CoreCpp.Bare.CheckSound

set_option doc.verso true

/-!
# Soundness of the executable Bare Core C++ evaluator

Proves that whenever the fuel-indexed executable evaluator
({name}`CoreCpp.Bare.Eval.evalProgram`) terminates with {lit}`.ok o`, there is a
relational derivation $`\vdash_B P \Downarrow o`
({name}`CoreCpp.Bare.Dynamic.ProgEval`).

## Induction on the triple of fuels {lit}`(fuel, tag, sub)`

The proof proceeds by mutual well-founded induction on the exact same
lexicographic 3-tuple {lit}`(fuel, tag, sub)` used to prove termination of
{lit}`CoreCpp.Bare.Eval`:

1. **{lit}`fuel`** decreases when {name}`CoreCpp.Bare.Eval.invoke` enters a
   function body and when {name}`CoreCpp.Bare.Eval.evalWhile` iterates to the
   next pass.
2. **{lit}`tag`** drops from {lit}`1` (AST evaluators) to {lit}`0`
   ({lit}`runCtors`, {lit}`runDtors`, {lit}`invoke`) at AST-to-lifecycle
   handoffs without spending {lit}`fuel`.
3. **{lit}`sub`** decreases structurally on sub-expressions, sub-commands and
   constructor/destructor chains.

Because every {lit}`.done` branch of {lit}`CoreCpp.Bare.Eval` mirrors a single
constructor of {lit}`CoreCpp.Bare.Dynamic`, each inductive case constructs the
matching relational rule directly.
-/

namespace CoreCpp.Bare.EvalSound

open CoreCpp.Bare
open CoreCpp.Bare.Dynamic
open CoreCpp.Bare.Eval

private theorem decodeMethodRes_false {res : Res} {sig : Sig} {S : ClassKey}
    {mn : MethodName} {ps : List ParamTy}
    (h : decodeMethodRes res = some (sig, S, mn, ps, false)) :
    res = .methodStatic (.method S mn ps) ∧ sig = .method S mn ps := by
  cases res with
  | methodStatic s =>
    cases s with
    | method S' mn' ps' =>
      simp only [decodeMethodRes, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl, rfl, _⟩
      exact ⟨rfl, rfl⟩
    | _ => simp [decodeMethodRes] at h
  | methodVirtual s =>
    cases s <;> simp [decodeMethodRes] at h
  | _ => simp [decodeMethodRes] at h

private theorem decodeMethodRes_true {res : Res} {sig : Sig} {S : ClassKey}
    {mn : MethodName} {ps : List ParamTy}
    (h : decodeMethodRes res = some (sig, S, mn, ps, true)) :
    res = .methodVirtual (.method S mn ps) ∧ sig = .method S mn ps := by
  cases res with
  | methodVirtual s =>
    cases s with
    | method S' mn' ps' =>
      simp only [decodeMethodRes, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl, rfl, _⟩
      exact ⟨rfl, rfl⟩
    | _ => simp [decodeMethodRes] at h
  | methodStatic s =>
    cases s <;> simp [decodeMethodRes] at h
  | _ => simp [decodeMethodRes] at h

private theorem not_hasObj_of_lookup_none {σ : Store} {ℓ : Loc}
    (h : Store.lookup σ ℓ = none) : ¬ hasObj σ ℓ := by
  rintro ⟨_, _, _, _, hobj⟩; rw [h] at hobj; cases hobj

private theorem not_hasObj_of_lookup_nonObj {σ : Store} {ℓ : Loc} {sv : StoredVal}
    (h : Store.lookup σ ℓ = some sv) (hno : sv.isObj = false) : ¬ hasObj σ ℓ := by
  rintro ⟨_, _, _, _, hobj⟩; rw [h] at hobj; cases hobj; simp [StoredVal.isObj] at hno

set_option maxHeartbeats 2000000 in
mutual

/-- Soundness of {name}`CoreCpp.Bare.Eval.evalExpr` by well-founded induction
on {lit}`(fuel, 1, sizeOf e)`. -/
theorem evalExpr_sound (fuel : Nat) (ct : ClassTable) (φ : FunTable) (Δ : Delta)
    (entry : FunEntry) (ρ : Env) (σ : Store) (e : Expr)
    {o : Outcome} {σ' : Store}
    (h : evalExpr fuel ct φ Δ entry ρ σ e = .done (o, σ')) :
    EvalExpr ct φ Δ entry ρ σ e o σ' := by
  cases e with
  | intLit z =>
    simp only [evalExpr, EvalRes.done.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; exact .intLit
  | boolLit b =>
    simp only [evalExpr, EvalRes.done.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; exact .boolLit
  | nullptr =>
    simp only [evalExpr, EvalRes.done.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; exact .nullptr
  | var x =>
    unfold evalExpr at h
    split at h
    · rename_i ℓ hl; cases h; exact .var hl
    · cases h
  | this =>
    unfold evalExpr at h
    split at h
    · cases h
    · rename_i ℓ hth
      split at h
      · rename_i v hrd; cases h; exact .thisVal hth hrd
      · rename_i ε hrd; cases h; exact .thisErr hth hrd
      · cases h
  | unop op e₁ =>
    unfold evalExpr at h
    cases he₁ : evalExpr fuel ct φ Δ entry ρ σ e₁ with
    | outOfFuel | stuck _ => simp [he₁] at h
    | done p =>
      rcases p with ⟨o₁, σ₁⟩
      simp only [he₁] at h
      have ih₁ := evalExpr_sound fuel ct φ Δ entry ρ σ e₁ he₁
      cases o₁ with
      | err ε => cases h; exact .unopErrE ih₁
      | res r =>
        cases hrd : rd σ₁ r with
        | err ε => simp [hrd] at h; rcases h with ⟨rfl, rfl⟩; exact .unopErrRd ih₁ hrd
        | stuck => simp [hrd] at h
        | ok v =>
          simp only [hrd] at h
          cases hop : evalUnOp op v with
          | ok v' => simp [hop] at h; rcases h with ⟨rfl, rfl⟩; exact .unopVal ih₁ hrd hop
          | err ε => simp [hop] at h; rcases h with ⟨rfl, rfl⟩; exact .unopErrOp ih₁ hrd hop
          | stuck => simp [hop] at h
  | binop op e₁ e₂ ι =>
    unfold evalExpr at h
    cases hΔ : Δ (entry.sig, ι) with
    | none => simp [hΔ] at h
    | some res =>
      simp only [hΔ] at h
      cases res with
      | builtinOp op' =>
        cases he₁ : evalExpr fuel ct φ Δ entry ρ σ e₁ with
        | outOfFuel | stuck _ => simp [he₁] at h
        | done p₁ =>
          rcases p₁ with ⟨o₁, σ₁⟩
          simp only [he₁] at h
          have ih₁ := evalExpr_sound fuel ct φ Δ entry ρ σ e₁ he₁
          cases o₁ with
          | err ε => cases h; exact .binopBuiltinErr1 hΔ ih₁
          | res r₁ =>
            cases hrd₁ : rd σ₁ r₁ with
            | err ε => simp [hrd₁] at h; rcases h with ⟨rfl, rfl⟩; exact .binopBuiltinErrRd1 hΔ ih₁ hrd₁
            | stuck => simp [hrd₁] at h
            | ok v₁ =>
              simp only [hrd₁] at h
              cases he₂ : evalExpr fuel ct φ Δ entry ρ σ₁ e₂ with
              | outOfFuel | stuck _ => simp [he₂] at h
              | done p₂ =>
                rcases p₂ with ⟨o₂, σ₂⟩
                simp only [he₂] at h
                have ih₂ := evalExpr_sound fuel ct φ Δ entry ρ σ₁ e₂ he₂
                cases o₂ with
                | err ε => cases h; exact .binopBuiltinErr2 hΔ ih₁ hrd₁ ih₂
                | res r₂ =>
                  cases hrd₂ : rd σ₂ r₂ with
                  | err ε => simp [hrd₂] at h; rcases h with ⟨rfl, rfl⟩; exact .binopBuiltinErrRd2 hΔ ih₁ hrd₁ ih₂ hrd₂
                  | stuck => simp [hrd₂] at h
                  | ok v₂ =>
                    simp only [hrd₂] at h
                    cases hop : evalBinOp op' v₁ v₂ with
                    | ok v => simp [hop] at h; rcases h with ⟨rfl, rfl⟩; exact .binopBuiltinVal hΔ ih₁ hrd₁ ih₂ hrd₂ hop
                    | err ε => simp [hop] at h; rcases h with ⟨rfl, rfl⟩; exact .binopBuiltinErrOp hΔ ih₁ hrd₁ ih₂ hrd₂ hop
                    | stuck => simp [hop] at h
      | opMember sig =>
        cases sig with
        | method S mn ps =>
          cases mn with
          | op op' =>
            cases hφ : φ.lookup (.method S (.op op') ps) with
            | none => simp [hφ] at h
            | some fe =>
              simp only [hφ] at h
              cases hp : fe.params with
              | nil => simp [hp] at h
              | cons p rest =>
                cases rest with
                | cons _ _ => simp [hp] at h
                | nil =>
                  simp only [hp] at h
                  cases he₁ : evalExpr fuel ct φ Δ entry ρ σ e₁ with
                  | outOfFuel | stuck _ => simp [he₁] at h
                  | done p₁ =>
                    rcases p₁ with ⟨o₁, σ₀⟩
                    simp only [he₁] at h
                    have ih₁ := evalExpr_sound fuel ct φ Δ entry ρ σ e₁ he₁
                    cases o₁ with
                    | err ε => cases h; exact .binopMemberErr1 hΔ hφ hp ih₁
                    | res r₁ =>
                      cases r₁ with
                      | val _ => simp at h
                      | lval ℓ =>
                        cases he₂ : evalExpr fuel ct φ Δ entry ρ σ₀ e₂ with
                        | outOfFuel | stuck _ => simp [he₂] at h
                        | done p₂ =>
                          rcases p₂ with ⟨o₂, σ₁⟩
                          simp only [he₂] at h
                          have ih₂ := evalExpr_sound fuel ct φ Δ entry ρ σ₀ e₂ he₂
                          cases o₂ with
                          | err ε => cases h; exact .binopMemberErr2 hΔ hφ hp ih₁ ih₂
                          | res r₂ =>
                            cases had : adaptArg σ₁ p.pty.byRef r₂ with
                            | err ε => simp [had] at h; rcases h with ⟨rfl, rfl⟩; exact .binopMemberErrArg hΔ hφ hp ih₁ ih₂ had
                            | stuck => simp [had] at h
                            | ok a =>
                              simp only [had] at h
                              cases hlk : Store.lookup σ₁ ℓ with
                              | none =>
                                simp [hlk] at h; rcases h with ⟨rfl, rfl⟩
                                exact .binopMemberNotObj hΔ hφ hp ih₁ ih₂ had (not_hasObj_of_lookup_none hlk)
                              | some sv =>
                                simp only [hlk] at h
                                cases sv with
                                | obj D₀ D ph fs =>
                                  by_cases hch : S ∈ ct.chain D
                                  · simp only [hch, ↓reduceIte] at h
                                    exact .binopMemberOk hΔ hφ hp ih₁ ih₂ had hlk hch
                                      (invoke_sound fuel ct φ Δ (.method S (.op op') ps) (some ℓ) [a] σ₁ h)
                                  · simp only [hch, ↓reduceIte, EvalRes.done.injEq, Prod.mk.injEq] at h
                                    rcases h with ⟨rfl, rfl⟩
                                    exact .binopMemberCdtor hΔ hφ hp ih₁ ih₂ had hlk hch
                                | val _ | uninit | arr _ =>
                                  cases h
                                  exact .binopMemberNotObj hΔ hφ hp ih₁ ih₂ had
                                    (not_hasObj_of_lookup_nonObj hlk rfl)
          | _ => simp at h
        | _ => simp at h
      | _ => simp at h
  | and e₁ e₂ =>
    unfold evalExpr at h
    cases he₁ : evalExpr fuel ct φ Δ entry ρ σ e₁ with
    | outOfFuel | stuck _ => simp [he₁] at h
    | done p₁ =>
      rcases p₁ with ⟨o₁, σ₁⟩
      simp only [he₁] at h
      have ih₁ := evalExpr_sound fuel ct φ Δ entry ρ σ e₁ he₁
      cases o₁ with
      | err ε => cases h; exact .andErr1 ih₁
      | res r₁ =>
        cases hrd₁ : rd σ₁ r₁ with
        | err ε => simp [hrd₁] at h; rcases h with ⟨rfl, rfl⟩; exact .andErrRd1 ih₁ hrd₁
        | stuck => simp [hrd₁] at h
        | ok v₁ =>
          simp only [hrd₁] at h
          cases v₁ with
          | bool b₁ =>
            cases b₁ with
            | false => cases h; exact .andFalse ih₁ hrd₁
            | true =>
              cases he₂ : evalExpr fuel ct φ Δ entry ρ σ₁ e₂ with
              | outOfFuel | stuck _ => simp [he₂] at h
              | done p₂ =>
                rcases p₂ with ⟨o₂, σ₂⟩
                simp only [he₂] at h
                have ih₂ := evalExpr_sound fuel ct φ Δ entry ρ σ₁ e₂ he₂
                cases o₂ with
                | err ε => cases h; exact .andErr2 ih₁ hrd₁ ih₂
                | res r₂ =>
                  cases hrd₂ : rd σ₂ r₂ with
                  | err ε => simp [hrd₂] at h; rcases h with ⟨rfl, rfl⟩; exact .andErrRd2 ih₁ hrd₁ ih₂ hrd₂
                  | stuck => simp [hrd₂] at h
                  | ok v₂ =>
                    simp only [hrd₂] at h
                    cases v₂ with
                    | bool b₂ => cases h; exact .andTrue ih₁ hrd₁ ih₂ hrd₂
                    | _ => simp at h
          | _ => simp at h
  | or e₁ e₂ =>
    unfold evalExpr at h
    cases he₁ : evalExpr fuel ct φ Δ entry ρ σ e₁ with
    | outOfFuel | stuck _ => simp [he₁] at h
    | done p₁ =>
      rcases p₁ with ⟨o₁, σ₁⟩
      simp only [he₁] at h
      have ih₁ := evalExpr_sound fuel ct φ Δ entry ρ σ e₁ he₁
      cases o₁ with
      | err ε => cases h; exact .orErr1 ih₁
      | res r₁ =>
        cases hrd₁ : rd σ₁ r₁ with
        | err ε => simp [hrd₁] at h; rcases h with ⟨rfl, rfl⟩; exact .orErrRd1 ih₁ hrd₁
        | stuck => simp [hrd₁] at h
        | ok v₁ =>
          simp only [hrd₁] at h
          cases v₁ with
          | bool b₁ =>
            cases b₁ with
            | true => cases h; exact .orTrue ih₁ hrd₁
            | false =>
              cases he₂ : evalExpr fuel ct φ Δ entry ρ σ₁ e₂ with
              | outOfFuel | stuck _ => simp [he₂] at h
              | done p₂ =>
                rcases p₂ with ⟨o₂, σ₂⟩
                simp only [he₂] at h
                have ih₂ := evalExpr_sound fuel ct φ Δ entry ρ σ₁ e₂ he₂
                cases o₂ with
                | err ε => cases h; exact .orErr2 ih₁ hrd₁ ih₂
                | res r₂ =>
                  cases hrd₂ : rd σ₂ r₂ with
                  | err ε => simp [hrd₂] at h; rcases h with ⟨rfl, rfl⟩; exact .orErrRd2 ih₁ hrd₁ ih₂ hrd₂
                  | stuck => simp [hrd₂] at h
                  | ok v₂ =>
                    simp only [hrd₂] at h
                    cases v₂ with
                    | bool b₂ => cases h; exact .orFalse ih₁ hrd₁ ih₂ hrd₂
                    | _ => simp at h
          | _ => simp at h
  | cond c t eBranch ι =>
    unfold evalExpr at h
    cases hc : evalExpr fuel ct φ Δ entry ρ σ c with
    | outOfFuel | stuck _ => simp [hc] at h
    | done pc =>
      rcases pc with ⟨oc, σ₁⟩
      simp only [hc] at h
      have ihc := evalExpr_sound fuel ct φ Δ entry ρ σ c hc
      cases oc with
      | err ε => cases h; exact .condErrC ihc
      | res rc =>
        cases hrdc : rd σ₁ rc with
        | err ε => simp [hrdc] at h; rcases h with ⟨rfl, rfl⟩; exact .condErrRdC ihc hrdc
        | stuck => simp [hrdc] at h
        | ok vc =>
          simp only [hrdc] at h
          cases vc with
          | bool b =>
            cases b with
            | true =>
              simp only [↓reduceIte] at h
              cases ht : evalExpr fuel ct φ Δ entry ρ σ₁ t with
              | outOfFuel | stuck _ => simp [ht] at h
              | done pt =>
                rcases pt with ⟨ot, σ₂⟩
                simp only [ht] at h
                have iht := evalExpr_sound fuel ct φ Δ entry ρ σ₁ t ht
                cases ot with
                | err ε => cases h; exact .condErrBranch ihc hrdc iht
                | res r =>
                  cases hΔ : Δ (entry.sig, ι) with
                  | none => simp [hΔ] at h
                  | some res =>
                    simp only [hΔ] at h
                    cases res with
                    | condCat k =>
                      cases k with
                      | lv => cases h; exact .condLval ihc hrdc iht hΔ
                      | pr =>
                        cases hrdb : rd σ₂ r with
                        | ok v => simp [hrdb] at h; rcases h with ⟨rfl, rfl⟩; exact .condPrval ihc hrdc iht hΔ hrdb
                        | err ε => simp [hrdb] at h; rcases h with ⟨rfl, rfl⟩; exact .condErrRdBranch ihc hrdc iht hΔ hrdb
                        | stuck => simp [hrdb] at h
                    | _ => simp at h
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at h
              cases he : evalExpr fuel ct φ Δ entry ρ σ₁ eBranch with
              | outOfFuel | stuck _ => simp [he] at h
              | done pe =>
                rcases pe with ⟨oe, σ₂⟩
                simp only [he] at h
                have ihe := evalExpr_sound fuel ct φ Δ entry ρ σ₁ eBranch he
                cases oe with
                | err ε => cases h; exact .condErrBranch ihc hrdc ihe
                | res r =>
                  cases hΔ : Δ (entry.sig, ι) with
                  | none => simp [hΔ] at h
                  | some res =>
                    simp only [hΔ] at h
                    cases res with
                    | condCat k =>
                      cases k with
                      | lv => cases h; exact .condLval ihc hrdc ihe hΔ
                      | pr =>
                        cases hrdb : rd σ₂ r with
                        | ok v => simp [hrdb] at h; rcases h with ⟨rfl, rfl⟩; exact .condPrval ihc hrdc ihe hΔ hrdb
                        | err ε => simp [hrdb] at h; rcases h with ⟨rfl, rfl⟩; exact .condErrRdBranch ihc hrdc ihe hΔ hrdb
                        | stuck => simp [hrdb] at h
                    | _ => simp at h
          | _ => simp at h
  | call f es ι =>
    unfold evalExpr at h
    cases hΔ : Δ (entry.sig, ι) with
    | none => simp [hΔ] at h
    | some res =>
      simp only [hΔ] at h
      cases res with
      | fnCall sig =>
        cases hφ : φ.lookup sig with
        | none => simp [hφ] at h
        | some fe =>
          simp only [hφ] at h
          cases ha : evalArgs fuel ct φ Δ entry ρ σ es fe.params with
          | outOfFuel | stuck _ => simp [ha] at h
          | done pa =>
            rcases pa with ⟨ao, σ₁⟩
            simp only [ha] at h
            have iha := evalArgs_sound fuel ct φ Δ entry ρ σ es fe.params ha
            cases ao with
            | err ε => cases h; exact .callErrArgs hΔ hφ iha
            | ok args =>
              exact .callOk hΔ hφ iha (invoke_sound fuel ct φ Δ sig none args σ₁ h)
      | _ => simp at h
  | methodCall recv m es ι =>
    unfold evalExpr at h
    cases hΔ : Δ (entry.sig, ι) with
    | none => simp [hΔ] at h
    | some res =>
      simp only [hΔ] at h
      cases hdec : decodeMethodRes res with
      | none => simp [hdec] at h
      | some tup =>
        rcases tup with ⟨sig, S, mn, ps, isV⟩
        simp only [hdec] at h
        cases hφ : φ.lookup sig with
        | none => simp [hφ] at h
        | some fe =>
          simp only [hφ] at h
          cases hr : evalExpr fuel ct φ Δ entry ρ σ recv with
          | outOfFuel | stuck _ => simp [hr] at h
          | done pr =>
            rcases pr with ⟨or, σ₀⟩
            simp only [hr] at h
            have ihr := evalExpr_sound fuel ct φ Δ entry ρ σ recv hr
            cases or with
            | err ε => cases h; exact .methodCallErrRecv hΔ hdec hφ ihr
            | res rr =>
              cases rr with
              | val _ => simp at h
              | lval ℓ =>
                cases ha : evalArgs fuel ct φ Δ entry ρ σ₀ es fe.params with
                | outOfFuel | stuck _ => simp [ha] at h
                | done pa =>
                  rcases pa with ⟨ao, σ₁⟩
                  simp only [ha] at h
                  have iha := evalArgs_sound fuel ct φ Δ entry ρ σ₀ es fe.params ha
                  cases ao with
                  | err ε => cases h; exact .methodCallErrArgs hΔ hdec hφ ihr iha
                  | ok args =>
                    cases hlk : Store.lookup σ₁ ℓ with
                    | none =>
                      simp [hlk] at h; rcases h with ⟨rfl, rfl⟩
                      exact .methodCallNotObj hΔ hdec hφ ihr iha (not_hasObj_of_lookup_none hlk)
                    | some sv =>
                      simp only [hlk] at h
                      cases sv with
                      | obj D₀ D ph fs =>
                        by_cases hch : S ∈ ct.chain D
                        · simp only [hch, ↓reduceIte] at h
                          cases isV with
                          | false =>
                            simp only [Bool.false_eq_true, ↓reduceIte] at h
                            obtain ⟨rfl, rfl⟩ := decodeMethodRes_false hdec
                            exact .methodCallStatic hΔ hφ ihr iha hlk hch
                              (invoke_sound fuel ct φ Δ (.method S mn ps) (some ℓ) args σ₁ h)
                          | true =>
                            simp only [↓reduceIte] at h
                            obtain ⟨rfl, rfl⟩ := decodeMethodRes_true hdec
                            cases hfo : ct.finalOverrider D mn ps with
                            | none => simp [hfo] at h
                            | some targetSig =>
                              simp only [hfo] at h
                              exact .methodCallVirtual hΔ hφ ihr iha hlk hch hfo
                                (invoke_sound fuel ct φ Δ targetSig (some ℓ) args σ₁ h)
                        · simp only [hch, ↓reduceIte, EvalRes.done.injEq, Prod.mk.injEq] at h
                          rcases h with ⟨rfl, rfl⟩
                          exact .methodCallCdtor hΔ hdec hφ ihr iha hlk hch
                      | val _ | uninit | arr _ =>
                        cases h
                        exact .methodCallNotObj hΔ hdec hφ ihr iha
                          (not_hasObj_of_lookup_nonObj hlk rfl)
  | field e₁ g =>
    unfold evalExpr at h
    cases he₁ : evalExpr fuel ct φ Δ entry ρ σ e₁ with
    | outOfFuel | stuck _ => simp [he₁] at h
    | done p₁ =>
      rcases p₁ with ⟨o₁, σ₁⟩
      simp only [he₁] at h
      have ih₁ := evalExpr_sound fuel ct φ Δ entry ρ σ e₁ he₁
      cases o₁ with
      | err ε => cases h; exact .fieldErrE ih₁
      | res r₁ =>
        cases r₁ with
        | val _ => simp at h
        | lval ℓ =>
          cases hlk : Store.lookup σ₁ ℓ with
          | none =>
            simp [hlk] at h; rcases h with ⟨rfl, rfl⟩
            exact .fieldNotObj ih₁ (not_hasObj_of_lookup_none hlk)
          | some sv =>
            simp only [hlk] at h
            cases sv with
            | obj D₀ D ph fs =>
              by_cases hmem : g ∈ (ct.fields D).map (·.1.name)
              · simp only [hmem, ↓reduceIte] at h
                cases hfl : fieldLookup fs g with
                | none => simp [hfl] at h
                | some ℓ_g =>
                  simp only [hfl, EvalRes.done.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨rfl, rfl⟩
                  exact .fieldOk ih₁ hlk hmem hfl
              · simp only [hmem, ↓reduceIte, EvalRes.done.injEq, Prod.mk.injEq] at h
                rcases h with ⟨rfl, rfl⟩
                exact .fieldCdtor ih₁ hlk hmem
            | val _ | uninit | arr _ =>
              cases h
              exact .fieldNotObj ih₁ (not_hasObj_of_lookup_nonObj hlk rfl)
  | deref e₁ =>
    unfold evalExpr at h
    cases he₁ : evalExpr fuel ct φ Δ entry ρ σ e₁ with
    | outOfFuel | stuck _ => simp [he₁] at h
    | done p₁ =>
      rcases p₁ with ⟨o₁, σ₁⟩
      simp only [he₁] at h
      have ih₁ := evalExpr_sound fuel ct φ Δ entry ρ σ e₁ he₁
      cases o₁ with
      | err ε => cases h; exact .derefErrE ih₁
      | res r =>
        cases hrd : rd σ₁ r with
        | err ε => simp [hrd] at h; rcases h with ⟨rfl, rfl⟩; exact .derefErrRd ih₁ hrd
        | stuck => simp [hrd] at h
        | ok v =>
          simp only [hrd] at h
          cases v with
          | null => cases h; exact .derefNull ih₁ hrd
          | ptr ℓ =>
            cases hlk : Store.lookup σ₁ ℓ with
            | none => simp [hlk] at h; rcases h with ⟨rfl, rfl⟩; exact .derefDangling ih₁ hrd hlk
            | some sv =>
              simp only [hlk] at h
              cases sv with
              | obj D₀ D ph fs => cases h; exact .derefObj ih₁ hrd hlk
              | arr elems =>
                cases h0 : elems[0]? with
                | none => simp [h0] at h; rcases h with ⟨rfl, rfl⟩; exact .derefEmptyArr ih₁ hrd hlk h0
                | some ℓ₀ => simp [h0] at h; rcases h with ⟨rfl, rfl⟩; exact .derefArr ih₁ hrd hlk h0
              | val _ | uninit => simp at h
          | _ => simp at h
  | index e₁ e₂ ι =>
    unfold evalExpr at h
    cases hΔ : Δ (entry.sig, ι) with
    | none => simp [hΔ] at h
    | some res =>
      simp only [hΔ] at h
      cases res with
      | builtinSub =>
        cases he₁ : evalExpr fuel ct φ Δ entry ρ σ e₁ with
        | outOfFuel | stuck _ => simp [he₁] at h
        | done p₁ =>
          rcases p₁ with ⟨o₁, σ₁⟩
          simp only [he₁] at h
          have ih₁ := evalExpr_sound fuel ct φ Δ entry ρ σ e₁ he₁
          cases o₁ with
          | err ε => cases h; exact .indexBuiltinErr1 hΔ ih₁
          | res r₁ =>
            cases hrd₁ : rd σ₁ r₁ with
            | err ε => simp [hrd₁] at h; rcases h with ⟨rfl, rfl⟩; exact .indexBuiltinErrRd1 hΔ ih₁ hrd₁
            | stuck => simp [hrd₁] at h
            | ok v₁ =>
              simp only [hrd₁] at h
              cases he₂ : evalExpr fuel ct φ Δ entry ρ σ₁ e₂ with
              | outOfFuel | stuck _ => simp [he₂] at h
              | done p₂ =>
                rcases p₂ with ⟨o₂, σ₂⟩
                simp only [he₂] at h
                have ih₂ := evalExpr_sound fuel ct φ Δ entry ρ σ₁ e₂ he₂
                cases o₂ with
                | err ε => cases h; exact .indexBuiltinErr2 hΔ ih₁ hrd₁ ih₂
                | res r₂ =>
                  cases hrd₂ : rd σ₂ r₂ with
                  | err ε => simp [hrd₂] at h; rcases h with ⟨rfl, rfl⟩; exact .indexBuiltinErrRd2 hΔ ih₁ hrd₁ ih₂ hrd₂
                  | stuck => simp [hrd₂] at h
                  | ok v₂ =>
                    simp only [hrd₂] at h
                    cases v₂ with
                    | int i =>
                      cases v₁ with
                      | null => cases h; exact .indexBuiltinNull hΔ ih₁ hrd₁ ih₂ hrd₂
                      | ptr ℓ =>
                        cases hlk : Store.lookup σ₂ ℓ with
                        | none => simp [hlk] at h; rcases h with ⟨rfl, rfl⟩; exact .indexBuiltinDangling hΔ ih₁ hrd₁ ih₂ hrd₂ hlk
                        | some sv =>
                          simp only [hlk] at h
                          cases sv with
                          | arr elems =>
                            by_cases hb : 0 ≤ i ∧ i.toNat < elems.size
                            · simp only [hb] at h
                              cases h
                              exact .indexBuiltinOk hb.1 hb.2 hΔ ih₁ hrd₁ ih₂ hrd₂ hlk
                            · simp only [hb, ↓reduceDIte, EvalRes.done.injEq, Prod.mk.injEq] at h
                              rcases h with ⟨rfl, rfl⟩
                              exact .indexBuiltinOOB hΔ ih₁ hrd₁ ih₂ hrd₂ hlk hb
                          | _ => simp at h
                      | _ => simp at h
                    | _ => simp at h
      | subMember sig =>
        cases sig with
        | method S mn ps =>
          cases mn with
          | index =>
            cases hφ : φ.lookup (.method S .index ps) with
            | none => simp [hφ] at h
            | some fe =>
              simp only [hφ] at h
              cases hp : fe.params with
              | nil => simp [hp] at h
              | cons p rest =>
                cases rest with
                | cons _ _ => simp [hp] at h
                | nil =>
                  simp only [hp] at h
                  cases he₁ : evalExpr fuel ct φ Δ entry ρ σ e₁ with
                  | outOfFuel | stuck _ => simp [he₁] at h
                  | done p₁ =>
                    rcases p₁ with ⟨o₁, σ₀⟩
                    simp only [he₁] at h
                    have ih₁ := evalExpr_sound fuel ct φ Δ entry ρ σ e₁ he₁
                    cases o₁ with
                    | err ε => cases h; exact .indexMemberErr1 hΔ hφ hp ih₁
                    | res r₁ =>
                      cases r₁ with
                      | val _ => simp at h
                      | lval ℓ =>
                        cases he₂ : evalExpr fuel ct φ Δ entry ρ σ₀ e₂ with
                        | outOfFuel | stuck _ => simp [he₂] at h
                        | done p₂ =>
                          rcases p₂ with ⟨o₂, σ₁⟩
                          simp only [he₂] at h
                          have ih₂ := evalExpr_sound fuel ct φ Δ entry ρ σ₀ e₂ he₂
                          cases o₂ with
                          | err ε => cases h; exact .indexMemberErr2 hΔ hφ hp ih₁ ih₂
                          | res r₂ =>
                            cases had : adaptArg σ₁ p.pty.byRef r₂ with
                            | err ε => simp [had] at h; rcases h with ⟨rfl, rfl⟩; exact .indexMemberErrArg hΔ hφ hp ih₁ ih₂ had
                            | stuck => simp [had] at h
                            | ok a =>
                              simp only [had] at h
                              cases hlk : Store.lookup σ₁ ℓ with
                              | none =>
                                simp [hlk] at h; rcases h with ⟨rfl, rfl⟩
                                exact .indexMemberNotObj hΔ hφ hp ih₁ ih₂ had (not_hasObj_of_lookup_none hlk)
                              | some sv =>
                                simp only [hlk] at h
                                cases sv with
                                | obj D₀ D ph fs =>
                                  by_cases hch : S ∈ ct.chain D
                                  · simp only [hch, ↓reduceIte] at h
                                    exact .indexMemberOk hΔ hφ hp ih₁ ih₂ had hlk hch
                                      (invoke_sound fuel ct φ Δ (.method S .index ps) (some ℓ) [a] σ₁ h)
                                  · simp only [hch, ↓reduceIte, EvalRes.done.injEq, Prod.mk.injEq] at h
                                    rcases h with ⟨rfl, rfl⟩
                                    exact .indexMemberCdtor hΔ hφ hp ih₁ ih₂ had hlk hch
                                | val _ | uninit | arr _ =>
                                  cases h
                                  exact .indexMemberNotObj hΔ hφ hp ih₁ ih₂ had
                                    (not_hasObj_of_lookup_nonObj hlk rfl)
          | _ => simp at h
        | _ => simp at h
      | _ => simp at h
  | newObj ty es ι =>
    unfold evalExpr at h
    cases hΔ : Δ (entry.sig, ι) with
    | none => simp [hΔ] at h
    | some res =>
      simp only [hΔ] at h
      cases res with
      | newObj D =>
        cases hct : ct.effectiveCtor D with
        | none => simp [hct] at h
        | some ctor =>
          simp only [hct] at h
          cases ha : evalArgs fuel ct φ Δ entry ρ σ es ctor.params with
          | outOfFuel | stuck _ => simp [ha] at h
          | done pa =>
            rcases pa with ⟨ao, σ₁⟩
            simp only [ha] at h
            have iha := evalArgs_sound fuel ct φ Δ entry ρ σ es ctor.params ha
            cases ao with
            | err ε => cases h; exact .newObjErrArgs hΔ hct iha
            | ok args =>
              cases hch : (ct.chain D).reverse with
              | nil => simp [hch] at h
              | cons C₁ rest =>
                simp only [hch] at h
                cases haf : allocFields σ₁ (ct.init D) with
                | mk fs σ₂ =>
                  cases hal : Store.alloc σ₂ (.obj D C₁ .constructing fs) with
                  | mk ℓ σ₃ =>
                    simp only [haf, hal] at h
                    cases hrc : runCtors fuel ct φ Δ (C₁ :: rest) ctor.paramTys ℓ args σ₃ with
                    | outOfFuel | stuck _ => simp [hrc] at h
                    | done prc =>
                      rcases prc with ⟨orc, σ₄⟩
                      simp only [hrc] at h
                      have ihrc := runCtors_sound fuel ct φ Δ (C₁ :: rest) ctor.paramTys ℓ args σ₃ hrc
                      cases orc with
                      | err ε =>
                        cases h
                        exact .newObjErrCtor hΔ hct iha hch haf hal ihrc
                      | res r =>
                        cases h
                        exact .newObjOk hΔ hct iha hch haf hal ihrc
      | _ => simp at h
  | newArr ty size ι =>
    unfold evalExpr at h
    cases hΔ : Δ (entry.sig, ι) with
    | none => simp [hΔ] at h
    | some res =>
      simp only [hΔ] at h
      cases res with
      | newArr iv =>
        cases hs : evalExpr fuel ct φ Δ entry ρ σ size with
        | outOfFuel | stuck _ => simp [hs] at h
        | done ps =>
          rcases ps with ⟨os, σ₁⟩
          simp only [hs] at h
          have ihs := evalExpr_sound fuel ct φ Δ entry ρ σ size hs
          cases os with
          | err ε => cases h; exact .newArrErrE hΔ ihs
          | res r =>
            cases hrd : rd σ₁ r with
            | err ε => simp [hrd] at h; rcases h with ⟨rfl, rfl⟩; exact .newArrErrRd hΔ ihs hrd
            | stuck => simp [hrd] at h
            | ok v =>
              simp only [hrd] at h
              cases v with
              | int z =>
                by_cases hneg : z < 0
                · simp only [hneg, ↓reduceIte, EvalRes.done.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨rfl, rfl⟩
                  exact .newArrNeg hΔ ihs hrd hneg
                · simp only [hneg, ↓reduceIte, EvalRes.done.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨rfl, rfl⟩
                  exact .newArrOk hΔ ihs hrd (by omega) rfl rfl
              | _ => simp at h
      | _ => simp at h
termination_by (fuel, 1, sizeOf e)

/-- Soundness of {name}`CoreCpp.Bare.Eval.evalArgs` by well-founded induction
on {lit}`(fuel, 1, sizeOf es)`. -/
theorem evalArgs_sound (fuel : Nat) (ct : ClassTable) (φ : FunTable) (Δ : Delta)
    (entry : FunEntry) (ρ : Env) (σ : Store) (es : List Expr) (ps : List Param)
    {ao : ArgsOutcome} {σ' : Store}
    (h : evalArgs fuel ct φ Δ entry ρ σ es ps = .done (ao, σ')) :
    EvalArgs ct φ Δ entry ρ σ es ps ao σ' := by
  cases es with
  | nil =>
    cases ps with
    | nil =>
      simp only [evalArgs, EvalRes.done.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩; exact .nil
    | cons _ _ => simp [evalArgs] at h
  | cons e es' =>
    cases ps with
    | nil => simp [evalArgs] at h
    | cons p ps' =>
      unfold evalArgs at h
      cases he : evalExpr fuel ct φ Δ entry ρ σ e with
      | outOfFuel | stuck _ => simp [he] at h
      | done pe =>
        rcases pe with ⟨oe, σ₁⟩
        simp only [he] at h
        have ihe := evalExpr_sound fuel ct φ Δ entry ρ σ e he
        cases oe with
        | err ε => cases h; exact .consErrE ihe
        | res r =>
          cases had : adaptArg σ₁ p.pty.byRef r with
          | err ε => simp [had] at h; rcases h with ⟨rfl, rfl⟩; exact .consErrAdapt ihe had
          | stuck => simp [had] at h
          | ok a =>
            simp only [had] at h
            cases hr : evalArgs fuel ct φ Δ entry ρ σ₁ es' ps' with
            | outOfFuel | stuck _ => simp [hr] at h
            | done pr =>
              rcases pr with ⟨aor, σ₂⟩
              simp only [hr] at h
              have ihr := evalArgs_sound fuel ct φ Δ entry ρ σ₁ es' ps' hr
              cases aor with
              | err ε => cases h; exact .consErrRest ihe had ihr
              | ok rest => cases h; exact .consOk ihe had ihr
termination_by (fuel, 1, sizeOf es)

/-- Soundness of {name}`CoreCpp.Bare.Eval.evalCmd` by well-founded induction
on {lit}`(fuel, 1, sizeOf c)`. -/
theorem evalCmd_sound (fuel : Nat) (ct : ClassTable) (φ : FunTable) (Δ : Delta)
    (entry : FunEntry) (ρ : Env) (σ : Store) (c : Cmd)
    {ctrl : Ctrl} {ρ' : Env} {σ' : Store} {L : List Loc}
    (h : evalCmd fuel ct φ Δ entry ρ σ c = .done (ctrl, ρ', σ', L)) :
    EvalCmd ct φ Δ entry ρ σ c ctrl ρ' σ' L := by
  cases c with
  | block cs =>
    unfold evalCmd at h
    cases hcs : evalCmds fuel ct φ Δ entry ρ σ cs with
    | outOfFuel | stuck _ => simp [hcs] at h
    | done p =>
      rcases p with ⟨ctrl₁, ρ₁, σ₁, L₁⟩
      simp only [hcs] at h
      have ih := evalCmds_sound fuel ct φ Δ entry ρ σ cs hcs
      cases ctrl₁ with
      | normal => cases h; exact .blockNormal ih
      | ret r => cases h; exact .blockRet ih
      | err ε => cases h; exact .blockErr ih
  | ite condExpr t eBranch =>
    unfold evalCmd at h
    cases hc : evalExpr fuel ct φ Δ entry ρ σ condExpr with
    | outOfFuel | stuck _ => simp [hc] at h
    | done pc =>
      rcases pc with ⟨oc, σ₁⟩
      simp only [hc] at h
      have ihc := evalExpr_sound fuel ct φ Δ entry ρ σ condExpr hc
      cases oc with
      | err ε => cases h; exact .iteErrC ihc
      | res rc =>
        cases hrd : rd σ₁ rc with
        | err ε => simp [hrd] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩; exact .iteErrRdC ihc hrd
        | stuck => simp [hrd] at h
        | ok vc =>
          simp only [hrd] at h
          cases vc with
          | bool b =>
            cases b with
            | true =>
              simp only [↓reduceIte] at h
              cases ht : evalCmds fuel ct φ Δ entry ρ σ₁ t with
              | outOfFuel | stuck _ => simp [ht] at h
              | done pt =>
                rcases pt with ⟨ctrl₂, ρ₂, σ₂, L₂⟩
                simp only [ht] at h
                have iht := evalCmds_sound fuel ct φ Δ entry ρ σ₁ t ht
                cases ctrl₂ with
                | normal => cases h; exact .iteNormal ihc hrd iht
                | ret r => cases h; exact .iteRet ihc hrd iht
                | err ε => cases h; exact .iteErrBranch ihc hrd iht
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at h
              cases he : evalCmds fuel ct φ Δ entry ρ σ₁ eBranch with
              | outOfFuel | stuck _ => simp [he] at h
              | done pe =>
                rcases pe with ⟨ctrl₂, ρ₂, σ₂, L₂⟩
                simp only [he] at h
                have ihe := evalCmds_sound fuel ct φ Δ entry ρ σ₁ eBranch he
                cases ctrl₂ with
                | normal => cases h; exact .iteNormal ihc hrd ihe
                | ret r => cases h; exact .iteRet ihc hrd ihe
                | err ε => cases h; exact .iteErrBranch ihc hrd ihe
          | _ => simp at h
  | «while» condExpr body =>
    unfold evalCmd at h
    exact evalWhile_sound fuel ct φ Δ entry ρ σ condExpr body h
  | retVoid =>
    unfold evalCmd at h
    by_cases hv : entry.ret == ⟨.void, false⟩
    · simp only [hv, ↓reduceIte, EvalRes.done.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl, rfl⟩
      exact .retVoid (eq_of_beq hv)
    · simp [hv] at h
  | ret e =>
    unfold evalCmd at h
    cases hbr : entry.ret.byRef with
    | true =>
      simp only [hbr, ↓reduceIte] at h
      cases he : evalExpr fuel ct φ Δ entry ρ σ e with
      | outOfFuel | stuck _ => simp [he] at h
      | done pe =>
        rcases pe with ⟨oe, σ₁⟩
        simp only [he] at h
        have ihe := evalExpr_sound fuel ct φ Δ entry ρ σ e he
        cases oe with
        | err ε => cases h; exact .retRefErrE hbr ihe
        | res r =>
          cases r with
          | val _ => simp at h
          | lval ℓ =>
            cases hlk : Store.lookup σ₁ ℓ with
            | some sv => simp [hlk] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩; exact .retRefOk hbr ihe (by simp [hlk])
            | none => simp [hlk] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩; exact .retRefDangling hbr ihe hlk
    | false =>
      simp only [hbr, Bool.false_eq_true, ↓reduceIte] at h
      cases he : evalExpr fuel ct φ Δ entry ρ σ e with
      | outOfFuel | stuck _ => simp [he] at h
      | done pe =>
        rcases pe with ⟨oe, σ₁⟩
        simp only [he] at h
        have ihe := evalExpr_sound fuel ct φ Δ entry ρ σ e he
        cases oe with
        | err ε => cases h; exact .retValErrE hbr ihe
        | res r =>
          cases hrd : rd σ₁ r with
          | ok v => simp [hrd] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩; exact .retValOk hbr ihe hrd
          | err ε => simp [hrd] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩; exact .retValErrRd hbr ihe hrd
          | stuck => simp [hrd] at h
  | decl ty x e =>
    unfold evalCmd at h
    cases he : evalExpr fuel ct φ Δ entry ρ σ e with
    | outOfFuel | stuck _ => simp [he] at h
    | done pe =>
      rcases pe with ⟨oe, σ₁⟩
      simp only [he] at h
      have ihe := evalExpr_sound fuel ct φ Δ entry ρ σ e he
      cases oe with
      | err ε => cases h; exact .declErrE ihe
      | res r =>
        cases hrd : rd σ₁ r with
        | err ε => simp [hrd] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩; exact .declErrRd ihe hrd
        | stuck => simp [hrd] at h
        | ok v =>
          simp only [hrd, EvalRes.done.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl, rfl⟩
          exact .declOk ihe hrd rfl
  | declAuto x e =>
    unfold evalCmd at h
    cases he : evalExpr fuel ct φ Δ entry ρ σ e with
    | outOfFuel | stuck _ => simp [he] at h
    | done pe =>
      rcases pe with ⟨oe, σ₁⟩
      simp only [he] at h
      have ihe := evalExpr_sound fuel ct φ Δ entry ρ σ e he
      cases oe with
      | err ε => cases h; exact .declAutoErrE ihe
      | res r =>
        cases hrd : rd σ₁ r with
        | err ε => simp [hrd] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩; exact .declAutoErrRd ihe hrd
        | stuck => simp [hrd] at h
        | ok v =>
          simp only [hrd, EvalRes.done.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl, rfl⟩
          exact .declAutoOk ihe hrd rfl
  | declRef ty x e =>
    unfold evalCmd at h
    cases he : evalExpr fuel ct φ Δ entry ρ σ e with
    | outOfFuel | stuck _ => simp [he] at h
    | done pe =>
      rcases pe with ⟨oe, σ₁⟩
      simp only [he] at h
      have ihe := evalExpr_sound fuel ct φ Δ entry ρ σ e he
      cases oe with
      | err ε => cases h; exact .declRefErrE ihe
      | res r =>
        cases r with
        | val _ => simp at h
        | lval ℓ =>
          cases hlk : Store.lookup σ₁ ℓ with
          | some sv => simp [hlk] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩; exact .declRefOk ihe (by simp [hlk])
          | none => simp [hlk] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩; exact .declRefDangling ihe hlk
  | assign lhs rhs =>
    unfold evalCmd at h
    cases hr : evalExpr fuel ct φ Δ entry ρ σ rhs with
    | outOfFuel | stuck _ => simp [hr] at h
    | done pr =>
      rcases pr with ⟨o₂, σ₁⟩
      simp only [hr] at h
      have ihr := evalExpr_sound fuel ct φ Δ entry ρ σ rhs hr
      cases o₂ with
      | err ε => cases h; exact .assignErrRhs ihr
      | res r₂ =>
        cases hrd : rd σ₁ r₂ with
        | err ε => simp [hrd] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩; exact .assignErrRdRhs ihr hrd
        | stuck => simp [hrd] at h
        | ok v =>
          simp only [hrd] at h
          cases hl : evalExpr fuel ct φ Δ entry ρ σ₁ lhs with
          | outOfFuel | stuck _ => simp [hl] at h
          | done pl =>
            rcases pl with ⟨o₁, σ₂⟩
            simp only [hl] at h
            have ihl := evalExpr_sound fuel ct φ Δ entry ρ σ₁ lhs hl
            cases o₁ with
            | err ε => cases h; exact .assignErrLhs ihr hrd ihl
            | res r₁ =>
              cases r₁ with
              | val _ => simp at h
              | lval ℓ =>
                cases hlk : Store.lookup σ₂ ℓ with
                | none => simp [hlk] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩; exact .assignDangling ihr hrd ihl hlk
                | some sv =>
                  simp only [hlk] at h
                  cases hvu : sv.isValOrUninit with
                  | true =>
                    simp only [hvu, ↓reduceIte, EvalRes.done.injEq, Prod.mk.injEq] at h
                    rcases h with ⟨rfl, rfl, rfl, rfl⟩
                    exact .assignOk ihr hrd ihl hlk hvu
                  | false => simp [hvu] at h
  | exprStmt e =>
    unfold evalCmd at h
    cases he : evalExpr fuel ct φ Δ entry ρ σ e with
    | outOfFuel | stuck _ => simp [he] at h
    | done pe =>
      rcases pe with ⟨oe, σ₁⟩
      simp only [he] at h
      have ihe := evalExpr_sound fuel ct φ Δ entry ρ σ e he
      cases oe with
      | err ε => cases h; exact .exprStmtErr ihe
      | res r => cases h; exact .exprStmtOk ihe
  | delete e ι =>
    unfold evalCmd at h
    cases he : evalExpr fuel ct φ Δ entry ρ σ e with
    | outOfFuel | stuck _ => simp [he] at h
    | done pe =>
      rcases pe with ⟨oe, σ₁⟩
      simp only [he] at h
      have ihe := evalExpr_sound fuel ct φ Δ entry ρ σ e he
      cases oe with
      | err ε => cases h; exact .deleteErrE ihe
      | res r =>
        cases hrd : rd σ₁ r with
        | err ε => simp [hrd] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩; exact .deleteErrRd ihe hrd
        | stuck => simp [hrd] at h
        | ok v =>
          simp only [hrd] at h
          cases v with
          | null => cases h; exact .deleteNull ihe hrd
          | ptr ℓ =>
            cases hlk : Store.lookup σ₁ ℓ with
            | none => simp [hlk] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩; exact .deleteDangling ihe hrd hlk
            | some sv =>
              simp only [hlk] at h
              cases sv with
              | obj D₀ D ph fs =>
                cases ph with
                | live =>
                  cases hΔ : Δ (entry.sig, ι) with
                  | none => simp [hΔ] at h
                  | some res =>
                    simp only [hΔ] at h
                    cases res with
                    | deleteCls S =>
                      by_cases hvd : ct.vdtor S = true ∨ D₀ = S
                      · have hcond : (ct.vdtor S || D₀ == S) = true := by
                          rcases hvd with hv | heq
                          · simp [hv]
                          · simp [heq]
                        simp only [hcond, ↓reduceIte] at h
                        cases hdt : runDtors fuel ct φ Δ (ct.chain D₀) ℓ
                            (Store.update σ₁ ℓ (.obj D₀ D₀ .destroying fs)) with
                        | outOfFuel | stuck _ => simp [hdt] at h
                        | done pdt =>
                          rcases pdt with ⟨odt, σ₃⟩
                          simp only [hdt] at h
                          have ihdt := runDtors_sound fuel ct φ Δ (ct.chain D₀) ℓ _ hdt
                          cases odt with
                          | err ε => cases h; exact .deleteErrDtor ihe hrd hlk hΔ hvd ihdt
                          | res r' => cases h; exact .deleteOk ihe hrd hlk hΔ hvd ihdt
                      · rcases not_or.mp hvd with ⟨hvf', hne⟩
                        have hvf : ct.vdtor S = false := by
                          cases h : ct.vdtor S <;> simp_all
                        have hcond : (ct.vdtor S || D₀ == S) = false := by
                          simp [hvf, hne]
                        simp only [hcond, Bool.false_eq_true, ↓reduceIte, EvalRes.done.injEq, Prod.mk.injEq] at h
                        rcases h with ⟨rfl, rfl, rfl, rfl⟩
                        exact .deleteNonVirtual ihe hrd hlk hΔ hvf hne
                    | _ => simp at h
                | constructing =>
                  cases h; exact .deleteNotLive ihe hrd hlk (by decide)
                | destroying =>
                  cases h; exact .deleteNotLive ihe hrd hlk (by decide)
              | val _ | uninit | arr _ =>
                cases h; exact .deleteNonObj ihe hrd hlk rfl
          | _ => simp at h
  | deleteArr e =>
    unfold evalCmd at h
    cases he : evalExpr fuel ct φ Δ entry ρ σ e with
    | outOfFuel | stuck _ => simp [he] at h
    | done pe =>
      rcases pe with ⟨oe, σ₁⟩
      simp only [he] at h
      have ihe := evalExpr_sound fuel ct φ Δ entry ρ σ e he
      cases oe with
      | err ε => cases h; exact .deleteArrErrE ihe
      | res r =>
        cases hrd : rd σ₁ r with
        | err ε => simp [hrd] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩; exact .deleteArrErrRd ihe hrd
        | stuck => simp [hrd] at h
        | ok v =>
          simp only [hrd] at h
          cases v with
          | null => cases h; exact .deleteArrNull ihe hrd
          | ptr ℓ =>
            cases hlk : Store.lookup σ₁ ℓ with
            | none => simp [hlk] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩; exact .deleteArrDangling ihe hrd hlk
            | some sv =>
              simp only [hlk] at h
              cases sv with
              | arr elems => cases h; exact .deleteArrOk ihe hrd hlk
              | val _ => cases h; exact .deleteArrNonArr ihe hrd hlk rfl
              | uninit => cases h; exact .deleteArrNonArr ihe hrd hlk rfl
              | obj _ _ _ _ => cases h; exact .deleteArrNonArr ihe hrd hlk rfl
          | _ => simp at h
termination_by (fuel, 1, sizeOf c)

/-- Soundness of {name}`CoreCpp.Bare.Eval.evalWhile` by well-founded induction
on {lit}`(fuel, 1, sizeOf condExpr + sizeOf body)`. -/
theorem evalWhile_sound (fuel : Nat) (ct : ClassTable) (φ : FunTable) (Δ : Delta)
    (entry : FunEntry) (ρ : Env) (σ : Store) (condExpr : Expr) (body : List Cmd)
    {ctrl : Ctrl} {ρ' : Env} {σ' : Store} {L : List Loc}
    (h : evalWhile fuel ct φ Δ entry ρ σ condExpr body = .done (ctrl, ρ', σ', L)) :
    EvalCmd ct φ Δ entry ρ σ (.while condExpr body) ctrl ρ' σ' L := by
  unfold evalWhile at h
  cases hc : evalExpr fuel ct φ Δ entry ρ σ condExpr with
  | outOfFuel | stuck _ => simp [hc] at h
  | done pc =>
    rcases pc with ⟨oc, σ₁⟩
    simp only [hc] at h
    have ihc := evalExpr_sound fuel ct φ Δ entry ρ σ condExpr hc
    cases oc with
    | err ε => cases h; exact .whileErrC ihc
    | res rc =>
      cases hrd : rd σ₁ rc with
      | err ε => simp [hrd] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩; exact .whileErrRdC ihc hrd
      | stuck => simp [hrd] at h
      | ok vc =>
        simp only [hrd] at h
        cases vc with
        | bool b =>
          cases b with
          | false => cases h; exact .whileFalse ihc hrd
          | true =>
            cases hb : evalCmds fuel ct φ Δ entry ρ σ₁ body with
            | outOfFuel | stuck _ => simp [hb] at h
            | done pb =>
              rcases pb with ⟨ctrl₂, ρ₂, σ₂, L₂⟩
              simp only [hb] at h
              have ihb := evalCmds_sound fuel ct φ Δ entry ρ σ₁ body hb
              cases ctrl₂ with
              | ret r => cases h; exact .whileTrueRet ihc hrd ihb
              | err ε => cases h; exact .whileTrueErr ihc hrd ihb
              | normal =>
                cases fuel with
                | zero => simp at h
                | succ fuel' =>
                  have ihw := evalWhile_sound fuel' ct φ Δ entry ρ (Store.free σ₂ L₂) condExpr body h
                  -- `evalWhile` always preserves ρ and returns L = []
                  cases ihw with
                  | whileFalse h1 h2 => exact .whileTrueNormal ihc hrd ihb (.whileFalse h1 h2)
                  | whileTrueNormal h1 h2 h3 h4 => exact .whileTrueNormal ihc hrd ihb (.whileTrueNormal h1 h2 h3 h4)
                  | whileTrueRet h1 h2 h3 => exact .whileTrueNormal ihc hrd ihb (.whileTrueRet h1 h2 h3)
                  | whileTrueErr h1 h2 h3 => exact .whileTrueNormal ihc hrd ihb (.whileTrueErr h1 h2 h3)
                  | whileErrC h1 => exact .whileTrueNormal ihc hrd ihb (.whileErrC h1)
                  | whileErrRdC h1 h2 => exact .whileTrueNormal ihc hrd ihb (.whileErrRdC h1 h2)
        | _ => simp at h
termination_by (fuel, 1, sizeOf condExpr + sizeOf body)
decreasing_by
  all_goals
    simp_wf
    first
    | exact Prod.Lex.right _ (Prod.Lex.right _ (Nat.lt_add_of_pos_right (sizeOf_list_pos body)))
    | exact Prod.Lex.right _ (Prod.Lex.right _ (Nat.lt_add_of_pos_left (sizeOf_expr_pos condExpr)))
    | exact Prod.Lex.left _ _ (by omega)

/-- Soundness of {name}`CoreCpp.Bare.Eval.evalCmds` by well-founded induction
on {lit}`(fuel, 1, sizeOf cs)`. -/
theorem evalCmds_sound (fuel : Nat) (ct : ClassTable) (φ : FunTable) (Δ : Delta)
    (entry : FunEntry) (ρ : Env) (σ : Store) (cs : List Cmd)
    {ctrl : Ctrl} {ρ' : Env} {σ' : Store} {L : List Loc}
    (h : evalCmds fuel ct φ Δ entry ρ σ cs = .done (ctrl, ρ', σ', L)) :
    EvalCmds ct φ Δ entry ρ σ cs ctrl ρ' σ' L := by
  cases cs with
  | nil =>
    simp only [evalCmds, EvalRes.done.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩; exact .nil
  | cons c cs' =>
    unfold evalCmds at h
    cases hc : evalCmd fuel ct φ Δ entry ρ σ c with
    | outOfFuel | stuck _ => simp [hc] at h
    | done pc =>
      rcases pc with ⟨ctrl₁, ρ₁, σ₁, L₁⟩
      simp only [hc] at h
      have ihc := evalCmd_sound fuel ct φ Δ entry ρ σ c hc
      cases ctrl₁ with
      | ret r => cases h; exact .consRet ihc
      | err ε => cases h; exact .consErr ihc
      | normal =>
        cases hcs : evalCmds fuel ct φ Δ entry ρ₁ σ₁ cs' with
        | outOfFuel | stuck _ => simp [hcs] at h
        | done pcs =>
          rcases pcs with ⟨ctrl₂, ρ₂, σ₂, L₂⟩
          simp only [hcs, EvalRes.done.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl, rfl⟩
          exact .consNormal ihc (evalCmds_sound fuel ct φ Δ entry ρ₁ σ₁ cs' hcs)
termination_by (fuel, 1, sizeOf cs)

/-- Soundness of {name}`CoreCpp.Bare.Eval.runCtors` by well-founded induction
on {lit}`(fuel, 0, clsList.length + 1)`. -/
theorem runCtors_sound (fuel : Nat) (ct : ClassTable) (φ : FunTable) (Δ : Delta)
    (clsList : List ClassKey) (dCtorPs : List ParamTy) (ℓ : Loc) (args : List Result)
    (σ : Store) {o : Outcome} {σ' : Store}
    (h : runCtors fuel ct φ Δ clsList dCtorPs ℓ args σ = .done (o, σ')) :
    RunCtors ct φ Δ clsList dCtorPs ℓ args σ o σ' := by
  cases clsList with
  | nil => simp [runCtors] at h
  | cons C rest =>
    cases rest with
    | nil =>
      unfold runCtors at h
      cases hlk : Store.lookup σ ℓ with
      | none => simp [hlk] at h
      | some sv =>
        simp only [hlk] at h
        cases sv with
        | obj D₀ D' ph fs =>
          cases ph with
          | constructing =>
            exact .single hlk (invoke_sound fuel ct φ Δ (.ctor C dCtorPs) (some ℓ) args _ h)
          | live | destroying => simp at h
        | _ => simp at h
    | cons C' tail =>
      unfold runCtors at h
      cases hlk : Store.lookup σ ℓ with
      | none => simp [hlk] at h
      | some sv =>
        simp only [hlk] at h
        cases sv with
        | obj D₀ D' ph fs =>
          cases ph with
          | constructing =>
            cases hinv : invoke fuel ct φ Δ (.ctor C []) (some ℓ) []
                (Store.update σ ℓ (.obj D₀ C .constructing fs)) with
            | outOfFuel | stuck _ => simp [hinv] at h
            | done pinv =>
              rcases pinv with ⟨oi, σ₂⟩
              simp only [hinv] at h
              have ihinv := invoke_sound fuel ct φ Δ (.ctor C []) (some ℓ) [] _ hinv
              cases oi with
              | err ε => cases h; exact .consErr hlk ihinv
              | res r =>
                exact .consOk hlk ihinv
                  (runCtors_sound fuel ct φ Δ (C' :: tail) dCtorPs ℓ args σ₂ h)
          | live | destroying => simp at h
        | _ => simp at h
termination_by (fuel, 0, clsList.length + 1)

/-- Soundness of {name}`CoreCpp.Bare.Eval.runDtors` by well-founded induction
on {lit}`(fuel, 0, clsList.length + 1)`. -/
theorem runDtors_sound (fuel : Nat) (ct : ClassTable) (φ : FunTable) (Δ : Delta)
    (clsList : List ClassKey) (ℓ : Loc) (σ : Store) {o : Outcome} {σ' : Store}
    (h : runDtors fuel ct φ Δ clsList ℓ σ = .done (o, σ')) :
    RunDtors ct φ Δ clsList ℓ σ o σ' := by
  cases clsList with
  | nil =>
    simp only [runDtors, EvalRes.done.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; exact .nil
  | cons C rest =>
    unfold runDtors at h
    cases hlk : Store.lookup σ ℓ with
    | none => simp [hlk] at h
    | some sv =>
      simp only [hlk] at h
      cases sv with
      | obj D₀ D' ph fs =>
        cases ph with
        | destroying =>
          cases hinv : invoke fuel ct φ Δ (.dtor C) (some ℓ) []
              (Store.update σ ℓ (.obj D₀ C .destroying fs)) with
          | outOfFuel | stuck _ => simp [hinv] at h
          | done pinv =>
            rcases pinv with ⟨oi, σ₂⟩
            simp only [hinv] at h
            have ihinv := invoke_sound fuel ct φ Δ (.dtor C) (some ℓ) [] _ hinv
            cases oi with
            | err ε => cases h; exact .consErr hlk ihinv
            | res r =>
              exact .consOk hlk ihinv (runDtors_sound fuel ct φ Δ rest ℓ σ₂ h)
        | constructing | live => simp at h
      | _ => simp at h
termination_by (fuel, 0, clsList.length + 1)

/-- Soundness of {name}`CoreCpp.Bare.Eval.invoke` by well-founded induction
on {lit}`(fuel, 0, 0)`. -/
theorem invoke_sound (fuel : Nat) (ct : ClassTable) (φ : FunTable) (Δ : Delta)
    (sig : Sig) (recv? : Option Loc) (args : List Result) (σ : Store)
    {o : Outcome} {σ' : Store}
    (h : invoke fuel ct φ Δ sig recv? args σ = .done (o, σ')) :
    Invoke ct φ Δ sig recv? args σ o σ' := by
  unfold invoke at h
  cases hφ : φ.lookup sig with
  | none => simp [hφ] at h
  | some fe =>
    simp only [hφ] at h
    cases recv? with
    | none =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      cases hb : bind σ none fe.params args with
      | none => simp [hb] at h
      | some triple =>
        rcases triple with ⟨ρ, σ₀, L⟩
        simp only [hb] at h
        cases fuel with
        | zero => simp at h
        | succ fuel' =>
          cases hcs : evalCmds fuel' ct φ Δ fe ρ σ₀ fe.body with
          | outOfFuel | stuck _ => simp [hcs] at h
          | done pcs =>
            rcases pcs with ⟨ctrl, ρ', σ₁, L_blk⟩
            simp only [hcs] at h
            have ihcs := evalCmds_sound fuel' ct φ Δ fe ρ σ₀ fe.body hcs
            cases ctrl with
            | ret r => cases h; exact .invokeRet hφ trivial hb ihcs
            | normal => cases h; exact .invokeEnd hφ trivial hb ihcs
            | err ε => cases h; exact .invokeErr hφ trivial hb ihcs
    | some ℓₜ =>
      cases hobj : hasObjBool σ ℓₜ with
      | false =>
        simp only [hobj, Bool.not_false, ↓reduceIte, EvalRes.done.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        have hnrl : ¬ recvLive σ (some ℓₜ) := fun ho => by
          have ht := (hasObjBool_eq_true_iff σ ℓₜ).mpr ho
          rw [ht] at hobj; cases hobj
        exact .invokeNotObj hφ hnrl
      | true =>
        have hrl : recvLive σ (some ℓₜ) := (hasObjBool_eq_true_iff σ ℓₜ).mp hobj
        simp only [hobj, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        cases hb : bind σ (some ℓₜ) fe.params args with
        | none => simp [hb] at h
        | some triple =>
          rcases triple with ⟨ρ, σ₀, L⟩
          simp only [hb] at h
          cases fuel with
          | zero => simp at h
          | succ fuel' =>
            cases hcs : evalCmds fuel' ct φ Δ fe ρ σ₀ fe.body with
            | outOfFuel | stuck _ => simp [hcs] at h
            | done pcs =>
              rcases pcs with ⟨ctrl, ρ', σ₁, L_blk⟩
              simp only [hcs] at h
              have ihcs := evalCmds_sound fuel' ct φ Δ fe ρ σ₀ fe.body hcs
              cases ctrl with
              | ret r => cases h; exact .invokeRet hφ hrl hb ihcs
              | normal => cases h; exact .invokeEnd hφ hrl hb ihcs
              | err ε => cases h; exact .invokeErr hφ hrl hb ihcs
termination_by (fuel, 0, 0)

end

/-! ## Whole-program soundness -/

/--
Soundness of the executable Bare Core C++ evaluator.

$$`\dfrac{\mathrm{eval}_B(\mathrm{fuel}, P) = \mathsf{ok}\,o}{\vdash_B P \Downarrow o}\;\textsf{(Bare-Eval-Sound)}`

Proof. Unfold {name}`CoreCpp.Bare.Eval.evalProgram`. The successful
{name}`CoreCpp.Bare.Check.check` call gives $`\vdash_B P \Rightarrow \Delta` by
{name}`CoreCpp.Bare.CheckSound.check_sound`. Applying {name}`invoke_sound` gives
an invocation derivation under {name}`CoreCpp.Bare.Eval.fastDelta`, which
{name}`CoreCpp.Bare.DynamicDeterminism.invoke_delta_ext` and
{name}`CoreCpp.Bare.Eval.fastDelta_eq` transport back to $`\Delta`.
-/
theorem evalProgram_sound {fuel : Nat} {p : Program} {o : Outcome}
    (h : evalProgram fuel p = .ok o) : ProgEval p o := by
  unfold evalProgram at h
  cases hchk : Check.check p with
  | error _ => simp [hchk] at h
  | ok Δ =>
    simp only [hchk] at h
    cases hinst : computeInst p with
    | none => simp [hinst] at h
    | some insts =>
      simp only [hinst] at h
      cases hinv : invoke fuel (buildClassTable p insts) (buildFunTable p (buildClassTable p insts))
          (fastDelta (buildFunTable p (buildClassTable p insts)) Δ)
          (.fn "main" []) none [] Store.empty with
      | outOfFuel | stuck _ => simp [hinv] at h
      | done res =>
        rcases res with ⟨o', σ'⟩
        simp only [hinv, ProgEvalRes.ok.injEq] at h
        subst h
        have hprog := CheckSound.check_sound hchk
        have hd := invoke_sound fuel _ _ _ _ _ _ _ hinv
        have hd' := DynamicDeterminism.invoke_delta_ext (fastDelta_eq _ Δ) hd
        exact .run hprog hinst hd'

end CoreCpp.Bare.EvalSound
