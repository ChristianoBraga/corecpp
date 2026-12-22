import CoreCpp.Bare.Eval
import CoreCpp.Bare.DynamicDeterminism
import CoreCpp.Bare.CheckComplete

set_option doc.verso true

/-!
# Completeness of the executable Bare Core C++ evaluator

Proves that every relational evaluation derivation $`\vdash_B P \Downarrow o`
({name}`CoreCpp.Bare.Dynamic.ProgEval`) is realized by the executable evaluator
({name}`CoreCpp.Bare.Eval.evalProgram`) for some sufficiently large budget
{lit}`fuel`.

## Fuel monotonicity on the triple of fuels {lit}`(fuel, tag, sub)`

Completeness proceeds in two stages:

1. **Fuel monotonicity ({lit}`evalExpr_mono`, ..., {lit}`invoke_mono`):**
   proved by mutual well-founded induction on the same lexicographic 3-tuple
   {lit}`(fuel₁, tag, sub)` used in {lit}`CoreCpp.Bare.Eval` and
   {lit}`CoreCpp.Bare.EvalSound`. Increasing {lit}`fuel` never changes a
   completed {lit}`.done` outcome, because {lit}`fuel` is only inspected at
   {name}`CoreCpp.Bare.Eval.invoke` and {name}`CoreCpp.Bare.Eval.evalWhile`
   back-edges.
2. **Relational completeness ({lit}`evalExpr_complete`, ...,
   {lit}`invoke_complete`):** proved by mutual structural induction on the
   {lit}`CoreCpp.Bare.Dynamic` derivation. Sequential premises with fuels
   $`f_1, f_2` combine via $`\max(f_1, f_2)` using fuel monotonicity, while
   loop back-edges and invocations add one unit ($`f + 1`).
-/

namespace CoreCpp.Bare.EvalComplete

open CoreCpp.Bare
open CoreCpp.Bare.Dynamic
open CoreCpp.Bare.Eval

/-! ## Fuel monotonicity -/

set_option maxHeartbeats 2000000 in
mutual

/-- Fuel monotonicity for {name}`CoreCpp.Bare.Eval.evalExpr` by well-founded
induction on {lit}`(fuel₁, 1, sizeOf e)`. -/
theorem evalExpr_mono {fuel₁ fuel₂ : Nat} (hle : fuel₁ ≤ fuel₂)
    (ct : ClassTable) (φ : FunTable) (Δ : Delta)
    (entry : FunEntry) (ρ : Env) (σ : Store) (e : Expr)
    {res : Outcome × Store}
    (h : evalExpr fuel₁ ct φ Δ entry ρ σ e = .done res) :
    evalExpr fuel₂ ct φ Δ entry ρ σ e = .done res := by
  cases e with
  | intLit z | boolLit b | nullptr => simpa [evalExpr] using h
  | var x => simpa [evalExpr] using h
  | this => simpa [evalExpr] using h
  | unop op e₁ =>
    unfold evalExpr at h ⊢
    cases he₁ : evalExpr fuel₁ ct φ Δ entry ρ σ e₁ with
    | outOfFuel | stuck _ => simp [he₁] at h
    | done p =>
      rw [evalExpr_mono hle ct φ Δ entry ρ σ e₁ he₁]
      simpa [he₁] using h
  | binop op e₁ e₂ ι =>
    unfold evalExpr at h ⊢
    cases hΔ : Δ (entry.sig, ι) with
    | none => simp [hΔ] at h
    | some r =>
      simp only [hΔ] at h ⊢
      cases r with
      | builtinOp op' =>
        cases he₁ : evalExpr fuel₁ ct φ Δ entry ρ σ e₁ with
        | outOfFuel | stuck _ => simp [he₁] at h
        | done p₁ =>
          rcases p₁ with ⟨o₁, σ₁⟩
          rw [evalExpr_mono hle ct φ Δ entry ρ σ e₁ he₁]
          simp only [he₁] at h
          cases o₁ with
          | err _ => exact h
          | res r₁ =>
            cases hrd₁ : rd σ₁ r₁ with
            | err _ => simp only [hrd₁] at h ⊢; exact h
            | stuck => simp [hrd₁] at h
            | ok v₁ =>
              simp only [hrd₁] at h ⊢
              cases he₂ : evalExpr fuel₁ ct φ Δ entry ρ σ₁ e₂ with
              | outOfFuel | stuck _ => simp [he₂] at h
              | done p₂ =>
                rw [evalExpr_mono hle ct φ Δ entry ρ σ₁ e₂ he₂]
                simpa [he₂] using h
      | opMember sig =>
        cases sig with
        | method S mn ps =>
          cases mn with
          | op op' =>
            cases hφ : φ.lookup (.method S (.op op') ps) with
            | none => simp [hφ] at h
            | some fe =>
              simp only [hφ] at h ⊢
              cases hp : fe.params with
              | nil => simp [hp] at h
              | cons p rest =>
                cases rest with
                | cons _ _ => simp [hp] at h
                | nil =>
                  simp only [hp] at h ⊢
                  cases he₁ : evalExpr fuel₁ ct φ Δ entry ρ σ e₁ with
                  | outOfFuel | stuck _ => simp [he₁] at h
                  | done p₁ =>
                    rcases p₁ with ⟨o₁, σ₀⟩
                    rw [evalExpr_mono hle ct φ Δ entry ρ σ e₁ he₁]
                    simp only [he₁] at h
                    cases o₁ with
                    | err _ => exact h
                    | res r₁ =>
                      cases r₁ with
                      | val _ => simp at h
                      | lval ℓ =>
                        dsimp only at h ⊢
                        cases he₂ : evalExpr fuel₁ ct φ Δ entry ρ σ₀ e₂ with
                        | outOfFuel | stuck _ => simp [he₂] at h
                        | done p₂ =>
                          rcases p₂ with ⟨o₂, σ₁⟩
                          rw [evalExpr_mono hle ct φ Δ entry ρ σ₀ e₂ he₂]
                          simp only [he₂] at h
                          cases o₂ with
                          | err _ => exact h
                          | res r₂ =>
                            cases had : adaptArg σ₁ p.pty.byRef r₂ with
                            | err _ => simp only [had] at h ⊢; exact h
                            | stuck => simp [had] at h
                            | ok a =>
                              simp only [had] at h ⊢
                              cases hlk : Store.lookup σ₁ ℓ with
                              | none => simp only [hlk] at h ⊢; exact h
                              | some sv =>
                                simp only [hlk] at h ⊢
                                cases sv with
                                | obj D₀ D ph fs =>
                                  by_cases hch : S ∈ ct.chain D
                                  · simp only [hch, ↓reduceIte] at h ⊢
                                    exact invoke_mono hle ct φ Δ (.method S (.op op') ps) (some ℓ) [a] σ₁ h
                                  · simp only [hch, ↓reduceIte] at h ⊢; exact h
                                | _ => exact h
          | _ => simp at h
        | _ => simp at h
      | _ => simp at h
  | and e₁ e₂ =>
    unfold evalExpr at h ⊢
    cases he₁ : evalExpr fuel₁ ct φ Δ entry ρ σ e₁ with
    | outOfFuel | stuck _ => simp [he₁] at h
    | done p₁ =>
      rcases p₁ with ⟨o₁, σ₁⟩
      rw [evalExpr_mono hle ct φ Δ entry ρ σ e₁ he₁]
      simp only [he₁] at h
      cases o₁ with
      | err _ => exact h
      | res r₁ =>
        cases hrd₁ : rd σ₁ r₁ with
        | err _ => simp only [hrd₁] at h ⊢; exact h
        | stuck => simp [hrd₁] at h
        | ok v₁ =>
          simp only [hrd₁] at h ⊢
          cases v₁ with
          | bool b =>
            cases b with
            | false => exact h
            | true =>
              cases he₂ : evalExpr fuel₁ ct φ Δ entry ρ σ₁ e₂ with
              | outOfFuel | stuck _ => simp [he₂] at h
              | done p₂ =>
                rw [evalExpr_mono hle ct φ Δ entry ρ σ₁ e₂ he₂]
                simpa [he₂] using h
          | _ => exact h
  | or e₁ e₂ =>
    unfold evalExpr at h ⊢
    cases he₁ : evalExpr fuel₁ ct φ Δ entry ρ σ e₁ with
    | outOfFuel | stuck _ => simp [he₁] at h
    | done p₁ =>
      rcases p₁ with ⟨o₁, σ₁⟩
      rw [evalExpr_mono hle ct φ Δ entry ρ σ e₁ he₁]
      simp only [he₁] at h
      cases o₁ with
      | err _ => exact h
      | res r₁ =>
        cases hrd₁ : rd σ₁ r₁ with
        | err _ => simp only [hrd₁] at h ⊢; exact h
        | stuck => simp [hrd₁] at h
        | ok v₁ =>
          simp only [hrd₁] at h ⊢
          cases v₁ with
          | bool b =>
            cases b with
            | true => exact h
            | false =>
              cases he₂ : evalExpr fuel₁ ct φ Δ entry ρ σ₁ e₂ with
              | outOfFuel | stuck _ => simp [he₂] at h
              | done p₂ =>
                rw [evalExpr_mono hle ct φ Δ entry ρ σ₁ e₂ he₂]
                simpa [he₂] using h
          | _ => exact h
  | cond c t eBranch ι =>
    unfold evalExpr at h ⊢
    cases hc : evalExpr fuel₁ ct φ Δ entry ρ σ c with
    | outOfFuel | stuck _ => simp [hc] at h
    | done pc =>
      rcases pc with ⟨oc, σ₁⟩
      rw [evalExpr_mono hle ct φ Δ entry ρ σ c hc]
      simp only [hc] at h
      cases oc with
      | err _ => exact h
      | res rc =>
        cases hrdc : rd σ₁ rc with
        | err _ => simp only [hrdc] at h ⊢; exact h
        | stuck => simp [hrdc] at h
        | ok vc =>
          simp only [hrdc] at h ⊢
          cases vc with
          | bool b =>
            cases b with
            | true =>
              simp only [↓reduceIte] at h ⊢
              cases ht : evalExpr fuel₁ ct φ Δ entry ρ σ₁ t with
              | outOfFuel | stuck _ => simp [ht] at h
              | done pt =>
                rw [evalExpr_mono hle ct φ Δ entry ρ σ₁ t ht]
                simpa [ht] using h
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
              cases he : evalExpr fuel₁ ct φ Δ entry ρ σ₁ eBranch with
              | outOfFuel | stuck _ => simp [he] at h
              | done pe =>
                rw [evalExpr_mono hle ct φ Δ entry ρ σ₁ eBranch he]
                simpa [he] using h
          | _ => exact h
  | call f es ι =>
    unfold evalExpr at h ⊢
    cases hΔ : Δ (entry.sig, ι) with
    | none => simp [hΔ] at h
    | some r =>
      simp only [hΔ] at h ⊢
      cases r with
      | fnCall sig =>
        cases hφ : φ.lookup sig with
        | none => simp [hφ] at h
        | some fe =>
          simp only [hφ] at h ⊢
          cases ha : evalArgs fuel₁ ct φ Δ entry ρ σ es fe.params with
          | outOfFuel | stuck _ => simp [ha] at h
          | done pa =>
            rcases pa with ⟨ao, σ₁⟩
            rw [evalArgs_mono hle ct φ Δ entry ρ σ es fe.params ha]
            simp only [ha] at h
            cases ao with
            | err _ => exact h
            | ok args => exact invoke_mono hle ct φ Δ sig none args σ₁ h
      | _ => simp at h
  | methodCall recv m es ι =>
    unfold evalExpr at h ⊢
    cases hΔ : Δ (entry.sig, ι) with
    | none => simp [hΔ] at h
    | some r =>
      simp only [hΔ] at h ⊢
      cases hdec : decodeMethodRes r with
      | none => simp [hdec] at h
      | some tup =>
        rcases tup with ⟨sig, S, mn, ps, isV⟩
        simp only [hdec] at h ⊢
        cases hφ : φ.lookup sig with
        | none => simp [hφ] at h
        | some fe =>
          simp only [hφ] at h ⊢
          cases hr : evalExpr fuel₁ ct φ Δ entry ρ σ recv with
          | outOfFuel | stuck _ => simp [hr] at h
          | done pr =>
            rcases pr with ⟨or, σ₀⟩
            rw [evalExpr_mono hle ct φ Δ entry ρ σ recv hr]
            simp only [hr] at h
            cases or with
            | err _ => exact h
            | res rr =>
              cases rr with
              | val _ => simp at h
              | lval ℓ =>
                dsimp only at h ⊢
                cases ha : evalArgs fuel₁ ct φ Δ entry ρ σ₀ es fe.params with
                | outOfFuel | stuck _ => simp [ha] at h
                | done pa =>
                  rcases pa with ⟨ao, σ₁⟩
                  rw [evalArgs_mono hle ct φ Δ entry ρ σ₀ es fe.params ha]
                  simp only [ha] at h
                  cases ao with
                  | err _ => exact h
                  | ok args =>
                    cases hlk : Store.lookup σ₁ ℓ with
                    | none => simp only [hlk] at h ⊢; exact h
                    | some sv =>
                      simp only [hlk] at h ⊢
                      cases sv with
                      | obj D₀ D ph fs =>
                        by_cases hch : S ∈ ct.chain D
                        · simp only [hch, ↓reduceIte] at h ⊢
                          cases isV with
                          | false =>
                            simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
                            exact invoke_mono hle ct φ Δ sig (some ℓ) args σ₁ h
                          | true =>
                            simp only [↓reduceIte] at h ⊢
                            cases hfo : ct.finalOverrider D mn ps with
                            | none => simp [hfo] at h
                            | some targetSig =>
                              simp only [hfo] at h ⊢
                              exact invoke_mono hle ct φ Δ targetSig (some ℓ) args σ₁ h
                        · simp only [hch, ↓reduceIte] at h ⊢; exact h
                      | _ => exact h
  | field e₁ g =>
    unfold evalExpr at h ⊢
    cases he₁ : evalExpr fuel₁ ct φ Δ entry ρ σ e₁ with
    | outOfFuel | stuck _ => simp [he₁] at h
    | done p₁ =>
      rw [evalExpr_mono hle ct φ Δ entry ρ σ e₁ he₁]
      simpa [he₁] using h
  | deref e₁ =>
    unfold evalExpr at h ⊢
    cases he₁ : evalExpr fuel₁ ct φ Δ entry ρ σ e₁ with
    | outOfFuel | stuck _ => simp [he₁] at h
    | done p₁ =>
      rw [evalExpr_mono hle ct φ Δ entry ρ σ e₁ he₁]
      simpa [he₁] using h
  | index e₁ e₂ ι =>
    unfold evalExpr at h ⊢
    cases hΔ : Δ (entry.sig, ι) with
    | none => simp [hΔ] at h
    | some r =>
      simp only [hΔ] at h ⊢
      cases r with
      | builtinSub =>
        cases he₁ : evalExpr fuel₁ ct φ Δ entry ρ σ e₁ with
        | outOfFuel | stuck _ => simp [he₁] at h
        | done p₁ =>
          rcases p₁ with ⟨o₁, σ₁⟩
          rw [evalExpr_mono hle ct φ Δ entry ρ σ e₁ he₁]
          simp only [he₁] at h
          cases o₁ with
          | err _ => exact h
          | res r₁ =>
            cases hrd₁ : rd σ₁ r₁ with
            | err _ => simp only [hrd₁] at h ⊢; exact h
            | stuck => simp [hrd₁] at h
            | ok v₁ =>
              simp only [hrd₁] at h ⊢
              cases he₂ : evalExpr fuel₁ ct φ Δ entry ρ σ₁ e₂ with
              | outOfFuel | stuck _ => simp [he₂] at h
              | done p₂ =>
                rw [evalExpr_mono hle ct φ Δ entry ρ σ₁ e₂ he₂]
                simpa [he₂] using h
      | subMember sig =>
        cases sig with
        | method S mn ps =>
          cases mn with
          | index =>
            cases hφ : φ.lookup (.method S .index ps) with
            | none => simp [hφ] at h
            | some fe =>
              simp only [hφ] at h ⊢
              cases hp : fe.params with
              | nil => simp [hp] at h
              | cons p rest =>
                cases rest with
                | cons _ _ => simp [hp] at h
                | nil =>
                  simp only [hp] at h ⊢
                  cases he₁ : evalExpr fuel₁ ct φ Δ entry ρ σ e₁ with
                  | outOfFuel | stuck _ => simp [he₁] at h
                  | done p₁ =>
                    rcases p₁ with ⟨o₁, σ₀⟩
                    rw [evalExpr_mono hle ct φ Δ entry ρ σ e₁ he₁]
                    simp only [he₁] at h
                    cases o₁ with
                    | err _ => exact h
                    | res r₁ =>
                      cases r₁ with
                      | val _ => simp at h
                      | lval ℓ =>
                        dsimp only at h ⊢
                        cases he₂ : evalExpr fuel₁ ct φ Δ entry ρ σ₀ e₂ with
                        | outOfFuel | stuck _ => simp [he₂] at h
                        | done p₂ =>
                          rcases p₂ with ⟨o₂, σ₁⟩
                          rw [evalExpr_mono hle ct φ Δ entry ρ σ₀ e₂ he₂]
                          simp only [he₂] at h
                          cases o₂ with
                          | err _ => exact h
                          | res r₂ =>
                            cases had : adaptArg σ₁ p.pty.byRef r₂ with
                            | err _ => simp only [had] at h ⊢; exact h
                            | stuck => simp [had] at h
                            | ok a =>
                              simp only [had] at h ⊢
                              cases hlk : Store.lookup σ₁ ℓ with
                              | none => simp only [hlk] at h ⊢; exact h
                              | some sv =>
                                simp only [hlk] at h ⊢
                                cases sv with
                                | obj D₀ D ph fs =>
                                  by_cases hch : S ∈ ct.chain D
                                  · simp only [hch, ↓reduceIte] at h ⊢
                                    exact invoke_mono hle ct φ Δ (.method S .index ps) (some ℓ) [a] σ₁ h
                                  · simp only [hch, ↓reduceIte] at h ⊢; exact h
                                | _ => exact h
          | _ => simp at h
        | _ => simp at h
      | _ => simp at h
  | newObj ty es ι =>
    unfold evalExpr at h ⊢
    cases hΔ : Δ (entry.sig, ι) with
    | none => simp [hΔ] at h
    | some r =>
      simp only [hΔ] at h ⊢
      cases r with
      | newObj D =>
        cases hct : ct.effectiveCtor D with
        | none => simp [hct] at h
        | some ctor =>
          simp only [hct] at h ⊢
          cases ha : evalArgs fuel₁ ct φ Δ entry ρ σ es ctor.params with
          | outOfFuel | stuck _ => simp [ha] at h
          | done pa =>
            rcases pa with ⟨ao, σ₁⟩
            rw [evalArgs_mono hle ct φ Δ entry ρ σ es ctor.params ha]
            simp only [ha] at h
            cases ao with
            | err _ => exact h
            | ok args =>
              cases hch : (ct.chain D).reverse with
              | nil => simp [hch] at h
              | cons C₁ rest =>
                simp only [hch] at h ⊢
                cases haf : allocFields σ₁ (ct.init D) with
                | mk fs σ₂ =>
                  cases hal : Store.alloc σ₂ (.obj D C₁ .constructing fs) with
                  | mk ℓ σ₃ =>
                    simp only [haf, hal] at h ⊢
                    cases hrc : runCtors fuel₁ ct φ Δ (C₁ :: rest) ctor.paramTys ℓ args σ₃ with
                    | outOfFuel | stuck _ => simp [hrc] at h
                    | done prc =>
                      rw [runCtors_mono hle ct φ Δ (C₁ :: rest) ctor.paramTys ℓ args σ₃ hrc]
                      simpa [hrc] using h
      | _ => simp at h
  | newArr ty size ι =>
    unfold evalExpr at h ⊢
    cases hΔ : Δ (entry.sig, ι) with
    | none => simp [hΔ] at h
    | some r =>
      simp only [hΔ] at h ⊢
      cases r with
      | newArr iv =>
        cases hs : evalExpr fuel₁ ct φ Δ entry ρ σ size with
        | outOfFuel | stuck _ => simp [hs] at h
        | done ps =>
          rw [evalExpr_mono hle ct φ Δ entry ρ σ size hs]
          simpa [hs] using h
      | _ => simp at h
termination_by (fuel₁, 1, sizeOf e)

/-- Fuel monotonicity for {name}`CoreCpp.Bare.Eval.evalArgs`. -/
theorem evalArgs_mono {fuel₁ fuel₂ : Nat} (hle : fuel₁ ≤ fuel₂)
    (ct : ClassTable) (φ : FunTable) (Δ : Delta)
    (entry : FunEntry) (ρ : Env) (σ : Store) (es : List Expr) (ps : List Param)
    {res : ArgsOutcome × Store}
    (h : evalArgs fuel₁ ct φ Δ entry ρ σ es ps = .done res) :
    evalArgs fuel₂ ct φ Δ entry ρ σ es ps = .done res := by
  cases es with
  | nil => cases ps with | nil => simpa [evalArgs] using h | cons _ _ => simp [evalArgs] at h
  | cons e es' =>
    cases ps with
    | nil => simp [evalArgs] at h
    | cons p ps' =>
      unfold evalArgs at h ⊢
      cases he : evalExpr fuel₁ ct φ Δ entry ρ σ e with
      | outOfFuel | stuck _ => simp [he] at h
      | done pe =>
        rcases pe with ⟨oe, σ₁⟩
        rw [evalExpr_mono hle ct φ Δ entry ρ σ e he]
        simp only [he] at h
        cases oe with
        | err _ => exact h
        | res r =>
          cases had : adaptArg σ₁ p.pty.byRef r with
          | err _ => simp only [had] at h ⊢; exact h
          | stuck => simp [had] at h
          | ok a =>
            simp only [had] at h ⊢
            cases hr : evalArgs fuel₁ ct φ Δ entry ρ σ₁ es' ps' with
            | outOfFuel | stuck _ => simp [hr] at h
            | done pr =>
              rw [evalArgs_mono hle ct φ Δ entry ρ σ₁ es' ps' hr]
              simpa [hr] using h
termination_by (fuel₁, 1, sizeOf es)

/-- Fuel monotonicity for {name}`CoreCpp.Bare.Eval.evalCmd`. -/
theorem evalCmd_mono {fuel₁ fuel₂ : Nat} (hle : fuel₁ ≤ fuel₂)
    (ct : ClassTable) (φ : FunTable) (Δ : Delta)
    (entry : FunEntry) (ρ : Env) (σ : Store) (c : Cmd)
    {res : Ctrl × Env × Store × List Loc}
    (h : evalCmd fuel₁ ct φ Δ entry ρ σ c = .done res) :
    evalCmd fuel₂ ct φ Δ entry ρ σ c = .done res := by
  cases c with
  | block cs =>
    unfold evalCmd at h ⊢
    cases hcs : evalCmds fuel₁ ct φ Δ entry ρ σ cs with
    | outOfFuel | stuck _ => simp [hcs] at h
    | done pcs =>
      rw [evalCmds_mono hle ct φ Δ entry ρ σ cs hcs]
      simpa [hcs] using h
  | ite condExpr t eBranch =>
    unfold evalCmd at h ⊢
    cases hc : evalExpr fuel₁ ct φ Δ entry ρ σ condExpr with
    | outOfFuel | stuck _ => simp [hc] at h
    | done pc =>
      rcases pc with ⟨oc, σ₁⟩
      rw [evalExpr_mono hle ct φ Δ entry ρ σ condExpr hc]
      simp only [hc] at h
      cases oc with
      | err _ => exact h
      | res rc =>
        cases hrd : rd σ₁ rc with
        | err _ => simp only [hrd] at h ⊢; exact h
        | stuck => simp [hrd] at h
        | ok vc =>
          simp only [hrd] at h ⊢
          cases vc with
          | bool b =>
            cases b with
            | true =>
              simp only [↓reduceIte] at h ⊢
              cases ht : evalCmds fuel₁ ct φ Δ entry ρ σ₁ t with
              | outOfFuel | stuck _ => simp [ht] at h
              | done pt =>
                rw [evalCmds_mono hle ct φ Δ entry ρ σ₁ t ht]
                simpa [ht] using h
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
              cases he : evalCmds fuel₁ ct φ Δ entry ρ σ₁ eBranch with
              | outOfFuel | stuck _ => simp [he] at h
              | done pe =>
                rw [evalCmds_mono hle ct φ Δ entry ρ σ₁ eBranch he]
                simpa [he] using h
          | _ => exact h
  | «while» condExpr body =>
    unfold evalCmd at h ⊢
    exact evalWhile_mono hle ct φ Δ entry ρ σ condExpr body h
  | retVoid => simpa [evalCmd] using h
  | ret e =>
    unfold evalCmd at h ⊢
    cases hbr : entry.ret.byRef with
    | true =>
      simp only [hbr, ↓reduceIte] at h ⊢
      cases he : evalExpr fuel₁ ct φ Δ entry ρ σ e with
      | outOfFuel | stuck _ => simp [he] at h
      | done pe =>
        rw [evalExpr_mono hle ct φ Δ entry ρ σ e he]
        simpa [he] using h
    | false =>
      simp only [hbr, Bool.false_eq_true, ↓reduceIte] at h ⊢
      cases he : evalExpr fuel₁ ct φ Δ entry ρ σ e with
      | outOfFuel | stuck _ => simp [he] at h
      | done pe =>
        rw [evalExpr_mono hle ct φ Δ entry ρ σ e he]
        simpa [he] using h
  | decl _ _ e | declAuto _ e | declRef _ _ e | exprStmt e | deleteArr e =>
    unfold evalCmd at h ⊢
    cases he : evalExpr fuel₁ ct φ Δ entry ρ σ e with
    | outOfFuel | stuck _ => simp [he] at h
    | done pe =>
      rw [evalExpr_mono hle ct φ Δ entry ρ σ e he]
      simpa [he] using h
  | assign lhs rhs =>
    unfold evalCmd at h ⊢
    cases hr : evalExpr fuel₁ ct φ Δ entry ρ σ rhs with
    | outOfFuel | stuck _ => simp [hr] at h
    | done pr =>
      rcases pr with ⟨o₂, σ₁⟩
      rw [evalExpr_mono hle ct φ Δ entry ρ σ rhs hr]
      simp only [hr] at h
      cases o₂ with
      | err _ => exact h
      | res r₂ =>
        cases hrd : rd σ₁ r₂ with
        | err _ => simp only [hrd] at h ⊢; exact h
        | stuck => simp [hrd] at h
        | ok v =>
          simp only [hrd] at h ⊢
          cases hl : evalExpr fuel₁ ct φ Δ entry ρ σ₁ lhs with
          | outOfFuel | stuck _ => simp [hl] at h
          | done pl =>
            rw [evalExpr_mono hle ct φ Δ entry ρ σ₁ lhs hl]
            simpa [hl] using h
  | delete e ι =>
    unfold evalCmd at h ⊢
    cases he : evalExpr fuel₁ ct φ Δ entry ρ σ e with
    | outOfFuel | stuck _ => simp [he] at h
    | done pe =>
      rcases pe with ⟨oe, σ₁⟩
      rw [evalExpr_mono hle ct φ Δ entry ρ σ e he]
      simp only [he] at h
      cases oe with
      | err _ => exact h
      | res r =>
        cases hrd : rd σ₁ r with
        | err _ => simp only [hrd] at h ⊢; exact h
        | stuck => simp [hrd] at h
        | ok v =>
          simp only [hrd] at h ⊢
          cases v with
          | ptr ℓ =>
            cases hlk : Store.lookup σ₁ ℓ with
            | none => simpa [hlk] using h
            | some sv =>
              simp only [hlk] at h ⊢
              cases sv with
              | obj D₀ D ph fs =>
                cases ph with
                | live =>
                  cases hΔ : Δ (entry.sig, ι) with
                  | none => simp [hΔ] at h
                  | some res =>
                    simp only [hΔ] at h ⊢
                    cases res with
                    | deleteCls S =>
                      by_cases hcond : (ct.vdtor S || D₀ == S) = true
                      · simp only [hcond, ↓reduceIte] at h ⊢
                        cases hdt : runDtors fuel₁ ct φ Δ (ct.chain D₀) ℓ
                            (Store.update σ₁ ℓ (.obj D₀ D₀ .destroying fs)) with
                        | outOfFuel | stuck _ => simp [hdt] at h
                        | done pdt =>
                          rw [runDtors_mono hle ct φ Δ (ct.chain D₀) ℓ _ hdt]
                          simpa [hdt] using h
                      · simp only [hcond] at h ⊢; exact h
                    | _ => exact h
                | constructing | destroying => exact h
              | _ => exact h
          | _ => exact h
termination_by (fuel₁, 1, sizeOf c)

/-- Fuel monotonicity for {name}`CoreCpp.Bare.Eval.evalWhile`. -/
theorem evalWhile_mono {fuel₁ fuel₂ : Nat} (hle : fuel₁ ≤ fuel₂)
    (ct : ClassTable) (φ : FunTable) (Δ : Delta)
    (entry : FunEntry) (ρ : Env) (σ : Store) (condExpr : Expr) (body : List Cmd)
    {res : Ctrl × Env × Store × List Loc}
    (h : evalWhile fuel₁ ct φ Δ entry ρ σ condExpr body = .done res) :
    evalWhile fuel₂ ct φ Δ entry ρ σ condExpr body = .done res := by
  unfold evalWhile at h ⊢
  cases hc : evalExpr fuel₁ ct φ Δ entry ρ σ condExpr with
  | outOfFuel | stuck _ => simp [hc] at h
  | done pc =>
    rcases pc with ⟨oc, σ₁⟩
    rw [evalExpr_mono hle ct φ Δ entry ρ σ condExpr hc]
    simp only [hc] at h
    cases oc with
    | err _ => exact h
    | res rc =>
      cases hrd : rd σ₁ rc with
      | err _ => simp only [hrd] at h ⊢; exact h
      | stuck => simp [hrd] at h
      | ok vc =>
        simp only [hrd] at h ⊢
        cases vc with
        | bool b =>
          cases b with
          | false => exact h
          | true =>
            cases hb : evalCmds fuel₁ ct φ Δ entry ρ σ₁ body with
            | outOfFuel | stuck _ => simp [hb] at h
            | done pb =>
              rcases pb with ⟨ctrl₂, ρ₂, σ₂, L₂⟩
              rw [evalCmds_mono hle ct φ Δ entry ρ σ₁ body hb]
              simp only [hb] at h
              cases ctrl₂ with
              | ret _ | err _ => exact h
              | normal =>
                cases fuel₁ with
                | zero => simp at h
                | succ fuel₁' =>
                  cases fuel₂ with
                  | zero => omega
                  | succ fuel₂' =>
                    exact evalWhile_mono (Nat.le_of_succ_le_succ hle) ct φ Δ entry ρ
                      (Store.free σ₂ L₂) condExpr body h
        | _ => exact h
termination_by (fuel₁, 1, sizeOf condExpr + sizeOf body)
decreasing_by
  all_goals
    simp_wf
    first
    | exact Prod.Lex.right _ (Prod.Lex.right _ (Nat.lt_add_of_pos_right (sizeOf_list_pos body)))
    | exact Prod.Lex.right _ (Prod.Lex.right _ (Nat.lt_add_of_pos_left (sizeOf_expr_pos condExpr)))
    | exact Prod.Lex.left _ _ (by omega)

/-- Fuel monotonicity for {name}`CoreCpp.Bare.Eval.evalCmds`. -/
theorem evalCmds_mono {fuel₁ fuel₂ : Nat} (hle : fuel₁ ≤ fuel₂)
    (ct : ClassTable) (φ : FunTable) (Δ : Delta)
    (entry : FunEntry) (ρ : Env) (σ : Store) (cs : List Cmd)
    {res : Ctrl × Env × Store × List Loc}
    (h : evalCmds fuel₁ ct φ Δ entry ρ σ cs = .done res) :
    evalCmds fuel₂ ct φ Δ entry ρ σ cs = .done res := by
  cases cs with
  | nil => simpa [evalCmds] using h
  | cons c cs' =>
    unfold evalCmds at h ⊢
    cases hc : evalCmd fuel₁ ct φ Δ entry ρ σ c with
    | outOfFuel | stuck _ => simp [hc] at h
    | done pc =>
      rcases pc with ⟨ctrl₁, ρ₁, σ₁, L₁⟩
      rw [evalCmd_mono hle ct φ Δ entry ρ σ c hc]
      simp only [hc] at h
      cases ctrl₁ with
      | ret _ | err _ => exact h
      | normal =>
        dsimp only at h ⊢
        cases hcs : evalCmds fuel₁ ct φ Δ entry ρ₁ σ₁ cs' with
        | outOfFuel | stuck _ => simp [hcs] at h
        | done pcs =>
          rw [evalCmds_mono hle ct φ Δ entry ρ₁ σ₁ cs' hcs]
          simpa [hcs] using h
termination_by (fuel₁, 1, sizeOf cs)

/-- Fuel monotonicity for {name}`CoreCpp.Bare.Eval.runCtors`. -/
theorem runCtors_mono {fuel₁ fuel₂ : Nat} (hle : fuel₁ ≤ fuel₂)
    (ct : ClassTable) (φ : FunTable) (Δ : Delta)
    (clsList : List ClassKey) (dCtorPs : List ParamTy) (ℓ : Loc) (args : List Result)
    (σ : Store) {res : Outcome × Store}
    (h : runCtors fuel₁ ct φ Δ clsList dCtorPs ℓ args σ = .done res) :
    runCtors fuel₂ ct φ Δ clsList dCtorPs ℓ args σ = .done res := by
  cases clsList with
  | nil => simp [runCtors] at h
  | cons C rest =>
    cases rest with
    | nil =>
      unfold runCtors at h ⊢
      cases hlk : Store.lookup σ ℓ with
      | none => simp [hlk] at h
      | some sv =>
        simp only [hlk] at h ⊢
        cases sv with
        | obj D₀ D' ph fs =>
          cases ph with
          | constructing =>
            exact invoke_mono hle ct φ Δ (.ctor C dCtorPs) (some ℓ) args _ h
          | _ => simp at h
        | _ => simp at h
    | cons C' tail =>
      unfold runCtors at h ⊢
      cases hlk : Store.lookup σ ℓ with
      | none => simp [hlk] at h
      | some sv =>
        simp only [hlk] at h ⊢
        cases sv with
        | obj D₀ D' ph fs =>
          cases ph with
          | constructing =>
            dsimp only at h ⊢
            cases hinv : invoke fuel₁ ct φ Δ (.ctor C []) (some ℓ) []
                (Store.update σ ℓ (.obj D₀ C .constructing fs)) with
            | outOfFuel | stuck _ => simp [hinv] at h
            | done pinv =>
              rcases pinv with ⟨oi, σ₂⟩
              rw [invoke_mono hle ct φ Δ (.ctor C []) (some ℓ) [] _ hinv]
              simp only [hinv] at h
              cases oi with
              | err _ => exact h
              | res _ =>
                dsimp only at h ⊢
                exact runCtors_mono hle ct φ Δ (C' :: tail) dCtorPs ℓ args σ₂ h
          | _ => simp at h
        | _ => simp at h
termination_by (fuel₁, 0, clsList.length + 1)

/-- Fuel monotonicity for {name}`CoreCpp.Bare.Eval.runDtors`. -/
theorem runDtors_mono {fuel₁ fuel₂ : Nat} (hle : fuel₁ ≤ fuel₂)
    (ct : ClassTable) (φ : FunTable) (Δ : Delta)
    (clsList : List ClassKey) (ℓ : Loc) (σ : Store) {res : Outcome × Store}
    (h : runDtors fuel₁ ct φ Δ clsList ℓ σ = .done res) :
    runDtors fuel₂ ct φ Δ clsList ℓ σ = .done res := by
  cases clsList with
  | nil => simpa [runDtors] using h
  | cons C rest =>
    unfold runDtors at h ⊢
    cases hlk : Store.lookup σ ℓ with
    | none => simp [hlk] at h
    | some sv =>
      simp only [hlk] at h ⊢
      cases sv with
      | obj D₀ D' ph fs =>
        cases ph with
        | destroying =>
          dsimp only at h ⊢
          cases hinv : invoke fuel₁ ct φ Δ (.dtor C) (some ℓ) []
              (Store.update σ ℓ (.obj D₀ C .destroying fs)) with
          | outOfFuel | stuck _ => simp [hinv] at h
          | done pinv =>
            rcases pinv with ⟨oi, σ₂⟩
            rw [invoke_mono hle ct φ Δ (.dtor C) (some ℓ) [] _ hinv]
            simp only [hinv] at h
            cases oi with
            | err _ => exact h
            | res _ =>
              dsimp only at h ⊢
              exact runDtors_mono hle ct φ Δ rest ℓ σ₂ h
        | _ => simp at h
      | _ => simp at h
termination_by (fuel₁, 0, clsList.length + 1)

/-- Fuel monotonicity for {name}`CoreCpp.Bare.Eval.invoke`. -/
theorem invoke_mono {fuel₁ fuel₂ : Nat} (hle : fuel₁ ≤ fuel₂)
    (ct : ClassTable) (φ : FunTable) (Δ : Delta)
    (sig : Sig) (recv? : Option Loc) (args : List Result) (σ : Store)
    {res : Outcome × Store}
    (h : invoke fuel₁ ct φ Δ sig recv? args σ = .done res) :
    invoke fuel₂ ct φ Δ sig recv? args σ = .done res := by
  unfold invoke at h ⊢
  cases hφ : φ.lookup sig with
  | none => simp [hφ] at h
  | some fe =>
    simp only [hφ] at h ⊢
    cases recv? with
    | none =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
      cases hb : bind σ none fe.params args with
      | none => simp [hb] at h
      | some triple =>
        rcases triple with ⟨ρ, σ₀, L⟩
        simp only [hb] at h ⊢
        cases fuel₁ with
        | zero => simp at h
        | succ fuel₁' =>
          cases fuel₂ with
          | zero => omega
          | succ fuel₂' =>
            dsimp only at h ⊢
            cases hcs : evalCmds fuel₁' ct φ Δ fe ρ σ₀ fe.body with
            | outOfFuel | stuck _ => simp [hcs] at h
            | done pcs =>
              rw [evalCmds_mono (Nat.le_of_succ_le_succ hle) ct φ Δ fe ρ σ₀ fe.body hcs]
              simpa [hcs] using h
    | some ℓₜ =>
      cases hobj : hasObjBool σ ℓₜ with
      | false => simpa [hobj] using h
      | true =>
        simp only [hobj, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases hb : bind σ (some ℓₜ) fe.params args with
        | none => simp [hb] at h
        | some triple =>
          rcases triple with ⟨ρ, σ₀, L⟩
          simp only [hb] at h ⊢
          cases fuel₁ with
          | zero => simp at h
          | succ fuel₁' =>
            cases fuel₂ with
            | zero => omega
            | succ fuel₂' =>
              dsimp only at h ⊢
              cases hcs : evalCmds fuel₁' ct φ Δ fe ρ σ₀ fe.body with
              | outOfFuel | stuck _ => simp [hcs] at h
              | done pcs =>
                rw [evalCmds_mono (Nat.le_of_succ_le_succ hle) ct φ Δ fe ρ σ₀ fe.body hcs]
                simpa [hcs] using h
termination_by (fuel₁, 0, 0)

end

/-! ## Completeness of relational dynamic judgments -/

private theorem not_hasObj_cases {σ : Store} {ℓ : Loc} (h : ¬ hasObj σ ℓ) :
    Store.lookup σ ℓ = none ∨
    (∃ v, Store.lookup σ ℓ = some (.val v)) ∨
    Store.lookup σ ℓ = some .uninit ∨
    (∃ elems, Store.lookup σ ℓ = some (.arr elems)) := by
  cases hlk : Store.lookup σ ℓ with
  | none => exact Or.inl rfl
  | some sv =>
    cases sv with
    | val v => exact Or.inr (Or.inl ⟨v, rfl⟩)
    | uninit => exact Or.inr (Or.inr (Or.inl rfl))
    | arr elems => exact Or.inr (Or.inr (Or.inr ⟨elems, rfl⟩))
    | obj D₀ D ph fs => exact absurd ⟨D₀, D, ph, fs, hlk⟩ h

set_option maxHeartbeats 2000000 in
mutual

/-- Completeness of {name}`CoreCpp.Bare.Eval.evalExpr`. -/
theorem evalExpr_complete {ct : ClassTable} {φ : FunTable} {Δ : Delta}
    {entry : FunEntry} {ρ : Env} {σ : Store} {e : Expr} {o : Outcome} {σ' : Store}
    (h : EvalExpr ct φ Δ entry ρ σ e o σ') :
    ∃ fuel, evalExpr fuel ct φ Δ entry ρ σ e = .done (o, σ') := by
  match h with
  | .intLit => exact ⟨0, by simp [evalExpr]⟩
  | .boolLit => exact ⟨0, by simp [evalExpr]⟩
  | .nullptr => exact ⟨0, by simp [evalExpr]⟩
  | .var hl => exact ⟨0, by simp [evalExpr, hl]⟩
  | .thisVal ht hrd => exact ⟨0, by simp [evalExpr, ht, hrd]⟩
  | .thisErr ht hrd => exact ⟨0, by simp [evalExpr, ht, hrd]⟩
  | .unopVal he hrd hop =>
    obtain ⟨f, hf⟩ := evalExpr_complete he
    exact ⟨f, by simp [evalExpr, hf, hrd, hop]⟩
  | .unopErrE he =>
    obtain ⟨f, hf⟩ := evalExpr_complete he
    exact ⟨f, by simp [evalExpr, hf]⟩
  | .unopErrRd he hrd =>
    obtain ⟨f, hf⟩ := evalExpr_complete he
    exact ⟨f, by simp [evalExpr, hf, hrd]⟩
  | .unopErrOp he hrd hop =>
    obtain ⟨f, hf⟩ := evalExpr_complete he
    exact ⟨f, by simp [evalExpr, hf, hrd, hop]⟩
  | .binopBuiltinVal hΔ he₁ hrd₁ he₂ hrd₂ hop =>
    obtain ⟨f₁, hf₁⟩ := evalExpr_complete he₁
    obtain ⟨f₂, hf₂⟩ := evalExpr_complete he₂
    refine ⟨max f₁ f₂, ?_⟩
    simp [evalExpr, hΔ, evalExpr_mono (Nat.le_max_left f₁ f₂) _ _ _ _ _ _ _ hf₁, hrd₁,
      evalExpr_mono (Nat.le_max_right f₁ f₂) _ _ _ _ _ _ _ hf₂, hrd₂, hop]
  | .binopBuiltinErr1 hΔ he₁ =>
    obtain ⟨f₁, hf₁⟩ := evalExpr_complete he₁
    exact ⟨f₁, by simp [evalExpr, hΔ, hf₁]⟩
  | .binopBuiltinErrRd1 hΔ he₁ hrd₁ =>
    obtain ⟨f₁, hf₁⟩ := evalExpr_complete he₁
    exact ⟨f₁, by simp [evalExpr, hΔ, hf₁, hrd₁]⟩
  | .binopBuiltinErr2 hΔ he₁ hrd₁ he₂ =>
    obtain ⟨f₁, hf₁⟩ := evalExpr_complete he₁
    obtain ⟨f₂, hf₂⟩ := evalExpr_complete he₂
    refine ⟨max f₁ f₂, ?_⟩
    simp [evalExpr, hΔ, evalExpr_mono (Nat.le_max_left f₁ f₂) _ _ _ _ _ _ _ hf₁, hrd₁,
      evalExpr_mono (Nat.le_max_right f₁ f₂) _ _ _ _ _ _ _ hf₂]
  | .binopBuiltinErrRd2 hΔ he₁ hrd₁ he₂ hrd₂ =>
    obtain ⟨f₁, hf₁⟩ := evalExpr_complete he₁
    obtain ⟨f₂, hf₂⟩ := evalExpr_complete he₂
    refine ⟨max f₁ f₂, ?_⟩
    simp [evalExpr, hΔ, evalExpr_mono (Nat.le_max_left f₁ f₂) _ _ _ _ _ _ _ hf₁, hrd₁,
      evalExpr_mono (Nat.le_max_right f₁ f₂) _ _ _ _ _ _ _ hf₂, hrd₂]
  | .binopBuiltinErrOp hΔ he₁ hrd₁ he₂ hrd₂ hop =>
    obtain ⟨f₁, hf₁⟩ := evalExpr_complete he₁
    obtain ⟨f₂, hf₂⟩ := evalExpr_complete he₂
    refine ⟨max f₁ f₂, ?_⟩
    simp [evalExpr, hΔ, evalExpr_mono (Nat.le_max_left f₁ f₂) _ _ _ _ _ _ _ hf₁, hrd₁,
      evalExpr_mono (Nat.le_max_right f₁ f₂) _ _ _ _ _ _ _ hf₂, hrd₂, hop]
  | .binopMemberOk hΔ hφ hp he₁ he₂ had hobj hch hinv =>
    obtain ⟨f₁, hf₁⟩ := evalExpr_complete he₁
    obtain ⟨f₂, hf₂⟩ := evalExpr_complete he₂
    obtain ⟨f₃, hf₃⟩ := invoke_complete hinv
    refine ⟨max f₁ (max f₂ f₃), ?_⟩
    have h1 := evalExpr_mono (Nat.le_max_left f₁ (max f₂ f₃)) _ _ _ _ _ _ _ hf₁
    have h2 := evalExpr_mono (Nat.le_trans (Nat.le_max_left f₂ f₃) (Nat.le_max_right f₁ (max f₂ f₃))) _ _ _ _ _ _ _ hf₂
    have h3 := invoke_mono (Nat.le_trans (Nat.le_max_right f₂ f₃) (Nat.le_max_right f₁ (max f₂ f₃))) _ _ _ _ _ _ _ hf₃
    simp [evalExpr, hΔ, hφ, hp, h1, h2, had, hobj, hch, h3]
  | .binopMemberErr1 hΔ hφ hp he₁ =>
    obtain ⟨f₁, hf₁⟩ := evalExpr_complete he₁
    exact ⟨f₁, by simp [evalExpr, hΔ, hφ, hp, hf₁]⟩
  | .binopMemberErr2 hΔ hφ hp he₁ he₂ =>
    obtain ⟨f₁, hf₁⟩ := evalExpr_complete he₁
    obtain ⟨f₂, hf₂⟩ := evalExpr_complete he₂
    refine ⟨max f₁ f₂, ?_⟩
    simp [evalExpr, hΔ, hφ, hp, evalExpr_mono (Nat.le_max_left f₁ f₂) _ _ _ _ _ _ _ hf₁,
      evalExpr_mono (Nat.le_max_right f₁ f₂) _ _ _ _ _ _ _ hf₂]
  | .binopMemberErrArg hΔ hφ hp he₁ he₂ had =>
    obtain ⟨f₁, hf₁⟩ := evalExpr_complete he₁
    obtain ⟨f₂, hf₂⟩ := evalExpr_complete he₂
    refine ⟨max f₁ f₂, ?_⟩
    simp [evalExpr, hΔ, hφ, hp, evalExpr_mono (Nat.le_max_left f₁ f₂) _ _ _ _ _ _ _ hf₁,
      evalExpr_mono (Nat.le_max_right f₁ f₂) _ _ _ _ _ _ _ hf₂, had]
  | .binopMemberNotObj hΔ hφ hp he₁ he₂ had hnot =>
    obtain ⟨f₁, hf₁⟩ := evalExpr_complete he₁
    obtain ⟨f₂, hf₂⟩ := evalExpr_complete he₂
    refine ⟨max f₁ f₂, ?_⟩
    have h1 := evalExpr_mono (Nat.le_max_left f₁ f₂) _ _ _ _ _ _ _ hf₁
    have h2 := evalExpr_mono (Nat.le_max_right f₁ f₂) _ _ _ _ _ _ _ hf₂
    rcases not_hasObj_cases hnot with hlk | ⟨v, hlk⟩ | hlk | ⟨elems, hlk⟩ <;>
      simp [evalExpr, hΔ, hφ, hp, h1, h2, had, hlk]
  | .binopMemberCdtor hΔ hφ hp he₁ he₂ had hobj hnot =>
    obtain ⟨f₁, hf₁⟩ := evalExpr_complete he₁
    obtain ⟨f₂, hf₂⟩ := evalExpr_complete he₂
    refine ⟨max f₁ f₂, ?_⟩
    simp [evalExpr, hΔ, hφ, hp, evalExpr_mono (Nat.le_max_left f₁ f₂) _ _ _ _ _ _ _ hf₁,
      evalExpr_mono (Nat.le_max_right f₁ f₂) _ _ _ _ _ _ _ hf₂, had, hobj, hnot]
  | .andFalse he₁ hrd₁ =>
    obtain ⟨f₁, hf₁⟩ := evalExpr_complete he₁
    exact ⟨f₁, by simp [evalExpr, hf₁, hrd₁]⟩
  | .andTrue he₁ hrd₁ he₂ hrd₂ =>
    obtain ⟨f₁, hf₁⟩ := evalExpr_complete he₁
    obtain ⟨f₂, hf₂⟩ := evalExpr_complete he₂
    refine ⟨max f₁ f₂, ?_⟩
    simp [evalExpr, evalExpr_mono (Nat.le_max_left f₁ f₂) _ _ _ _ _ _ _ hf₁, hrd₁,
      evalExpr_mono (Nat.le_max_right f₁ f₂) _ _ _ _ _ _ _ hf₂, hrd₂]
  | .andErr1 he₁ =>
    obtain ⟨f₁, hf₁⟩ := evalExpr_complete he₁
    exact ⟨f₁, by simp [evalExpr, hf₁]⟩
  | .andErrRd1 he₁ hrd₁ =>
    obtain ⟨f₁, hf₁⟩ := evalExpr_complete he₁
    exact ⟨f₁, by simp [evalExpr, hf₁, hrd₁]⟩
  | .andErr2 he₁ hrd₁ he₂ =>
    obtain ⟨f₁, hf₁⟩ := evalExpr_complete he₁
    obtain ⟨f₂, hf₂⟩ := evalExpr_complete he₂
    refine ⟨max f₁ f₂, ?_⟩
    simp [evalExpr, evalExpr_mono (Nat.le_max_left f₁ f₂) _ _ _ _ _ _ _ hf₁, hrd₁,
      evalExpr_mono (Nat.le_max_right f₁ f₂) _ _ _ _ _ _ _ hf₂]
  | .andErrRd2 he₁ hrd₁ he₂ hrd₂ =>
    obtain ⟨f₁, hf₁⟩ := evalExpr_complete he₁
    obtain ⟨f₂, hf₂⟩ := evalExpr_complete he₂
    refine ⟨max f₁ f₂, ?_⟩
    simp [evalExpr, evalExpr_mono (Nat.le_max_left f₁ f₂) _ _ _ _ _ _ _ hf₁, hrd₁,
      evalExpr_mono (Nat.le_max_right f₁ f₂) _ _ _ _ _ _ _ hf₂, hrd₂]
  | .orTrue he₁ hrd₁ =>
    obtain ⟨f₁, hf₁⟩ := evalExpr_complete he₁
    exact ⟨f₁, by simp [evalExpr, hf₁, hrd₁]⟩
  | .orFalse he₁ hrd₁ he₂ hrd₂ =>
    obtain ⟨f₁, hf₁⟩ := evalExpr_complete he₁
    obtain ⟨f₂, hf₂⟩ := evalExpr_complete he₂
    refine ⟨max f₁ f₂, ?_⟩
    simp [evalExpr, evalExpr_mono (Nat.le_max_left f₁ f₂) _ _ _ _ _ _ _ hf₁, hrd₁,
      evalExpr_mono (Nat.le_max_right f₁ f₂) _ _ _ _ _ _ _ hf₂, hrd₂]
  | .orErr1 he₁ =>
    obtain ⟨f₁, hf₁⟩ := evalExpr_complete he₁
    exact ⟨f₁, by simp [evalExpr, hf₁]⟩
  | .orErrRd1 he₁ hrd₁ =>
    obtain ⟨f₁, hf₁⟩ := evalExpr_complete he₁
    exact ⟨f₁, by simp [evalExpr, hf₁, hrd₁]⟩
  | .orErr2 he₁ hrd₁ he₂ =>
    obtain ⟨f₁, hf₁⟩ := evalExpr_complete he₁
    obtain ⟨f₂, hf₂⟩ := evalExpr_complete he₂
    refine ⟨max f₁ f₂, ?_⟩
    simp [evalExpr, evalExpr_mono (Nat.le_max_left f₁ f₂) _ _ _ _ _ _ _ hf₁, hrd₁,
      evalExpr_mono (Nat.le_max_right f₁ f₂) _ _ _ _ _ _ _ hf₂]
  | .orErrRd2 he₁ hrd₁ he₂ hrd₂ =>
    obtain ⟨f₁, hf₁⟩ := evalExpr_complete he₁
    obtain ⟨f₂, hf₂⟩ := evalExpr_complete he₂
    refine ⟨max f₁ f₂, ?_⟩
    simp [evalExpr, evalExpr_mono (Nat.le_max_left f₁ f₂) _ _ _ _ _ _ _ hf₁, hrd₁,
      evalExpr_mono (Nat.le_max_right f₁ f₂) _ _ _ _ _ _ _ hf₂, hrd₂]
  | .condLval (b := b) hc hrdc hb hΔ =>
    obtain ⟨f₁, hf₁⟩ := evalExpr_complete hc
    obtain ⟨f₂, hf₂⟩ := evalExpr_complete hb
    refine ⟨max f₁ f₂, ?_⟩
    have h1 := evalExpr_mono (Nat.le_max_left f₁ f₂) _ _ _ _ _ _ _ hf₁
    have h2 := evalExpr_mono (Nat.le_max_right f₁ f₂) _ _ _ _ _ _ _ hf₂
    cases b <;> (simp only [↓reduceIte, Bool.false_eq_true] at h2; simp [evalExpr, h1, hrdc, h2, hΔ])
  | .condPrval (b := b) hc hrdc hb hΔ hrdb =>
    obtain ⟨f₁, hf₁⟩ := evalExpr_complete hc
    obtain ⟨f₂, hf₂⟩ := evalExpr_complete hb
    refine ⟨max f₁ f₂, ?_⟩
    have h1 := evalExpr_mono (Nat.le_max_left f₁ f₂) _ _ _ _ _ _ _ hf₁
    have h2 := evalExpr_mono (Nat.le_max_right f₁ f₂) _ _ _ _ _ _ _ hf₂
    cases b <;> (simp only [↓reduceIte, Bool.false_eq_true] at h2; simp [evalExpr, h1, hrdc, h2, hΔ, hrdb])
  | .condErrC hc =>
    obtain ⟨f₁, hf₁⟩ := evalExpr_complete hc
    exact ⟨f₁, by simp [evalExpr, hf₁]⟩
  | .condErrRdC hc hrdc =>
    obtain ⟨f₁, hf₁⟩ := evalExpr_complete hc
    exact ⟨f₁, by simp [evalExpr, hf₁, hrdc]⟩
  | .condErrBranch (b := b) hc hrdc hb =>
    obtain ⟨f₁, hf₁⟩ := evalExpr_complete hc
    obtain ⟨f₂, hf₂⟩ := evalExpr_complete hb
    refine ⟨max f₁ f₂, ?_⟩
    have h1 := evalExpr_mono (Nat.le_max_left f₁ f₂) _ _ _ _ _ _ _ hf₁
    have h2 := evalExpr_mono (Nat.le_max_right f₁ f₂) _ _ _ _ _ _ _ hf₂
    cases b <;> (simp only [↓reduceIte, Bool.false_eq_true] at h2; simp [evalExpr, h1, hrdc, h2])
  | .condErrRdBranch (b := b) hc hrdc hb hΔ hrdb =>
    obtain ⟨f₁, hf₁⟩ := evalExpr_complete hc
    obtain ⟨f₂, hf₂⟩ := evalExpr_complete hb
    refine ⟨max f₁ f₂, ?_⟩
    have h1 := evalExpr_mono (Nat.le_max_left f₁ f₂) _ _ _ _ _ _ _ hf₁
    have h2 := evalExpr_mono (Nat.le_max_right f₁ f₂) _ _ _ _ _ _ _ hf₂
    cases b <;> (simp only [↓reduceIte, Bool.false_eq_true] at h2; simp [evalExpr, h1, hrdc, h2, hΔ, hrdb])
  | .callOk hΔ hφ ha hinv =>
    obtain ⟨f₁, hf₁⟩ := evalArgs_complete ha
    obtain ⟨f₂, hf₂⟩ := invoke_complete hinv
    refine ⟨max f₁ f₂, ?_⟩
    simp [evalExpr, hΔ, hφ, evalArgs_mono (Nat.le_max_left f₁ f₂) _ _ _ _ _ _ _ _ hf₁,
      invoke_mono (Nat.le_max_right f₁ f₂) _ _ _ _ _ _ _ hf₂]
  | .callErrArgs hΔ hφ ha =>
    obtain ⟨f₁, hf₁⟩ := evalArgs_complete ha
    exact ⟨f₁, by simp [evalExpr, hΔ, hφ, hf₁]⟩
  | .methodCallStatic hΔ hφ hr ha hobj hch hinv =>
    obtain ⟨f₁, hf₁⟩ := evalExpr_complete hr
    obtain ⟨f₂, hf₂⟩ := evalArgs_complete ha
    obtain ⟨f₃, hf₃⟩ := invoke_complete hinv
    refine ⟨max f₁ (max f₂ f₃), ?_⟩
    have h1 := evalExpr_mono (Nat.le_max_left f₁ (max f₂ f₃)) _ _ _ _ _ _ _ hf₁
    have h2 := evalArgs_mono (Nat.le_trans (Nat.le_max_left f₂ f₃) (Nat.le_max_right f₁ (max f₂ f₃))) _ _ _ _ _ _ _ _ hf₂
    have h3 := invoke_mono (Nat.le_trans (Nat.le_max_right f₂ f₃) (Nat.le_max_right f₁ (max f₂ f₃))) _ _ _ _ _ _ _ hf₃
    simp [evalExpr, hΔ, decodeMethodRes, hφ, h1, h2, hobj, hch, h3]
  | .methodCallVirtual hΔ hφ hr ha hobj hch hfo hinv =>
    obtain ⟨f₁, hf₁⟩ := evalExpr_complete hr
    obtain ⟨f₂, hf₂⟩ := evalArgs_complete ha
    obtain ⟨f₃, hf₃⟩ := invoke_complete hinv
    refine ⟨max f₁ (max f₂ f₃), ?_⟩
    have h1 := evalExpr_mono (Nat.le_max_left f₁ (max f₂ f₃)) _ _ _ _ _ _ _ hf₁
    have h2 := evalArgs_mono (Nat.le_trans (Nat.le_max_left f₂ f₃) (Nat.le_max_right f₁ (max f₂ f₃))) _ _ _ _ _ _ _ _ hf₂
    have h3 := invoke_mono (Nat.le_trans (Nat.le_max_right f₂ f₃) (Nat.le_max_right f₁ (max f₂ f₃))) _ _ _ _ _ _ _ hf₃
    simp [evalExpr, hΔ, decodeMethodRes, hφ, h1, h2, hobj, hch, hfo, h3]
  | .methodCallErrRecv hΔ hdec hφ hr =>
    obtain ⟨f₁, hf₁⟩ := evalExpr_complete hr
    exact ⟨f₁, by simp [evalExpr, hΔ, hdec, hφ, hf₁]⟩
  | .methodCallErrArgs hΔ hdec hφ hr ha =>
    obtain ⟨f₁, hf₁⟩ := evalExpr_complete hr
    obtain ⟨f₂, hf₂⟩ := evalArgs_complete ha
    refine ⟨max f₁ f₂, ?_⟩
    simp [evalExpr, hΔ, hdec, hφ, evalExpr_mono (Nat.le_max_left f₁ f₂) _ _ _ _ _ _ _ hf₁,
      evalArgs_mono (Nat.le_max_right f₁ f₂) _ _ _ _ _ _ _ _ hf₂]
  | .methodCallNotObj hΔ hdec hφ hr ha hnot =>
    obtain ⟨f₁, hf₁⟩ := evalExpr_complete hr
    obtain ⟨f₂, hf₂⟩ := evalArgs_complete ha
    refine ⟨max f₁ f₂, ?_⟩
    have h1 := evalExpr_mono (Nat.le_max_left f₁ f₂) _ _ _ _ _ _ _ hf₁
    have h2 := evalArgs_mono (Nat.le_max_right f₁ f₂) _ _ _ _ _ _ _ _ hf₂
    rcases not_hasObj_cases hnot with hlk | ⟨v, hlk⟩ | hlk | ⟨elems, hlk⟩ <;>
      simp [evalExpr, hΔ, hdec, hφ, h1, h2, hlk]
  | .methodCallCdtor hΔ hdec hφ hr ha hobj hnot =>
    obtain ⟨f₁, hf₁⟩ := evalExpr_complete hr
    obtain ⟨f₂, hf₂⟩ := evalArgs_complete ha
    refine ⟨max f₁ f₂, ?_⟩
    simp [evalExpr, hΔ, hdec, hφ, evalExpr_mono (Nat.le_max_left f₁ f₂) _ _ _ _ _ _ _ hf₁,
      evalArgs_mono (Nat.le_max_right f₁ f₂) _ _ _ _ _ _ _ _ hf₂, hobj, hnot]
  | .fieldOk he hobj hmem hfl =>
    obtain ⟨f₁, hf₁⟩ := evalExpr_complete he
    exact ⟨f₁, by simp [evalExpr, hf₁, hobj, hmem, hfl]⟩
  | .fieldErrE he =>
    obtain ⟨f₁, hf₁⟩ := evalExpr_complete he
    exact ⟨f₁, by simp [evalExpr, hf₁]⟩
  | .fieldNotObj he hnot =>
    obtain ⟨f₁, hf₁⟩ := evalExpr_complete he
    refine ⟨f₁, ?_⟩
    rcases not_hasObj_cases hnot with hlk | ⟨v, hlk⟩ | hlk | ⟨elems, hlk⟩ <;>
      simp [evalExpr, hf₁, hlk]
  | .fieldCdtor he hobj hnot =>
    obtain ⟨f₁, hf₁⟩ := evalExpr_complete he
    exact ⟨f₁, by simp [evalExpr, hf₁, hobj, hnot]⟩
  | .derefObj he hrd hobj =>
    obtain ⟨f₁, hf₁⟩ := evalExpr_complete he
    exact ⟨f₁, by simp [evalExpr, hf₁, hrd, hobj]⟩
  | .derefArr he hrd harr h0 =>
    obtain ⟨f₁, hf₁⟩ := evalExpr_complete he
    exact ⟨f₁, by simp [evalExpr, hf₁, hrd, harr, h0]⟩
  | .derefEmptyArr he hrd harr h0 =>
    obtain ⟨f₁, hf₁⟩ := evalExpr_complete he
    exact ⟨f₁, by simp [evalExpr, hf₁, hrd, harr, h0]⟩
  | .derefNull he hrd =>
    obtain ⟨f₁, hf₁⟩ := evalExpr_complete he
    exact ⟨f₁, by simp [evalExpr, hf₁, hrd]⟩
  | .derefDangling he hrd hlk =>
    obtain ⟨f₁, hf₁⟩ := evalExpr_complete he
    exact ⟨f₁, by simp [evalExpr, hf₁, hrd, hlk]⟩
  | .derefErrE he =>
    obtain ⟨f₁, hf₁⟩ := evalExpr_complete he
    exact ⟨f₁, by simp [evalExpr, hf₁]⟩
  | .derefErrRd he hrd =>
    obtain ⟨f₁, hf₁⟩ := evalExpr_complete he
    exact ⟨f₁, by simp [evalExpr, hf₁, hrd]⟩
  | .indexBuiltinOk hlo hhi hΔ he₁ hrd₁ he₂ hrd₂ harr =>
    obtain ⟨f₁, hf₁⟩ := evalExpr_complete he₁
    obtain ⟨f₂, hf₂⟩ := evalExpr_complete he₂
    refine ⟨max f₁ f₂, ?_⟩
    have hb := And.intro hlo hhi
    simp [evalExpr, hΔ, evalExpr_mono (Nat.le_max_left f₁ f₂) _ _ _ _ _ _ _ hf₁, hrd₁,
      evalExpr_mono (Nat.le_max_right f₁ f₂) _ _ _ _ _ _ _ hf₂, hrd₂, harr, hb]
  | .indexBuiltinOOB hΔ he₁ hrd₁ he₂ hrd₂ harr hnot =>
    obtain ⟨f₁, hf₁⟩ := evalExpr_complete he₁
    obtain ⟨f₂, hf₂⟩ := evalExpr_complete he₂
    refine ⟨max f₁ f₂, ?_⟩
    simp [evalExpr, hΔ, evalExpr_mono (Nat.le_max_left f₁ f₂) _ _ _ _ _ _ _ hf₁, hrd₁,
      evalExpr_mono (Nat.le_max_right f₁ f₂) _ _ _ _ _ _ _ hf₂, hrd₂, harr, hnot]
  | .indexBuiltinNull hΔ he₁ hrd₁ he₂ hrd₂ =>
    obtain ⟨f₁, hf₁⟩ := evalExpr_complete he₁
    obtain ⟨f₂, hf₂⟩ := evalExpr_complete he₂
    refine ⟨max f₁ f₂, ?_⟩
    simp [evalExpr, hΔ, evalExpr_mono (Nat.le_max_left f₁ f₂) _ _ _ _ _ _ _ hf₁, hrd₁,
      evalExpr_mono (Nat.le_max_right f₁ f₂) _ _ _ _ _ _ _ hf₂, hrd₂]
  | .indexBuiltinDangling hΔ he₁ hrd₁ he₂ hrd₂ hlk =>
    obtain ⟨f₁, hf₁⟩ := evalExpr_complete he₁
    obtain ⟨f₂, hf₂⟩ := evalExpr_complete he₂
    refine ⟨max f₁ f₂, ?_⟩
    simp [evalExpr, hΔ, evalExpr_mono (Nat.le_max_left f₁ f₂) _ _ _ _ _ _ _ hf₁, hrd₁,
      evalExpr_mono (Nat.le_max_right f₁ f₂) _ _ _ _ _ _ _ hf₂, hrd₂, hlk]
  | .indexBuiltinErr1 hΔ he₁ =>
    obtain ⟨f₁, hf₁⟩ := evalExpr_complete he₁
    exact ⟨f₁, by simp [evalExpr, hΔ, hf₁]⟩
  | .indexBuiltinErrRd1 hΔ he₁ hrd₁ =>
    obtain ⟨f₁, hf₁⟩ := evalExpr_complete he₁
    exact ⟨f₁, by simp [evalExpr, hΔ, hf₁, hrd₁]⟩
  | .indexBuiltinErr2 hΔ he₁ hrd₁ he₂ =>
    obtain ⟨f₁, hf₁⟩ := evalExpr_complete he₁
    obtain ⟨f₂, hf₂⟩ := evalExpr_complete he₂
    refine ⟨max f₁ f₂, ?_⟩
    simp [evalExpr, hΔ, evalExpr_mono (Nat.le_max_left f₁ f₂) _ _ _ _ _ _ _ hf₁, hrd₁,
      evalExpr_mono (Nat.le_max_right f₁ f₂) _ _ _ _ _ _ _ hf₂]
  | .indexBuiltinErrRd2 hΔ he₁ hrd₁ he₂ hrd₂ =>
    obtain ⟨f₁, hf₁⟩ := evalExpr_complete he₁
    obtain ⟨f₂, hf₂⟩ := evalExpr_complete he₂
    refine ⟨max f₁ f₂, ?_⟩
    simp [evalExpr, hΔ, evalExpr_mono (Nat.le_max_left f₁ f₂) _ _ _ _ _ _ _ hf₁, hrd₁,
      evalExpr_mono (Nat.le_max_right f₁ f₂) _ _ _ _ _ _ _ hf₂, hrd₂]
  | .indexMemberOk hΔ hφ hp he₁ he₂ had hobj hch hinv =>
    obtain ⟨f₁, hf₁⟩ := evalExpr_complete he₁
    obtain ⟨f₂, hf₂⟩ := evalExpr_complete he₂
    obtain ⟨f₃, hf₃⟩ := invoke_complete hinv
    refine ⟨max f₁ (max f₂ f₃), ?_⟩
    have h1 := evalExpr_mono (Nat.le_max_left f₁ (max f₂ f₃)) _ _ _ _ _ _ _ hf₁
    have h2 := evalExpr_mono (Nat.le_trans (Nat.le_max_left f₂ f₃) (Nat.le_max_right f₁ (max f₂ f₃))) _ _ _ _ _ _ _ hf₂
    have h3 := invoke_mono (Nat.le_trans (Nat.le_max_right f₂ f₃) (Nat.le_max_right f₁ (max f₂ f₃))) _ _ _ _ _ _ _ hf₃
    simp [evalExpr, hΔ, hφ, hp, h1, h2, had, hobj, hch, h3]
  | .indexMemberErr1 hΔ hφ hp he₁ =>
    obtain ⟨f₁, hf₁⟩ := evalExpr_complete he₁
    exact ⟨f₁, by simp [evalExpr, hΔ, hφ, hp, hf₁]⟩
  | .indexMemberErr2 hΔ hφ hp he₁ he₂ =>
    obtain ⟨f₁, hf₁⟩ := evalExpr_complete he₁
    obtain ⟨f₂, hf₂⟩ := evalExpr_complete he₂
    refine ⟨max f₁ f₂, ?_⟩
    simp [evalExpr, hΔ, hφ, hp, evalExpr_mono (Nat.le_max_left f₁ f₂) _ _ _ _ _ _ _ hf₁,
      evalExpr_mono (Nat.le_max_right f₁ f₂) _ _ _ _ _ _ _ hf₂]
  | .indexMemberErrArg hΔ hφ hp he₁ he₂ had =>
    obtain ⟨f₁, hf₁⟩ := evalExpr_complete he₁
    obtain ⟨f₂, hf₂⟩ := evalExpr_complete he₂
    refine ⟨max f₁ f₂, ?_⟩
    simp [evalExpr, hΔ, hφ, hp, evalExpr_mono (Nat.le_max_left f₁ f₂) _ _ _ _ _ _ _ hf₁,
      evalExpr_mono (Nat.le_max_right f₁ f₂) _ _ _ _ _ _ _ hf₂, had]
  | .indexMemberNotObj hΔ hφ hp he₁ he₂ had hnot =>
    obtain ⟨f₁, hf₁⟩ := evalExpr_complete he₁
    obtain ⟨f₂, hf₂⟩ := evalExpr_complete he₂
    refine ⟨max f₁ f₂, ?_⟩
    have h1 := evalExpr_mono (Nat.le_max_left f₁ f₂) _ _ _ _ _ _ _ hf₁
    have h2 := evalExpr_mono (Nat.le_max_right f₁ f₂) _ _ _ _ _ _ _ hf₂
    rcases not_hasObj_cases hnot with hlk | ⟨v, hlk⟩ | hlk | ⟨elems, hlk⟩ <;>
      simp [evalExpr, hΔ, hφ, hp, h1, h2, had, hlk]
  | .indexMemberCdtor hΔ hφ hp he₁ he₂ had hobj hnot =>
    obtain ⟨f₁, hf₁⟩ := evalExpr_complete he₁
    obtain ⟨f₂, hf₂⟩ := evalExpr_complete he₂
    refine ⟨max f₁ f₂, ?_⟩
    simp [evalExpr, hΔ, hφ, hp, evalExpr_mono (Nat.le_max_left f₁ f₂) _ _ _ _ _ _ _ hf₁,
      evalExpr_mono (Nat.le_max_right f₁ f₂) _ _ _ _ _ _ _ hf₂, had, hobj, hnot]
  | .newObjOk hΔ hc ha hch haf hal hrc =>
    obtain ⟨f₁, hf₁⟩ := evalArgs_complete ha
    obtain ⟨f₂, hf₂⟩ := runCtors_complete hrc
    refine ⟨max f₁ f₂, ?_⟩
    have h1 := evalArgs_mono (Nat.le_max_left f₁ f₂) _ _ _ _ _ _ _ _ hf₁
    have h2 := runCtors_mono (Nat.le_max_right f₁ f₂) _ _ _ _ _ _ _ _ hf₂
    simp [evalExpr, hΔ, hc, h1, hch, haf, hal, h2]
  | .newObjErrArgs hΔ hc ha =>
    obtain ⟨f₁, hf₁⟩ := evalArgs_complete ha
    exact ⟨f₁, by simp [evalExpr, hΔ, hc, hf₁]⟩
  | .newObjErrCtor hΔ hc ha hch haf hal hrc =>
    obtain ⟨f₁, hf₁⟩ := evalArgs_complete ha
    obtain ⟨f₂, hf₂⟩ := runCtors_complete hrc
    refine ⟨max f₁ f₂, ?_⟩
    have h1 := evalArgs_mono (Nat.le_max_left f₁ f₂) _ _ _ _ _ _ _ _ hf₁
    have h2 := runCtors_mono (Nat.le_max_right f₁ f₂) _ _ _ _ _ _ _ _ hf₂
    simp [evalExpr, hΔ, hc, h1, hch, haf, hal, h2]
  | .newArrOk hΔ he hrd hge hae hal =>
    obtain ⟨f₁, hf₁⟩ := evalExpr_complete he
    have hnot : ¬ (_ < (0 : Int)) := Int.not_lt.mpr hge
    exact ⟨f₁, by simp [evalExpr, hΔ, hf₁, hrd, hnot, hae, hal]⟩
  | .newArrNeg hΔ he hrd hlt =>
    obtain ⟨f₁, hf₁⟩ := evalExpr_complete he
    exact ⟨f₁, by simp [evalExpr, hΔ, hf₁, hrd, hlt]⟩
  | .newArrErrE hΔ he =>
    obtain ⟨f₁, hf₁⟩ := evalExpr_complete he
    exact ⟨f₁, by simp [evalExpr, hΔ, hf₁]⟩
  | .newArrErrRd hΔ he hrd =>
    obtain ⟨f₁, hf₁⟩ := evalExpr_complete he
    exact ⟨f₁, by simp [evalExpr, hΔ, hf₁, hrd]⟩
termination_by structural h

/-- Completeness of {name}`CoreCpp.Bare.Eval.evalArgs`. -/
theorem evalArgs_complete {ct : ClassTable} {φ : FunTable} {Δ : Delta}
    {entry : FunEntry} {ρ : Env} {σ : Store} {es : List Expr} {ps : List Param}
    {ao : ArgsOutcome} {σ' : Store}
    (h : EvalArgs ct φ Δ entry ρ σ es ps ao σ') :
    ∃ fuel, evalArgs fuel ct φ Δ entry ρ σ es ps = .done (ao, σ') := by
  match h with
  | .nil => exact ⟨0, by simp [evalArgs]⟩
  | .consOk he had hr =>
    obtain ⟨f₁, hf₁⟩ := evalExpr_complete he
    obtain ⟨f₂, hf₂⟩ := evalArgs_complete hr
    refine ⟨max f₁ f₂, ?_⟩
    simp [evalArgs, evalExpr_mono (Nat.le_max_left f₁ f₂) _ _ _ _ _ _ _ hf₁, had,
      evalArgs_mono (Nat.le_max_right f₁ f₂) _ _ _ _ _ _ _ _ hf₂]
  | .consErrE he =>
    obtain ⟨f₁, hf₁⟩ := evalExpr_complete he
    exact ⟨f₁, by simp [evalArgs, hf₁]⟩
  | .consErrAdapt he had =>
    obtain ⟨f₁, hf₁⟩ := evalExpr_complete he
    exact ⟨f₁, by simp [evalArgs, hf₁, had]⟩
  | .consErrRest he had hr =>
    obtain ⟨f₁, hf₁⟩ := evalExpr_complete he
    obtain ⟨f₂, hf₂⟩ := evalArgs_complete hr
    refine ⟨max f₁ f₂, ?_⟩
    simp [evalArgs, evalExpr_mono (Nat.le_max_left f₁ f₂) _ _ _ _ _ _ _ hf₁, had,
      evalArgs_mono (Nat.le_max_right f₁ f₂) _ _ _ _ _ _ _ _ hf₂]
termination_by structural h

/-- Completeness of {name}`CoreCpp.Bare.Eval.evalCmd`. -/
theorem evalCmd_complete {ct : ClassTable} {φ : FunTable} {Δ : Delta}
    {entry : FunEntry} {ρ : Env} {σ : Store} {c : Cmd}
    {ctrl : Ctrl} {ρ' : Env} {σ' : Store} {L : List Loc}
    (h : EvalCmd ct φ Δ entry ρ σ c ctrl ρ' σ' L) :
    ∃ fuel, evalCmd fuel ct φ Δ entry ρ σ c = .done (ctrl, ρ', σ', L) := by
  match h with
  | .blockNormal hcs =>
    obtain ⟨f, hf⟩ := evalCmds_complete hcs
    exact ⟨f, by simp [evalCmd, hf]⟩
  | .blockRet hcs =>
    obtain ⟨f, hf⟩ := evalCmds_complete hcs
    exact ⟨f, by simp [evalCmd, hf]⟩
  | .blockErr hcs =>
    obtain ⟨f, hf⟩ := evalCmds_complete hcs
    exact ⟨f, by simp [evalCmd, hf]⟩
  | .iteNormal (b := b) hc hrd hb =>
    obtain ⟨f₁, hf₁⟩ := evalExpr_complete hc
    obtain ⟨f₂, hf₂⟩ := evalCmds_complete hb
    refine ⟨max f₁ f₂, ?_⟩
    have h1 := evalExpr_mono (Nat.le_max_left f₁ f₂) _ _ _ _ _ _ _ hf₁
    have h2 := evalCmds_mono (Nat.le_max_right f₁ f₂) _ _ _ _ _ _ _ hf₂
    cases b <;> (simp only [↓reduceIte, Bool.false_eq_true] at h2; simp [evalCmd, h1, hrd, h2])
  | .iteRet (b := b) hc hrd hb =>
    obtain ⟨f₁, hf₁⟩ := evalExpr_complete hc
    obtain ⟨f₂, hf₂⟩ := evalCmds_complete hb
    refine ⟨max f₁ f₂, ?_⟩
    have h1 := evalExpr_mono (Nat.le_max_left f₁ f₂) _ _ _ _ _ _ _ hf₁
    have h2 := evalCmds_mono (Nat.le_max_right f₁ f₂) _ _ _ _ _ _ _ hf₂
    cases b <;> (simp only [↓reduceIte, Bool.false_eq_true] at h2; simp [evalCmd, h1, hrd, h2])
  | .iteErrBranch (b := b) hc hrd hb =>
    obtain ⟨f₁, hf₁⟩ := evalExpr_complete hc
    obtain ⟨f₂, hf₂⟩ := evalCmds_complete hb
    refine ⟨max f₁ f₂, ?_⟩
    have h1 := evalExpr_mono (Nat.le_max_left f₁ f₂) _ _ _ _ _ _ _ hf₁
    have h2 := evalCmds_mono (Nat.le_max_right f₁ f₂) _ _ _ _ _ _ _ hf₂
    cases b <;> (simp only [↓reduceIte, Bool.false_eq_true] at h2; simp [evalCmd, h1, hrd, h2])
  | .iteErrC hc =>
    obtain ⟨f₁, hf₁⟩ := evalExpr_complete hc
    exact ⟨f₁, by simp [evalCmd, hf₁]⟩
  | .iteErrRdC hc hrd =>
    obtain ⟨f₁, hf₁⟩ := evalExpr_complete hc
    exact ⟨f₁, by simp [evalCmd, hf₁, hrd]⟩
  | .whileFalse hc hrd =>
    obtain ⟨f₁, hf₁⟩ := evalExpr_complete hc
    exact ⟨f₁, by simp [evalCmd, evalWhile, hf₁, hrd]⟩
  | .whileTrueNormal hc hrd hb hw =>
    obtain ⟨f₁, hf₁⟩ := evalExpr_complete hc
    obtain ⟨f₂, hf₂⟩ := evalCmds_complete hb
    obtain ⟨f₃, hf₃⟩ := evalCmd_complete hw
    let f := max (max f₁ f₂) f₃
    refine ⟨f + 1, ?_⟩
    have h1 := evalExpr_mono (Nat.le_trans (Nat.le_trans (Nat.le_max_left f₁ f₂) (Nat.le_max_left (max f₁ f₂) f₃)) (Nat.le_succ f)) _ _ _ _ _ _ _ hf₁
    have h2 := evalCmds_mono (Nat.le_trans (Nat.le_trans (Nat.le_max_right f₁ f₂) (Nat.le_max_left (max f₁ f₂) f₃)) (Nat.le_succ f)) _ _ _ _ _ _ _ hf₂
    have h3 := evalWhile_mono (Nat.le_max_right (max f₁ f₂) f₃) _ _ _ _ _ _ _ _ (by simpa [evalCmd] using hf₃)
    rw [evalCmd, evalWhile]
    simp only [h1, hrd, h2]
    exact h3
  | .whileTrueRet hc hrd hb =>
    obtain ⟨f₁, hf₁⟩ := evalExpr_complete hc
    obtain ⟨f₂, hf₂⟩ := evalCmds_complete hb
    refine ⟨max f₁ f₂, ?_⟩
    rw [evalCmd, evalWhile]
    simp [evalExpr_mono (Nat.le_max_left f₁ f₂) _ _ _ _ _ _ _ hf₁, hrd,
      evalCmds_mono (Nat.le_max_right f₁ f₂) _ _ _ _ _ _ _ hf₂]
  | .whileTrueErr hc hrd hb =>
    obtain ⟨f₁, hf₁⟩ := evalExpr_complete hc
    obtain ⟨f₂, hf₂⟩ := evalCmds_complete hb
    refine ⟨max f₁ f₂, ?_⟩
    rw [evalCmd, evalWhile]
    simp [evalExpr_mono (Nat.le_max_left f₁ f₂) _ _ _ _ _ _ _ hf₁, hrd,
      evalCmds_mono (Nat.le_max_right f₁ f₂) _ _ _ _ _ _ _ hf₂]
  | .whileErrC hc =>
    obtain ⟨f₁, hf₁⟩ := evalExpr_complete hc
    exact ⟨f₁, by rw [evalCmd, evalWhile]; simp [hf₁]⟩
  | .whileErrRdC hc hrd =>
    obtain ⟨f₁, hf₁⟩ := evalExpr_complete hc
    exact ⟨f₁, by rw [evalCmd, evalWhile]; simp [hf₁, hrd]⟩
  | .retVoid hv => exact ⟨0, by simp [evalCmd, hv]⟩
  | .retValOk hbr he hrd =>
    obtain ⟨f₁, hf₁⟩ := evalExpr_complete he
    exact ⟨f₁, by simp [evalCmd, hbr, hf₁, hrd]⟩
  | .retValErrE hbr he =>
    obtain ⟨f₁, hf₁⟩ := evalExpr_complete he
    exact ⟨f₁, by simp [evalCmd, hbr, hf₁]⟩
  | .retValErrRd hbr he hrd =>
    obtain ⟨f₁, hf₁⟩ := evalExpr_complete he
    exact ⟨f₁, by simp [evalCmd, hbr, hf₁, hrd]⟩
  | .retRefOk hbr he hlive =>
    obtain ⟨f₁, hf₁⟩ := evalExpr_complete he
    exact ⟨f₁, by simp [evalCmd, hbr, hf₁, hlive]⟩
  | .retRefErrE hbr he =>
    obtain ⟨f₁, hf₁⟩ := evalExpr_complete he
    exact ⟨f₁, by simp [evalCmd, hbr, hf₁]⟩
  | .retRefDangling hbr he hlk =>
    obtain ⟨f₁, hf₁⟩ := evalExpr_complete he
    exact ⟨f₁, by simp [evalCmd, hbr, hf₁, hlk]⟩
  | .declOk he hrd hal =>
    obtain ⟨f₁, hf₁⟩ := evalExpr_complete he
    exact ⟨f₁, by simp [evalCmd, hf₁, hrd, hal]⟩
  | .declErrE he =>
    obtain ⟨f₁, hf₁⟩ := evalExpr_complete he
    exact ⟨f₁, by simp [evalCmd, hf₁]⟩
  | .declErrRd he hrd =>
    obtain ⟨f₁, hf₁⟩ := evalExpr_complete he
    exact ⟨f₁, by simp [evalCmd, hf₁, hrd]⟩
  | .declAutoOk he hrd hal =>
    obtain ⟨f₁, hf₁⟩ := evalExpr_complete he
    exact ⟨f₁, by simp [evalCmd, hf₁, hrd, hal]⟩
  | .declAutoErrE he =>
    obtain ⟨f₁, hf₁⟩ := evalExpr_complete he
    exact ⟨f₁, by simp [evalCmd, hf₁]⟩
  | .declAutoErrRd he hrd =>
    obtain ⟨f₁, hf₁⟩ := evalExpr_complete he
    exact ⟨f₁, by simp [evalCmd, hf₁, hrd]⟩
  | .declRefOk he hlive =>
    obtain ⟨f₁, hf₁⟩ := evalExpr_complete he
    exact ⟨f₁, by simp [evalCmd, hf₁, hlive]⟩
  | .declRefErrE he =>
    obtain ⟨f₁, hf₁⟩ := evalExpr_complete he
    exact ⟨f₁, by simp [evalCmd, hf₁]⟩
  | .declRefDangling he hlk =>
    obtain ⟨f₁, hf₁⟩ := evalExpr_complete he
    exact ⟨f₁, by simp [evalCmd, hf₁, hlk]⟩
  | .assignOk hr hrd hl hlk hvu =>
    obtain ⟨f₁, hf₁⟩ := evalExpr_complete hr
    obtain ⟨f₂, hf₂⟩ := evalExpr_complete hl
    refine ⟨max f₁ f₂, ?_⟩
    simp [evalCmd, evalExpr_mono (Nat.le_max_left f₁ f₂) _ _ _ _ _ _ _ hf₁, hrd,
      evalExpr_mono (Nat.le_max_right f₁ f₂) _ _ _ _ _ _ _ hf₂, hlk, hvu]
  | .assignErrRhs hr =>
    obtain ⟨f₁, hf₁⟩ := evalExpr_complete hr
    exact ⟨f₁, by simp [evalCmd, hf₁]⟩
  | .assignErrRdRhs hr hrd =>
    obtain ⟨f₁, hf₁⟩ := evalExpr_complete hr
    exact ⟨f₁, by simp [evalCmd, hf₁, hrd]⟩
  | .assignErrLhs hr hrd hl =>
    obtain ⟨f₁, hf₁⟩ := evalExpr_complete hr
    obtain ⟨f₂, hf₂⟩ := evalExpr_complete hl
    refine ⟨max f₁ f₂, ?_⟩
    simp [evalCmd, evalExpr_mono (Nat.le_max_left f₁ f₂) _ _ _ _ _ _ _ hf₁, hrd,
      evalExpr_mono (Nat.le_max_right f₁ f₂) _ _ _ _ _ _ _ hf₂]
  | .assignDangling hr hrd hl hlk =>
    obtain ⟨f₁, hf₁⟩ := evalExpr_complete hr
    obtain ⟨f₂, hf₂⟩ := evalExpr_complete hl
    refine ⟨max f₁ f₂, ?_⟩
    simp [evalCmd, evalExpr_mono (Nat.le_max_left f₁ f₂) _ _ _ _ _ _ _ hf₁, hrd,
      evalExpr_mono (Nat.le_max_right f₁ f₂) _ _ _ _ _ _ _ hf₂, hlk]
  | .exprStmtOk he =>
    obtain ⟨f₁, hf₁⟩ := evalExpr_complete he
    exact ⟨f₁, by simp [evalCmd, hf₁]⟩
  | .exprStmtErr he =>
    obtain ⟨f₁, hf₁⟩ := evalExpr_complete he
    exact ⟨f₁, by simp [evalCmd, hf₁]⟩
  | .deleteNull he hrd =>
    obtain ⟨f₁, hf₁⟩ := evalExpr_complete he
    exact ⟨f₁, by simp [evalCmd, hf₁, hrd]⟩
  | .deleteOk (D₀ := D₀) (S := S) he hrd hobj hΔ hvd hdt =>
    obtain ⟨f₁, hf₁⟩ := evalExpr_complete he
    obtain ⟨f₂, hf₂⟩ := runDtors_complete hdt
    refine ⟨max f₁ f₂, ?_⟩
    have hcond : (ct.vdtor S || D₀ == S) = true := by
      rcases hvd with hv | heq
      · simp [hv]
      · simp [heq]
    simp [evalCmd, evalExpr_mono (Nat.le_max_left f₁ f₂) _ _ _ _ _ _ _ hf₁, hrd, hobj, hΔ, hcond,
      runDtors_mono (Nat.le_max_right f₁ f₂) _ _ _ _ _ _ hf₂]
  | .deleteErrDtor (D₀ := D₀) (S := S) he hrd hobj hΔ hvd hdt =>
    obtain ⟨f₁, hf₁⟩ := evalExpr_complete he
    obtain ⟨f₂, hf₂⟩ := runDtors_complete hdt
    refine ⟨max f₁ f₂, ?_⟩
    have hcond : (ct.vdtor S || D₀ == S) = true := by
      rcases hvd with hv | heq
      · simp [hv]
      · simp [heq]
    simp [evalCmd, evalExpr_mono (Nat.le_max_left f₁ f₂) _ _ _ _ _ _ _ hf₁, hrd, hobj, hΔ, hcond,
      runDtors_mono (Nat.le_max_right f₁ f₂) _ _ _ _ _ _ hf₂]
  | .deleteNonVirtual (D₀ := D₀) (S := S) he hrd hobj hΔ hvf hne =>
    obtain ⟨f₁, hf₁⟩ := evalExpr_complete he
    have hcond : (ct.vdtor S || D₀ == S) = false := by simp [hvf, hne]
    exact ⟨f₁, by simp [evalCmd, hf₁, hrd, hobj, hΔ, hcond]⟩
  | .deleteNotLive (ph := ph) he hrd hobj hnl =>
    obtain ⟨f₁, hf₁⟩ := evalExpr_complete he
    cases ph with
    | live => exact absurd rfl hnl
    | constructing => exact ⟨f₁, by simp [evalCmd, hf₁, hrd, hobj]⟩
    | destroying => exact ⟨f₁, by simp [evalCmd, hf₁, hrd, hobj]⟩
  | .deleteNonObj (sv := sv) he hrd hlk hno =>
    obtain ⟨f₁, hf₁⟩ := evalExpr_complete he
    cases sv with
    | obj _ _ _ _ => simp [StoredVal.isObj] at hno
    | val _ => exact ⟨f₁, by simp [evalCmd, hf₁, hrd, hlk]⟩
    | uninit => exact ⟨f₁, by simp [evalCmd, hf₁, hrd, hlk]⟩
    | arr _ => exact ⟨f₁, by simp [evalCmd, hf₁, hrd, hlk]⟩
  | .deleteDangling he hrd hlk =>
    obtain ⟨f₁, hf₁⟩ := evalExpr_complete he
    exact ⟨f₁, by simp [evalCmd, hf₁, hrd, hlk]⟩
  | .deleteErrE he =>
    obtain ⟨f₁, hf₁⟩ := evalExpr_complete he
    exact ⟨f₁, by simp [evalCmd, hf₁]⟩
  | .deleteErrRd he hrd =>
    obtain ⟨f₁, hf₁⟩ := evalExpr_complete he
    exact ⟨f₁, by simp [evalCmd, hf₁, hrd]⟩
  | .deleteArrNull he hrd =>
    obtain ⟨f₁, hf₁⟩ := evalExpr_complete he
    exact ⟨f₁, by simp [evalCmd, hf₁, hrd]⟩
  | .deleteArrOk he hrd harr =>
    obtain ⟨f₁, hf₁⟩ := evalExpr_complete he
    exact ⟨f₁, by simp [evalCmd, hf₁, hrd, harr]⟩
  | .deleteArrNonArr (sv := sv) he hrd hlk hna =>
    obtain ⟨f₁, hf₁⟩ := evalExpr_complete he
    cases sv with
    | arr _ => simp [StoredVal.isArr] at hna
    | val _ => exact ⟨f₁, by simp [evalCmd, hf₁, hrd, hlk]⟩
    | uninit => exact ⟨f₁, by simp [evalCmd, hf₁, hrd, hlk]⟩
    | obj _ _ _ _ => exact ⟨f₁, by simp [evalCmd, hf₁, hrd, hlk]⟩
  | .deleteArrDangling he hrd hlk =>
    obtain ⟨f₁, hf₁⟩ := evalExpr_complete he
    exact ⟨f₁, by simp [evalCmd, hf₁, hrd, hlk]⟩
  | .deleteArrErrE he =>
    obtain ⟨f₁, hf₁⟩ := evalExpr_complete he
    exact ⟨f₁, by simp [evalCmd, hf₁]⟩
  | .deleteArrErrRd he hrd =>
    obtain ⟨f₁, hf₁⟩ := evalExpr_complete he
    exact ⟨f₁, by simp [evalCmd, hf₁, hrd]⟩
termination_by structural h

/-- Completeness of {name}`CoreCpp.Bare.Eval.evalCmds`. -/
theorem evalCmds_complete {ct : ClassTable} {φ : FunTable} {Δ : Delta}
    {entry : FunEntry} {ρ : Env} {σ : Store} {cs : List Cmd}
    {ctrl : Ctrl} {ρ' : Env} {σ' : Store} {L : List Loc}
    (h : EvalCmds ct φ Δ entry ρ σ cs ctrl ρ' σ' L) :
    ∃ fuel, evalCmds fuel ct φ Δ entry ρ σ cs = .done (ctrl, ρ', σ', L) := by
  match h with
  | .nil => exact ⟨0, by simp [evalCmds]⟩
  | .consNormal hc hcs =>
    obtain ⟨f₁, hf₁⟩ := evalCmd_complete hc
    obtain ⟨f₂, hf₂⟩ := evalCmds_complete hcs
    refine ⟨max f₁ f₂, ?_⟩
    simp [evalCmds, evalCmd_mono (Nat.le_max_left f₁ f₂) _ _ _ _ _ _ _ hf₁,
      evalCmds_mono (Nat.le_max_right f₁ f₂) _ _ _ _ _ _ _ hf₂]
  | .consRet hc =>
    obtain ⟨f₁, hf₁⟩ := evalCmd_complete hc
    exact ⟨f₁, by simp [evalCmds, hf₁]⟩
  | .consErr hc =>
    obtain ⟨f₁, hf₁⟩ := evalCmd_complete hc
    exact ⟨f₁, by simp [evalCmds, hf₁]⟩
termination_by structural h

/-- Completeness of {name}`CoreCpp.Bare.Eval.invoke`. -/
theorem invoke_complete {ct : ClassTable} {φ : FunTable} {Δ : Delta}
    {sig : Sig} {recv? : Option Loc} {args : List Result} {σ : Store}
    {o : Outcome} {σ' : Store}
    (h : Invoke ct φ Δ sig recv? args σ o σ') :
    ∃ fuel, invoke fuel ct φ Δ sig recv? args σ = .done (o, σ') := by
  match h with
  | .invokeRet hφ hlive hb hcs =>
    obtain ⟨f, hf⟩ := evalCmds_complete hcs
    cases recv? with
    | none => exact ⟨f + 1, by rw [invoke.eq_def]; simp [hφ, hb, hf]⟩
    | some ℓₜ =>
      have hlt : hasObjBool σ ℓₜ = true := (hasObjBool_eq_true_iff σ ℓₜ).mpr hlive
      exact ⟨f + 1, by rw [invoke.eq_def]; simp [hφ, hlt, hb, hf]⟩
  | .invokeEnd hφ hlive hb hcs =>
    obtain ⟨f, hf⟩ := evalCmds_complete hcs
    cases recv? with
    | none => exact ⟨f + 1, by rw [invoke.eq_def]; simp [hφ, hb, hf]⟩
    | some ℓₜ =>
      have hlt : hasObjBool σ ℓₜ = true := (hasObjBool_eq_true_iff σ ℓₜ).mpr hlive
      exact ⟨f + 1, by rw [invoke.eq_def]; simp [hφ, hlt, hb, hf]⟩
  | .invokeErr hφ hlive hb hcs =>
    obtain ⟨f, hf⟩ := evalCmds_complete hcs
    cases recv? with
    | none => exact ⟨f + 1, by rw [invoke.eq_def]; simp [hφ, hb, hf]⟩
    | some ℓₜ =>
      have hlt : hasObjBool σ ℓₜ = true := (hasObjBool_eq_true_iff σ ℓₜ).mpr hlive
      exact ⟨f + 1, by rw [invoke.eq_def]; simp [hφ, hlt, hb, hf]⟩
  | .invokeNotObj hφ hnot =>
    cases recv? with
    | none => exact absurd trivial hnot
    | some ℓₜ =>
      have hlf : hasObjBool σ ℓₜ = false := by
        cases h : hasObjBool σ ℓₜ with
        | false => rfl
        | true => exact absurd ((hasObjBool_eq_true_iff σ ℓₜ).mp h) hnot
      exact ⟨0, by rw [invoke.eq_def]; simp [hφ, hlf]⟩
termination_by structural h

/-- Completeness of {name}`CoreCpp.Bare.Eval.runCtors`. -/
theorem runCtors_complete {ct : ClassTable} {φ : FunTable} {Δ : Delta}
    {cs : List ClassKey} {dCtorPs : List ParamTy} {ℓ : Loc} {args : List Result}
    {σ : Store} {o : Outcome} {σ' : Store}
    (h : RunCtors ct φ Δ cs dCtorPs ℓ args σ o σ') :
    ∃ fuel, runCtors fuel ct φ Δ cs dCtorPs ℓ args σ = .done (o, σ') := by
  match h with
  | .single hobj hinv =>
    obtain ⟨f, hf⟩ := invoke_complete hinv
    exact ⟨f, by rw [runCtors]; simp [hobj, hf]⟩
  | .consOk hobj hinv hrc =>
    obtain ⟨f₁, hf₁⟩ := invoke_complete hinv
    obtain ⟨f₂, hf₂⟩ := runCtors_complete hrc
    refine ⟨max f₁ f₂, ?_⟩
    rw [runCtors]
    simp [hobj, invoke_mono (Nat.le_max_left f₁ f₂) _ _ _ _ _ _ _ hf₁,
      runCtors_mono (Nat.le_max_right f₁ f₂) _ _ _ _ _ _ _ _ hf₂]
  | .consErr hobj hinv =>
    obtain ⟨f₁, hf₁⟩ := invoke_complete hinv
    exact ⟨f₁, by rw [runCtors]; simp [hobj, hf₁]⟩
termination_by structural h

/-- Completeness of {name}`CoreCpp.Bare.Eval.runDtors`. -/
theorem runDtors_complete {ct : ClassTable} {φ : FunTable} {Δ : Delta}
    {cs : List ClassKey} {ℓ : Loc} {σ : Store} {o : Outcome} {σ' : Store}
    (h : RunDtors ct φ Δ cs ℓ σ o σ') :
    ∃ fuel, runDtors fuel ct φ Δ cs ℓ σ = .done (o, σ') := by
  match h with
  | .nil => exact ⟨0, by simp [runDtors]⟩
  | .consOk hobj hinv hrd =>
    obtain ⟨f₁, hf₁⟩ := invoke_complete hinv
    obtain ⟨f₂, hf₂⟩ := runDtors_complete hrd
    refine ⟨max f₁ f₂, ?_⟩
    rw [runDtors]
    simp [hobj, invoke_mono (Nat.le_max_left f₁ f₂) _ _ _ _ _ _ _ hf₁,
      runDtors_mono (Nat.le_max_right f₁ f₂) _ _ _ _ _ _ hf₂]
  | .consErr hobj hinv =>
    obtain ⟨f₁, hf₁⟩ := invoke_complete hinv
    exact ⟨f₁, by rw [runDtors]; simp [hobj, hf₁]⟩
termination_by structural h

end

/-! ## Whole-program completeness -/

/--
Completeness of the executable Bare Core C++ evaluator.

$$`\dfrac{\vdash_B P \Downarrow o}{\exists \mathrm{fuel},\ \mathrm{eval}_B(\mathrm{fuel}, P) = \mathsf{ok}\,o}\;\textsf{(Bare-Eval-Complete)}`

Proof. Invert {lit}`Run` to get $`\vdash_B P \Rightarrow \Delta` and an
invocation derivation of {lit}`main()`. By
{name}`CoreCpp.Bare.CheckComplete.check_complete`, the executable checker
succeeds with some $`\Delta'` agreeing pointwise with $`\Delta`. Combining
{name}`CoreCpp.Bare.Eval.fastDelta_eq` with
{name}`CoreCpp.Bare.DynamicDeterminism.invoke_delta_ext` transports the
derivation to {name}`CoreCpp.Bare.Eval.fastDelta`, and {name}`invoke_complete`
yields the required budget {lit}`fuel`.
-/
theorem evalProgram_complete {p : Program} {o : Outcome}
    (h : ProgEval p o) : ∃ fuel, evalProgram fuel p = .ok o := by
  match h with
  | .run (Δ := Δ) (insts := insts) hchk hinst hinv =>
    obtain ⟨Δ', hchk', hΔeq⟩ := CheckComplete.check_complete hchk
    let ct := buildClassTable p insts
    let φ := buildFunTable p ct
    have hΔtrans : ∀ k, Δ k = fastDelta φ Δ' k := fun k => by
      rw [fastDelta_eq φ Δ' k, hΔeq k]
    have hinv' := DynamicDeterminism.invoke_delta_ext hΔtrans hinv
    obtain ⟨fuel, hf⟩ := invoke_complete hinv'
    refine ⟨fuel, ?_⟩
    unfold evalProgram
    simp only [hchk', hinst]
    dsimp only [ct, φ] at hf
    rw [hf]

end CoreCpp.Bare.EvalComplete
