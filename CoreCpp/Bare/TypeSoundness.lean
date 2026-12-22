import CoreCpp.Bare.Eval
import CoreCpp.Bare.CheckComplete

set_option doc.verso true

/-!
# Type soundness of Bare Core C++

Proves that no well-typed Bare Core C++ program ever reaches a {lit}`.stuck`
configuration in the executable evaluator ({name}`CoreCpp.Bare.Eval.evalProgram`),
for any fuel budget, and that whenever {lit}`main()` completes with a value it
produces a 32-bit signed integer.

## Invariants

* **Monotonic location type map** $`\Sigma : \mathrm{Loc} \to \mathrm{Option}\,\mathrm{CellTy}`:
  partitions allocated locations into disjoint value cells, object cells and
  array cells. Freed locations keep their $`\Sigma` entry so value and result
  typing stay preserved under store growth ($`\Sigma \sqsubseteq \Sigma'`).
* **Store typing** ({lit}`StoreTyped`) and **environment typing** ({lit}`EnvTyped`).
* **Non-live object preservation** ({lit}`NonLivePreserved`,
  {lit}`NonLivePreservedExcept`): because {lit}`delete` rejects any object whose
  phase is not {lit}`.live` and all other deallocations free only value or array
  cells, objects in {lit}`.constructing` or {lit}`.destroying` phase stay intact
  across arbitrary sub-evaluations, keeping {name}`CoreCpp.Bare.Eval.runCtors`,
  {name}`CoreCpp.Bare.Eval.runDtors` and {lit}`newObj` from ever getting stuck.

## Induction on the triple of fuels {lit}`(fuel, tag, sub)`

The main preservation and progress theorem proceeds by mutual well-founded
induction on the same lexicographic 3-tuple {lit}`(fuel, tag, sub)` used in
{lit}`CoreCpp.Bare.Eval`: {lit}`fuel` decreases on {lit}`invoke` and
{lit}`evalWhile` back-edges, {lit}`tag` drops from {lit}`1` (AST evaluators) to
{lit}`0` ({lit}`runCtors`, {lit}`runDtors`, {lit}`invoke`), and {lit}`sub`
decreases structurally on AST nodes and constructor/destructor chains.
-/

namespace CoreCpp.Bare.TypeSoundness

open CoreCpp.Bare
open CoreCpp.Bare.Static
open CoreCpp.Bare.Dynamic
open CoreCpp.Bare.Eval

/-! ## Bundled program typing context -/

/-- Well-typed Bare Core C++ program tables and checked function bodies. -/
structure ProgTyped (p : Program) (insts : List ClassKey)
    (ct : ClassTable) (φ : FunTable) (Δ : Delta) : Prop where
  hinst   : computeInst p = some insts
  hct     : ct = buildClassTable p insts
  hφ      : φ = buildFunTable p ct
  hwf     : WellFormed p insts ct φ
  hbodies : ∀ entry ∈ φ,
    ∃ Γ', CmdsCheck (flattenProgram p) ct Δ entry (paramEnv entry.params) entry.body Γ'

/-! ## Static and program-table helper lemmas -/

private theorem eq_of_nodup_map {α β : Type} {f : α → β} {xs : List α}
    (hnd : (xs.map f).Nodup) {a b : α} (ha : a ∈ xs) (hb : b ∈ xs) (hfab : f a = f b) :
    a = b := by
  induction xs with
  | nil => cases ha
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · exact absurd (hfab ▸ List.mem_map_of_mem hb') hnd.1
    · exact absurd (hfab.symm ▸ List.mem_map_of_mem ha') hnd.1
    · exact ih hnd.2 ha' hb'

private theorem find?_eq_some_of_nodup_map {α β : Type} [BEq β] [LawfulBEq β]
    {f : α → β} {xs : List α} (hnd : (xs.map f).Nodup) {a : α} (ha : a ∈ xs) :
    xs.find? (fun x => f x == f a) = some a := by
  cases hf : xs.find? (fun x => f x == f a) with
  | none =>
    have := List.find?_eq_none.mp hf a ha
    simp at this
  | some b =>
    have hb := List.mem_of_find?_eq_some hf
    have hbeq : (f b == f a) = true := List.find?_some (p := fun x => f x == f a) hf
    have heq := eq_of_nodup_map hnd hb ha (eq_of_beq hbeq)
    rw [heq]

private theorem ct_lookup_mem {ct : ClassTable} {c : ClassKey} {ci : ClassInfo}
    (h : ct.lookup c = some ci) : ci ∈ ct ∧ ci.key = c := by
  unfold ClassTable.lookup at h
  have hbeq : (ci.key == c) = true := List.find?_some (p := fun x : ClassInfo => x.key == c) h
  exact ⟨List.mem_of_find?_eq_some h, eq_of_beq hbeq⟩

private theorem phi_lookup_mem {φ : FunTable} {sig : Sig} {fe : FunEntry}
    (h : φ.lookup sig = some fe) : fe ∈ φ ∧ fe.sig = sig := by
  unfold FunTable.lookup at h
  have hbeq : (fe.sig == sig) = true := List.find?_some (p := fun x : FunEntry => x.sig == sig) h
  exact ⟨List.mem_of_find?_eq_some h, eq_of_beq hbeq⟩

private theorem ClassKey.toTy_inj {c₁ c₂ : ClassKey} (h : c₁.toTy = c₂.toTy) : c₁ = c₂ := by
  cases c₁; cases c₂
  simp only [ClassKey.toTy, Ty.cls.injEq] at h
  rw [h.1, h.2]

private theorem isValidValueTy_isValidTy {ct : ClassTable} {τ : Ty}
    (h : isValidValueTy ct τ = true) : isValidTy ct τ = true := by
  cases τ <;> simp [isValidValueTy, isValidTy] at h ⊢
  exact h

private theorem isValidTy_ne_void {ct : ClassTable} {τ : Ty}
    (h : isValidTy ct τ = true) : τ ≠ .void := by
  intro heq; subst heq; simp [isValidTy] at h

private theorem isValidTy_ne_nullT {ct : ClassTable} {τ : Ty}
    (h : isValidTy ct τ = true) : τ ≠ .nullT := by
  intro heq; subst heq; simp [isValidTy] at h

private theorem isValidTyList_of_all {ct : ClassTable} :
    ∀ {ts : List Ty}, (∀ τ ∈ ts, isValidTy ct τ = true) → isValidTyList ct ts = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [isValidTyList, Bool.and_eq_true]
    exact ⟨h t (List.mem_cons_self ..),
      isValidTyList_of_all (fun τ hτ => h τ (List.mem_cons_of_mem t hτ))⟩

private theorem specializations_nonempty :
    ∀ (t : Ty) (s : ClassKey), s ∈ t.specializations → s.targs ≠ []
  | .int, _, h | .bool, _, h | .void, _, h | .tparam _, _, h | .nullT, _, h => by
    simp [Ty.specializations] at h
  | .ptr t, s, h => specializations_nonempty t s h
  | .cls qn ts, s, h => by
    simp only [Ty.specializations] at h
    by_cases he : ts.isEmpty
    · simp only [he, ↓reduceIte] at h
      exact specializationsList_nonempty ts s h
    · simp only [he, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at h
      rcases h with rfl | h'
      · intro hnil; simp only [List.isEmpty_iff] at he; exact he hnil
      · exact specializationsList_nonempty ts s h'
where
  specializationsList_nonempty :
      ∀ (ts : List Ty) (s : ClassKey), s ∈ Ty.specializationsList ts → s.targs ≠ []
    | [], _, h => by simp [Ty.specializationsList] at h
    | t :: ts, s, h => by
      simp only [Ty.specializationsList, List.mem_append] at h
      rcases h with h1 | h2
      · exact specializations_nonempty t s h1
      · exact specializationsList_nonempty ts s h2

private theorem dedup_mem {α : Type} [BEq α] [LawfulBEq α] (xs : List α) :
    ∀ {x : α}, x ∈ dedup xs → x ∈ xs := by
  unfold dedup
  suffices ∀ (acc ys : List α) (x : α),
      x ∈ ys.foldl (fun a y => if a.contains y then a else a ++ [y]) acc → x ∈ acc ∨ x ∈ ys by
    intro x hx
    rcases this [] xs x hx with h0 | h1
    · cases h0
    · exact h1
  intro acc ys
  induction ys generalizing acc with
  | nil => intro x hx; exact Or.inl hx
  | cons y ys ih =>
    intro x hx
    simp only [List.foldl_cons] at hx
    by_cases hc : acc.contains y
    · simp only [hc, ↓reduceIte] at hx
      rcases ih acc x hx with ha | hy
      · exact Or.inl ha
      · exact Or.inr (List.mem_cons_of_mem y hy)
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hx
      rcases ih (acc ++ [y]) x hx with ha | hy
      · rcases List.mem_append.mp ha with ha1 | ha2
        · exact Or.inl ha1
        · simp only [List.mem_singleton] at ha2; exact Or.inr (ha2 ▸ List.mem_cons_self ..)
      · exact Or.inr (List.mem_cons_of_mem y hy)

private theorem specsOfTypes_nonempty {ts : List Ty} {s : ClassKey}
    (h : s ∈ specsOfTypes ts) : s.targs ≠ [] := by
  have hm := dedup_mem _ h
  rw [List.mem_flatMap] at hm
  rcases hm with ⟨t, _, hs⟩
  exact specializations_nonempty t s hs

private theorem nodup_map_inj {α β : Type} {f : α → β} (hinj : ∀ a b, f a = f b → a = b)
    {xs : List α} (hnd : xs.Nodup) : (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.nodup_cons, List.map_cons] at hnd ⊢
    refine ⟨?_, ih hnd.2⟩
    intro hm
    rw [List.mem_map] at hm
    rcases hm with ⟨y, hy, hfy⟩
    exact hnd.1 (hinj y x hfy ▸ hy)

private theorem nodup_of_map_fn {α β : Type} (f : α → β) {xs : List α}
    (hnd : (xs.map f).Nodup) : xs.Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd ⊢
    exact ⟨fun hm => hnd.1 (List.mem_map_of_mem hm), ih hnd.2⟩

private theorem nodup_append_singleton {α : Type} {xs : List α} {x : α}
    (hnd : xs.Nodup) (hnot : x ∉ xs) : (xs ++ [x]).Nodup := by
  rw [List.nodup_append]
  refine ⟨hnd, by simp, ?_⟩
  intro a ha b hb
  simp only [List.mem_singleton] at hb
  subst hb
  intro heq; subst heq; exact hnot ha

private theorem visitSpec_inv (fp : FlatProgram) :
    ∀ (rem : Nat) (path visited : List ClassKey) (s : ClassKey) (visited' : List ClassKey),
      (visited.Nodup ∧ ∀ x ∈ visited, x.targs ≠ []) →
      s.targs ≠ [] →
      visitSpec fp rem path visited s = some visited' →
      visited'.Nodup ∧ ∀ x ∈ visited', x.targs ≠ []
  | 0, path, visited, s, visited', hinv, hs, h => by
    unfold visitSpec at h
    by_cases hp : path.contains s
    · simp only [hp, ↓reduceIte, Option.some.injEq] at h; subst h; exact hinv
    · simp only [hp, Bool.false_eq_true, ↓reduceIte] at h
      cases hex : expandOne fp s with
      | none => simp [hex] at h
      | some deps =>
        simp only [hex] at h
        split at h
        · cases h
        · injection h with heq
          subst heq
          by_cases hv : visited.contains s
          · simp only [hv, ↓reduceIte]; exact hinv
          · simp only [hv, Bool.false_eq_true, ↓reduceIte]
            have hnot : s ∉ visited := by
              intro hm; have : visited.contains s = true := by simp [hm]
              rw [this] at hv; exact hv rfl
            refine ⟨nodup_append_singleton hinv.1 hnot, ?_⟩
            intro x hx
            rcases List.mem_append.mp hx with h1 | h2
            · exact hinv.2 x h1
            · simp only [List.mem_singleton] at h2; subst h2; exact hs
  | rem + 1, path, visited, s, visited', hinv, hs, h => by
    unfold visitSpec at h
    by_cases hp : path.contains s
    · simp only [hp, ↓reduceIte, Option.some.injEq] at h; subst h; exact hinv
    · simp only [hp, Bool.false_eq_true, ↓reduceIte] at h
      cases hex : expandOne fp s with
      | none => simp [hex] at h
      | some deps =>
        simp only [hex] at h
        have hdeps : ∀ d ∈ deps, d.targs ≠ [] := by
          unfold expandOne at hex
          cases hft : findTemplate fp s.qn with
          | none => simp [hft] at hex
          | some tmpl =>
            simp only [hft] at hex
            split at hex
            · cases hex
            · split at hex
              · cases hex
              · injection hex with heq; subst heq
                intro d hd; exact specsOfTypes_nonempty hd
        have hinv1 :
            (if visited.contains s then visited else visited ++ [s]).Nodup ∧
            ∀ x ∈ (if visited.contains s then visited else visited ++ [s]), x.targs ≠ [] := by
          by_cases hv : visited.contains s
          · simp only [hv, ↓reduceIte]; exact hinv
          · simp only [hv, Bool.false_eq_true, ↓reduceIte]
            have hnot : s ∉ visited := by
              intro hm; have : visited.contains s = true := by simp [hm]
              rw [this] at hv; exact hv rfl
            refine ⟨nodup_append_singleton hinv.1 hnot, ?_⟩
            intro x hx
            rcases List.mem_append.mp hx with h1 | h2
            · exact hinv.2 x h1
            · simp only [List.mem_singleton] at h2; subst h2; exact hs
        have hnext : ∀ d ∈ deps.filter (fun d => !path.contains d && d != s), d.targs ≠ [] :=
          fun d hd => hdeps d (List.mem_filter.mp hd).1
        generalize deps.filter (fun d => !path.contains d && d != s) = nextDeps at h hnext
        generalize (if visited.contains s then visited else visited ++ [s]) = v1 at h hinv1
        induction nextDeps generalizing v1 with
        | nil => simp [foldVisit] at h; subst h; exact hinv1
        | cons d ds ih =>
          simp only [foldVisit] at h
          cases hv2 : visitSpec fp rem (s :: path) v1 d with
          | none => simp [hv2] at h
          | some v2 =>
            simp only [hv2] at h
            have hinv2 := visitSpec_inv fp rem (s :: path) v1 d v2 hinv1
              (hnext d (List.mem_cons_self ..)) hv2
            exact ih (fun x hx => hnext x (List.mem_cons_of_mem d hx)) v2 h hinv2

private theorem computeInst_nodup_nonempty {p : Program} {insts : List ClassKey}
    (h : computeInst p = some insts) :
    insts.Nodup ∧ ∀ s ∈ insts, s.targs ≠ [] := by
  have hgo : ∀ (seeds v : List ClassKey),
      (∀ s ∈ seeds, s.targs ≠ []) →
      (v.Nodup ∧ ∀ x ∈ v, x.targs ≠ []) →
      foldVisit (visitSpec (flattenProgram p) maxInstDepth []) v seeds = some insts →
      insts.Nodup ∧ ∀ s ∈ insts, s.targs ≠ [] := by
    intro seeds
    induction seeds with
    | nil =>
      intro v _ hinit hf
      simp [foldVisit] at hf; subst hf; exact hinit
    | cons s ss ih =>
      intro v hseeds hinit hf
      simp only [foldVisit] at hf
      cases hv1 : visitSpec (flattenProgram p) maxInstDepth [] v s with
      | none => simp [hv1] at hf
      | some v1 =>
        simp only [hv1] at hf
        have hinv1 := visitSpec_inv (flattenProgram p) maxInstDepth [] v s v1 hinit
          (hseeds s (List.mem_cons_self ..)) hv1
        exact ih v1 (fun x hx => hseeds x (List.mem_cons_of_mem s hx)) hinv1 hf
  exact hgo _ [] (fun _ hs => specsOfTypes_nonempty hs)
    ⟨List.nodup_nil, fun _ hx => by cases hx⟩ h

private theorem nodup_map_filterMap_key {α β : Type} {xs : List α} {f : α → Option β} {g : β → α}
    (hnd : xs.Nodup) (hfg : ∀ x b, f x = some b → g b = x) :
    ((xs.filterMap f).map g).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.nodup_cons] at hnd
    simp only [List.filterMap_cons]
    cases hf : f x with
    | none => exact ih hnd.2
    | some b =>
      simp only [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih hnd.2⟩
      intro hmem
      rw [List.mem_map] at hmem
      rcases hmem with ⟨b', hb', hgb⟩
      rw [List.mem_filterMap] at hb'
      rcases hb' with ⟨x', hx', hf'⟩
      have h1 := hfg x b hf
      have h2 := hfg x' b' hf'
      rw [h1, h2] at hgb
      subst hgb
      exact hnd.1 hx'

/-- Every class key in {lit}`buildClassTable p insts` is unique under {name}`WellFormed`. -/
theorem ct_keys_nodup {p : Program} {insts : List ClassKey} {ct : ClassTable} {φ : FunTable}
    (hinst : computeInst p = some insts)
    (hct : ct = buildClassTable p insts)
    (hwf : WellFormed p insts ct φ) :
    (ct.map (·.key)).Nodup := by
  subst hct
  unfold buildClassTable
  rw [List.map_append, List.nodup_append]
  obtain ⟨hinstNd, hinstNe⟩ := computeInst_nodup_nonempty hinst
  have hclsNd : ((flattenProgram p).clsDefs.map (·.qn)).Nodup := by
    have h := hwf.uniqueClassNames
    rw [List.nodup_append] at h
    exact h.1
  refine ⟨?_, ?_, ?_⟩
  · rw [List.map_map]
    have hcomp : (ClassInfo.key ∘ fun c : FlatClsDef => buildClassInfo ⟨c.qn, []⟩ c.pos c.base [] c.members) =
        (fun c : FlatClsDef => (⟨c.qn, []⟩ : ClassKey)) := rfl
    rw [hcomp]
    have : (fun c : FlatClsDef => (⟨c.qn, []⟩ : ClassKey)) = (fun qn => ⟨qn, []⟩) ∘ FlatClsDef.qn := rfl
    rw [this, ← List.map_map]
    exact nodup_map_inj (fun _ _ h => by cases h; rfl) hclsNd
  · exact nodup_map_filterMap_key hinstNd (fun s b hb => by
      cases hft : findTemplate (flattenProgram p) s.qn with
      | none => simp [hft] at hb
      | some t => simp [hft, buildClassInfo] at hb; subst hb; rfl)
  · intro k₁ hk₁ k₂ hk₂ heq
    subst heq
    rw [List.mem_map] at hk₁ hk₂
    rcases hk₁ with ⟨ci₁, hci₁, rfl⟩
    rcases hk₂ with ⟨ci₂, hci₂, hk2eq⟩
    rw [List.mem_map] at hci₁
    rcases hci₁ with ⟨c, _, rfl⟩
    rw [List.mem_filterMap] at hci₂
    rcases hci₂ with ⟨s, hs, hmap⟩
    cases hft : findTemplate (flattenProgram p) s.qn with
    | none => simp [hft] at hmap
    | some t =>
      simp only [hft, Option.map_some, Option.some.injEq] at hmap
      subst hmap
      simp only [buildClassInfo] at hk2eq
      exact hinstNe s hs (congrArg ClassKey.targs hk2eq)

private theorem ct_lookup_of_mem {p insts ct φ Δ} (hpt : ProgTyped p insts ct φ Δ)
    {ci : ClassInfo} (hmem : ci ∈ ct) : ct.lookup ci.key = some ci :=
  find?_eq_some_of_nodup_map (ct_keys_nodup hpt.hinst hpt.hct hpt.hwf) hmem

private theorem ct_key_isValidTy {p insts ct φ Δ} (hpt : ProgTyped p insts ct φ Δ)
    {c : ClassKey} {ci : ClassInfo} (hl : ct.lookup c = some ci) :
    isValidTy ct c.toTy = true := by
  have ⟨hci, hk⟩ := ct_lookup_mem hl
  subst hk
  simp only [ClassKey.toTy, isValidTy, hl, Option.isSome_some, Bool.true_and]
  have hct := hpt.hct
  rw [hct] at hci
  unfold buildClassTable at hci
  rcases List.mem_append.mp hci with hplain | hspec
  · rw [List.mem_map] at hplain
    rcases hplain with ⟨cd, _, rfl⟩
    rfl
  · rw [List.mem_filterMap] at hspec
    rcases hspec with ⟨s, hs, hmap⟩
    cases hft : findTemplate (flattenProgram p) s.qn with
    | none => simp [hft] at hmap
    | some t =>
      simp only [hft, Option.map_some, Option.some.injEq] at hmap
      subst hmap
      exact isValidTyList_of_all (hpt.hwf.instArgsNoVoid s hs)

private theorem nodup_flatMap_disjoint {α β : Type} {xs : List α} {f : α → List β}
    (hnd : xs.Nodup)
    (hinner : ∀ x ∈ xs, (f x).Nodup)
    (hdisj : ∀ x ∈ xs, ∀ y ∈ xs, x ≠ y → ∀ b ∈ f x, b ∉ f y) :
    (xs.flatMap f).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.nodup_cons] at hnd
    simp only [List.flatMap_cons, List.nodup_append]
    refine ⟨hinner x (List.mem_cons_self ..),
      ih hnd.2 (fun y hy => hinner y (List.mem_cons_of_mem x hy))
        (fun a ha b hb hne z hz => hdisj a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb) hne z hz),
      ?_⟩
    intro b₁ hb₁ b₂ hb₂ heq
    subst heq
    rw [List.mem_flatMap] at hb₂
    rcases hb₂ with ⟨y, hy, hby⟩
    exact hdisj x (List.mem_cons_self ..) y (List.mem_cons_of_mem x hy) (fun h => hnd.1 (h ▸ hy)) b₁ hb₁ hby

/-- Every signature in {lit}`buildFunTable p ct` is unique under {name}`WellFormed`. -/
theorem phi_sigs_nodup {p : Program} {insts : List ClassKey} {ct : ClassTable} {φ : FunTable}
    (hinst : computeInst p = some insts)
    (hct : ct = buildClassTable p insts)
    (hφ : φ = buildFunTable p ct)
    (hwf : WellFormed p insts ct φ) :
    (φ.map (·.sig)).Nodup := by
  have hctNd := ct_keys_nodup hinst hct hwf
  subst hφ
  unfold buildFunTable
  rw [List.map_append, List.nodup_append]
  refine ⟨?_, ?_, ?_⟩
  · have hfnNd := hwf.uniqueFnDefs
    have heq : ((flattenProgram p).fns.filterMap fun f =>
          f.body.map fun body =>
            ⟨Sig.fn f.name (f.params.map (·.pty)), f.params, ⟨f.ret, false⟩, body, f.pos, none, [], false⟩).map FunEntry.sig =
        (((flattenProgram p).fns.filter (·.body.isSome)).map fun f => Sig.fn f.name (f.params.map (·.pty))) := by
      induction (flattenProgram p).fns with
      | nil => rfl
      | cons f fs ih =>
        cases hb : f.body with
        | none => simp [hb, ih]
        | some b => simp [hb, ih]
    rw [heq]; exact hfnNd
  · rw [List.map_flatMap]
    have hctRawNd : ct.Nodup := nodup_of_map_fn ClassInfo.key hctNd
    apply nodup_flatMap_disjoint hctRawNd
    · intro ci hci
      have hmdNd := (hwf.classesValid ci hci).2.2.1
      simp only [List.map_append, List.map_cons, List.map_nil, List.map_map]
      rw [List.nodup_append]
      refine ⟨?_, ?_, ?_⟩
      · have hcomp : (FunEntry.sig ∘ fun m : MethodInfo =>
            ⟨Sig.method ci.key m.name m.paramTys, m.params, m.ret, m.body, ci.pos, some ci.key, ci.tSubst, false⟩) =
            (fun m : MethodInfo => Sig.method ci.key m.name m.paramTys) := rfl
        rw [hcomp]
        have hcomp2 : (fun m : MethodInfo => Sig.method ci.key m.name m.paramTys) =
            (fun p : MethodName × List ParamTy => Sig.method ci.key p.1 p.2) ∘ (fun m => (m.name, m.paramTys)) := rfl
        rw [hcomp2, ← List.map_map]
        exact nodup_map_inj (fun a b h => by cases a; cases b; cases h; rfl) hmdNd
      · simp
      · intro s₁ hs₁ s₂ hs₂ heq
        rw [List.mem_map] at hs₁
        rcases hs₁ with ⟨m, _, rfl⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs₂
        rcases hs₂ with rfl | rfl <;> cases heq
    · intro ci₁ hci₁ ci₂ hci₂ hne s hs₁ hs₂
      have hkne : ci₁.key ≠ ci₂.key := fun hk => hne (eq_of_nodup_map hctNd hci₁ hci₂ hk)
      simp only [List.mem_map, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hs₁ hs₂
      rcases hs₁ with ⟨e₁, (he₁ | rfl | rfl), rfl⟩ <;> rcases hs₂ with ⟨e₂, (he₂ | rfl | rfl), heq⟩
      all_goals
        try (rcases he₁ with ⟨_, _, rfl⟩)
        try (rcases he₂ with ⟨_, _, rfl⟩)
        first
        | cases heq
        | (injection heq with hk; exact hkne hk.symm)
        | (injection heq with hk; exact hkne hk)
  · intro s₁ hs₁ s₂ hs₂ heq
    subst heq
    rw [List.mem_map] at hs₁ hs₂
    rcases hs₁ with ⟨e₁, he₁, rfl⟩
    rcases hs₂ with ⟨e₂, he₂, hs2eq⟩
    rw [List.mem_filterMap] at he₁
    rcases he₁ with ⟨f, _, hfb⟩
    cases hb : f.body with
    | none => simp [hb] at hfb
    | some b =>
      simp only [hb, Option.map_some, Option.some.injEq] at hfb
      subst hfb
      rw [List.mem_flatMap] at he₂
      rcases he₂ with ⟨ci, _, hce⟩
      simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hce
      rcases hce with ⟨m, _, rfl⟩ | rfl | rfl <;> cases hs2eq

private theorem phi_lookup_of_mem {p insts ct φ Δ} (hpt : ProgTyped p insts ct φ Δ)
    {fe : FunEntry} (hmem : fe ∈ φ) : φ.lookup fe.sig = some fe :=
  find?_eq_some_of_nodup_map (phi_sigs_nodup hpt.hinst hpt.hct hpt.hφ hpt.hwf) hmem

private theorem phi_lookup_fn_of_cand {p insts ct φ Δ} (hpt : ProgTyped p insts ct φ Δ)
    {pos : DeclPos} {f : String} {ps : List ParamTy} {ret : Ty}
    (hcand : FnCandidate (flattenProgram p) pos f ps ret) :
    ∃ fe, φ.lookup (.fn f ps) = some fe ∧
      fe.params.map (·.pty) = ps ∧ fe.ret = ⟨ret, false⟩ ∧ fe.ownerCls = none := by
  rcases hcand with ⟨_, d, hdmem, _, hdname, _, hdps, hdret⟩
  have hdef : ∃ d' ∈ (flattenProgram p).fns, ∃ b, d'.body = some b ∧ d'.name = f ∧
      d'.params.map (·.pty) = ps ∧ d'.ret = ret := by
    cases hdb : d.body with
    | some b => exact ⟨d, hdmem, b, hdb, hdname, hdps.symm, hdret.symm⟩
    | none =>
      obtain ⟨d', hd'mem, hd'some, hd'name, hd'ps, hd'ret⟩ :=
        hpt.hwf.fwdFnsConsistent.1 d hdmem (by simp [hdb])
      cases hd'b : d'.body with
      | none => simp [hd'b] at hd'some
      | some b =>
        exact ⟨d', hd'mem, b, hd'b, hd'name.trans hdname, hd'ps.trans hdps.symm, hd'ret.trans hdret.symm⟩
  rcases hdef with ⟨d', hd'mem, b, hd'b, hd'name, hd'ps, hd'ret⟩
  let fe : FunEntry :=
    ⟨.fn d'.name (d'.params.map (·.pty)), d'.params, ⟨d'.ret, false⟩, b, d'.pos, none, [], false⟩
  have hmem : fe ∈ φ := by
    rw [hpt.hφ]; unfold buildFunTable
    apply List.mem_append_left
    rw [List.mem_filterMap]
    exact ⟨d', hd'mem, by simp [hd'b, fe]⟩
  have hlk := phi_lookup_of_mem hpt hmem
  have hsig : fe.sig = .fn f ps := by simp [fe, hd'name, hd'ps]
  rw [hsig] at hlk
  exact ⟨fe, hlk, hd'ps, by simp [fe, hd'ret], rfl⟩

private theorem phi_lookup_method_of_mem {p insts ct φ Δ} (hpt : ProgTyped p insts ct φ Δ)
    {S : ClassKey} {ci : ClassInfo} (hl : ct.lookup S = some ci)
    {md : MethodInfo} (hmd : md ∈ ci.methods) :
    ∃ fe, φ.lookup (.method S md.name md.paramTys) = some fe ∧
      fe.params = md.params ∧ fe.ret = md.ret ∧ fe.ownerCls = some S := by
  have ⟨hci, hk⟩ := ct_lookup_mem hl
  subst hk
  let fe : FunEntry :=
    ⟨.method ci.key md.name md.paramTys, md.params, md.ret, md.body, ci.pos, some ci.key, ci.tSubst, false⟩
  have hmem : fe ∈ φ := by
    rw [hpt.hφ]; unfold buildFunTable
    apply List.mem_append_right
    rw [List.mem_flatMap]
    refine ⟨ci, hci, ?_⟩
    apply List.mem_append_left
    rw [List.mem_map]
    exact ⟨md, hmd, rfl⟩
  exact ⟨fe, phi_lookup_of_mem hpt hmem, rfl, rfl, rfl⟩

private theorem phi_lookup_ctor_of_lookup {p insts ct φ Δ} (hpt : ProgTyped p insts ct φ Δ)
    {C : ClassKey} {ci : ClassInfo} (hl : ct.lookup C = some ci) :
    let ctor := ci.ctor.getD ⟨.pub, [], []⟩
    ∃ fe, φ.lookup (.ctor C ctor.paramTys) = some fe ∧
      fe.params = ctor.params ∧ fe.ret = ⟨.void, false⟩ ∧ fe.ownerCls = some C := by
  have ⟨hci, hk⟩ := ct_lookup_mem hl
  subst hk
  let ctor := ci.ctor.getD ⟨.pub, [], []⟩
  let fe : FunEntry :=
    ⟨.ctor ci.key ctor.paramTys, ctor.params, ⟨.void, false⟩, ctor.body,
     ci.pos, some ci.key, ci.tSubst, true⟩
  have hmem : fe ∈ φ := by
    rw [hpt.hφ]; unfold buildFunTable
    apply List.mem_append_right
    rw [List.mem_flatMap]
    refine ⟨ci, hci, ?_⟩
    apply List.mem_append_right
    simp [fe, ctor]
  exact ⟨fe, phi_lookup_of_mem hpt hmem, rfl, rfl, rfl⟩

private theorem phi_lookup_dtor_of_lookup {p insts ct φ Δ} (hpt : ProgTyped p insts ct φ Δ)
    {C : ClassKey} {ci : ClassInfo} (hl : ct.lookup C = some ci) :
    ∃ fe, φ.lookup (.dtor C) = some fe ∧
      fe.params = [] ∧ fe.ret = ⟨.void, false⟩ ∧ fe.ownerCls = some C := by
  have ⟨hci, hk⟩ := ct_lookup_mem hl
  subst hk
  let dtor := ci.dtor.getD ⟨.pub, false, []⟩
  let fe : FunEntry :=
    ⟨.dtor ci.key, [], ⟨.void, false⟩, dtor.body, ci.pos, some ci.key, ci.tSubst, true⟩
  have hmem : fe ∈ φ := by
    rw [hpt.hφ]; unfold buildFunTable
    apply List.mem_append_right
    rw [List.mem_flatMap]
    refine ⟨ci, hci, ?_⟩
    apply List.mem_append_right
    simp [fe, dtor]
  exact ⟨fe, phi_lookup_of_mem hpt hmem, rfl, rfl, rfl⟩

/-! ## Inheritance chain, fields and virtual dispatch lemmas -/

private theorem chainAux_eq_of_acyc {ct : ClassTable} :
    ∀ (n : Nat) (seen : List ClassKey) (c : ClassKey),
      ClassTable.chainAcyclic.go ct n seen c = true →
      ∀ m, n ≤ m → chainAux ct m c = chainAux ct n c
  | 0, _, _, h, _, _ => by simp [ClassTable.chainAcyclic.go] at h
  | n + 1, seen, c, h, m, hle => by
    cases m with
    | zero => omega
    | succ m' =>
      unfold ClassTable.chainAcyclic.go at h
      split at h
      · cases h
      · cases hl : ct.lookup c with
        | none => simp [hl] at h
        | some ci =>
          simp only [hl] at h
          simp only [chainAux, hl]
          cases hb : ci.base with
          | none => simp
          | some b =>
            simp only [hb] at h ⊢
            rw [chainAux_eq_of_acyc n (c :: seen) b h m' (Nat.le_of_succ_le_succ hle)]

private theorem chain_unfold {ct : ClassTable} {c : ClassKey} {ci : ClassInfo}
    (hl : ct.lookup c = some ci) (hacyc : ct.chainAcyclic c = true) :
    ct.chain c = match ci.base with | none => [c] | some b => c :: ct.chain b := by
  unfold ClassTable.chainAcyclic at hacyc
  unfold ClassTable.chain
  cases hn : ct.length with
  | zero => rw [hn] at hacyc; simp [ClassTable.chainAcyclic.go] at hacyc
  | succ n =>
    rw [hn] at hacyc
    unfold ClassTable.chainAcyclic.go at hacyc
    simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte, hl] at hacyc
    simp only [chainAux, hl]
    cases hb : ci.base with
    | none => simp
    | some b =>
      simp only [hb] at hacyc ⊢
      congr 1
      exact (chainAux_eq_of_acyc n [c] b hacyc (n + 1) (Nat.le_succ n)).symm

private theorem chain_acyc_of_lookup {p insts ct φ Δ} (hpt : ProgTyped p insts ct φ Δ)
    {c : ClassKey} {ci : ClassInfo} (hl : ct.lookup c = some ci) :
    ct.chainAcyclic c = true := by
  have ⟨hci, hk⟩ := ct_lookup_mem hl
  exact hk ▸ (hpt.hwf.classesValid ci hci).2.2.2.2.2.2.1

private theorem chain_go_props {ct : ClassTable}
    (hacyc : ∀ ci ∈ ct, ct.chainAcyclic ci.key = true) :
    ∀ (n : Nat) (seen : List ClassKey) (D₀ : ClassKey),
      n ≤ ct.length →
      ClassTable.chainAcyclic.go ct n seen D₀ = true →
      ∀ D ∈ chainAux ct n D₀,
        (∃ ci, ct.lookup D = some ci) ∧
        (∀ x ∈ ct.chain D, x ∈ chainAux ct n D₀)
  | 0, _, _, _, h => by simp [ClassTable.chainAcyclic.go] at h
  | n + 1, seen, D₀, hle, h => by
    unfold ClassTable.chainAcyclic.go at h
    split at h
    · cases h
    · cases hl : ct.lookup D₀ with
      | none => simp [hl] at h
      | some ci₀ =>
        have ⟨hci₀, hk₀⟩ := ct_lookup_mem hl
        have ha₀ : ct.chainAcyclic D₀ = true := hk₀ ▸ hacyc ci₀ hci₀
        simp only [hl] at h
        cases hb : ci₀.base with
        | none =>
          intro D hD
          simp only [chainAux, hl, hb, List.mem_singleton] at hD
          subst hD
          refine ⟨⟨ci₀, hl⟩, ?_⟩
          intro x hx
          rw [chain_unfold hl ha₀, hb] at hx
          simp only [List.mem_singleton] at hx
          subst hx; simp [chainAux, hl, hb]
        | some b =>
          simp only [hb] at h
          intro D hD
          simp only [chainAux, hl, hb, List.mem_cons] at hD
          rcases hD with rfl | hrest
          · refine ⟨⟨ci₀, hl⟩, ?_⟩
            intro x hx
            simp only [chain_unfold hl ha₀, hb] at hx
            have hcb : ct.chain b = chainAux ct n b :=
              chainAux_eq_of_acyc n (D :: seen) b h ct.length (Nat.le_of_succ_le hle)
            rw [hcb] at hx
            simpa [chainAux, hl, hb] using hx
          · obtain ⟨hlD, hsub⟩ := chain_go_props hacyc n (D₀ :: seen) b (Nat.le_of_succ_le hle) h D hrest
            exact ⟨hlD, fun x hx => by simp only [chainAux, hl, hb, List.mem_cons]; exact Or.inr (hsub x hx)⟩

private theorem chain_mem_lookup {p insts ct φ Δ} (hpt : ProgTyped p insts ct φ Δ)
    {D₀ D : ClassKey} (hmem : D ∈ ct.chain D₀) : ∃ ci, ct.lookup D = some ci := by
  have hacyc : ∀ ci ∈ ct, ct.chainAcyclic ci.key = true :=
    fun ci hci => (hpt.hwf.classesValid ci hci).2.2.2.2.2.2.1
  unfold ClassTable.chain at hmem
  cases hn : ct.length with
  | zero => rw [hn] at hmem; simp [chainAux] at hmem
  | succ n =>
    rw [hn] at hmem
    simp only [chainAux] at hmem
    cases hl : ct.lookup D₀ with
    | none => simp [hl] at hmem
    | some ci₀ =>
      have ha₀ := chain_acyc_of_lookup hpt hl
      have hgo : ClassTable.chainAcyclic.go ct ct.length [] D₀ = true := ha₀
      exact (chain_go_props hacyc ct.length [] D₀ (Nat.le_refl _) hgo D (by rw [hn]; simpa [chainAux, hl] using hmem)).1

private theorem chain_trans {p insts ct φ Δ} (hpt : ProgTyped p insts ct φ Δ)
    {D₀ D B : ClassKey} (hD : D ∈ ct.chain D₀) (hB : B ∈ ct.chain D) :
    B ∈ ct.chain D₀ := by
  have hacyc : ∀ ci ∈ ct, ct.chainAcyclic ci.key = true :=
    fun ci hci => (hpt.hwf.classesValid ci hci).2.2.2.2.2.2.1
  have ⟨ci₀, hl₀⟩ : ∃ ci₀, ct.lookup D₀ = some ci₀ := by
    unfold ClassTable.chain at hD
    cases hn : ct.length with
    | zero => rw [hn] at hD; simp [chainAux] at hD
    | succ n =>
      rw [hn] at hD; simp only [chainAux] at hD
      cases hl : ct.lookup D₀ with
      | none => simp [hl] at hD
      | some ci => exact ⟨ci, rfl⟩
  have hgo : ClassTable.chainAcyclic.go ct ct.length [] D₀ = true :=
    chain_acyc_of_lookup hpt hl₀
  exact (chain_go_props hacyc ct.length [] D₀ (Nat.le_refl _) hgo D hD).2 B hB

private theorem chain_self {p insts ct φ Δ} (hpt : ProgTyped p insts ct φ Δ)
    {C : ClassKey} {ci : ClassInfo} (hl : ct.lookup C = some ci) :
    C ∈ ct.chain C ∧ ct.chain C ≠ [] := by
  have ha := chain_acyc_of_lookup hpt hl
  rw [chain_unfold hl ha]
  cases ci.base <;> simp

private theorem chain_head_eq {p insts ct φ Δ} (hpt : ProgTyped p insts ct φ Δ)
    {C : ClassKey} {ci : ClassInfo} (hl : ct.lookup C = some ci) :
    ∃ bs, ct.chain C = C :: bs := by
  have ha := chain_acyc_of_lookup hpt hl
  rw [chain_unfold hl ha]
  cases ci.base with
  | none => exact ⟨[], rfl⟩
  | some b => exact ⟨ct.chain b, rfl⟩

private theorem chain_bases_zero_arg_ctor {p insts ct φ Δ} (hpt : ProgTyped p insts ct φ Δ) :
    ∀ (n : Nat) (seen : List ClassKey) (D : ClassKey),
      n ≤ ct.length →
      ClassTable.chainAcyclic.go ct n seen D = true →
      ∀ b ∈ (chainAux ct n D).drop 1,
        ∃ bc, ct.effectiveCtor b = some bc ∧ bc.params = []
  | 0, _, _, _, h => by simp [ClassTable.chainAcyclic.go] at h
  | n + 1, seen, D, hle, h => by
    unfold ClassTable.chainAcyclic.go at h
    split at h
    · cases h
    · cases hl : ct.lookup D with
      | none => simp [hl] at h
      | some ci =>
        have ⟨hci, hk⟩ := ct_lookup_mem hl
        simp only [hl] at h
        cases hb : ci.base with
        | none =>
          intro b hmem; simp [chainAux, hl, hb] at hmem
        | some base =>
          simp only [hb] at h
          intro b hmem
          simp only [chainAux, hl, hb, List.drop_succ_cons, List.drop_zero] at hmem
          have hbaseValid := (hpt.hwf.classesValid ci hci).2.2.2.2.2.2.2.1 base hb
          have hcb : ct.chain base = chainAux ct n base :=
            chainAux_eq_of_acyc n (D :: seen) base h ct.length (Nat.le_of_succ_le hle)
          have ⟨ciB, hlB⟩ := chain_mem_lookup hpt (show base ∈ ct.chain base by
            rw [hcb]
            cases n with
            | zero => simp [ClassTable.chainAcyclic.go] at h
            | succ n' =>
              unfold ClassTable.chainAcyclic.go at h
              split at h
              · cases h
              · cases hl' : ct.lookup base with
                | none => simp [hl'] at h
                | some ci' => simp only [chainAux, hl']; cases ci'.base <;> simp)
          have hbaseUnfold := chain_unfold hlB (chain_acyc_of_lookup hpt hlB)
          rw [← hcb, hbaseUnfold] at hmem
          cases hbb : ciB.base with
          | none =>
            simp only [hbb, List.mem_singleton] at hmem
            subst hmem
            obtain ⟨bc, hbc, hbp, _⟩ := hbaseValid.2.1
            exact ⟨bc, hbc, hbp⟩
          | some b2 =>
            simp only [hbb, List.mem_cons] at hmem
            rcases hmem with rfl | htail
            · obtain ⟨bc, hbc, hbp, _⟩ := hbaseValid.2.1
              exact ⟨bc, hbc, hbp⟩
            · have hdrop : b ∈ (chainAux ct n base).drop 1 := by
                rw [← hcb, hbaseUnfold, hbb]; simpa using htail
              exact chain_bases_zero_arg_ctor hpt n (D :: seen) base (Nat.le_of_succ_le hle) h b hdrop

private theorem fields_names_nodup_aux {p insts ct φ Δ} (hpt : ProgTyped p insts ct φ Δ) :
    ∀ (n : Nat) (seen : List ClassKey) (D : ClassKey),
      n ≤ ct.length →
      ClassTable.chainAcyclic.go ct n seen D = true →
      ((ct.fields D).map (·.1.name)).Nodup
  | 0, _, _, _, h => by simp [ClassTable.chainAcyclic.go] at h
  | n + 1, seen, D, hle, h => by
    unfold ClassTable.chainAcyclic.go at h
    split at h
    · cases h
    · cases hl : ct.lookup D with
      | none => simp [hl] at h
      | some ci =>
        have ⟨hci, hk⟩ := ct_lookup_mem hl
        have hcv := hpt.hwf.classesValid ci hci
        have ha := chain_acyc_of_lookup hpt hl
        simp only [hl] at h
        cases hb : ci.base with
        | none =>
          unfold ClassTable.fields
          rw [chain_unfold hl ha, hb]
          simp only [List.reverse_singleton, List.flatMap_cons, List.flatMap_nil,
            List.append_nil, hl, List.map_map]
          have hfn : ((fun x : FieldInfo × ClassKey => x.1.name) ∘ fun f => (f, D)) = FieldInfo.name := rfl
          rw [hfn]; exact hcv.1
        | some base =>
          simp only [hb] at h
          have hih := fields_names_nodup_aux hpt n (D :: seen) base (Nat.le_of_succ_le hle) h
          unfold ClassTable.fields
          rw [chain_unfold hl ha, hb]
          simp only [List.reverse_cons, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
            List.append_nil, hl, List.map_append, List.nodup_append]
          have hfn : ((fun x : FieldInfo × ClassKey => x.1.name) ∘ fun f => (f, D)) = FieldInfo.name := rfl
          refine ⟨hih, by rw [List.map_map, hfn]; exact hcv.1, ?_⟩
          intro name₁ h1 name₂ h2 heq
          subst heq
          rw [List.mem_map] at h1 h2
          rcases h1 with ⟨⟨bf, bk⟩, hbf, rfl⟩
          rcases h2 with ⟨⟨f, fk⟩, hf, hfeq⟩
          rw [List.mem_map] at hf
          rcases hf with ⟨fi, hfi, hpair⟩
          simp only [Prod.mk.injEq] at hpair
          rcases hpair with ⟨rfl, rfl⟩
          rw [List.mem_flatMap] at hbf
          rcases hbf with ⟨k, hkmem, hkm⟩
          rw [List.mem_reverse] at hkmem
          cases hlk : ct.lookup k with
          | none => simp [hlk] at hkm
          | some bi =>
            simp only [hlk, List.mem_map] at hkm
            rcases hkm with ⟨bf', hbf', hpair'⟩
            simp only [Prod.mk.injEq] at hpair'
            rcases hpair' with ⟨rfl, rfl⟩
            have hkbase : k ∈ ct.bases ci.key := by
              unfold ClassTable.bases
              rw [hk, chain_unfold hl ha, hb]
              simpa using hkmem
            exact hcv.2.2.2.2.2.2.2.2 fi hfi k hkbase bi hlk bf' hbf' hfeq.symm

private theorem fields_names_nodup {p insts ct φ Δ} (hpt : ProgTyped p insts ct φ Δ)
    {D : ClassKey} {ci : ClassInfo} (hl : ct.lookup D = some ci) :
    ((ct.fields D).map (·.1.name)).Nodup :=
  fields_names_nodup_aux hpt ct.length [] D (Nat.le_refl _) (chain_acyc_of_lookup hpt hl)

private theorem fields_sub_of_chain {p insts ct φ Δ} (hpt : ProgTyped p insts ct φ Δ)
    {D₀ D : ClassKey} (hmem : D ∈ ct.chain D₀) :
    ∀ x ∈ ct.fields D, x ∈ ct.fields D₀ := by
  intro x hx
  unfold ClassTable.fields at hx ⊢
  rw [List.mem_flatMap] at hx ⊢
  rcases hx with ⟨k, hk, hkx⟩
  rw [List.mem_reverse] at hk
  exact ⟨k, List.mem_reverse.mpr (chain_trans hpt hmem hk), hkx⟩

private theorem memberLookup_field_spec {ct : ClassTable} {κ S : ClassKey}
    {g : String} {fi : FieldInfo}
    (h : ct.memberLookup κ g = some (.field S fi)) :
    S ∈ ct.chain κ ∧ (fi, S) ∈ ct.fields κ ∧ fi.name = g ∧
    ∃ ci, ct.lookup S = some ci ∧ fi ∈ ci.fields := by
  unfold ClassTable.memberLookup at h
  rw [List.findSome?_eq_some_iff] at h
  rcases h with ⟨l₁, k, l₂, hch, hsome, _⟩
  cases hl : ct.lookup k with
  | none => simp [hl] at hsome
  | some ci =>
    simp only [hl] at hsome
    cases hf : ci.fields.find? (·.name == g) with
    | none =>
      simp only [hf] at hsome
      split at hsome <;> simp at hsome
    | some fi' =>
      simp only [hf, Option.some.injEq, MemberHit.field.injEq] at hsome
      rcases hsome with ⟨hkS, hfi'⟩
      subst hkS; subst hfi'
      have hSm : k ∈ ct.chain κ := by rw [hch]; simp
      have hfim : fi' ∈ ci.fields := List.mem_of_find?_eq_some hf
      have hbeq : (fi'.name == g) = true := List.find?_some (p := fun x : FieldInfo => x.name == g) hf
      have hname : fi'.name = g := eq_of_beq hbeq
      have hinf : (fi', k) ∈ ct.fields κ := by
        unfold ClassTable.fields
        rw [List.mem_flatMap]
        refine ⟨k, List.mem_reverse.mpr hSm, ?_⟩
        simp only [hl, List.mem_map]
        exact ⟨fi', hfim, rfl⟩
      exact ⟨hSm, hinf, hname, ci, hl, hfim⟩

private theorem memberLookup_methods_spec {ct : ClassTable} {κ S : ClassKey}
    {m : String} {ms : List MethodInfo}
    (h : ct.memberLookup κ m = some (.methods S ms)) :
    S ∈ ct.chain κ ∧ ∃ ci, ct.lookup S = some ci ∧ ∀ md ∈ ms, md ∈ ci.methods ∧ md.name = .ident m := by
  unfold ClassTable.memberLookup at h
  rw [List.findSome?_eq_some_iff] at h
  rcases h with ⟨l₁, k, l₂, hch, hsome, _⟩
  cases hl : ct.lookup k with
  | none => simp [hl] at hsome
  | some ci =>
    simp only [hl] at hsome
    cases hf : ci.fields.find? (·.name == m) with
    | some _ => simp [hf] at hsome
    | none =>
      simp only [hf] at hsome
      split at hsome
      · cases hsome
      · simp only [Option.some.injEq, MemberHit.methods.injEq] at hsome
        rcases hsome with ⟨rfl, rfl⟩
        refine ⟨by rw [hch]; simp, ci, hl, ?_⟩
        intro md hmd
        have hflt := List.mem_filter.mp hmd
        exact ⟨hflt.1, eq_of_beq hflt.2⟩

private theorem opLookup_spec {ct : ClassTable} {κ S : ClassKey}
    {mn : MethodName} {ms : List MethodInfo}
    (h : ct.opLookup κ mn = some (S, ms)) :
    S ∈ ct.chain κ ∧ ∃ ci, ct.lookup S = some ci ∧ ∀ md ∈ ms, md ∈ ci.methods ∧ md.name = mn := by
  unfold ClassTable.opLookup at h
  rw [List.findSome?_eq_some_iff] at h
  rcases h with ⟨l₁, k, l₂, hch, hsome, _⟩
  cases hl : ct.lookup k with
  | none => simp [hl] at hsome
  | some ci =>
    simp only [hl] at hsome
    split at hsome
    · cases hsome
    · simp only [Option.some.injEq, Prod.mk.injEq] at hsome
      rcases hsome with ⟨rfl, rfl⟩
      refine ⟨by rw [hch]; simp, ci, hl, ?_⟩
      intro md hmd
      have hflt := List.mem_filter.mp hmd
      exact ⟨hflt.1, eq_of_beq hflt.2⟩

private theorem finalOverrider_spec_aux {p insts ct φ Δ} (hpt : ProgTyped p insts ct φ Δ)
    {S : ClassKey} {ciS : ClassInfo} {md : MethodInfo}
    (hlS : ct.lookup S = some ciS) (hmdS : md ∈ ciS.methods)
    (hvirt : ct.virt S md.name md.paramTys = true) :
    ∀ (n : Nat) (seen : List ClassKey) (D : ClassKey),
      n ≤ ct.length →
      ClassTable.chainAcyclic.go ct n seen D = true →
      S ∈ ct.chain D →
      ∃ D' ciD' md',
        ct.finalOverrider D md.name md.paramTys = some (.method D' md.name md.paramTys) ∧
        D' ∈ ct.chain D ∧ ct.lookup D' = some ciD' ∧ md' ∈ ciD'.methods ∧
        md'.name = md.name ∧ md'.paramTys = md.paramTys ∧ md'.ret = md.ret
  | 0, _, _, _, hgo, _ => by simp [ClassTable.chainAcyclic.go] at hgo
  | n + 1, seen, D, hle, hgo, hSinD => by
    unfold ClassTable.chainAcyclic.go at hgo
    split at hgo
    · cases hgo
    · cases hlD : ct.lookup D with
      | none => simp [hlD] at hgo
      | some ciD =>
        have ⟨hciD, hkD⟩ := ct_lookup_mem hlD
        have haD := chain_acyc_of_lookup hpt hlD
        simp only [hlD] at hgo
        have hfoUnfold :
            ct.finalOverrider D md.name md.paramTys =
            if ciD.methods.any (fun m => m.name == md.name && m.paramTys == md.paramTys) then
              some (.method D md.name md.paramTys)
            else
              match ciD.base with
              | none => none
              | some b => ct.finalOverrider b md.name md.paramTys := by
          unfold ClassTable.finalOverrider
          rw [chain_unfold hlD haD]
          cases ciD.base with
          | none =>
            simp only [List.findSome?_cons, hlD]
            cases h : ciD.methods.any (fun m => m.name == md.name && m.paramTys == md.paramTys) <;> simp
          | some b =>
            simp only [List.findSome?_cons, hlD]
            cases h : ciD.methods.any (fun m => m.name == md.name && m.paramTys == md.paramTys) <;> simp
        by_cases hany : ciD.methods.any (fun m => m.name == md.name && m.paramTys == md.paramTys) = true
        · rw [List.any_eq_true] at hany
          rcases hany with ⟨md', hmd', hcond⟩
          simp only [Bool.and_eq_true, beq_iff_eq] at hcond
          have hret : md'.ret = md.ret := by
            by_cases hEq : D = S
            · subst hEq
              rw [hlD] at hlS; cases hlS
              have hnd := (hpt.hwf.classesValid ciS hciD).2.2.1
              have heqm := eq_of_nodup_map hnd hmd' hmdS (Prod.ext hcond.1 hcond.2)
              rw [heqm]
            · have hSb : S ∈ ct.bases ciD.key := by
                unfold ClassTable.bases
                rw [hkD, chain_unfold hlD haD]
                rw [chain_unfold hlD haD] at hSinD
                cases hb : ciD.base with
                | none =>
                  rw [hb] at hSinD
                  simp only [List.mem_singleton] at hSinD
                  exact absurd hSinD.symm hEq
                | some b =>
                  rw [hb] at hSinD
                  rcases List.mem_cons.mp hSinD with heq | htail
                  · exact absurd heq.symm hEq
                  · simpa using htail
              have hmdValid := (hpt.hwf.classesValid ciD hciD).2.2.2.2.1 md' hmd'
              exact hmdValid.2.2.2.2.2 S hSb ciS hlS md hmdS hcond.1.symm hcond.2.symm
                (hcond.1 ▸ hcond.2 ▸ hvirt)
          refine ⟨D, ciD, md', ?_, (chain_self hpt hlD).1, hlD, hmd', hcond.1, hcond.2, hret⟩
          rw [hfoUnfold]
          have hany' : ciD.methods.any (fun m => m.name == md.name && m.paramTys == md.paramTys) = true :=
            List.any_eq_true.mpr ⟨md', hmd', by simp [hcond.1, hcond.2]⟩
          simp [hany']
        · have hanyF : ciD.methods.any (fun m => m.name == md.name && m.paramTys == md.paramTys) = false :=
            Bool.eq_false_iff.mpr hany
          have hne : S ≠ D := by
            intro heq; subst heq
            rw [hlD] at hlS; cases hlS
            have : ciS.methods.any (fun m => m.name == md.name && m.paramTys == md.paramTys) = true :=
              List.any_eq_true.mpr ⟨md, hmdS, by simp⟩
            rw [this] at hanyF; cases hanyF
          cases hb : ciD.base with
          | none =>
            rw [chain_unfold hlD haD, hb] at hSinD
            simp only [List.mem_singleton] at hSinD
            exact absurd hSinD hne
          | some b =>
            simp only [hb] at hgo
            have hSinB : S ∈ ct.chain b := by
              rw [chain_unfold hlD haD, hb] at hSinD
              rcases List.mem_cons.mp hSinD with rfl | htail
              · exact absurd rfl hne
              · exact htail
            obtain ⟨D', ciD', md', hfoB, hD'inB, hlD', hmd', hmn, hps, hret⟩ :=
              finalOverrider_spec_aux hpt hlS hmdS hvirt n (D :: seen) b (Nat.le_of_succ_le hle) hgo hSinB
            refine ⟨D', ciD', md', ?_, ?_, hlD', hmd', hmn, hps, hret⟩
            · rw [hfoUnfold, hanyF]; simp [hb, hfoB]
            · rw [chain_unfold hlD haD, hb]; exact List.mem_cons_of_mem D hD'inB

private theorem finalOverrider_spec {p insts ct φ Δ} (hpt : ProgTyped p insts ct φ Δ)
    {D S : ClassKey} {ciS : ClassInfo} {md : MethodInfo}
    (hSinD : S ∈ ct.chain D) (hlS : ct.lookup S = some ciS)
    (hmdS : md ∈ ciS.methods) (hvirt : ct.virt S md.name md.paramTys = true) :
    ∃ D' ciD' md',
      ct.finalOverrider D md.name md.paramTys = some (.method D' md.name md.paramTys) ∧
      D' ∈ ct.chain D ∧ ct.lookup D' = some ciD' ∧ md' ∈ ciD'.methods ∧
      md'.name = md.name ∧ md'.paramTys = md.paramTys ∧ md'.ret = md.ret := by
  have ⟨ciD, hlD⟩ : ∃ ciD, ct.lookup D = some ciD := by
    unfold ClassTable.chain at hSinD
    cases hn : ct.length with
    | zero => rw [hn] at hSinD; simp [chainAux] at hSinD
    | succ n =>
      rw [hn] at hSinD; simp only [chainAux] at hSinD
      cases hl : ct.lookup D with
      | none => simp [hl] at hSinD
      | some ci => exact ⟨ci, rfl⟩
  exact finalOverrider_spec_aux hpt hlS hmdS hvirt ct.length [] D (Nat.le_refl _)
    (chain_acyc_of_lookup hpt hlD) hSinD

/-! ## Static typing validity helpers -/

/-- Every variable in $`\Gamma` maps to a valid non-{lit}`void`, non-{lit}`nullT` type. -/
def ΓValid (ct : ClassTable) (Γ : TyEnv) : Prop :=
  ∀ x τ, Γ.lookup x = some τ → isValidTy ct τ = true

private theorem ΓValid_extend {ct : ClassTable} {Γ : TyEnv} {x : String} {τ : Ty}
    (hΓ : ΓValid ct Γ) (hτ : isValidTy ct τ = true) :
    ΓValid ct (Γ.extend x τ) := by
  intro y τ' hl
  unfold TyEnv.extend TyEnv.lookup at hl
  simp only [List.find?_cons] at hl
  by_cases hxy : (x == y) = true
  · simp only [hxy, Option.map_some, Option.some.injEq] at hl
    subst hl; exact hτ
  · simp only [hxy] at hl
    exact hΓ y τ' hl

private theorem hasType_class_is_lval {p insts ct φ Δ} (hpt : ProgTyped p insts ct φ Δ)
    {entry : FunEntry} {Γ : TyEnv} {e : Expr} {qn : QualName} {ts : List Ty} {k : ValCat}
    (h : HasType (flattenProgram p) ct Δ entry Γ e (.cls qn ts) k) :
    k = .lv := by
  generalize hty : Ty.cls qn ts = τ at h
  cases h with
  | tVar | tDeref | tField | tCondLval | tIndexBuiltin => rfl
  | tIntLit | tBoolLit | tNullptr | tThis | tNeg | tNot
  | tBinOpArith | tBinOpRel | tBinOpEqBasic | tBinOpEqPtr
  | tAnd | tOr | tCondVoid | tNewObj | tNewArr => cases hty
  | tCondPrBasic _ _ _ _ _ _ _ _ _ _ _ hbas _ _ =>
    rcases hbas with rfl | rfl | rfl <;> cases hty
  | tCondPrPtr _ _ _ _ _ _ _ _ _ _ _ _ _ hcomp _ _ =>
    cases hcomp <;> cases hty
  | tCall _ _ _ _ _ _ _ hvf _ =>
    obtain ⟨⟨_, d, hdmem, _, _, _, _, hdret⟩, _, _⟩ := hvf
    have hvr := (hpt.hwf.fnsTypesValid d hdmem).2.1
    rw [← hdret, ← hty] at hvr
    rcases hvr with h0 | h1
    · cases h0
    · simp [isValidValueTy] at h1
  | tBinOpMember _ _ _ _ _ _ _ _ _ md _ _ _ _ hop hvm _ _ =>
    obtain ⟨_, ci, hlS, hms⟩ := opLookup_spec hop
    have ⟨hci, _⟩ := ct_lookup_mem hlS
    have hmd := (hms md hvm.1).1
    have hvr := (hpt.hwf.classesValid ci hci).2.2.2.2.1 md hmd |>.2.1
    unfold validMethodRet at hvr
    unfold ParamTy.valCat
    cases hbr : md.ret.byRef with
    | true => rfl
    | false =>
      simp only [hbr, Bool.false_eq_true, ↓reduceIte, ← hty] at hvr
      rcases hvr with h0 | h1
      · cases h0
      · simp [isValidValueTy] at h1
  | tMethodCall _ _ _ _ _ _ _ _ md _ _ _ _ hml hvm _ _ =>
    obtain ⟨_, ci, hlS, hms⟩ := memberLookup_methods_spec hml
    have ⟨hci, _⟩ := ct_lookup_mem hlS
    have hmd := (hms md hvm.1).1
    have hvr := (hpt.hwf.classesValid ci hci).2.2.2.2.1 md hmd |>.2.1
    unfold validMethodRet at hvr
    unfold ParamTy.valCat
    cases hbr : md.ret.byRef with
    | true => rfl
    | false =>
      simp only [hbr, Bool.false_eq_true, ↓reduceIte, ← hty] at hvr
      rcases hvr with h0 | h1
      · cases h0
      · simp [isValidValueTy] at h1
  | tIndexMember _ _ _ _ _ _ _ _ md _ _ _ _ hop hvm _ _ =>
    obtain ⟨_, ci, hlS, hms⟩ := opLookup_spec hop
    have ⟨hci, _⟩ := ct_lookup_mem hlS
    have hmd := (hms md hvm.1).1
    have hvr := (hpt.hwf.classesValid ci hci).2.2.2.2.1 md hmd |>.2.1
    unfold validMethodRet at hvr
    unfold ParamTy.valCat
    cases hbr : md.ret.byRef with
    | true => rfl
    | false =>
      simp only [hbr, Bool.false_eq_true, ↓reduceIte, ← hty] at hvr
      rcases hvr with h0 | h1
      · cases h0
      · simp [isValidValueTy] at h1

private theorem hasType_void_is_prval {p insts ct φ Δ} (hpt : ProgTyped p insts ct φ Δ)
    {entry : FunEntry} {Γ : TyEnv} {e : Expr} {k : ValCat}
    (hΓ : ΓValid ct Γ)
    (h : HasType (flattenProgram p) ct Δ entry Γ e .void k) :
    k = .pr := by
  generalize hty : Ty.void = τ at h
  cases h with
  | tIntLit | tBoolLit | tNullptr | tThis | tNeg | tNot
  | tBinOpArith | tBinOpRel | tBinOpEqBasic | tBinOpEqPtr
  | tAnd | tOr | tCondVoid | tCondPrBasic | tCondPrPtr | tCall | tNewObj | tNewArr => rfl
  | tVar x _ hl =>
    have hv := hΓ x _ hl; rw [← hty] at hv; simp [isValidTy] at hv
  | tDeref _ _ _ _ hv =>
    rw [← hty] at hv; simp [isValidTy] at hv
  | tField _ _ _ _ _ _ _ _ hml _ =>
    obtain ⟨_, _, _, ci, hlS, hfim⟩ := memberLookup_field_spec hml
    have ⟨hci, _⟩ := ct_lookup_mem hlS
    have hfv := (hpt.hwf.classesValid ci hci).2.2.2.1 _ hfim
    rw [← hty] at hfv; simp [isValidValueTy] at hfv
  | tCondLval _ _ _ _ _ _ _ _ _ hne _ => exact absurd hty.symm hne
  | tIndexBuiltin _ _ _ _ _ _ _ hv _ _ =>
    rw [← hty] at hv; simp [isValidValueTy] at hv
  | tBinOpMember _ _ _ _ _ _ _ _ _ md _ _ _ _ hop hvm _ _ =>
    obtain ⟨_, ci, hlS, hms⟩ := opLookup_spec hop
    have ⟨hci, _⟩ := ct_lookup_mem hlS
    have hmd := (hms md hvm.1).1
    have hvr := (hpt.hwf.classesValid ci hci).2.2.2.2.1 md hmd |>.2.1
    unfold validMethodRet at hvr
    unfold ParamTy.valCat
    cases hbr : md.ret.byRef with
    | false => rfl
    | true => simp only [hbr, ↓reduceIte, ← hty, isValidTy] at hvr; cases hvr
  | tMethodCall _ _ _ _ _ _ _ _ md _ _ _ _ hml hvm _ _ =>
    obtain ⟨_, ci, hlS, hms⟩ := memberLookup_methods_spec hml
    have ⟨hci, _⟩ := ct_lookup_mem hlS
    have hmd := (hms md hvm.1).1
    have hvr := (hpt.hwf.classesValid ci hci).2.2.2.2.1 md hmd |>.2.1
    unfold validMethodRet at hvr
    unfold ParamTy.valCat
    cases hbr : md.ret.byRef with
    | false => rfl
    | true => simp only [hbr, ↓reduceIte, ← hty, isValidTy] at hvr; cases hvr
  | tIndexMember _ _ _ _ _ _ _ _ md _ _ _ _ hop hvm _ _ =>
    obtain ⟨_, ci, hlS, hms⟩ := opLookup_spec hop
    have ⟨hci, _⟩ := ct_lookup_mem hlS
    have hmd := (hms md hvm.1).1
    have hvr := (hpt.hwf.classesValid ci hci).2.2.2.2.1 md hmd |>.2.1
    unfold validMethodRet at hvr
    unfold ParamTy.valCat
    cases hbr : md.ret.byRef with
    | false => rfl
    | true => simp only [hbr, ↓reduceIte, ← hty, isValidTy] at hvr; cases hvr

private theorem hasType_lval_isValidTy {p insts ct φ Δ} (hpt : ProgTyped p insts ct φ Δ)
    {entry : FunEntry} {Γ : TyEnv} {e : Expr} {τ : Ty}
    (hΓ : ΓValid ct Γ)
    (h : HasType (flattenProgram p) ct Δ entry Γ e τ .lv) :
    isValidTy ct τ = true := by
  generalize hk : ValCat.lv = k at h
  cases h with
  | tVar x _ hl => exact hΓ x _ hl
  | tDeref _ _ _ _ hv => exact hv
  | tField _ _ _ _ _ _ _ _ hml _ =>
    obtain ⟨_, _, _, ci, hlS, hfim⟩ := memberLookup_field_spec hml
    have ⟨hci, _⟩ := ct_lookup_mem hlS
    exact isValidValueTy_isValidTy ((hpt.hwf.classesValid ci hci).2.2.2.1 _ hfim)
  | tCondLval _ _ _ _ _ _ _ ht₂ _ _ _ => exact hasType_lval_isValidTy hpt hΓ ht₂
  | tIndexBuiltin _ _ _ _ _ _ _ hv _ _ => exact isValidValueTy_isValidTy hv
  | tBinOpMember _ _ _ _ _ _ _ _ _ md _ _ _ _ hop hvm _ _ =>
    obtain ⟨_, ci, hlS, hms⟩ := opLookup_spec hop
    have ⟨hci, _⟩ := ct_lookup_mem hlS
    have hmd := (hms md hvm.1).1
    have hvr := (hpt.hwf.classesValid ci hci).2.2.2.2.1 md hmd |>.2.1
    unfold ParamTy.valCat at hk
    cases hbr : md.ret.byRef with
    | false => simp [hbr] at hk
    | true => simpa [validMethodRet, hbr] using hvr
  | tMethodCall _ _ _ _ _ _ _ _ md _ _ _ _ hml hvm _ _ =>
    obtain ⟨_, ci, hlS, hms⟩ := memberLookup_methods_spec hml
    have ⟨hci, _⟩ := ct_lookup_mem hlS
    have hmd := (hms md hvm.1).1
    have hvr := (hpt.hwf.classesValid ci hci).2.2.2.2.1 md hmd |>.2.1
    unfold ParamTy.valCat at hk
    cases hbr : md.ret.byRef with
    | false => simp [hbr] at hk
    | true => simpa [validMethodRet, hbr] using hvr
  | tIndexMember _ _ _ _ _ _ _ _ md _ _ _ _ hop hvm _ _ =>
    obtain ⟨_, ci, hlS, hms⟩ := opLookup_spec hop
    have ⟨hci, _⟩ := ct_lookup_mem hlS
    have hmd := (hms md hvm.1).1
    have hvr := (hpt.hwf.classesValid ci hci).2.2.2.2.1 md hmd |>.2.1
    unfold ParamTy.valCat at hk
    cases hbr : md.ret.byRef with
    | false => simp [hbr] at hk
    | true => simpa [validMethodRet, hbr] using hvr
  | _ => cases hk
termination_by sizeOf e

/-! ## Store, value, result, and environment typing invariants -/

/-- Type classification of an allocated store location in $`\Sigma`. -/
inductive CellTy where
  | valCell (τ : Ty)
  | objCell (D₀ : ClassKey)
  | arrCell (τ : Ty)
  deriving Repr, BEq, DecidableEq

/-- Monotonic location type map $`\Sigma : \mathrm{Loc} \to \mathrm{Option}\,\mathrm{CellTy}`. -/
abbrev StoreTy := Loc → Option CellTy

def StoreTy.Le (Ψ₁ Ψ₂ : StoreTy) : Prop :=
  ∀ ℓ c, Ψ₁ ℓ = some c → Ψ₂ ℓ = some c

private theorem StoreTy.Le.refl (Ψ : StoreTy) : Ψ.Le Ψ :=
  fun _ _ h => h

private theorem StoreTy.Le.trans {Ψ₁ Ψ₂ Ψ₃ : StoreTy}
    (h₁ : Ψ₁.Le Ψ₂) (h₂ : Ψ₂.Le Ψ₃) : Ψ₁.Le Ψ₃ :=
  fun ℓ c hc => h₂ ℓ c (h₁ ℓ c hc)

/-- Extend $`\Sigma` at a single location {lean}`ℓ`. -/
def StoreTy.set (Ψ : StoreTy) (ℓ : Loc) (c : CellTy) : StoreTy :=
  fun ℓ' => if ℓ' = ℓ then some c else Ψ ℓ'

private theorem StoreTy.le_set {Ψ : StoreTy} {ℓ : Loc} {c : CellTy}
    (hnone : Ψ ℓ = none) : Ψ.Le (Ψ.set ℓ c) := by
  intro ℓ' c' h'
  unfold StoreTy.set
  by_cases heq : ℓ' = ℓ
  · subst heq; rw [hnone] at h'; cases h'
  · simp [heq, h']

/-- Runtime value typing $`\mathcal{C}, \Sigma \vdash v : \tau`. -/
def ValHasType (ct : ClassTable) (Ψ : StoreTy) : Val → Ty → Prop
  | .int n, .int => int32Min ≤ n ∧ n ≤ int32Max
  | .bool _, .bool => True
  | .unit, .void => True
  | .null, .nullT => True
  | .null, .ptr τ => isValidTy ct τ = true
  | .ptr ℓ, .ptr τ =>
    (∃ D₀ qn ts, τ = .cls qn ts ∧ Ψ ℓ = some (.objCell D₀) ∧ ⟨qn, ts⟩ ∈ ct.chain D₀) ∨
    (isValidValueTy ct τ = true ∧ Ψ ℓ = some (.arrCell τ))
  | _, _ => False

/-- Expression result typing $`\mathcal{C}, \Sigma \vdash r : \tau, k`. -/
def ResHasType (ct : ClassTable) (Ψ : StoreTy) (r : Result) (τ : Ty) : ValCat → Prop
  | .pr => ∃ v, r = .val v ∧ ValHasType ct Ψ v τ
  | .lv =>
    ∃ ℓ, r = .lval ℓ ∧
      ((∃ D₀ qn ts, τ = .cls qn ts ∧ Ψ ℓ = some (.objCell D₀) ∧ ⟨qn, ts⟩ ∈ ct.chain D₀) ∨
       (isValidValueTy ct τ = true ∧ Ψ ℓ = some (.valCell τ)))

/-- Return result typing matching {lit}`entry.ret`. -/
def RetHasType (ct : ClassTable) (Ψ : StoreTy) (r : Result) (u : ParamTy) : Prop :=
  ResHasType ct Ψ r u.ty (ParamTy.valCat u)

/-- Argument results matching parameter list modes and types. -/
inductive ArgsMatchParams (ct : ClassTable) (Ψ : StoreTy) : List Result → List Param → Prop where
  | nil : ArgsMatchParams ct Ψ [] []
  | consVal {v : Val} {rs : List Result} {p : Param} {ps : List Param} :
      p.pty.byRef = false →
      ValHasType ct Ψ v p.pty.ty →
      ArgsMatchParams ct Ψ rs ps →
      ArgsMatchParams ct Ψ (.val v :: rs) (p :: ps)
  | consRef {ℓ : Loc} {rs : List Result} {p : Param} {ps : List Param} :
      p.pty.byRef = true →
      ResHasType ct Ψ (.lval ℓ) p.pty.ty .lv →
      ArgsMatchParams ct Ψ rs ps →
      ArgsMatchParams ct Ψ (.lval ℓ :: rs) (p :: ps)

/-- Store typing invariant $`\mathcal{C}, \Sigma \vdash \sigma`. -/
structure StoreTyped (ct : ClassTable) (Ψ : StoreTy) (σ : Store) : Prop where
  dom_sub  : ∀ ℓ sv, Store.lookup σ ℓ = some sv → (Ψ ℓ).isSome = true
  bound    : ∀ ℓ c, Ψ ℓ = some c → ℓ < σ.size
  val_ok   : ∀ ℓ v, Store.lookup σ ℓ = some (.val v) →
               ∃ τ, Ψ ℓ = some (.valCell τ) ∧ isValidValueTy ct τ = true ∧ ValHasType ct Ψ v τ
  uninit_ok : ∀ ℓ, Store.lookup σ ℓ = some .uninit →
               ∃ τ, Ψ ℓ = some (.valCell τ) ∧ isValidValueTy ct τ = true
  obj_ok   : ∀ ℓ D₀ D ph fs, Store.lookup σ ℓ = some (.obj D₀ D ph fs) →
               Ψ ℓ = some (.objCell D₀) ∧ (ct.lookup D₀).isSome = true ∧ D ∈ ct.chain D₀ ∧
               (∀ fi k, (fi, k) ∈ ct.fields D₀ →
                 ∃ ℓ_g, fieldLookup fs fi.name = some ℓ_g ∧ Ψ ℓ_g = some (.valCell fi.ty)) ∧
               (∀ p ∈ fs, ∃ τ, Ψ p.2 = some (.valCell τ))
  arr_ok   : ∀ ℓ elems, Store.lookup σ ℓ = some (.arr elems) →
               ∃ τ, Ψ ℓ = some (.arrCell τ) ∧ isValidValueTy ct τ = true ∧
               ∀ ℓᵢ ∈ elems.toList, Ψ ℓᵢ = some (.valCell τ)

/-- Environment typing invariant $`\mathcal{C}, \Sigma \vdash \rho : \Gamma, C?`. -/
structure EnvTyped (ct : ClassTable) (Ψ : StoreTy) (Γ : TyEnv) (ρ : Env)
    (ownerCls : Option ClassKey) : Prop where
  vars_ok : ∀ x τ, Γ.lookup x = some τ →
    ∃ ℓ, ρ.lookup x = some ℓ ∧ ResHasType ct Ψ (.lval ℓ) τ .lv
  this_ok : ∀ C, ownerCls = some C →
    ∃ ℓₜ, ρ.thisLoc = some ℓₜ ∧ Ψ ℓₜ = some (.valCell (.ptr C.toTy))

/-- Preservation of every non-{lit}`.live` object cell across evaluation steps. -/
def NonLivePreserved (σ σ' : Store) : Prop :=
  ∀ ℓ D₀ D ph fs, Store.lookup σ ℓ = some (.obj D₀ D ph fs) → ph ≠ .live →
    Store.lookup σ' ℓ = some (.obj D₀ D ph fs)

/-- Preservation of every non-{lit}`.live` object cell other than {lean}`ℓ_t`. -/
def NonLivePreservedExcept (ℓ_t : Loc) (σ σ' : Store) : Prop :=
  ∀ ℓ D₀ D ph fs, ℓ ≠ ℓ_t → Store.lookup σ ℓ = some (.obj D₀ D ph fs) → ph ≠ .live →
    Store.lookup σ' ℓ = some (.obj D₀ D ph fs)

private theorem NonLivePreserved.refl (σ : Store) : NonLivePreserved σ σ :=
  fun _ _ _ _ _ h _ => h

private theorem NonLivePreserved.trans {σ₁ σ₂ σ₃ : Store}
    (h₁ : NonLivePreserved σ₁ σ₂) (h₂ : NonLivePreserved σ₂ σ₃) :
    NonLivePreserved σ₁ σ₃ :=
  fun ℓ D₀ D ph fs h hnl => h₂ ℓ D₀ D ph fs (h₁ ℓ D₀ D ph fs h hnl) hnl

/-! ## Monotonicity and store-operation preservation lemmas -/

private theorem valHasType_mono {ct : ClassTable} {Ψ₁ Ψ₂ : StoreTy} (hle : Ψ₁.Le Ψ₂)
    {v : Val} {τ : Ty} (h : ValHasType ct Ψ₁ v τ) : ValHasType ct Ψ₂ v τ := by
  cases v <;> cases τ <;> simp only [ValHasType] at h ⊢
  all_goals try exact h
  rcases h with ⟨D₀, qn, ts, hτ, hΨ, hch⟩ | ⟨hv, hΨ⟩
  · exact Or.inl ⟨D₀, qn, ts, hτ, hle _ _ hΨ, hch⟩
  · exact Or.inr ⟨hv, hle _ _ hΨ⟩

private theorem resHasType_mono {ct : ClassTable} {Ψ₁ Ψ₂ : StoreTy} (hle : Ψ₁.Le Ψ₂)
    {r : Result} {τ : Ty} {k : ValCat} (h : ResHasType ct Ψ₁ r τ k) :
    ResHasType ct Ψ₂ r τ k := by
  cases k with
  | pr =>
    rcases h with ⟨v, rfl, hv⟩
    exact ⟨v, rfl, valHasType_mono hle hv⟩
  | lv =>
    rcases h with ⟨ℓ, rfl, hcase⟩
    refine ⟨ℓ, rfl, ?_⟩
    rcases hcase with ⟨D₀, qn, ts, hτ, hΨ, hch⟩ | ⟨hv, hΨ⟩
    · exact Or.inl ⟨D₀, qn, ts, hτ, hle _ _ hΨ, hch⟩
    · exact Or.inr ⟨hv, hle _ _ hΨ⟩

private theorem retHasType_mono {ct : ClassTable} {Ψ₁ Ψ₂ : StoreTy} (hle : Ψ₁.Le Ψ₂)
    {r : Result} {u : ParamTy} (h : RetHasType ct Ψ₁ r u) : RetHasType ct Ψ₂ r u :=
  resHasType_mono hle h

private theorem argsMatchParams_mono {ct : ClassTable} {Ψ₁ Ψ₂ : StoreTy} (hle : Ψ₁.Le Ψ₂)
    {args : List Result} {ps : List Param} (h : ArgsMatchParams ct Ψ₁ args ps) :
    ArgsMatchParams ct Ψ₂ args ps := by
  induction h with
  | nil => exact .nil
  | consVal hbr hv _ ih => exact .consVal hbr (valHasType_mono hle hv) ih
  | consRef hbr hr _ ih => exact .consRef hbr (resHasType_mono hle hr) ih

private theorem envTyped_mono {ct : ClassTable} {Ψ₁ Ψ₂ : StoreTy} (hle : Ψ₁.Le Ψ₂)
    {Γ : TyEnv} {ρ : Env} {owner : Option ClassKey}
    (h : EnvTyped ct Ψ₁ Γ ρ owner) : EnvTyped ct Ψ₂ Γ ρ owner where
  vars_ok x τ hl := by
    obtain ⟨ℓ, hρ, hr⟩ := h.vars_ok x τ hl
    exact ⟨ℓ, hρ, resHasType_mono hle hr⟩
  this_ok C ho := by
    obtain ⟨ℓₜ, hth, hΨ⟩ := h.this_ok C ho
    exact ⟨ℓₜ, hth, hle _ _ hΨ⟩

private theorem envTyped_ΓValid {ct : ClassTable} {Ψ : StoreTy} {Γ : TyEnv} {ρ : Env}
    {owner : Option ClassKey} (hpt : ProgTyped p insts ct φ Δ)
    (h : EnvTyped ct Ψ Γ ρ owner) : ΓValid ct Γ := by
  intro x τ hl
  obtain ⟨ℓ, _, hr⟩ := h.vars_ok x τ hl
  rcases hr with ⟨ℓ', _, hcase⟩
  rcases hcase with ⟨D₀, qn, ts, rfl, _, hch⟩ | ⟨hv, _⟩
  · obtain ⟨ci, hlk⟩ := chain_mem_lookup hpt hch
    exact ct_key_isValidTy hpt hlk
  · exact isValidValueTy_isValidTy hv

private theorem envTyped_extend {ct : ClassTable} {Ψ : StoreTy} {Γ : TyEnv} {ρ : Env}
    {owner : Option ClassKey} {x : String} {τ : Ty} {ℓ : Loc}
    (h : EnvTyped ct Ψ Γ ρ owner) (hr : ResHasType ct Ψ (.lval ℓ) τ .lv) :
    EnvTyped ct Ψ (Γ.extend x τ) (ρ.extend x ℓ) owner where
  vars_ok y τ' hl := by
    unfold TyEnv.extend TyEnv.lookup at hl
    unfold Env.extend Env.lookup
    simp only [List.find?_cons] at hl ⊢
    by_cases hxy : (x == y) = true
    · simp only [hxy, Option.map_some, Option.some.injEq] at hl ⊢
      subst hl; exact ⟨ℓ, rfl, hr⟩
    · simp only [hxy] at hl ⊢
      exact h.vars_ok y τ' hl
  this_ok C ho := h.this_ok C ho

private theorem valHasType_converts {p insts ct φ Δ} (hpt : ProgTyped p insts ct φ Δ)
    {pos : DeclPos} {curCls : Option ClassKey} {Ψ : StoreTy} {v : Val} {τ₁ τ₂ : Ty}
    (hv : ValHasType ct Ψ v τ₁) (hc : Converts ct pos curCls τ₁ τ₂) :
    ValHasType ct Ψ v τ₂ := by
  cases hc with
  | refl => exact hv
  | nullPtr τ hτ =>
    cases v <;> simp only [ValHasType] at hv ⊢
    exact hτ
  | derivedToBase D B hBinD _ =>
    cases v with
    | null =>
      obtain ⟨ciB, hlB⟩ := chain_mem_lookup hpt hBinD
      exact ct_key_isValidTy hpt hlB
    | ptr ℓ =>
      simp only [ValHasType] at hv ⊢
      rcases hv with ⟨D₀, qn, ts, hτ, hΨ, hDinD₀⟩ | ⟨hval, _⟩
      · cases D with | mk qD tsD =>
        simp only [ClassKey.toTy, Ty.cls.injEq] at hτ
        rcases hτ with ⟨rfl, rfl⟩
        exact Or.inl ⟨D₀, B.qn, B.targs, rfl, hΨ, chain_trans hpt hDinD₀ hBinD⟩
      · simp [ClassKey.toTy, isValidValueTy] at hval
    | int _ | bool _ | unit => simp [ValHasType] at hv

private theorem evalBinOp_arith_safe {op : BinOp} {a b : Int}
    (hop : BinOp.isArith op = true) :
    match evalBinOp op (.int a) (.int b) with
    | .stuck => False
    | .err _ => True
    | .ok v => ∃ n, v = .int n ∧ int32Min ≤ n ∧ n ≤ int32Max := by
  have hchk : ∀ x : Int,
      match checkInt32Val x with
      | .stuck => False
      | .err _ => True
      | .ok v => ∃ n, v = .int n ∧ int32Min ≤ n ∧ n ≤ int32Max := fun x => by
    unfold checkInt32Val
    by_cases h : (decide (int32Min ≤ x) && decide (x ≤ int32Max)) = true
    · simp only [h, ↓reduceIte]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨x, rfl, h⟩
    · simp [h]
  cases op <;> simp [BinOp.isArith] at hop
  · exact hchk (a + b)
  · exact hchk (a - b)
  · exact hchk (a * b)
  · simp only [evalBinOp]
    by_cases h0 : (b == 0) = true
    · simp [h0]
    · simp only [h0, Bool.false_eq_true, ↓reduceIte]
      by_cases hov : (a == int32Min && b == -1) = true
      · simp [hov]
      · simp only [hov, Bool.false_eq_true, ↓reduceIte]; exact hchk (a.tdiv b)
  · simp only [evalBinOp]
    by_cases h0 : (b == 0) = true
    · simp [h0]
    · simp only [h0, Bool.false_eq_true, ↓reduceIte]
      by_cases hov : (a == int32Min && b == -1) = true
      · simp [hov]
      · simp only [hov, Bool.false_eq_true, ↓reduceIte]; exact hchk (a.tmod b)

private theorem converts_src_isValidValueTy {ct : ClassTable} {pos : DeclPos}
    {curCls : Option ClassKey} {τ₁ τ₂ : Ty}
    (hconv : Converts ct pos curCls τ₁ τ₂) (hv : isValidTy ct τ₁ = true) :
    isValidValueTy ct τ₁ = true := by
  cases hconv with
  | refl _ h => exact h
  | nullPtr _ _ => simp [isValidTy] at hv
  | derivedToBase _ _ _ _ => simpa [isValidTy, isValidValueTy] using hv

private theorem argsMatchParams_of_paramTys_eq {ct : ClassTable} {Ψ : StoreTy}
    {args : List Result} {ps₁ ps₂ : List Param}
    (h : ArgsMatchParams ct Ψ args ps₁) (heq : ps₂.map (·.pty) = ps₁.map (·.pty)) :
    ArgsMatchParams ct Ψ args ps₂ := by
  induction h generalizing ps₂ with
  | nil =>
    cases ps₂ with
    | nil => exact .nil
    | cons _ _ => simp at heq
  | consVal hbr hv _ ih =>
    cases ps₂ with
    | nil => simp at heq
    | cons q qs =>
      simp only [List.map_cons, List.cons.injEq] at heq
      exact .consVal (heq.1.symm ▸ hbr) (heq.1.symm ▸ hv) (ih heq.2)
  | consRef hbr hr _ ih =>
    cases ps₂ with
    | nil => simp at heq
    | cons q qs =>
      simp only [List.map_cons, List.cons.injEq] at heq
      exact .consRef (heq.1.symm ▸ hbr) (heq.1.symm ▸ hr) (ih heq.2)

private theorem rd_safe {ct : ClassTable} {Ψ : StoreTy} {σ : Store}
    {r : Result} {τ : Ty} {k : ValCat}
    (hst : StoreTyped ct Ψ σ) (hr : ResHasType ct Ψ r τ k)
    (hnonCls : k = .lv → isValidValueTy ct τ = true) :
    match rd σ r with
    | .stuck => False
    | .err _ => True
    | .ok v => ValHasType ct Ψ v τ := by
  cases k with
  | pr =>
    rcases hr with ⟨v, rfl, hv⟩
    simpa [rd] using hv
  | lv =>
    have hvalTy := hnonCls rfl
    rcases hr with ⟨ℓ, rfl, hcase⟩
    have hcell : Ψ ℓ = some (.valCell τ) := by
      rcases hcase with ⟨_, _, _, rfl, _, _⟩ | ⟨_, hΨ⟩
      · simp [isValidValueTy] at hvalTy
      · exact hΨ
    unfold rd
    cases hlk : Store.lookup σ ℓ with
    | none => simp [hlk]
    | some sv =>
      simp only [hlk]
      cases sv with
      | uninit => trivial
      | val v =>
        obtain ⟨τ', hΨ', _, hv'⟩ := hst.val_ok ℓ v hlk
        rw [hcell] at hΨ'; cases hΨ'; exact hv'
      | obj D₀ D ph fs =>
        obtain ⟨hΨ', _⟩ := hst.obj_ok ℓ D₀ D ph fs hlk
        rw [hcell] at hΨ'; cases hΨ'
      | arr elems =>
        obtain ⟨τ', hΨ', _⟩ := hst.arr_ok ℓ elems hlk
        rw [hcell] at hΨ'; cases hΨ'

private theorem lookup_alloc_size (σ : Store) (sv : StoredVal) :
    Store.lookup (Store.alloc σ sv).2 σ.size = some sv :=
  Store.lookup_alloc_eq σ sv

private theorem storeTyped_alloc_val {ct : ClassTable} {Ψ : StoreTy} {σ : Store}
    {v : Val} {τ : Ty}
    (hst : StoreTyped ct Ψ σ) (hτ : isValidValueTy ct τ = true) (hv : ValHasType ct Ψ v τ) :
    let ℓ := (Store.alloc σ (.val v)).1
    let σ' := (Store.alloc σ (.val v)).2
    let Ψ' := Ψ.set ℓ (.valCell τ)
    Ψ.Le Ψ' ∧ StoreTyped ct Ψ' σ' ∧ NonLivePreserved σ σ' ∧ Ψ' ℓ = some (.valCell τ) := by
  have hnone : Ψ σ.size = none := by
    cases h : Ψ σ.size with
    | none => rfl
    | some c => exact absurd (hst.bound σ.size c h) (Nat.lt_irrefl _)
  have hle : Ψ.Le (Ψ.set σ.size (.valCell τ)) := StoreTy.le_set hnone
  refine ⟨hle, ?_, ?_, by simp [StoreTy.set]⟩
  · constructor
    · intro ℓ' sv hlk
      by_cases heq : ℓ' = σ.size
      · subst heq; simp [StoreTy.set]
      · rw [Store.lookup_alloc_ne σ (.val v) heq] at hlk
        have hs := hst.dom_sub ℓ' sv hlk
        cases hΨ : Ψ ℓ' with
        | none => simp [hΨ] at hs
        | some c => simp [hle ℓ' c hΨ]
    · intro ℓ' c hc
      unfold StoreTy.set at hc
      by_cases heq : ℓ' = σ.size
      · subst heq; simp [Store.size_alloc]
      · simp only [Store.fst_alloc, if_neg heq] at hc
        have hlt := hst.bound ℓ' c hc
        rw [Store.size_alloc]; exact Nat.lt_succ_of_lt hlt
    · intro ℓ' v' hlk
      by_cases heq : ℓ' = σ.size
      · subst heq
        rw [lookup_alloc_size] at hlk
        cases hlk
        exact ⟨τ, by simp [StoreTy.set], hτ, valHasType_mono hle hv⟩
      · rw [Store.lookup_alloc_ne σ (.val v) heq] at hlk
        obtain ⟨τ', hΨ', hτ', hv'⟩ := hst.val_ok ℓ' v' hlk
        exact ⟨τ', hle _ _ hΨ', hτ', valHasType_mono hle hv'⟩
    · intro ℓ' hlk
      by_cases heq : ℓ' = σ.size
      · subst heq; rw [lookup_alloc_size] at hlk; cases hlk
      · rw [Store.lookup_alloc_ne σ (.val v) heq] at hlk
        obtain ⟨τ', hΨ', hτ'⟩ := hst.uninit_ok ℓ' hlk
        exact ⟨τ', hle _ _ hΨ', hτ'⟩
    · intro ℓ' D₀ D ph fs hlk
      by_cases heq : ℓ' = σ.size
      · subst heq; rw [lookup_alloc_size] at hlk; cases hlk
      · rw [Store.lookup_alloc_ne σ (.val v) heq] at hlk
        obtain ⟨hΨ', hcl, hch, hfs, hfv⟩ := hst.obj_ok ℓ' D₀ D ph fs hlk
        refine ⟨hle _ _ hΨ', hcl, hch, ?_, ?_⟩
        · intro fi k hmem
          obtain ⟨ℓ_g, hfl, hΨg⟩ := hfs fi k hmem
          exact ⟨ℓ_g, hfl, hle _ _ hΨg⟩
        · intro p hp
          obtain ⟨τp, hΨp⟩ := hfv p hp
          exact ⟨τp, hle _ _ hΨp⟩
    · intro ℓ' elems hlk
      by_cases heq : ℓ' = σ.size
      · subst heq; rw [lookup_alloc_size] at hlk; cases hlk
      · rw [Store.lookup_alloc_ne σ (.val v) heq] at hlk
        obtain ⟨τ', hΨ', hτ', hel⟩ := hst.arr_ok ℓ' elems hlk
        exact ⟨τ', hle _ _ hΨ', hτ', fun ℓᵢ hᵢ => hle _ _ (hel ℓᵢ hᵢ)⟩
  · intro ℓ' D₀ D ph fs hlk _
    have hne : ℓ' ≠ σ.size := Nat.ne_of_lt (Store.lookup_lt_size hlk)
    rw [Store.lookup_alloc_ne σ (.val v) hne]
    exact hlk

private theorem storeTyped_alloc_uninit {ct : ClassTable} {Ψ : StoreTy} {σ : Store}
    {τ : Ty} (hst : StoreTyped ct Ψ σ) (hτ : isValidValueTy ct τ = true) :
    let ℓ := (Store.alloc σ .uninit).1
    let σ' := (Store.alloc σ .uninit).2
    let Ψ' := Ψ.set ℓ (.valCell τ)
    Ψ.Le Ψ' ∧ StoreTyped ct Ψ' σ' ∧ NonLivePreserved σ σ' ∧ Ψ' ℓ = some (.valCell τ) := by
  have hnone : Ψ σ.size = none := by
    cases h : Ψ σ.size with
    | none => rfl
    | some c => exact absurd (hst.bound σ.size c h) (Nat.lt_irrefl _)
  have hle : Ψ.Le (Ψ.set σ.size (.valCell τ)) := StoreTy.le_set hnone
  refine ⟨hle, ?_, ?_, by simp [StoreTy.set]⟩
  · constructor
    · intro ℓ' sv hlk
      by_cases heq : ℓ' = σ.size
      · subst heq; simp [StoreTy.set]
      · rw [Store.lookup_alloc_ne σ .uninit heq] at hlk
        have hs := hst.dom_sub ℓ' sv hlk
        cases hΨ : Ψ ℓ' with
        | none => simp [hΨ] at hs
        | some c => simp [hle ℓ' c hΨ]
    · intro ℓ' c hc
      unfold StoreTy.set at hc
      by_cases heq : ℓ' = σ.size
      · subst heq; simp [Store.size_alloc]
      · simp only [Store.fst_alloc, if_neg heq] at hc
        have hlt := hst.bound ℓ' c hc; rw [Store.size_alloc]; exact Nat.lt_succ_of_lt hlt
    · intro ℓ' v' hlk
      by_cases heq : ℓ' = σ.size
      · subst heq; rw [lookup_alloc_size] at hlk; cases hlk
      · rw [Store.lookup_alloc_ne σ .uninit heq] at hlk
        obtain ⟨τ', hΨ', hτ', hv'⟩ := hst.val_ok ℓ' v' hlk
        exact ⟨τ', hle _ _ hΨ', hτ', valHasType_mono hle hv'⟩
    · intro ℓ' hlk
      by_cases heq : ℓ' = σ.size
      · subst heq; exact ⟨τ, by simp [StoreTy.set], hτ⟩
      · rw [Store.lookup_alloc_ne σ .uninit heq] at hlk
        obtain ⟨τ', hΨ', hτ'⟩ := hst.uninit_ok ℓ' hlk
        exact ⟨τ', hle _ _ hΨ', hτ'⟩
    · intro ℓ' D₀ D ph fs hlk
      by_cases heq : ℓ' = σ.size
      · subst heq; rw [lookup_alloc_size] at hlk; cases hlk
      · rw [Store.lookup_alloc_ne σ .uninit heq] at hlk
        obtain ⟨hΨ', hcl, hch, hfs, hfv⟩ := hst.obj_ok ℓ' D₀ D ph fs hlk
        exact ⟨hle _ _ hΨ', hcl, hch,
          fun fi k hm => let ⟨ℓ_g, hfl, hΨg⟩ := hfs fi k hm; ⟨ℓ_g, hfl, hle _ _ hΨg⟩,
          fun p hp => let ⟨τp, hΨp⟩ := hfv p hp; ⟨τp, hle _ _ hΨp⟩⟩
    · intro ℓ' elems hlk
      by_cases heq : ℓ' = σ.size
      · subst heq; rw [lookup_alloc_size] at hlk; cases hlk
      · rw [Store.lookup_alloc_ne σ .uninit heq] at hlk
        obtain ⟨τ', hΨ', hτ', hel⟩ := hst.arr_ok ℓ' elems hlk
        exact ⟨τ', hle _ _ hΨ', hτ', fun ℓᵢ hᵢ => hle _ _ (hel ℓᵢ hᵢ)⟩
  · intro ℓ' D₀ D ph fs hlk _
    have hne : ℓ' ≠ σ.size := Nat.ne_of_lt (Store.lookup_lt_size hlk)
    rw [Store.lookup_alloc_ne σ .uninit hne]; exact hlk

private theorem storeTyped_update_val {ct : ClassTable} {Ψ : StoreTy} {σ : Store}
    {ℓ : Loc} {v : Val} {τ : Ty}
    (hst : StoreTyped ct Ψ σ) (hΨ : Ψ ℓ = some (.valCell τ))
    (hτ : isValidValueTy ct τ = true) (hv : ValHasType ct Ψ v τ) :
    StoreTyped ct Ψ (Store.update σ ℓ (.val v)) ∧
    NonLivePreserved σ (Store.update σ ℓ (.val v)) := by
  have hlt : ℓ < σ.size := hst.bound ℓ _ hΨ
  constructor
  · constructor
    · intro ℓ' sv hlk
      by_cases heq : ℓ' = ℓ
      · subst heq; simp [hΨ]
      · rw [Store.lookup_update_ne σ (.val v) heq] at hlk; exact hst.dom_sub ℓ' sv hlk
    · intro ℓ' c hc; simp [hst.bound ℓ' c hc]
    · intro ℓ' v' hlk
      by_cases heq : ℓ' = ℓ
      · subst heq
        rw [Store.lookup_update_eq σ (.val v) hlt] at hlk; cases hlk
        exact ⟨τ, hΨ, hτ, hv⟩
      · rw [Store.lookup_update_ne σ (.val v) heq] at hlk; exact hst.val_ok ℓ' v' hlk
    · intro ℓ' hlk
      by_cases heq : ℓ' = ℓ
      · subst heq; rw [Store.lookup_update_eq σ (.val v) hlt] at hlk; cases hlk
      · rw [Store.lookup_update_ne σ (.val v) heq] at hlk; exact hst.uninit_ok ℓ' hlk
    · intro ℓ' D₀ D ph fs hlk
      by_cases heq : ℓ' = ℓ
      · subst heq; rw [Store.lookup_update_eq σ (.val v) hlt] at hlk; cases hlk
      · rw [Store.lookup_update_ne σ (.val v) heq] at hlk; exact hst.obj_ok ℓ' D₀ D ph fs hlk
    · intro ℓ' elems hlk
      by_cases heq : ℓ' = ℓ
      · subst heq; rw [Store.lookup_update_eq σ (.val v) hlt] at hlk; cases hlk
      · rw [Store.lookup_update_ne σ (.val v) heq] at hlk; exact hst.arr_ok ℓ' elems hlk
  · intro ℓ' D₀ D ph fs hlk _
    have hne : ℓ' ≠ ℓ := by
      intro heq; subst heq
      obtain ⟨hobj, _⟩ := hst.obj_ok ℓ' D₀ D ph fs hlk
      rw [hΨ] at hobj; cases hobj
    rw [Store.lookup_update_ne σ (.val v) hne]; exact hlk

private theorem storeTyped_update_obj {ct : ClassTable} {Ψ : StoreTy} {σ : Store}
    {ℓ : Loc} {D₀ D' Dnew : ClassKey} {ph phNew : Phase} {fs : List (String × Loc)}
    (hst : StoreTyped ct Ψ σ)
    (hobj : Store.lookup σ ℓ = some (.obj D₀ D' ph fs))
    (hDnew : Dnew ∈ ct.chain D₀) :
    StoreTyped ct Ψ (Store.update σ ℓ (.obj D₀ Dnew phNew fs)) ∧
    NonLivePreservedExcept ℓ σ (Store.update σ ℓ (.obj D₀ Dnew phNew fs)) := by
  obtain ⟨hΨ, hcl, _, hfs, hfv⟩ := hst.obj_ok ℓ D₀ D' ph fs hobj
  have hlt : ℓ < σ.size := hst.bound ℓ _ hΨ
  constructor
  · constructor
    · intro ℓ' sv hlk
      by_cases heq : ℓ' = ℓ
      · subst heq; simp [hΨ]
      · rw [Store.lookup_update_ne σ _ heq] at hlk; exact hst.dom_sub ℓ' sv hlk
    · intro ℓ' c hc; simp [hst.bound ℓ' c hc]
    · intro ℓ' v' hlk
      by_cases heq : ℓ' = ℓ
      · subst heq; rw [Store.lookup_update_eq σ _ hlt] at hlk; cases hlk
      · rw [Store.lookup_update_ne σ _ heq] at hlk; exact hst.val_ok ℓ' v' hlk
    · intro ℓ' hlk
      by_cases heq : ℓ' = ℓ
      · subst heq; rw [Store.lookup_update_eq σ _ hlt] at hlk; cases hlk
      · rw [Store.lookup_update_ne σ _ heq] at hlk; exact hst.uninit_ok ℓ' hlk
    · intro ℓ' D₀' D'' ph'' fs'' hlk
      by_cases heq : ℓ' = ℓ
      · subst heq; rw [Store.lookup_update_eq σ _ hlt] at hlk; cases hlk
        exact ⟨hΨ, hcl, hDnew, hfs, hfv⟩
      · rw [Store.lookup_update_ne σ _ heq] at hlk; exact hst.obj_ok ℓ' D₀' D'' ph'' fs'' hlk
    · intro ℓ' elems hlk
      by_cases heq : ℓ' = ℓ
      · subst heq; rw [Store.lookup_update_eq σ _ hlt] at hlk; cases hlk
      · rw [Store.lookup_update_ne σ _ heq] at hlk; exact hst.arr_ok ℓ' elems hlk
  · intro ℓ' D₀' D'' ph'' fs'' hne hlk _
    rw [Store.lookup_update_ne σ _ hne]; exact hlk

private theorem storeTyped_free {ct : ClassTable} {Ψ : StoreTy} {σ : Store} {ls : List Loc}
    (hst : StoreTyped ct Ψ σ) :
    StoreTyped ct Ψ (Store.free σ ls) where
  dom_sub ℓ sv hlk := by
    by_cases hm : ℓ ∈ ls
    · rw [Store.lookup_free_mem σ ls hm] at hlk; cases hlk
    · rw [Store.lookup_free_not_mem σ ls hm] at hlk; exact hst.dom_sub ℓ sv hlk
  bound ℓ c hc := by simp [hst.bound ℓ c hc]
  val_ok ℓ v hlk := by
    by_cases hm : ℓ ∈ ls
    · rw [Store.lookup_free_mem σ ls hm] at hlk; cases hlk
    · rw [Store.lookup_free_not_mem σ ls hm] at hlk; exact hst.val_ok ℓ v hlk
  uninit_ok ℓ hlk := by
    by_cases hm : ℓ ∈ ls
    · rw [Store.lookup_free_mem σ ls hm] at hlk; cases hlk
    · rw [Store.lookup_free_not_mem σ ls hm] at hlk; exact hst.uninit_ok ℓ hlk
  obj_ok ℓ D₀ D ph fs hlk := by
    by_cases hm : ℓ ∈ ls
    · rw [Store.lookup_free_mem σ ls hm] at hlk; cases hlk
    · rw [Store.lookup_free_not_mem σ ls hm] at hlk; exact hst.obj_ok ℓ D₀ D ph fs hlk
  arr_ok ℓ elems hlk := by
    by_cases hm : ℓ ∈ ls
    · rw [Store.lookup_free_mem σ ls hm] at hlk; cases hlk
    · rw [Store.lookup_free_not_mem σ ls hm] at hlk; exact hst.arr_ok ℓ elems hlk

private theorem free_nonObj_nonLivePreserved {ct : ClassTable} {Ψ : StoreTy} {σ : Store}
    {ls : List Loc} (hst : StoreTyped ct Ψ σ)
    (hno : ∀ ℓ ∈ ls, ∀ D₀, Ψ ℓ ≠ some (.objCell D₀)) :
    NonLivePreserved σ (Store.free σ ls) := by
  intro ℓ D₀ D ph fs hlk _
  have hnot : ℓ ∉ ls := by
    intro hm
    exact hno ℓ hm D₀ (hst.obj_ok ℓ D₀ D ph fs hlk).1
  rw [Store.lookup_free_not_mem σ ls hnot]; exact hlk

private theorem initValToVal_typed {ct : ClassTable} {Ψ : StoreTy} {τ : Ty} {iv : InitVal}
    (hτ : isValidValueTy ct τ = true) (hiv : τ.initVal? = some iv) :
    ValHasType ct Ψ (initValToVal iv) τ := by
  cases τ with
  | int => simp [Ty.initVal?] at hiv; subst hiv; simp [initValToVal, ValHasType, int32Min, int32Max]
  | bool => simp [Ty.initVal?] at hiv; subst hiv; simp [initValToVal, ValHasType]
  | ptr t =>
    simp [Ty.initVal?] at hiv; subst hiv
    simp [initValToVal, ValHasType]
    simpa [isValidValueTy] using hτ
  | void | cls _ _ | tparam _ | nullT => simp [Ty.initVal?] at hiv

private theorem allocArrayElemsAux_safe {ct : ClassTable}
    {τ : Ty} {iv : InitVal} (hτ : isValidValueTy ct τ = true) (hiv : τ.initVal? = some iv) :
    ∀ (n : Nat) (acc : Array Loc) (Ψ : StoreTy) (σ : Store),
      StoreTyped ct Ψ σ →
      (∀ ℓ ∈ acc.toList, Ψ ℓ = some (.valCell τ)) →
      let p := allocArrayElemsAux σ (initValToVal iv) acc n
      ∃ Ψ', Ψ.Le Ψ' ∧ StoreTyped ct Ψ' p.2 ∧ NonLivePreserved σ p.2 ∧
        ∀ ℓ ∈ p.1.toList, Ψ' ℓ = some (.valCell τ)
  | 0, acc, Ψ, σ, hst, hacc => ⟨Ψ, StoreTy.Le.refl Ψ, hst, NonLivePreserved.refl σ, hacc⟩
  | n + 1, acc, Ψ, σ, hst, hacc => by
    unfold allocArrayElemsAux
    have hv : ValHasType ct Ψ (initValToVal iv) τ := initValToVal_typed hτ hiv
    have hstep := storeTyped_alloc_val hst hτ hv
    rcases hstep with ⟨hle1, hst1, hnl1, hΨ1⟩
    have hacc1 : ∀ ℓ ∈ (acc.push (Store.alloc σ (.val (initValToVal iv))).1).toList,
        (Ψ.set (Store.alloc σ (.val (initValToVal iv))).1 (.valCell τ)) ℓ = some (.valCell τ) := by
      intro ℓ hmem
      rw [Array.toList_push, List.mem_append, List.mem_singleton] at hmem
      rcases hmem with h1 | rfl
      · exact hle1 _ _ (hacc ℓ h1)
      · exact hΨ1
    obtain ⟨Ψ', hle2, hst2, hnl2, helems⟩ :=
      allocArrayElemsAux_safe hτ hiv n (acc.push (Store.alloc σ (.val (initValToVal iv))).1)
        _ (Store.alloc σ (.val (initValToVal iv))).2 hst1 hacc1
    exact ⟨Ψ', hle1.trans hle2, hst2, hnl1.trans hnl2, helems⟩

private theorem storeTyped_alloc_arr {ct : ClassTable} {Ψ : StoreTy} {σ : Store}
    {τ : Ty} {elems : Array Loc}
    (hst : StoreTyped ct Ψ σ) (hτ : isValidValueTy ct τ = true)
    (hel : ∀ ℓ ∈ elems.toList, Ψ ℓ = some (.valCell τ)) :
    let ℓ := (Store.alloc σ (.arr elems)).1
    let σ' := (Store.alloc σ (.arr elems)).2
    let Ψ' := Ψ.set ℓ (.arrCell τ)
    Ψ.Le Ψ' ∧ StoreTyped ct Ψ' σ' ∧ NonLivePreserved σ σ' ∧ Ψ' ℓ = some (.arrCell τ) := by
  have hnone : Ψ σ.size = none := by
    cases h : Ψ σ.size with
    | none => rfl
    | some c => exact absurd (hst.bound σ.size c h) (Nat.lt_irrefl _)
  have hle : Ψ.Le (Ψ.set σ.size (.arrCell τ)) := StoreTy.le_set hnone
  refine ⟨hle, ?_, ?_, by simp [StoreTy.set]⟩
  · constructor
    · intro ℓ' sv hlk
      by_cases heq : ℓ' = σ.size
      · subst heq; simp [StoreTy.set]
      · rw [Store.lookup_alloc_ne σ (.arr elems) heq] at hlk
        have hs := hst.dom_sub ℓ' sv hlk
        cases hΨ : Ψ ℓ' with
        | none => simp [hΨ] at hs
        | some c => simp [hle ℓ' c hΨ]
    · intro ℓ' c hc
      unfold StoreTy.set at hc
      by_cases heq : ℓ' = σ.size
      · subst heq; simp [Store.size_alloc]
      · simp only [Store.fst_alloc, if_neg heq] at hc
        have hlt := hst.bound ℓ' c hc; rw [Store.size_alloc]; exact Nat.lt_succ_of_lt hlt
    · intro ℓ' v' hlk
      by_cases heq : ℓ' = σ.size
      · subst heq; rw [lookup_alloc_size] at hlk; cases hlk
      · rw [Store.lookup_alloc_ne σ (.arr elems) heq] at hlk
        obtain ⟨τ', hΨ', hτ', hv'⟩ := hst.val_ok ℓ' v' hlk
        exact ⟨τ', hle _ _ hΨ', hτ', valHasType_mono hle hv'⟩
    · intro ℓ' hlk
      by_cases heq : ℓ' = σ.size
      · subst heq; rw [lookup_alloc_size] at hlk; cases hlk
      · rw [Store.lookup_alloc_ne σ (.arr elems) heq] at hlk
        obtain ⟨τ', hΨ', hτ'⟩ := hst.uninit_ok ℓ' hlk
        exact ⟨τ', hle _ _ hΨ', hτ'⟩
    · intro ℓ' D₀ D ph fs hlk
      by_cases heq : ℓ' = σ.size
      · subst heq; rw [lookup_alloc_size] at hlk; cases hlk
      · rw [Store.lookup_alloc_ne σ (.arr elems) heq] at hlk
        obtain ⟨hΨ', hcl, hch, hfs, hfv⟩ := hst.obj_ok ℓ' D₀ D ph fs hlk
        exact ⟨hle _ _ hΨ', hcl, hch,
          fun fi k hm => let ⟨ℓ_g, hfl, hΨg⟩ := hfs fi k hm; ⟨ℓ_g, hfl, hle _ _ hΨg⟩,
          fun p hp => let ⟨τp, hΨp⟩ := hfv p hp; ⟨τp, hle _ _ hΨp⟩⟩
    · intro ℓ' elems' hlk
      by_cases heq : ℓ' = σ.size
      · subst heq
        rw [lookup_alloc_size] at hlk; cases hlk
        exact ⟨τ, by simp [StoreTy.set], hτ, fun ℓᵢ hᵢ => hle _ _ (hel ℓᵢ hᵢ)⟩
      · rw [Store.lookup_alloc_ne σ (.arr elems) heq] at hlk
        obtain ⟨τ', hΨ', hτ', hel'⟩ := hst.arr_ok ℓ' elems' hlk
        exact ⟨τ', hle _ _ hΨ', hτ', fun ℓᵢ hᵢ => hle _ _ (hel' ℓᵢ hᵢ)⟩
  · intro ℓ' D₀ D ph fs hlk _
    have hne : ℓ' ≠ σ.size := Nat.ne_of_lt (Store.lookup_lt_size hlk)
    rw [Store.lookup_alloc_ne σ (.arr elems) hne]; exact hlk

private theorem allocFields_safe {ct : ClassTable} :
    ∀ (flds : List (FieldInfo × ClassKey)) (zeroInit : Bool) (Ψ : StoreTy) (σ : Store),
      StoreTyped ct Ψ σ →
      (flds.map (·.1.name)).Nodup →
      (∀ fi k, (fi, k) ∈ flds → isValidValueTy ct fi.ty = true) →
      let initList := flds.map fun (f, _) => (f.name, if zeroInit then f.ty.initVal? else none)
      let p := allocFields σ initList
      ∃ Ψ', Ψ.Le Ψ' ∧ StoreTyped ct Ψ' p.2 ∧ NonLivePreserved σ p.2 ∧
        (∀ fi k, (fi, k) ∈ flds → ∃ ℓ_g, fieldLookup p.1 fi.name = some ℓ_g ∧ Ψ' ℓ_g = some (.valCell fi.ty)) ∧
        (∀ q ∈ p.1, ∃ τ, Ψ' q.2 = some (.valCell τ))
  | [], _, Ψ, σ, hst, _, _ =>
    ⟨Ψ, StoreTy.Le.refl Ψ, hst, NonLivePreserved.refl σ, (fun _ _ hm => nomatch hm), (fun _ hm => nomatch hm)⟩
  | (fi, k) :: rest, zeroInit, Ψ, σ, hst, hnd, hval => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hfiVal : isValidValueTy ct fi.ty = true := hval fi k (List.mem_cons_self ..)
    have hrestVal : ∀ fi' k', (fi', k') ∈ rest → isValidValueTy ct fi'.ty = true :=
      fun fi' k' hm => hval fi' k' (List.mem_cons_of_mem _ hm)
    simp only [List.map_cons, allocFields]
    cases hiv : (if zeroInit then fi.ty.initVal? else none) with
    | none =>
      have hstep := storeTyped_alloc_uninit hst hfiVal
      rcases hstep with ⟨hle1, hst1, hnl1, hΨ1⟩
      obtain ⟨Ψ', hle2, hst2, hnl2, hfs2, hfv2⟩ :=
        allocFields_safe rest zeroInit _ (Store.alloc σ .uninit).2 hst1 hnd.2 hrestVal
      refine ⟨Ψ', hle1.trans hle2, hst2, hnl1.trans hnl2, ?_, ?_⟩
      · intro fi' k' hm
        rcases List.mem_cons.mp hm with hpair | hm'
        · cases hpair
          exact ⟨(Store.alloc σ .uninit).1, by simp [fieldLookup], hle2 _ _ hΨ1⟩
        · have hne : fi.name ≠ fi'.name := fun heq =>
            hnd.1 (heq ▸ List.mem_map.mpr ⟨(fi', k'), hm', rfl⟩)
          obtain ⟨ℓ_g, hfl, hΨg⟩ := hfs2 fi' k' hm'
          have hbeq : (fi.name == fi'.name) = false := beq_false_of_ne hne
          exact ⟨ℓ_g, by simpa [fieldLookup, hbeq] using hfl, hΨg⟩
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact ⟨fi.ty, hle2 _ _ hΨ1⟩
        · exact hfv2 q hq'
    | some iv =>
      have htyIv : fi.ty.initVal? = some iv := by
        cases zeroInit with
        | false => simp at hiv
        | true => simpa using hiv
      have hv : ValHasType ct Ψ (initValToVal iv) fi.ty := initValToVal_typed hfiVal htyIv
      have hstep := storeTyped_alloc_val hst hfiVal hv
      rcases hstep with ⟨hle1, hst1, hnl1, hΨ1⟩
      obtain ⟨Ψ', hle2, hst2, hnl2, hfs2, hfv2⟩ :=
        allocFields_safe rest zeroInit _ (Store.alloc σ (.val (initValToVal iv))).2 hst1 hnd.2 hrestVal
      refine ⟨Ψ', hle1.trans hle2, hst2, hnl1.trans hnl2, ?_, ?_⟩
      · intro fi' k' hm
        rcases List.mem_cons.mp hm with hpair | hm'
        · cases hpair
          exact ⟨(Store.alloc σ (.val (initValToVal iv))).1, by simp [fieldLookup], hle2 _ _ hΨ1⟩
        · have hne : fi.name ≠ fi'.name := fun heq =>
            hnd.1 (heq ▸ List.mem_map.mpr ⟨(fi', k'), hm', rfl⟩)
          obtain ⟨ℓ_g, hfl, hΨg⟩ := hfs2 fi' k' hm'
          have hbeq : (fi.name == fi'.name) = false := beq_false_of_ne hne
          exact ⟨ℓ_g, by simpa [fieldLookup, hbeq] using hfl, hΨg⟩
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact ⟨fi.ty, hle2 _ _ hΨ1⟩
        · exact hfv2 q hq'

private theorem storeTyped_alloc_obj {ct : ClassTable} {Ψ : StoreTy} {σ : Store}
    {D₀ C₁ : ClassKey} {fs : List (String × Loc)}
    (hst : StoreTyped ct Ψ σ)
    (hcl : (ct.lookup D₀).isSome = true) (hC₁ : C₁ ∈ ct.chain D₀)
    (hfs : ∀ fi k, (fi, k) ∈ ct.fields D₀ → ∃ ℓ_g, fieldLookup fs fi.name = some ℓ_g ∧ Ψ ℓ_g = some (.valCell fi.ty))
    (hfv : ∀ p ∈ fs, ∃ τ, Ψ p.2 = some (.valCell τ)) :
    let ℓ := (Store.alloc σ (.obj D₀ C₁ .constructing fs)).1
    let σ' := (Store.alloc σ (.obj D₀ C₁ .constructing fs)).2
    let Ψ' := Ψ.set ℓ (.objCell D₀)
    Ψ.Le Ψ' ∧ StoreTyped ct Ψ' σ' ∧ NonLivePreserved σ σ' ∧ Ψ' ℓ = some (.objCell D₀) := by
  have hnone : Ψ σ.size = none := by
    cases h : Ψ σ.size with
    | none => rfl
    | some c => exact absurd (hst.bound σ.size c h) (Nat.lt_irrefl _)
  have hle : Ψ.Le (Ψ.set σ.size (.objCell D₀)) := StoreTy.le_set hnone
  refine ⟨hle, ?_, ?_, by simp [StoreTy.set]⟩
  · constructor
    · intro ℓ' sv hlk
      by_cases heq : ℓ' = σ.size
      · subst heq; simp [StoreTy.set]
      · rw [Store.lookup_alloc_ne σ _ heq] at hlk
        have hs := hst.dom_sub ℓ' sv hlk
        cases hΨ : Ψ ℓ' with
        | none => simp [hΨ] at hs
        | some c => simp [hle ℓ' c hΨ]
    · intro ℓ' c hc
      unfold StoreTy.set at hc
      by_cases heq : ℓ' = σ.size
      · subst heq; simp [Store.size_alloc]
      · simp only [Store.fst_alloc, if_neg heq] at hc
        have hlt := hst.bound ℓ' c hc; rw [Store.size_alloc]; exact Nat.lt_succ_of_lt hlt
    · intro ℓ' v' hlk
      by_cases heq : ℓ' = σ.size
      · subst heq; rw [lookup_alloc_size] at hlk; cases hlk
      · rw [Store.lookup_alloc_ne σ _ heq] at hlk
        obtain ⟨τ', hΨ', hτ', hv'⟩ := hst.val_ok ℓ' v' hlk
        exact ⟨τ', hle _ _ hΨ', hτ', valHasType_mono hle hv'⟩
    · intro ℓ' hlk
      by_cases heq : ℓ' = σ.size
      · subst heq; rw [lookup_alloc_size] at hlk; cases hlk
      · rw [Store.lookup_alloc_ne σ _ heq] at hlk
        obtain ⟨τ', hΨ', hτ'⟩ := hst.uninit_ok ℓ' hlk
        exact ⟨τ', hle _ _ hΨ', hτ'⟩
    · intro ℓ' D₀' D' ph' fs' hlk
      by_cases heq : ℓ' = σ.size
      · subst heq
        rw [lookup_alloc_size] at hlk; cases hlk
        exact ⟨by simp [StoreTy.set], hcl, hC₁,
          fun fi k hm => let ⟨ℓ_g, hfl, hΨg⟩ := hfs fi k hm; ⟨ℓ_g, hfl, hle _ _ hΨg⟩,
          fun p hp => let ⟨τp, hΨp⟩ := hfv p hp; ⟨τp, hle _ _ hΨp⟩⟩
      · rw [Store.lookup_alloc_ne σ _ heq] at hlk
        obtain ⟨hΨ', hcl', hch', hfs', hfv'⟩ := hst.obj_ok ℓ' D₀' D' ph' fs' hlk
        exact ⟨hle _ _ hΨ', hcl', hch',
          fun fi k hm => let ⟨ℓ_g, hfl, hΨg⟩ := hfs' fi k hm; ⟨ℓ_g, hfl, hle _ _ hΨg⟩,
          fun p hp => let ⟨τp, hΨp⟩ := hfv' p hp; ⟨τp, hle _ _ hΨp⟩⟩
    · intro ℓ' elems hlk
      by_cases heq : ℓ' = σ.size
      · subst heq; rw [lookup_alloc_size] at hlk; cases hlk
      · rw [Store.lookup_alloc_ne σ _ heq] at hlk
        obtain ⟨τ', hΨ', hτ', hel⟩ := hst.arr_ok ℓ' elems hlk
        exact ⟨τ', hle _ _ hΨ', hτ', fun ℓᵢ hᵢ => hle _ _ (hel ℓᵢ hᵢ)⟩
  · intro ℓ' D₀' D' ph' fs' hlk _
    have hne : ℓ' ≠ σ.size := Nat.ne_of_lt (Store.lookup_lt_size hlk)
    rw [Store.lookup_alloc_ne σ _ hne]; exact hlk

private theorem bindParams_safe {ct : ClassTable}
    {ps : List Param} {args : List Result} {Ψ : StoreTy} {σ : Store}
    (hst : StoreTyped ct Ψ σ)
    (hvps : ∀ p ∈ ps, validParamTy ct p.pty)
    (hamp : ArgsMatchParams ct Ψ args ps) :
    ∃ vars σ' L Ψ',
      bindParams σ ps args = some (vars, σ', L) ∧
      Ψ.Le Ψ' ∧ StoreTyped ct Ψ' σ' ∧ NonLivePreserved σ σ' ∧
      (∀ ℓ ∈ L, ∃ τ, Ψ' ℓ = some (.valCell τ)) ∧
      (∀ x τ, (paramEnv ps).lookup x = some τ →
        ∃ ℓ, (vars.find? (·.1 == x)).map (·.2) = some ℓ ∧ ResHasType ct Ψ' (.lval ℓ) τ .lv) := by
  induction ps generalizing args Ψ σ with
  | nil =>
    cases hamp
    exact ⟨[], σ, [], Ψ, rfl, StoreTy.Le.refl Ψ, hst, NonLivePreserved.refl σ,
      (fun _ hm => nomatch hm), (fun _ _ hl => by simp [paramEnv, TyEnv.lookup] at hl)⟩
  | cons p ps ih =>
    cases hamp with
    | @consVal v _ _ _ hbr hv hrest =>
      have hvp := hvps p (List.mem_cons_self ..)
      simp only [validParamTy, hbr, Bool.false_eq_true, ↓reduceIte] at hvp
      have hstep := storeTyped_alloc_val hst hvp hv
      rcases hstep with ⟨hle1, hst1, hnl1, hΨ1⟩
      obtain ⟨vars, σ', L, Ψ', hbp, hle2, hst2, hnl2, hL, hvars⟩ :=
        ih hst1 (fun q hq => hvps q (List.mem_cons_of_mem p hq))
          (argsMatchParams_mono hle1 hrest)
      refine ⟨(p.name, (Store.alloc σ (.val v)).1) :: vars, σ',
        (Store.alloc σ (.val v)).1 :: L, Ψ', ?_, hle1.trans hle2, hst2, hnl1.trans hnl2, ?_, ?_⟩
      · simp [bindParams, hbr, hbp]
      · intro ℓ hm
        rcases List.mem_cons.mp hm with rfl | hm'
        · exact ⟨p.pty.ty, hle2 _ _ hΨ1⟩
        · exact hL ℓ hm'
      · intro x τ hl
        unfold paramEnv TyEnv.lookup at hl
        simp only [List.map_cons, List.find?_cons] at hl ⊢
        by_cases hpx : (p.name == x) = true
        · simp only [hpx, Option.map_some, Option.some.injEq] at hl ⊢
          subst hl
          exact ⟨_, rfl, ⟨_, rfl, Or.inr ⟨hvp, hle2 _ _ hΨ1⟩⟩⟩
        · simp only [hpx] at hl ⊢
          exact hvars x τ hl
    | @consRef ℓ _ _ _ hbr hr hrest =>
      obtain ⟨vars, σ', L, Ψ', hbp, hle, hst', hnl, hL, hvars⟩ :=
        ih hst (fun q hq => hvps q (List.mem_cons_of_mem p hq)) hrest
      refine ⟨(p.name, ℓ) :: vars, σ', L, Ψ', ?_, hle, hst', hnl, hL, ?_⟩
      · simp [bindParams, hbr, hbp]
      · intro x τ hl
        unfold paramEnv TyEnv.lookup at hl
        simp only [List.map_cons, List.find?_cons] at hl ⊢
        by_cases hpx : (p.name == x) = true
        · simp only [hpx, Option.map_some, Option.some.injEq] at hl ⊢
          subst hl
          exact ⟨_, rfl, resHasType_mono hle hr⟩
        · simp only [hpx] at hl ⊢
          exact hvars x τ hl

private theorem entry_params_valid {p insts ct φ Δ} (hpt : ProgTyped p insts ct φ Δ)
    {fe : FunEntry} (hmem : fe ∈ φ) :
    ∀ pr ∈ fe.params, validParamTy ct pr.pty := by
  rw [hpt.hφ] at hmem
  unfold buildFunTable at hmem
  rcases List.mem_append.mp hmem with htop | hcls
  · rw [List.mem_filterMap] at htop
    rcases htop with ⟨f, hf, hfb⟩
    cases hb : f.body with
    | none => simp [hb] at hfb
    | some b =>
      simp only [hb, Option.map_some, Option.some.injEq] at hfb
      subst hfb
      intro pr hpr
      exact ((hpt.hwf.fnsTypesValid f hf).2.2.2 pr hpr).1
  · rw [List.mem_flatMap] at hcls
    rcases hcls with ⟨ci, hci, hce⟩
    have hcv := hpt.hwf.classesValid ci hci
    rcases List.mem_append.mp hce with hms | hcd
    · rw [List.mem_map] at hms
      rcases hms with ⟨m, hm, rfl⟩
      exact (hcv.2.2.2.2.1 m hm).2.2.1
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcd
      rcases hcd with rfl | rfl
      · cases hc : ci.ctor with
        | none => intro pr hpr; simp at hpr
        | some c => simpa [hc] using (hcv.2.2.2.2.2.1 c hc).2
      · intro pr hpr; simp at hpr

/-! ## Main mutual preservation and progress theorem on {lit}`(fuel, tag, sub)` -/

set_option maxHeartbeats 4000000 in
mutual

/-- Type safety of {name}`CoreCpp.Bare.Eval.evalExpr` by mutual well-founded
induction on {lit}`(fuel, 1, sizeOf e)`. -/
theorem evalExpr_safe {p insts ct φ Δ} (hpt : ProgTyped p insts ct φ Δ)
    (fuel : Nat) {entry : FunEntry} {Γ : TyEnv} {ρ : Env} {Ψ : StoreTy} {σ : Store}
    {e : Expr} {τ : Ty} {k : ValCat}
    (hentry : entry ∈ φ) (hst : StoreTyped ct Ψ σ)
    (henv : EnvTyped ct Ψ Γ ρ entry.ownerCls)
    (ht : HasType (flattenProgram p) ct Δ entry Γ e τ k) :
    match evalExpr fuel ct φ Δ entry ρ σ e with
    | .stuck _ => False
    | .outOfFuel => True
    | .done (o, σ') =>
      ∃ Ψ', Ψ.Le Ψ' ∧ StoreTyped ct Ψ' σ' ∧ NonLivePreserved σ σ' ∧
        (∀ r, o = .res r → ResHasType ct Ψ' r τ k) := by
  have hΓV : ΓValid ct Γ := envTyped_ΓValid hpt henv
  cases ht with
  | tIntLit z hle =>
    simp only [evalExpr]
    refine ⟨Ψ, StoreTy.Le.refl Ψ, hst, NonLivePreserved.refl σ, ?_⟩
    intro r hr; cases hr
    refine ⟨.int (Int.ofNat z), rfl, ?_⟩
    simp only [ValHasType, int32Min, int32Max, Int.ofNat_eq_natCast]; omega
  | tBoolLit b =>
    simp only [evalExpr]
    refine ⟨Ψ, StoreTy.Le.refl Ψ, hst, NonLivePreserved.refl σ, ?_⟩
    intro r hr; cases hr; exact ⟨.bool b, rfl, trivial⟩
  | tNullptr =>
    simp only [evalExpr]
    refine ⟨Ψ, StoreTy.Le.refl Ψ, hst, NonLivePreserved.refl σ, ?_⟩
    intro r hr; cases hr; exact ⟨.null, rfl, trivial⟩
  | tVar x τ hl =>
    obtain ⟨ℓ, hρ, hr⟩ := henv.vars_ok x τ hl
    simp only [evalExpr, hρ]
    refine ⟨Ψ, StoreTy.Le.refl Ψ, hst, NonLivePreserved.refl σ, ?_⟩
    intro r hreq; cases hreq; exact hr
  | tThis C ho =>
    obtain ⟨ℓₜ, hth, hΨt⟩ := henv.this_ok C ho
    have hvalTy : isValidValueTy ct (.ptr C.toTy) = true := by
      -- C is in ct since entry ∈ φ with ownerCls = some C
      have ⟨ci, hlk⟩ : ∃ ci, ct.lookup C = some ci := by
        rw [hpt.hφ] at hentry; unfold buildFunTable at hentry
        rcases List.mem_append.mp hentry with htop | hcls
        · rw [List.mem_filterMap] at htop
          rcases htop with ⟨f, _, hfb⟩
          try dsimp only
          cases hb : f.body with
          | none => simp [hb] at hfb
          | some _ => simp [hb] at hfb; subst hfb; simp at ho
        · rw [List.mem_flatMap] at hcls
          rcases hcls with ⟨ci, hci, hce⟩
          rcases List.mem_append.mp hce with hms | hcd
          · rw [List.mem_map] at hms; rcases hms with ⟨m, _, rfl⟩
            simp only [Option.some.injEq] at ho; subst ho
            exact ⟨ci, ct_lookup_of_mem hpt hci⟩
          · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcd
            rcases hcd with rfl | rfl <;> (simp only [Option.some.injEq] at ho; subst ho; exact ⟨ci, ct_lookup_of_mem hpt hci⟩)
      simpa [isValidValueTy] using ct_key_isValidTy hpt hlk
    have hrd := rd_safe hst (show ResHasType ct Ψ (.lval ℓₜ) (.ptr C.toTy) .lv from ⟨ℓₜ, rfl, Or.inr ⟨hvalTy, hΨt⟩⟩) (fun _ => hvalTy)
    unfold evalExpr
    simp only [hth]
    try dsimp only
    cases h : rd σ (.lval ℓₜ) with
    | stuck => simp [h] at hrd
    | err ε => exact ⟨Ψ, StoreTy.Le.refl Ψ, hst, NonLivePreserved.refl σ, fun _ hr => by cases hr⟩
    | ok v =>
      simp only [h] at hrd
      exact ⟨Ψ, StoreTy.Le.refl Ψ, hst, NonLivePreserved.refl σ, fun r hr => (by cases hr; exact ⟨v, rfl, hrd⟩)⟩
  | tNeg e₁ k₁ ht₁ =>
    have ih := evalExpr_safe hpt fuel hentry hst henv ht₁
    unfold evalExpr
    try dsimp only
    cases he₁ : evalExpr fuel ct φ Δ entry ρ σ e₁ with
    | outOfFuel => trivial
    | stuck m => simp [he₁] at ih
    | done p₁ =>
      rcases p₁ with ⟨o₁, σ₁⟩
      simp only [he₁] at ih
      obtain ⟨Ψ₁, hle₁, hst₁, hnl₁, hres₁⟩ := ih
      cases o₁ with
      | err ε => exact ⟨Ψ₁, hle₁, hst₁, hnl₁, fun _ hr => by cases hr⟩
      | res r₁ =>
        have hrd := rd_safe hst₁ (hres₁ r₁ rfl) (fun _ => rfl)
        try dsimp only
        cases hr : rd σ₁ r₁ with
        | stuck => simp [hr] at hrd
        | err ε => exact ⟨Ψ₁, hle₁, hst₁, hnl₁, fun _ h => by cases h⟩
        | ok v =>
          simp only [hr] at hrd
          cases v with
          | int n =>
            try dsimp only
            unfold evalUnOp checkInt32Val
            by_cases hrg : int32Min ≤ -n && -n ≤ int32Max
            · simp only [hrg, ↓reduceIte]
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hrg
              exact ⟨Ψ₁, hle₁, hst₁, hnl₁, fun r h => (by cases h; exact ⟨.int (-n), rfl, hrg⟩)⟩
            · simp only [hrg, Bool.false_eq_true, ↓reduceIte]
              exact ⟨Ψ₁, hle₁, hst₁, hnl₁, fun _ h => by cases h⟩
          | _ => simp [ValHasType] at hrd
  | tNot e₁ k₁ ht₁ =>
    have ih := evalExpr_safe hpt fuel hentry hst henv ht₁
    unfold evalExpr
    try dsimp only
    cases he₁ : evalExpr fuel ct φ Δ entry ρ σ e₁ with
    | outOfFuel => trivial
    | stuck m => simp [he₁] at ih
    | done p₁ =>
      rcases p₁ with ⟨o₁, σ₁⟩
      simp only [he₁] at ih
      obtain ⟨Ψ₁, hle₁, hst₁, hnl₁, hres₁⟩ := ih
      cases o₁ with
      | err ε => exact ⟨Ψ₁, hle₁, hst₁, hnl₁, fun _ hr => by cases hr⟩
      | res r₁ =>
        have hrd := rd_safe hst₁ (hres₁ r₁ rfl) (fun _ => rfl)
        try dsimp only
        cases hr : rd σ₁ r₁ with
        | stuck => simp [hr] at hrd
        | err ε => exact ⟨Ψ₁, hle₁, hst₁, hnl₁, fun _ h => by cases h⟩
        | ok v =>
          simp only [hr] at hrd
          cases v with
          | bool b =>
            simp only [evalUnOp]
            exact ⟨Ψ₁, hle₁, hst₁, hnl₁, fun r h => (by cases h; exact ⟨.bool (!b), rfl, trivial⟩)⟩
          | _ => simp [ValHasType] at hrd
  | tDeref e₁ τ₁ k₁ ht₁ hvτ =>
    have ih := evalExpr_safe hpt fuel hentry hst henv ht₁
    unfold evalExpr
    try dsimp only
    cases he₁ : evalExpr fuel ct φ Δ entry ρ σ e₁ with
    | outOfFuel => trivial
    | stuck m => simp [he₁] at ih
    | done p₁ =>
      rcases p₁ with ⟨o₁, σ₁⟩
      simp only [he₁] at ih
      obtain ⟨Ψ₁, hle₁, hst₁, hnl₁, hres₁⟩ := ih
      cases o₁ with
      | err ε => exact ⟨Ψ₁, hle₁, hst₁, hnl₁, fun _ h => by cases h⟩
      | res r₁ =>
        have hrd := rd_safe hst₁ (hres₁ r₁ rfl) (fun _ => by simpa [isValidValueTy] using hvτ)
        try dsimp only
        cases hr : rd σ₁ r₁ with
        | stuck => simp [hr] at hrd
        | err ε => exact ⟨Ψ₁, hle₁, hst₁, hnl₁, fun _ h => by cases h⟩
        | ok v =>
          simp only [hr] at hrd
          cases v with
          | null => exact ⟨Ψ₁, hle₁, hst₁, hnl₁, fun _ h => by cases h⟩
          | ptr ℓ =>
            try dsimp only
            cases hlk : Store.lookup σ₁ ℓ with
            | none => exact ⟨Ψ₁, hle₁, hst₁, hnl₁, fun _ h => by cases h⟩
            | some sv =>
              cases sv with
              | obj D₀ D ph fs =>
                obtain ⟨hΨo, _⟩ := hst₁.obj_ok ℓ D₀ D ph fs hlk
                simp only [ValHasType] at hrd
                rcases hrd with ⟨D₀', qn, ts, rfl, hΨ', hch⟩ | ⟨_, hΨ'⟩
                · rw [hΨo] at hΨ'; cases hΨ'
                  exact ⟨Ψ₁, hle₁, hst₁, hnl₁, fun r h => by
                    cases h; exact ⟨ℓ, rfl, Or.inl ⟨D₀, qn, ts, rfl, hΨo, hch⟩⟩⟩
                · rw [hΨo] at hΨ'; cases hΨ'
              | arr elems =>
                obtain ⟨τ', hΨa, hτ', hel⟩ := hst₁.arr_ok ℓ elems hlk
                simp only [ValHasType] at hrd
                rcases hrd with ⟨_, _, _, _, hΨ', _⟩ | ⟨_, hΨ'⟩
                · rw [hΨa] at hΨ'; cases hΨ'
                · rw [hΨa] at hΨ'; cases hΨ'
                  try dsimp only
                  cases h0 : elems[0]? with
                  | none => exact ⟨Ψ₁, hle₁, hst₁, hnl₁, fun _ h => by cases h⟩
                  | some ℓ₀ =>
                    have hmem : ℓ₀ ∈ elems.toList := by
                      have hlt : 0 < elems.size := by
                        by_cases hlt : 0 < elems.size
                        · exact hlt
                        · simp [Array.getElem?_eq_none (Nat.le_of_not_lt hlt)] at h0
                      have heq : elems[0] = ℓ₀ := by simpa [Array.getElem?_eq_getElem hlt] using h0
                      rw [← heq]; exact Array.getElem_mem_toList hlt
                    exact ⟨Ψ₁, hle₁, hst₁, hnl₁, fun r h => by
                      cases h; exact ⟨ℓ₀, rfl, Or.inr ⟨hτ', hel ℓ₀ hmem⟩⟩⟩
              | val v' =>
                obtain ⟨τ', hΨv, _⟩ := hst₁.val_ok ℓ v' hlk
                simp only [ValHasType] at hrd
                rcases hrd with ⟨_, _, _, _, hΨ', _⟩ | ⟨_, hΨ'⟩ <;> (rw [hΨv] at hΨ'; cases hΨ')
              | uninit =>
                obtain ⟨τ', hΨv, _⟩ := hst₁.uninit_ok ℓ hlk
                simp only [ValHasType] at hrd
                rcases hrd with ⟨_, _, _, _, hΨ', _⟩ | ⟨_, hΨ'⟩ <;> (rw [hΨv] at hΨ'; cases hΨ')
          | _ => simp [ValHasType] at hrd
  | tField e₁ κ S k₁ g fi ht₁ _ hml _ =>
    have hk₁ : k₁ = .lv := hasType_class_is_lval hpt ht₁
    subst hk₁
    have ih := evalExpr_safe hpt fuel hentry hst henv ht₁
    obtain ⟨hSinκ, hfiInκ, hname, ciS, hlS, hfim⟩ := memberLookup_field_spec hml
    have ⟨hciS, _⟩ := ct_lookup_mem hlS
    have hfiVal : isValidValueTy ct fi.ty = true := (hpt.hwf.classesValid ciS hciS).2.2.2.1 fi hfim
    unfold evalExpr
    try dsimp only
    cases he₁ : evalExpr fuel ct φ Δ entry ρ σ e₁ with
    | outOfFuel => trivial
    | stuck m => simp [he₁] at ih
    | done p₁ =>
      rcases p₁ with ⟨o₁, σ₁⟩
      simp only [he₁] at ih
      obtain ⟨Ψ₁, hle₁, hst₁, hnl₁, hres₁⟩ := ih
      cases o₁ with
      | err ε => exact ⟨Ψ₁, hle₁, hst₁, hnl₁, fun _ h => by cases h⟩
      | res r₁ =>
        rcases hres₁ r₁ rfl with ⟨ℓ, rfl, hcase⟩
        rcases hcase with ⟨D₀, qn, ts, hκeq, hΨo, hκinD₀⟩ | ⟨hval, _⟩
        · cases κ with | mk qκ tsκ =>
          simp only [ClassKey.toTy, Ty.cls.injEq] at hκeq
          rcases hκeq with ⟨rfl, rfl⟩
          try dsimp only
          cases hlk : Store.lookup σ₁ ℓ with
          | none => exact ⟨Ψ₁, hle₁, hst₁, hnl₁, fun _ h => by cases h⟩
          | some sv =>
            cases sv with
            | obj D₀' D ph fs =>
              obtain ⟨hΨo', hcl', hDinD₀', hfs', _⟩ := hst₁.obj_ok ℓ D₀' D ph fs hlk
              rw [hΨo] at hΨo'; cases hΨo'
              by_cases hmem : g ∈ (ct.fields D).map (·.1.name)
              · simp only [hmem, ↓reduceIte]
                have hfiInD₀ : (fi, S) ∈ ct.fields D₀ := fields_sub_of_chain hpt hκinD₀ _ hfiInκ
                obtain ⟨ℓ_g, hfl, hΨg⟩ := hfs' fi S hfiInD₀
                rw [hname] at hfl
                simp only [hfl]
                exact ⟨Ψ₁, hle₁, hst₁, hnl₁, fun r h => (by cases h; exact ⟨ℓ_g, rfl, Or.inr ⟨hfiVal, hΨg⟩⟩)⟩
              · simp only [hmem, ↓reduceIte]
                exact ⟨Ψ₁, hle₁, hst₁, hnl₁, fun _ h => by cases h⟩
            | val _ | uninit | arr _ => exact ⟨Ψ₁, hle₁, hst₁, hnl₁, fun _ h => by cases h⟩
        · simp [ClassKey.toTy, isValidValueTy] at hval
  | tBinOpArith op e₁ e₂ k₁ k₂ ι hop ht₁ ht₂ hΔ =>
    have ih₁ := evalExpr_safe hpt fuel hentry hst henv ht₁
    unfold evalExpr; simp only [hΔ]
    try dsimp only
    cases he₁ : evalExpr fuel ct φ Δ entry ρ σ e₁ with
    | outOfFuel => trivial
    | stuck m => simp [he₁] at ih₁
    | done p₁ =>
      rcases p₁ with ⟨o₁, σ₁⟩; simp only [he₁] at ih₁
      obtain ⟨Ψ₁, hle₁, hst₁, hnl₁, hres₁⟩ := ih₁
      cases o₁ with
      | err ε => exact ⟨Ψ₁, hle₁, hst₁, hnl₁, fun _ h => by cases h⟩
      | res r₁ =>
        have hrd₁ := rd_safe hst₁ (hres₁ r₁ rfl) (fun _ => rfl)
        try dsimp only
        cases hr₁ : rd σ₁ r₁ with
        | stuck => simp [hr₁] at hrd₁
        | err ε => exact ⟨Ψ₁, hle₁, hst₁, hnl₁, fun _ h => by cases h⟩
        | ok v₁ =>
          simp only [hr₁] at hrd₁
          have ih₂ := evalExpr_safe hpt fuel hentry hst₁ (envTyped_mono hle₁ henv) ht₂
          try dsimp only
          cases he₂ : evalExpr fuel ct φ Δ entry ρ σ₁ e₂ with
          | outOfFuel => trivial
          | stuck m => simp [he₂] at ih₂
          | done p₂ =>
            rcases p₂ with ⟨o₂, σ₂⟩; simp only [he₂] at ih₂
            obtain ⟨Ψ₂, hle₂, hst₂, hnl₂, hres₂⟩ := ih₂
            cases o₂ with
            | err ε => exact ⟨Ψ₂, hle₁.trans hle₂, hst₂, hnl₁.trans hnl₂, fun _ h => by cases h⟩
            | res r₂ =>
              have hrd₂ := rd_safe hst₂ (hres₂ r₂ rfl) (fun _ => rfl)
              try dsimp only
              cases hr₂ : rd σ₂ r₂ with
              | stuck => simp [hr₂] at hrd₂
              | err ε => exact ⟨Ψ₂, hle₁.trans hle₂, hst₂, hnl₁.trans hnl₂, fun _ h => by cases h⟩
              | ok v₂ =>
                simp only [hr₂] at hrd₂
                cases v₁ with
                | int a =>
                  cases v₂ with
                  | int b =>
                    have hbo := evalBinOp_arith_safe (a := a) (b := b) hop
                    try dsimp only
                    cases hres : evalBinOp op (.int a) (.int b) with
                    | stuck => simp [hres] at hbo
                    | err ε => exact ⟨Ψ₂, hle₁.trans hle₂, hst₂, hnl₁.trans hnl₂, fun _ h => by cases h⟩
                    | ok v =>
                      simp only [hres] at hbo
                      rcases hbo with ⟨n, rfl, hrg⟩
                      exact ⟨Ψ₂, hle₁.trans hle₂, hst₂, hnl₁.trans hnl₂, fun r h => (by cases h; exact ⟨.int n, rfl, hrg⟩)⟩
                  | _ => simp [ValHasType] at hrd₂
                | _ => simp [ValHasType] at hrd₁
  | tBinOpRel op e₁ e₂ k₁ k₂ ι hop ht₁ ht₂ hΔ =>
    have ih₁ := evalExpr_safe hpt fuel hentry hst henv ht₁
    unfold evalExpr; simp only [hΔ]
    try dsimp only
    cases he₁ : evalExpr fuel ct φ Δ entry ρ σ e₁ with
    | outOfFuel => trivial
    | stuck m => simp [he₁] at ih₁
    | done p₁ =>
      rcases p₁ with ⟨o₁, σ₁⟩; simp only [he₁] at ih₁
      obtain ⟨Ψ₁, hle₁, hst₁, hnl₁, hres₁⟩ := ih₁
      cases o₁ with
      | err ε => exact ⟨Ψ₁, hle₁, hst₁, hnl₁, fun _ h => by cases h⟩
      | res r₁ =>
        have hrd₁ := rd_safe hst₁ (hres₁ r₁ rfl) (fun _ => rfl)
        try dsimp only
        cases hr₁ : rd σ₁ r₁ with
        | stuck => simp [hr₁] at hrd₁
        | err ε => exact ⟨Ψ₁, hle₁, hst₁, hnl₁, fun _ h => by cases h⟩
        | ok v₁ =>
          simp only [hr₁] at hrd₁
          have ih₂ := evalExpr_safe hpt fuel hentry hst₁ (envTyped_mono hle₁ henv) ht₂
          try dsimp only
          cases he₂ : evalExpr fuel ct φ Δ entry ρ σ₁ e₂ with
          | outOfFuel => trivial
          | stuck m => simp [he₂] at ih₂
          | done p₂ =>
            rcases p₂ with ⟨o₂, σ₂⟩; simp only [he₂] at ih₂
            obtain ⟨Ψ₂, hle₂, hst₂, hnl₂, hres₂⟩ := ih₂
            cases o₂ with
            | err ε => exact ⟨Ψ₂, hle₁.trans hle₂, hst₂, hnl₁.trans hnl₂, fun _ h => by cases h⟩
            | res r₂ =>
              have hrd₂ := rd_safe hst₂ (hres₂ r₂ rfl) (fun _ => rfl)
              try dsimp only
              cases hr₂ : rd σ₂ r₂ with
              | stuck => simp [hr₂] at hrd₂
              | err ε => exact ⟨Ψ₂, hle₁.trans hle₂, hst₂, hnl₁.trans hnl₂, fun _ h => by cases h⟩
              | ok v₂ =>
                simp only [hr₂] at hrd₂
                cases v₁ with
                | int a =>
                  cases v₂ with
                  | int b =>
                    cases op <;> simp [BinOp.isRel] at hop
                    all_goals
                      exact ⟨Ψ₂, hle₁.trans hle₂, hst₂, hnl₁.trans hnl₂, fun r h => (by cases h; exact ⟨.bool _, rfl, trivial⟩)⟩
                  | _ => simp [ValHasType] at hrd₂
                | _ => simp [ValHasType] at hrd₁
  | tBinOpEqBasic op e₁ e₂ τb k₁ k₂ ι hop hbas ht₁ ht₂ hΔ =>
    have ih₁ := evalExpr_safe hpt fuel hentry hst henv ht₁
    unfold evalExpr; simp only [hΔ]
    have hnc₁ : k₁ = .lv → isValidValueTy ct τb = true := fun hk => by
      subst hk
      rcases hbas with rfl | rfl | rfl
      · rfl
      · rfl
      · exact absurd rfl (isValidTy_ne_nullT (hasType_lval_isValidTy hpt hΓV ht₁))
    have hnc₂ : k₂ = .lv → isValidValueTy ct τb = true := fun hk => by
      subst hk
      rcases hbas with rfl | rfl | rfl
      · rfl
      · rfl
      · exact absurd rfl (isValidTy_ne_nullT (hasType_lval_isValidTy hpt hΓV ht₂))
    try dsimp only
    cases he₁ : evalExpr fuel ct φ Δ entry ρ σ e₁ with
    | outOfFuel => trivial
    | stuck m => simp [he₁] at ih₁
    | done p₁ =>
      rcases p₁ with ⟨o₁, σ₁⟩; simp only [he₁] at ih₁
      obtain ⟨Ψ₁, hle₁, hst₁, hnl₁, hres₁⟩ := ih₁
      cases o₁ with
      | err ε => exact ⟨Ψ₁, hle₁, hst₁, hnl₁, fun _ h => by cases h⟩
      | res r₁ =>
        have hrd₁ := rd_safe hst₁ (hres₁ r₁ rfl) hnc₁
        try dsimp only
        cases hr₁ : rd σ₁ r₁ with
        | stuck => simp [hr₁] at hrd₁
        | err ε => exact ⟨Ψ₁, hle₁, hst₁, hnl₁, fun _ h => by cases h⟩
        | ok v₁ =>
          simp only [hr₁] at hrd₁
          have ih₂ := evalExpr_safe hpt fuel hentry hst₁ (envTyped_mono hle₁ henv) ht₂
          try dsimp only
          cases he₂ : evalExpr fuel ct φ Δ entry ρ σ₁ e₂ with
          | outOfFuel => trivial
          | stuck m => simp [he₂] at ih₂
          | done p₂ =>
            rcases p₂ with ⟨o₂, σ₂⟩; simp only [he₂] at ih₂
            obtain ⟨Ψ₂, hle₂, hst₂, hnl₂, hres₂⟩ := ih₂
            cases o₂ with
            | err ε => exact ⟨Ψ₂, hle₁.trans hle₂, hst₂, hnl₁.trans hnl₂, fun _ h => by cases h⟩
            | res r₂ =>
              have hrd₂ := rd_safe hst₂ (hres₂ r₂ rfl) hnc₂
              try dsimp only
              cases hr₂ : rd σ₂ r₂ with
              | stuck => simp [hr₂] at hrd₂
              | err ε => exact ⟨Ψ₂, hle₁.trans hle₂, hst₂, hnl₁.trans hnl₂, fun _ h => by cases h⟩
              | ok v₂ =>
                simp only [hr₂] at hrd₂
                cases op <;> simp [BinOp.isEq] at hop
                all_goals
                  rcases hbas with rfl | rfl | rfl <;> cases v₁ <;> cases v₂ <;> simp [ValHasType] at hrd₁ hrd₂
                  all_goals exact ⟨Ψ₂, hle₁.trans hle₂, hst₂, hnl₁.trans hnl₂, fun r h => (by cases h; exact ⟨.bool _, rfl, trivial⟩)⟩
  | tBinOpEqPtr op e₁ e₂ τ₁ τ₂ τc k₁ k₂ ι hop ht₁ ht₂ hcomp hΔ =>
    have ih₁ := evalExpr_safe hpt fuel hentry hst henv ht₁
    unfold evalExpr; simp only [hΔ]
    have hnc₁ : k₁ = .lv → isValidValueTy ct τ₁ = true := fun hk => by
      subst hk; have hv := hasType_lval_isValidTy hpt hΓV ht₁
      cases hcomp <;> simp [isValidTy, isValidValueTy] at hv ⊢ <;> exact hv
    have hnc₂ : k₂ = .lv → isValidValueTy ct τ₂ = true := fun hk => by
      subst hk; have hv := hasType_lval_isValidTy hpt hΓV ht₂
      cases hcomp <;> simp [isValidTy, isValidValueTy] at hv ⊢ <;> exact hv
    try dsimp only
    cases he₁ : evalExpr fuel ct φ Δ entry ρ σ e₁ with
    | outOfFuel => trivial
    | stuck m => simp [he₁] at ih₁
    | done p₁ =>
      rcases p₁ with ⟨o₁, σ₁⟩; simp only [he₁] at ih₁
      obtain ⟨Ψ₁, hle₁, hst₁, hnl₁, hres₁⟩ := ih₁
      cases o₁ with
      | err ε => exact ⟨Ψ₁, hle₁, hst₁, hnl₁, fun _ h => by cases h⟩
      | res r₁ =>
        have hrd₁ := rd_safe hst₁ (hres₁ r₁ rfl) hnc₁
        try dsimp only
        cases hr₁ : rd σ₁ r₁ with
        | stuck => simp [hr₁] at hrd₁
        | err ε => exact ⟨Ψ₁, hle₁, hst₁, hnl₁, fun _ h => by cases h⟩
        | ok v₁ =>
          simp only [hr₁] at hrd₁
          have ih₂ := evalExpr_safe hpt fuel hentry hst₁ (envTyped_mono hle₁ henv) ht₂
          try dsimp only
          cases he₂ : evalExpr fuel ct φ Δ entry ρ σ₁ e₂ with
          | outOfFuel => trivial
          | stuck m => simp [he₂] at ih₂
          | done p₂ =>
            rcases p₂ with ⟨o₂, σ₂⟩; simp only [he₂] at ih₂
            obtain ⟨Ψ₂, hle₂, hst₂, hnl₂, hres₂⟩ := ih₂
            cases o₂ with
            | err ε => exact ⟨Ψ₂, hle₁.trans hle₂, hst₂, hnl₁.trans hnl₂, fun _ h => by cases h⟩
            | res r₂ =>
              have hrd₂ := rd_safe hst₂ (hres₂ r₂ rfl) hnc₂
              try dsimp only
              cases hr₂ : rd σ₂ r₂ with
              | stuck => simp [hr₂] at hrd₂
              | err ε => exact ⟨Ψ₂, hle₁.trans hle₂, hst₂, hnl₁.trans hnl₂, fun _ h => by cases h⟩
              | ok v₂ =>
                simp only [hr₂] at hrd₂
                have hv₁Ptr : (v₁ = .null ∨ ∃ ℓ, v₁ = .ptr ℓ) := by
                  cases hcomp <;> cases v₁ <;> simp [ValHasType] at hrd₁ <;> simp
                have hv₂Ptr : (v₂ = .null ∨ ∃ ℓ, v₂ = .ptr ℓ) := by
                  cases hcomp <;> cases v₂ <;> simp [ValHasType] at hrd₂ <;> simp
                cases op <;> simp [BinOp.isEq] at hop
                all_goals
                  rcases hv₁Ptr with rfl | ⟨ℓ₁, rfl⟩ <;> rcases hv₂Ptr with rfl | ⟨ℓ₂, rfl⟩
                  all_goals exact ⟨Ψ₂, hle₁.trans hle₂, hst₂, hnl₁.trans hnl₂, fun r h => (by cases h; exact ⟨.bool _, rfl, trivial⟩)⟩
  | tBinOpMember op e₁ e₂ κ S k₁ k₂ τ₂ ms md ι ht₁ _ ht₂ hop hvm _ hΔ =>
    have hk₁ : k₁ = .lv := hasType_class_is_lval hpt ht₁
    subst hk₁
    obtain ⟨_, ciS, hlS, hms⟩ := opLookup_spec hop
    have ⟨hciS, _⟩ := ct_lookup_mem hlS
    obtain ⟨hmd, hmdName⟩ := hms md hvm.1
    obtain ⟨fe, hφ, hfeParams, hfeRet, hfeOwner⟩ := phi_lookup_method_of_mem hpt hlS hmd
    rw [hmdName] at hφ
    have hlen1 : md.params.length = 1 :=
      ((hpt.hwf.classesValid ciS hciS).2.2.2.2.1 md hmd).2.2.2.1 (by simp [hmdName]) |>.1
    try dsimp only
    cases hmp : md.params with
    | nil => simp [hmp] at hlen1
    | cons p rest =>
      cases rest with
      | cons _ _ => simp [hmp] at hlen1
      | nil =>
        have hfep : fe.params = [p] := hfeParams.trans hmp
        have hargAcc : ArgAccepts ct entry.pos entry.ownerCls p.pty τ₂ k₂ := by
          have haa := hvm.2.1
          simp only [MethodInfo.paramTys, hmp, List.map_cons, List.map_nil] at haa
          cases haa with | cons _ _ _ _ _ ha _ => exact ha
        have ih₁ := evalExpr_safe hpt fuel hentry hst henv ht₁
        unfold evalExpr; simp only [hΔ, hφ, hfep]
        try dsimp only
        cases he₁ : evalExpr fuel ct φ Δ entry ρ σ e₁ with
        | outOfFuel => trivial
        | stuck m => simp [he₁] at ih₁
        | done p₁ =>
          rcases p₁ with ⟨o₁, σ₀⟩; simp only [he₁] at ih₁
          obtain ⟨Ψ₀, hle₀, hst₀, hnl₀, hres₀⟩ := ih₁
          cases o₁ with
          | err ε => exact ⟨Ψ₀, hle₀, hst₀, hnl₀, fun _ h => by cases h⟩
          | res r₁ =>
            rcases hres₀ r₁ rfl with ⟨ℓ, rfl, hcase⟩
            rcases hcase with ⟨D₀, qn, ts, hκeq, hΨo, hκinD₀⟩ | ⟨hval, _⟩
            · have ih₂ := evalExpr_safe hpt fuel hentry hst₀ (envTyped_mono hle₀ henv) ht₂
              try dsimp only
              cases he₂ : evalExpr fuel ct φ Δ entry ρ σ₀ e₂ with
              | outOfFuel => trivial
              | stuck m => simp [he₂] at ih₂
              | done p₂ =>
                rcases p₂ with ⟨o₂, σ₁⟩; simp only [he₂] at ih₂
                obtain ⟨Ψ₁, hle₁, hst₁, hnl₁, hres₁⟩ := ih₂
                cases o₂ with
                | err ε => exact ⟨Ψ₁, hle₀.trans hle₁, hst₁, hnl₀.trans hnl₁, fun _ h => by cases h⟩
                | res r₂ =>
                  have hres₂ := hres₁ r₂ rfl
                  rcases p with ⟨pname, ⟨pτ, pbr⟩⟩
                  cases hargAcc with
                  | byVal _ _ _ hvpτ hconv =>
                    have hnc : k₂ = .lv → isValidValueTy ct τ₂ = true := fun hk =>
                      converts_src_isValidValueTy hconv (hasType_lval_isValidTy hpt hΓV (hk ▸ ht₂))
                    have hrd₂ := rd_safe hst₁ hres₂ hnc
                    simp only [adaptArg, Bool.false_eq_true, ↓reduceIte]
                    try dsimp only
                    cases hr₂ : rd σ₁ r₂ with
                    | stuck => simp [hr₂] at hrd₂
                    | err ε => exact ⟨Ψ₁, hle₀.trans hle₁, hst₁, hnl₀.trans hnl₁, fun _ h => by cases h⟩
                    | ok v₂ =>
                      simp only [hr₂] at hrd₂
                      have hv₂' := valHasType_converts hpt hrd₂ hconv
                      try dsimp only
                      cases hlk : Store.lookup σ₁ ℓ with
                      | none => exact ⟨Ψ₁, hle₀.trans hle₁, hst₁, hnl₀.trans hnl₁, fun _ h => by cases h⟩
                      | some sv =>
                        cases sv with
                        | obj D₀' D ph fs =>
                          by_cases hch : S ∈ ct.chain D
                          · simp only [hch, ↓reduceIte]
                            obtain ⟨hΨo', _, hDinD₀', _, _⟩ := hst₁.obj_ok ℓ D₀' D ph fs hlk
                            have hSinD₀' : S ∈ ct.chain D₀' := chain_trans hpt hDinD₀' hch
                            have hamp : ArgsMatchParams ct Ψ₁ [.val v₂] fe.params := by
                              rw [hfep]; exact .consVal rfl hv₂' .nil
                            have hinv := invoke_safe hpt fuel hst₁ hφ hamp
                              (Or.inr ⟨S, ℓ, hfeOwner, rfl, D₀', hΨo', hSinD₀'⟩)
                            try dsimp only
                            cases hi : invoke fuel ct φ Δ (.method S (.op op) md.paramTys) (some ℓ) [.val v₂] σ₁ with
                            | outOfFuel => trivial
                            | stuck m => simp [hi] at hinv
                            | done pi =>
                              rcases pi with ⟨oi, σ₂⟩; simp only [hi] at hinv
                              obtain ⟨Ψ₂, hle₂, hst₂, hnl₂, hreti⟩ := hinv
                              refine ⟨Ψ₂, (hle₀.trans hle₁).trans hle₂, hst₂, (hnl₀.trans hnl₁).trans hnl₂, ?_⟩
                              intro r hr; rw [← hfeRet]; exact hreti r hr
                          · simp only [hch, ↓reduceIte]
                            exact ⟨Ψ₁, hle₀.trans hle₁, hst₁, hnl₀.trans hnl₁, fun _ h => by cases h⟩
                        | val _ | uninit | arr _ =>
                          exact ⟨Ψ₁, hle₀.trans hle₁, hst₁, hnl₀.trans hnl₁, fun _ h => by cases h⟩
                  | byRef _ _ =>
                    rcases hres₂ with ⟨ℓ₂, rfl, hcase₂⟩
                    simp only [adaptArg, ↓reduceIte]
                    by_cases hlive₂ : (Store.lookup σ₁ ℓ₂).isSome = true
                    · simp only [hlive₂, ↓reduceIte]
                      try dsimp only
                      cases hlk : Store.lookup σ₁ ℓ with
                      | none => exact ⟨Ψ₁, hle₀.trans hle₁, hst₁, hnl₀.trans hnl₁, fun _ h => by cases h⟩
                      | some sv =>
                        cases sv with
                        | obj D₀' D ph fs =>
                          by_cases hch : S ∈ ct.chain D
                          · simp only [hch, ↓reduceIte]
                            obtain ⟨hΨo', _, hDinD₀', _, _⟩ := hst₁.obj_ok ℓ D₀' D ph fs hlk
                            have hSinD₀' : S ∈ ct.chain D₀' := chain_trans hpt hDinD₀' hch
                            have hamp : ArgsMatchParams ct Ψ₁ [.lval ℓ₂] fe.params := by
                              rw [hfep]; exact .consRef rfl ⟨ℓ₂, rfl, hcase₂⟩ .nil
                            have hinv := invoke_safe hpt fuel hst₁ hφ hamp
                              (Or.inr ⟨S, ℓ, hfeOwner, rfl, D₀', hΨo', hSinD₀'⟩)
                            try dsimp only
                            cases hi : invoke fuel ct φ Δ (.method S (.op op) md.paramTys) (some ℓ) [.lval ℓ₂] σ₁ with
                            | outOfFuel => trivial
                            | stuck m => simp [hi] at hinv
                            | done pi =>
                              rcases pi with ⟨oi, σ₂⟩; simp only [hi] at hinv
                              obtain ⟨Ψ₂, hle₂, hst₂, hnl₂, hreti⟩ := hinv
                              refine ⟨Ψ₂, (hle₀.trans hle₁).trans hle₂, hst₂, (hnl₀.trans hnl₁).trans hnl₂, ?_⟩
                              intro r hr; rw [← hfeRet]; exact hreti r hr
                          · simp only [hch, ↓reduceIte]
                            exact ⟨Ψ₁, hle₀.trans hle₁, hst₁, hnl₀.trans hnl₁, fun _ h => by cases h⟩
                        | val _ | uninit | arr _ =>
                          exact ⟨Ψ₁, hle₀.trans hle₁, hst₁, hnl₀.trans hnl₁, fun _ h => by cases h⟩
                    · simp only [hlive₂]
                      exact ⟨Ψ₁, hle₀.trans hle₁, hst₁, hnl₀.trans hnl₁, fun _ h => by cases h⟩
            · simp [ClassKey.toTy, isValidValueTy] at hval
  | tAnd e₁ e₂ k₁ k₂ ht₁ ht₂ =>
    have ih₁ := evalExpr_safe hpt fuel hentry hst henv ht₁
    unfold evalExpr
    try dsimp only
    cases he₁ : evalExpr fuel ct φ Δ entry ρ σ e₁ with
    | outOfFuel => trivial
    | stuck m => simp [he₁] at ih₁
    | done p₁ =>
      rcases p₁ with ⟨o₁, σ₁⟩; simp only [he₁] at ih₁
      obtain ⟨Ψ₁, hle₁, hst₁, hnl₁, hres₁⟩ := ih₁
      cases o₁ with
      | err ε => exact ⟨Ψ₁, hle₁, hst₁, hnl₁, fun _ h => by cases h⟩
      | res r₁ =>
        have hrd₁ := rd_safe hst₁ (hres₁ r₁ rfl) (fun _ => rfl)
        try dsimp only
        cases hr₁ : rd σ₁ r₁ with
        | stuck => simp [hr₁] at hrd₁
        | err ε => exact ⟨Ψ₁, hle₁, hst₁, hnl₁, fun _ h => by cases h⟩
        | ok v₁ =>
          simp only [hr₁] at hrd₁
          cases v₁ with
          | bool b₁ =>
            cases b₁ with
            | false => exact ⟨Ψ₁, hle₁, hst₁, hnl₁, fun r h => (by cases h; exact ⟨.bool false, rfl, trivial⟩)⟩
            | true =>
              have ih₂ := evalExpr_safe hpt fuel hentry hst₁ (envTyped_mono hle₁ henv) ht₂
              try dsimp only
              cases he₂ : evalExpr fuel ct φ Δ entry ρ σ₁ e₂ with
              | outOfFuel => trivial
              | stuck m => simp [he₂] at ih₂
              | done p₂ =>
                rcases p₂ with ⟨o₂, σ₂⟩; simp only [he₂] at ih₂
                obtain ⟨Ψ₂, hle₂, hst₂, hnl₂, hres₂⟩ := ih₂
                cases o₂ with
                | err ε => exact ⟨Ψ₂, hle₁.trans hle₂, hst₂, hnl₁.trans hnl₂, fun _ h => by cases h⟩
                | res r₂ =>
                  have hrd₂ := rd_safe hst₂ (hres₂ r₂ rfl) (fun _ => rfl)
                  try dsimp only
                  cases hr₂ : rd σ₂ r₂ with
                  | stuck => simp [hr₂] at hrd₂
                  | err ε => exact ⟨Ψ₂, hle₁.trans hle₂, hst₂, hnl₁.trans hnl₂, fun _ h => by cases h⟩
                  | ok v₂ =>
                    simp only [hr₂] at hrd₂
                    cases v₂ with
                    | bool b₂ => exact ⟨Ψ₂, hle₁.trans hle₂, hst₂, hnl₁.trans hnl₂, fun r h => (by cases h; exact ⟨.bool b₂, rfl, trivial⟩)⟩
                    | _ => simp [ValHasType] at hrd₂
          | _ => simp [ValHasType] at hrd₁
  | tOr e₁ e₂ k₁ k₂ ht₁ ht₂ =>
    have ih₁ := evalExpr_safe hpt fuel hentry hst henv ht₁
    unfold evalExpr
    try dsimp only
    cases he₁ : evalExpr fuel ct φ Δ entry ρ σ e₁ with
    | outOfFuel => trivial
    | stuck m => simp [he₁] at ih₁
    | done p₁ =>
      rcases p₁ with ⟨o₁, σ₁⟩; simp only [he₁] at ih₁
      obtain ⟨Ψ₁, hle₁, hst₁, hnl₁, hres₁⟩ := ih₁
      cases o₁ with
      | err ε => exact ⟨Ψ₁, hle₁, hst₁, hnl₁, fun _ h => by cases h⟩
      | res r₁ =>
        have hrd₁ := rd_safe hst₁ (hres₁ r₁ rfl) (fun _ => rfl)
        try dsimp only
        cases hr₁ : rd σ₁ r₁ with
        | stuck => simp [hr₁] at hrd₁
        | err ε => exact ⟨Ψ₁, hle₁, hst₁, hnl₁, fun _ h => by cases h⟩
        | ok v₁ =>
          simp only [hr₁] at hrd₁
          cases v₁ with
          | bool b₁ =>
            cases b₁ with
            | true => exact ⟨Ψ₁, hle₁, hst₁, hnl₁, fun r h => (by cases h; exact ⟨.bool true, rfl, trivial⟩)⟩
            | false =>
              have ih₂ := evalExpr_safe hpt fuel hentry hst₁ (envTyped_mono hle₁ henv) ht₂
              try dsimp only
              cases he₂ : evalExpr fuel ct φ Δ entry ρ σ₁ e₂ with
              | outOfFuel => trivial
              | stuck m => simp [he₂] at ih₂
              | done p₂ =>
                rcases p₂ with ⟨o₂, σ₂⟩; simp only [he₂] at ih₂
                obtain ⟨Ψ₂, hle₂, hst₂, hnl₂, hres₂⟩ := ih₂
                cases o₂ with
                | err ε => exact ⟨Ψ₂, hle₁.trans hle₂, hst₂, hnl₁.trans hnl₂, fun _ h => by cases h⟩
                | res r₂ =>
                  have hrd₂ := rd_safe hst₂ (hres₂ r₂ rfl) (fun _ => rfl)
                  try dsimp only
                  cases hr₂ : rd σ₂ r₂ with
                  | stuck => simp [hr₂] at hrd₂
                  | err ε => exact ⟨Ψ₂, hle₁.trans hle₂, hst₂, hnl₁.trans hnl₂, fun _ h => by cases h⟩
                  | ok v₂ =>
                    simp only [hr₂] at hrd₂
                    cases v₂ with
                    | bool b₂ => exact ⟨Ψ₂, hle₁.trans hle₂, hst₂, hnl₁.trans hnl₂, fun r h => (by cases h; exact ⟨.bool b₂, rfl, trivial⟩)⟩
                    | _ => simp [ValHasType] at hrd₂
          | _ => simp [ValHasType] at hrd₁
  | tCondVoid c t eBranch k₁ k₂ k₃ ι htc htt hte hΔ =>
    have hk₂ : k₂ = .pr := hasType_void_is_prval hpt hΓV htt
    have hk₃ : k₃ = .pr := hasType_void_is_prval hpt hΓV hte
    subst hk₂; subst hk₃
    have ihc := evalExpr_safe hpt fuel hentry hst henv htc
    unfold evalExpr
    try dsimp only
    cases hc : evalExpr fuel ct φ Δ entry ρ σ c with
    | outOfFuel => trivial
    | stuck m => simp [hc] at ihc
    | done pc =>
      rcases pc with ⟨oc, σ₁⟩; simp only [hc] at ihc
      obtain ⟨Ψ₁, hle₁, hst₁, hnl₁, hresc⟩ := ihc
      cases oc with
      | err ε => exact ⟨Ψ₁, hle₁, hst₁, hnl₁, fun _ h => by cases h⟩
      | res rc =>
        have hrdc := rd_safe hst₁ (hresc rc rfl) (fun _ => rfl)
        try dsimp only
        cases hrc : rd σ₁ rc with
        | stuck => simp [hrc] at hrdc
        | err ε => exact ⟨Ψ₁, hle₁, hst₁, hnl₁, fun _ h => by cases h⟩
        | ok vc =>
          simp only [hrc] at hrdc
          cases vc with
          | bool b =>
            cases b with
            | true =>
              simp only [↓reduceIte]
              have iht := evalExpr_safe hpt fuel hentry hst₁ (envTyped_mono hle₁ henv) htt
              try dsimp only
              cases ht' : evalExpr fuel ct φ Δ entry ρ σ₁ t with
              | outOfFuel => trivial
              | stuck m => simp [ht'] at iht
              | done pt =>
                rcases pt with ⟨ot, σ₂⟩; simp only [ht'] at iht
                obtain ⟨Ψ₂, hle₂, hst₂, hnl₂, hrest⟩ := iht
                cases ot with
                | err ε => exact ⟨Ψ₂, hle₁.trans hle₂, hst₂, hnl₁.trans hnl₂, fun _ h => by cases h⟩
                | res r =>
                  simp only [hΔ]
                  rcases hrest r rfl with ⟨v, rfl, hv⟩
                  simp only [rd]
                  exact ⟨Ψ₂, hle₁.trans hle₂, hst₂, hnl₁.trans hnl₂, fun r' h => (by cases h; exact ⟨v, rfl, hv⟩)⟩
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              have ihe := evalExpr_safe hpt fuel hentry hst₁ (envTyped_mono hle₁ henv) hte
              try dsimp only
              cases he' : evalExpr fuel ct φ Δ entry ρ σ₁ eBranch with
              | outOfFuel => trivial
              | stuck m => simp [he'] at ihe
              | done pe =>
                rcases pe with ⟨oe, σ₂⟩; simp only [he'] at ihe
                obtain ⟨Ψ₂, hle₂, hst₂, hnl₂, hrese⟩ := ihe
                cases oe with
                | err ε => exact ⟨Ψ₂, hle₁.trans hle₂, hst₂, hnl₁.trans hnl₂, fun _ h => by cases h⟩
                | res r =>
                  simp only [hΔ]
                  rcases hrese r rfl with ⟨v, rfl, hv⟩
                  simp only [rd]
                  exact ⟨Ψ₂, hle₁.trans hle₂, hst₂, hnl₁.trans hnl₂, fun r' h => (by cases h; exact ⟨v, rfl, hv⟩)⟩
          | _ => simp [ValHasType] at hrdc
  | tCondLval c t eBranch τl k₁ ι htc htt hte _ hΔ =>
    have ihc := evalExpr_safe hpt fuel hentry hst henv htc
    unfold evalExpr
    try dsimp only
    cases hc : evalExpr fuel ct φ Δ entry ρ σ c with
    | outOfFuel => trivial
    | stuck m => simp [hc] at ihc
    | done pc =>
      rcases pc with ⟨oc, σ₁⟩; simp only [hc] at ihc
      obtain ⟨Ψ₁, hle₁, hst₁, hnl₁, hresc⟩ := ihc
      cases oc with
      | err ε => exact ⟨Ψ₁, hle₁, hst₁, hnl₁, fun _ h => by cases h⟩
      | res rc =>
        have hrdc := rd_safe hst₁ (hresc rc rfl) (fun _ => rfl)
        try dsimp only
        cases hrc : rd σ₁ rc with
        | stuck => simp [hrc] at hrdc
        | err ε => exact ⟨Ψ₁, hle₁, hst₁, hnl₁, fun _ h => by cases h⟩
        | ok vc =>
          simp only [hrc] at hrdc
          cases vc with
          | bool b =>
            cases b with
            | true =>
              simp only [↓reduceIte]
              have iht := evalExpr_safe hpt fuel hentry hst₁ (envTyped_mono hle₁ henv) htt
              try dsimp only
              cases ht' : evalExpr fuel ct φ Δ entry ρ σ₁ t with
              | outOfFuel => trivial
              | stuck m => simp [ht'] at iht
              | done pt =>
                rcases pt with ⟨ot, σ₂⟩; simp only [ht'] at iht
                obtain ⟨Ψ₂, hle₂, hst₂, hnl₂, hrest⟩ := iht
                cases ot with
                | err ε => exact ⟨Ψ₂, hle₁.trans hle₂, hst₂, hnl₁.trans hnl₂, fun _ h => by cases h⟩
                | res r =>
                  simp only [hΔ]
                  exact ⟨Ψ₂, hle₁.trans hle₂, hst₂, hnl₁.trans hnl₂, fun r' h => (by cases h; exact hrest r rfl)⟩
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              have ihe := evalExpr_safe hpt fuel hentry hst₁ (envTyped_mono hle₁ henv) hte
              try dsimp only
              cases he' : evalExpr fuel ct φ Δ entry ρ σ₁ eBranch with
              | outOfFuel => trivial
              | stuck m => simp [he'] at ihe
              | done pe =>
                rcases pe with ⟨oe, σ₂⟩; simp only [he'] at ihe
                obtain ⟨Ψ₂, hle₂, hst₂, hnl₂, hrese⟩ := ihe
                cases oe with
                | err ε => exact ⟨Ψ₂, hle₁.trans hle₂, hst₂, hnl₁.trans hnl₂, fun _ h => by cases h⟩
                | res r =>
                  simp only [hΔ]
                  exact ⟨Ψ₂, hle₁.trans hle₂, hst₂, hnl₁.trans hnl₂, fun r' h => (by cases h; exact hrese r rfl)⟩
          | _ => simp [ValHasType] at hrdc
  | tCondPrBasic c t eBranch τb k₁ k₂ k₃ ι htc htt hte hbas _ hΔ =>
    have hnc₂ : k₂ = .lv → isValidValueTy ct τ = true := fun hk => by
      subst hk; rcases hbas with rfl | rfl | rfl
      · rfl
      · rfl
      · exact absurd rfl (isValidTy_ne_nullT (hasType_lval_isValidTy hpt hΓV htt))
    have hnc₃ : k₃ = .lv → isValidValueTy ct τ = true := fun hk => by
      subst hk; rcases hbas with rfl | rfl | rfl
      · rfl
      · rfl
      · exact absurd rfl (isValidTy_ne_nullT (hasType_lval_isValidTy hpt hΓV hte))
    have ihc := evalExpr_safe hpt fuel hentry hst henv htc
    unfold evalExpr
    try dsimp only
    cases hc : evalExpr fuel ct φ Δ entry ρ σ c with
    | outOfFuel => trivial
    | stuck m => simp [hc] at ihc
    | done pc =>
      rcases pc with ⟨oc, σ₁⟩; simp only [hc] at ihc
      obtain ⟨Ψ₁, hle₁, hst₁, hnl₁, hresc⟩ := ihc
      cases oc with
      | err ε => exact ⟨Ψ₁, hle₁, hst₁, hnl₁, fun _ h => by cases h⟩
      | res rc =>
        have hrdc := rd_safe hst₁ (hresc rc rfl) (fun _ => rfl)
        try dsimp only
        cases hrc : rd σ₁ rc with
        | stuck => simp [hrc] at hrdc
        | err ε => exact ⟨Ψ₁, hle₁, hst₁, hnl₁, fun _ h => by cases h⟩
        | ok vc =>
          simp only [hrc] at hrdc
          cases vc with
          | bool b =>
            cases b with
            | true =>
              simp only [↓reduceIte]
              have iht := evalExpr_safe hpt fuel hentry hst₁ (envTyped_mono hle₁ henv) htt
              try dsimp only
              cases ht' : evalExpr fuel ct φ Δ entry ρ σ₁ t with
              | outOfFuel => trivial
              | stuck m => simp [ht'] at iht
              | done pt =>
                rcases pt with ⟨ot, σ₂⟩; simp only [ht'] at iht
                obtain ⟨Ψ₂, hle₂, hst₂, hnl₂, hrest⟩ := iht
                cases ot with
                | err ε => exact ⟨Ψ₂, hle₁.trans hle₂, hst₂, hnl₁.trans hnl₂, fun _ h => by cases h⟩
                | res r =>
                  simp only [hΔ]
                  have hrdb := rd_safe hst₂ (hrest r rfl) hnc₂
                  try dsimp only
                  cases hrb : rd σ₂ r with
                  | stuck => simp [hrb] at hrdb
                  | err ε => exact ⟨Ψ₂, hle₁.trans hle₂, hst₂, hnl₁.trans hnl₂, fun _ h => by cases h⟩
                  | ok v =>
                    simp only [hrb] at hrdb
                    exact ⟨Ψ₂, hle₁.trans hle₂, hst₂, hnl₁.trans hnl₂, fun r' h => (by cases h; exact ⟨v, rfl, hrdb⟩)⟩
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              have ihe := evalExpr_safe hpt fuel hentry hst₁ (envTyped_mono hle₁ henv) hte
              try dsimp only
              cases he' : evalExpr fuel ct φ Δ entry ρ σ₁ eBranch with
              | outOfFuel => trivial
              | stuck m => simp [he'] at ihe
              | done pe =>
                rcases pe with ⟨oe, σ₂⟩; simp only [he'] at ihe
                obtain ⟨Ψ₂, hle₂, hst₂, hnl₂, hrese⟩ := ihe
                cases oe with
                | err ε => exact ⟨Ψ₂, hle₁.trans hle₂, hst₂, hnl₁.trans hnl₂, fun _ h => by cases h⟩
                | res r =>
                  simp only [hΔ]
                  have hrdb := rd_safe hst₂ (hrese r rfl) hnc₃
                  try dsimp only
                  cases hrb : rd σ₂ r with
                  | stuck => simp [hrb] at hrdb
                  | err ε => exact ⟨Ψ₂, hle₁.trans hle₂, hst₂, hnl₁.trans hnl₂, fun _ h => by cases h⟩
                  | ok v =>
                    simp only [hrb] at hrdb
                    exact ⟨Ψ₂, hle₁.trans hle₂, hst₂, hnl₁.trans hnl₂, fun r' h => (by cases h; exact ⟨v, rfl, hrdb⟩)⟩
          | _ => simp [ValHasType] at hrdc
  | tCondPrPtr c t eBranch τ₂ τ₃ τc k₁ k₂ k₃ ι htc htt hte hcomp _ hΔ =>
    have hconv₂ : Converts ct entry.pos entry.ownerCls τ₂ τ := by
      cases hcomp with
      | eqPtr τ' hτ => exact .refl (.ptr τ') (by simpa [isValidValueTy] using hτ)
      | nullLeft τ' hτ => exact .nullPtr τ' hτ
      | nullRight τ' hτ => exact .refl (.ptr τ') (by simpa [isValidValueTy] using hτ)
      | derivedLeft D B hB hc => exact .derivedToBase D B hB hc
      | derivedRight B D hB _ =>
        obtain ⟨ciB, hlB⟩ := chain_mem_lookup hpt hB
        exact .refl (.ptr B.toTy) (by simpa [isValidValueTy] using ct_key_isValidTy hpt hlB)
    have hconv₃ : Converts ct entry.pos entry.ownerCls τ₃ τ := by
      cases hcomp with
      | eqPtr τ' hτ => exact .refl (.ptr τ') (by simpa [isValidValueTy] using hτ)
      | nullLeft τ' hτ => exact .refl (.ptr τ') (by simpa [isValidValueTy] using hτ)
      | nullRight τ' hτ => exact .nullPtr τ' hτ
      | derivedLeft D B hB _ =>
        obtain ⟨ciB, hlB⟩ := chain_mem_lookup hpt hB
        exact .refl (.ptr B.toTy) (by simpa [isValidValueTy] using ct_key_isValidTy hpt hlB)
      | derivedRight B D hB hc => exact .derivedToBase D B hB hc
    have hnc₂ : k₂ = .lv → isValidValueTy ct τ₂ = true := fun hk => by
      subst hk; have hv := hasType_lval_isValidTy hpt hΓV htt
      cases hcomp <;> simp [isValidTy, isValidValueTy] at hv ⊢ <;> exact hv
    have hnc₃ : k₃ = .lv → isValidValueTy ct τ₃ = true := fun hk => by
      subst hk; have hv := hasType_lval_isValidTy hpt hΓV hte
      cases hcomp <;> simp [isValidTy, isValidValueTy] at hv ⊢ <;> exact hv
    have ihc := evalExpr_safe hpt fuel hentry hst henv htc
    unfold evalExpr
    try dsimp only
    cases hc : evalExpr fuel ct φ Δ entry ρ σ c with
    | outOfFuel => trivial
    | stuck m => simp [hc] at ihc
    | done pc =>
      rcases pc with ⟨oc, σ₁⟩; simp only [hc] at ihc
      obtain ⟨Ψ₁, hle₁, hst₁, hnl₁, hresc⟩ := ihc
      cases oc with
      | err ε => exact ⟨Ψ₁, hle₁, hst₁, hnl₁, fun _ h => by cases h⟩
      | res rc =>
        have hrdc := rd_safe hst₁ (hresc rc rfl) (fun _ => rfl)
        try dsimp only
        cases hrc : rd σ₁ rc with
        | stuck => simp [hrc] at hrdc
        | err ε => exact ⟨Ψ₁, hle₁, hst₁, hnl₁, fun _ h => by cases h⟩
        | ok vc =>
          simp only [hrc] at hrdc
          cases vc with
          | bool b =>
            cases b with
            | true =>
              simp only [↓reduceIte]
              have iht := evalExpr_safe hpt fuel hentry hst₁ (envTyped_mono hle₁ henv) htt
              try dsimp only
              cases ht' : evalExpr fuel ct φ Δ entry ρ σ₁ t with
              | outOfFuel => trivial
              | stuck m => simp [ht'] at iht
              | done pt =>
                rcases pt with ⟨ot, σ₂⟩; simp only [ht'] at iht
                obtain ⟨Ψ₂, hle₂, hst₂, hnl₂, hrest⟩ := iht
                cases ot with
                | err ε => exact ⟨Ψ₂, hle₁.trans hle₂, hst₂, hnl₁.trans hnl₂, fun _ h => by cases h⟩
                | res r =>
                  simp only [hΔ]
                  have hrdb := rd_safe hst₂ (hrest r rfl) hnc₂
                  try dsimp only
                  cases hrb : rd σ₂ r with
                  | stuck => simp [hrb] at hrdb
                  | err ε => exact ⟨Ψ₂, hle₁.trans hle₂, hst₂, hnl₁.trans hnl₂, fun _ h => by cases h⟩
                  | ok v =>
                    simp only [hrb] at hrdb
                    exact ⟨Ψ₂, hle₁.trans hle₂, hst₂, hnl₁.trans hnl₂,
                      fun r' h => (by cases h; exact ⟨v, rfl, valHasType_converts hpt hrdb hconv₂⟩)⟩
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              have ihe := evalExpr_safe hpt fuel hentry hst₁ (envTyped_mono hle₁ henv) hte
              try dsimp only
              cases he' : evalExpr fuel ct φ Δ entry ρ σ₁ eBranch with
              | outOfFuel => trivial
              | stuck m => simp [he'] at ihe
              | done pe =>
                rcases pe with ⟨oe, σ₂⟩; simp only [he'] at ihe
                obtain ⟨Ψ₂, hle₂, hst₂, hnl₂, hrese⟩ := ihe
                cases oe with
                | err ε => exact ⟨Ψ₂, hle₁.trans hle₂, hst₂, hnl₁.trans hnl₂, fun _ h => by cases h⟩
                | res r =>
                  simp only [hΔ]
                  have hrdb := rd_safe hst₂ (hrese r rfl) hnc₃
                  try dsimp only
                  cases hrb : rd σ₂ r with
                  | stuck => simp [hrb] at hrdb
                  | err ε => exact ⟨Ψ₂, hle₁.trans hle₂, hst₂, hnl₁.trans hnl₂, fun _ h => by cases h⟩
                  | ok v =>
                    simp only [hrb] at hrdb
                    exact ⟨Ψ₂, hle₁.trans hle₂, hst₂, hnl₁.trans hnl₂,
                      fun r' h => (by cases h; exact ⟨v, rfl, valHasType_converts hpt hrdb hconv₃⟩)⟩
          | _ => simp [ValHasType] at hrdc
  | tCall f es argTys ps ret ι hes hvf hΔ =>
    obtain ⟨fe, hφ, hfePs, hfeRet, hfeOwner⟩ := phi_lookup_fn_of_cand hpt hvf.1
    have haa : ArgsAccept ct entry.pos entry.ownerCls (fe.params.map (·.pty)) argTys := by
      rw [hfePs]; exact hvf.2.1
    have iha := evalArgs_safe hpt fuel hentry hst henv hes haa
    unfold evalExpr; simp only [hΔ, hφ]
    try dsimp only
    cases ha : evalArgs fuel ct φ Δ entry ρ σ es fe.params with
    | outOfFuel => trivial
    | stuck m => simp [ha] at iha
    | done pa =>
      rcases pa with ⟨ao, σ₁⟩; simp only [ha] at iha
      obtain ⟨Ψ₁, hle₁, hst₁, hnl₁, hamp⟩ := iha
      cases ao with
      | err ε => exact ⟨Ψ₁, hle₁, hst₁, hnl₁, fun _ h => by cases h⟩
      | ok args =>
        have hinv := invoke_safe hpt fuel hst₁ hφ (hamp args rfl) (Or.inl ⟨hfeOwner, rfl⟩)
        try dsimp only
        cases hi : invoke fuel ct φ Δ (.fn f ps) none args σ₁ with
        | outOfFuel => trivial
        | stuck m => simp [hi] at hinv
        | done pi =>
          rcases pi with ⟨oi, σ₂⟩; simp only [hi] at hinv
          obtain ⟨Ψ₂, hle₂, hst₂, hnl₂, hreti⟩ := hinv
          refine ⟨Ψ₂, hle₁.trans hle₂, hst₂, hnl₁.trans hnl₂, ?_⟩
          intro r hr
          have := hreti r hr
          simpa [RetHasType, hfeRet, ParamTy.valCat] using this
  | tMethodCall recv κ S k₁ m es argTys ms md ι htr _ hes hml hvm _ hΔ =>
    have hk₁ : k₁ = .lv := hasType_class_is_lval hpt htr
    subst hk₁
    obtain ⟨_, ciS, hlS, hms⟩ := memberLookup_methods_spec hml
    obtain ⟨hmd, hmdName⟩ := hms md hvm.1
    obtain ⟨fe, hφ, hfePs, hfeRet, hfeOwner⟩ := phi_lookup_method_of_mem hpt hlS hmd
    rw [hmdName] at hφ
    have haa : ArgsAccept ct entry.pos entry.ownerCls (fe.params.map (·.pty)) argTys := by
      rw [hfePs]; exact hvm.2.1
    have ihr := evalExpr_safe hpt fuel hentry hst henv htr
    unfold evalExpr; simp only [hΔ]
    by_cases hvirt : ct.virt S (.ident m) md.paramTys = true
    · simp only [hvirt, ↓reduceIte, decodeMethodRes, hφ]
      try dsimp only
      cases hr : evalExpr fuel ct φ Δ entry ρ σ recv with
      | outOfFuel => trivial
      | stuck msg => simp [hr] at ihr
      | done pr =>
        rcases pr with ⟨or, σ₀⟩; simp only [hr] at ihr
        obtain ⟨Ψ₀, hle₀, hst₀, hnl₀, hres₀⟩ := ihr
        cases or with
        | err ε => exact ⟨Ψ₀, hle₀, hst₀, hnl₀, fun _ h => by cases h⟩
        | res r₁ =>
          rcases hres₀ r₁ rfl with ⟨ℓ, rfl, hcase⟩
          rcases hcase with ⟨D₀, qn, ts, _, _, _⟩ | ⟨hval, _⟩
          · have iha := evalArgs_safe hpt fuel hentry hst₀ (envTyped_mono hle₀ henv) hes haa
            try dsimp only
            cases ha : evalArgs fuel ct φ Δ entry ρ σ₀ es fe.params with
            | outOfFuel => trivial
            | stuck msg => simp [ha] at iha
            | done pa =>
              rcases pa with ⟨ao, σ₁⟩; simp only [ha] at iha
              obtain ⟨Ψ₁, hle₁, hst₁, hnl₁, hamp⟩ := iha
              cases ao with
              | err ε => exact ⟨Ψ₁, hle₀.trans hle₁, hst₁, hnl₀.trans hnl₁, fun _ h => by cases h⟩
              | ok args =>
                try dsimp only
                cases hlk : Store.lookup σ₁ ℓ with
                | none => exact ⟨Ψ₁, hle₀.trans hle₁, hst₁, hnl₀.trans hnl₁, fun _ h => by cases h⟩
                | some sv =>
                  cases sv with
                  | obj D₀' D ph fs =>
                    by_cases hch : S ∈ ct.chain D
                    · simp only [hch, ↓reduceIte]
                      obtain ⟨hΨo', _, hDinD₀', _, _⟩ := hst₁.obj_ok ℓ D₀' D ph fs hlk
                      obtain ⟨D', ciD', md', hfo, hD'inD, hlD', hmd', hmn', hps', hret'⟩ :=
                        finalOverrider_spec hpt hch hlS hmd (hmdName ▸ hvirt)
                      rw [hmdName] at hfo hmn'
                      obtain ⟨fe', hφ', hfe'Ps, hfe'Ret, hfe'Owner⟩ := phi_lookup_method_of_mem hpt hlD' hmd'
                      rw [hmn', hps'] at hφ'
                      simp only [hfo]
                      have hamp' : ArgsMatchParams ct Ψ₁ args fe'.params :=
                        argsMatchParams_of_paramTys_eq (hamp args rfl) (by
                          rw [hfe'Ps, hfePs]; exact hps')
                      have hD'inD₀' : D' ∈ ct.chain D₀' := chain_trans hpt hDinD₀' hD'inD
                      have hinv := invoke_safe hpt fuel hst₁ hφ' hamp'
                        (Or.inr ⟨D', ℓ, hfe'Owner, rfl, D₀', hΨo', hD'inD₀'⟩)
                      try dsimp only
                      cases hi : invoke fuel ct φ Δ (.method D' (.ident m) md.paramTys) (some ℓ) args σ₁ with
                      | outOfFuel => trivial
                      | stuck msg => simp [hi] at hinv
                      | done pi =>
                        rcases pi with ⟨oi, σ₂⟩; simp only [hi] at hinv
                        obtain ⟨Ψ₂, hle₂, hst₂, hnl₂, hreti⟩ := hinv
                        refine ⟨Ψ₂, (hle₀.trans hle₁).trans hle₂, hst₂, (hnl₀.trans hnl₁).trans hnl₂, ?_⟩
                        intro r hreq; rw [← hret', ← hfe'Ret]; exact hreti r hreq
                    · simp only [hch, ↓reduceIte]
                      exact ⟨Ψ₁, hle₀.trans hle₁, hst₁, hnl₀.trans hnl₁, fun _ h => by cases h⟩
                  | val _ | uninit | arr _ =>
                    exact ⟨Ψ₁, hle₀.trans hle₁, hst₁, hnl₀.trans hnl₁, fun _ h => by cases h⟩
          · simp [ClassKey.toTy, isValidValueTy] at hval
    · have hvF : ct.virt S (.ident m) md.paramTys = false := by
        cases h : ct.virt S (.ident m) md.paramTys <;> simp_all
      simp only [hvF, Bool.false_eq_true, ↓reduceIte, decodeMethodRes, hφ]
      try dsimp only
      cases hr : evalExpr fuel ct φ Δ entry ρ σ recv with
      | outOfFuel => trivial
      | stuck msg => simp [hr] at ihr
      | done pr =>
        rcases pr with ⟨or, σ₀⟩; simp only [hr] at ihr
        obtain ⟨Ψ₀, hle₀, hst₀, hnl₀, hres₀⟩ := ihr
        cases or with
        | err ε => exact ⟨Ψ₀, hle₀, hst₀, hnl₀, fun _ h => by cases h⟩
        | res r₁ =>
          rcases hres₀ r₁ rfl with ⟨ℓ, rfl, hcase⟩
          rcases hcase with ⟨D₀, qn, ts, _, _, _⟩ | ⟨hval, _⟩
          · have iha := evalArgs_safe hpt fuel hentry hst₀ (envTyped_mono hle₀ henv) hes haa
            try dsimp only
            cases ha : evalArgs fuel ct φ Δ entry ρ σ₀ es fe.params with
            | outOfFuel => trivial
            | stuck msg => simp [ha] at iha
            | done pa =>
              rcases pa with ⟨ao, σ₁⟩; simp only [ha] at iha
              obtain ⟨Ψ₁, hle₁, hst₁, hnl₁, hamp⟩ := iha
              cases ao with
              | err ε => exact ⟨Ψ₁, hle₀.trans hle₁, hst₁, hnl₀.trans hnl₁, fun _ h => by cases h⟩
              | ok args =>
                try dsimp only
                cases hlk : Store.lookup σ₁ ℓ with
                | none => exact ⟨Ψ₁, hle₀.trans hle₁, hst₁, hnl₀.trans hnl₁, fun _ h => by cases h⟩
                | some sv =>
                  cases sv with
                  | obj D₀' D ph fs =>
                    by_cases hch : S ∈ ct.chain D
                    · simp only [hch, ↓reduceIte]
                      obtain ⟨hΨo', _, hDinD₀', _, _⟩ := hst₁.obj_ok ℓ D₀' D ph fs hlk
                      have hSinD₀' : S ∈ ct.chain D₀' := chain_trans hpt hDinD₀' hch
                      have hinv := invoke_safe hpt fuel hst₁ hφ (hamp args rfl)
                        (Or.inr ⟨S, ℓ, hfeOwner, rfl, D₀', hΨo', hSinD₀'⟩)
                      try dsimp only
                      cases hi : invoke fuel ct φ Δ (.method S (.ident m) md.paramTys) (some ℓ) args σ₁ with
                      | outOfFuel => trivial
                      | stuck msg => simp [hi] at hinv
                      | done pi =>
                        rcases pi with ⟨oi, σ₂⟩; simp only [hi] at hinv
                        obtain ⟨Ψ₂, hle₂, hst₂, hnl₂, hreti⟩ := hinv
                        refine ⟨Ψ₂, (hle₀.trans hle₁).trans hle₂, hst₂, (hnl₀.trans hnl₁).trans hnl₂, ?_⟩
                        intro r hreq; rw [← hfeRet]; exact hreti r hreq
                    · simp only [hch, ↓reduceIte]
                      exact ⟨Ψ₁, hle₀.trans hle₁, hst₁, hnl₀.trans hnl₁, fun _ h => by cases h⟩
                  | val _ | uninit | arr _ =>
                    exact ⟨Ψ₁, hle₀.trans hle₁, hst₁, hnl₀.trans hnl₁, fun _ h => by cases h⟩
          · simp [ClassKey.toTy, isValidValueTy] at hval
  | tIndexBuiltin e₁ e₂ τ₁ k₁ k₂ ι ht₁ hvτ ht₂ hΔ =>
    have ih₁ := evalExpr_safe hpt fuel hentry hst henv ht₁
    unfold evalExpr; simp only [hΔ]
    try dsimp only
    cases he₁ : evalExpr fuel ct φ Δ entry ρ σ e₁ with
    | outOfFuel => trivial
    | stuck m => simp [he₁] at ih₁
    | done p₁ =>
      rcases p₁ with ⟨o₁, σ₁⟩; simp only [he₁] at ih₁
      obtain ⟨Ψ₁, hle₁, hst₁, hnl₁, hres₁⟩ := ih₁
      cases o₁ with
      | err ε => exact ⟨Ψ₁, hle₁, hst₁, hnl₁, fun _ h => by cases h⟩
      | res r₁ =>
        have hrd₁ := rd_safe hst₁ (hres₁ r₁ rfl) (fun _ => by simpa [isValidValueTy] using isValidValueTy_isValidTy hvτ)
        try dsimp only
        cases hr₁ : rd σ₁ r₁ with
        | stuck => simp [hr₁] at hrd₁
        | err ε => exact ⟨Ψ₁, hle₁, hst₁, hnl₁, fun _ h => by cases h⟩
        | ok v₁ =>
          simp only [hr₁] at hrd₁
          have ih₂ := evalExpr_safe hpt fuel hentry hst₁ (envTyped_mono hle₁ henv) ht₂
          try dsimp only
          cases he₂ : evalExpr fuel ct φ Δ entry ρ σ₁ e₂ with
          | outOfFuel => trivial
          | stuck m => simp [he₂] at ih₂
          | done p₂ =>
            rcases p₂ with ⟨o₂, σ₂⟩; simp only [he₂] at ih₂
            obtain ⟨Ψ₂, hle₂, hst₂, hnl₂, hres₂⟩ := ih₂
            cases o₂ with
            | err ε => exact ⟨Ψ₂, hle₁.trans hle₂, hst₂, hnl₁.trans hnl₂, fun _ h => by cases h⟩
            | res r₂ =>
              have hrd₂ := rd_safe hst₂ (hres₂ r₂ rfl) (fun _ => rfl)
              try dsimp only
              cases hr₂ : rd σ₂ r₂ with
              | stuck => simp [hr₂] at hrd₂
              | err ε => exact ⟨Ψ₂, hle₁.trans hle₂, hst₂, hnl₁.trans hnl₂, fun _ h => by cases h⟩
              | ok v₂ =>
                simp only [hr₂] at hrd₂
                cases v₂ with
                | int i =>
                  have hv₁' := valHasType_mono hle₂ hrd₁
                  cases v₁ with
                  | null => exact ⟨Ψ₂, hle₁.trans hle₂, hst₂, hnl₁.trans hnl₂, fun _ h => by cases h⟩
                  | ptr ℓ =>
                    have hΨa : Ψ₂ ℓ = some (.arrCell τ) := by
                      simp only [ValHasType] at hv₁'
                      rcases hv₁' with ⟨_, _, _, rfl, _, _⟩ | ⟨_, hΨa⟩
                      · simp [isValidValueTy] at hvτ
                      · exact hΨa
                    try dsimp only
                    cases hlk : Store.lookup σ₂ ℓ with
                    | none => exact ⟨Ψ₂, hle₁.trans hle₂, hst₂, hnl₁.trans hnl₂, fun _ h => by cases h⟩
                    | some sv =>
                      cases sv with
                      | arr elems =>
                        obtain ⟨τ', hΨa', _, hel⟩ := hst₂.arr_ok ℓ elems hlk
                        rw [hΨa] at hΨa'; cases hΨa'
                        by_cases hb : 0 ≤ i ∧ i.toNat < elems.size
                        · simp only [hb]
                          have hmem : elems[i.toNat]'(hb.2) ∈ elems.toList := Array.getElem_mem_toList hb.2
                          exact ⟨Ψ₂, hle₁.trans hle₂, hst₂, hnl₁.trans hnl₂, fun r h => by
                            cases h; exact ⟨elems[i.toNat]'(hb.2), rfl, Or.inr ⟨hvτ, hel _ hmem⟩⟩⟩
                        · simp only [hb]
                          exact ⟨Ψ₂, hle₁.trans hle₂, hst₂, hnl₁.trans hnl₂, fun _ h => by cases h⟩
                      | val v' => obtain ⟨_, hΨ', _⟩ := hst₂.val_ok ℓ v' hlk; rw [hΨa] at hΨ'; cases hΨ'
                      | uninit => obtain ⟨_, hΨ', _⟩ := hst₂.uninit_ok ℓ hlk; rw [hΨa] at hΨ'; cases hΨ'
                      | obj D₀ D ph fs => obtain ⟨hΨ', _⟩ := hst₂.obj_ok ℓ D₀ D ph fs hlk; rw [hΨa] at hΨ'; cases hΨ'
                  | _ => simp [ValHasType] at hv₁'
                | _ => simp [ValHasType] at hrd₂
  | tIndexMember e₁ e₂ κ S k₁ k₂ τ₂ ms md ι ht₁ _ ht₂ hop hvm _ hΔ =>
    have hk₁ : k₁ = .lv := hasType_class_is_lval hpt ht₁
    subst hk₁
    obtain ⟨_, ciS, hlS, hms⟩ := opLookup_spec hop
    have ⟨hciS, _⟩ := ct_lookup_mem hlS
    obtain ⟨hmd, hmdName⟩ := hms md hvm.1
    obtain ⟨fe, hφ, hfeParams, hfeRet, hfeOwner⟩ := phi_lookup_method_of_mem hpt hlS hmd
    rw [hmdName] at hφ
    have hlen1 : md.params.length = 1 :=
      ((hpt.hwf.classesValid ciS hciS).2.2.2.2.1 md hmd).2.2.2.1 (by simp [hmdName]) |>.1
    try dsimp only
    cases hmp : md.params with
    | nil => simp [hmp] at hlen1
    | cons p rest =>
      cases rest with
      | cons _ _ => simp [hmp] at hlen1
      | nil =>
        have hfep : fe.params = [p] := hfeParams.trans hmp
        have hargAcc : ArgAccepts ct entry.pos entry.ownerCls p.pty τ₂ k₂ := by
          have haa := hvm.2.1
          simp only [MethodInfo.paramTys, hmp, List.map_cons, List.map_nil] at haa
          cases haa with | cons _ _ _ _ _ ha _ => exact ha
        have ih₁ := evalExpr_safe hpt fuel hentry hst henv ht₁
        unfold evalExpr; simp only [hΔ, hφ, hfep]
        try dsimp only
        cases he₁ : evalExpr fuel ct φ Δ entry ρ σ e₁ with
        | outOfFuel => trivial
        | stuck m => simp [he₁] at ih₁
        | done p₁ =>
          rcases p₁ with ⟨o₁, σ₀⟩; simp only [he₁] at ih₁
          obtain ⟨Ψ₀, hle₀, hst₀, hnl₀, hres₀⟩ := ih₁
          cases o₁ with
          | err ε => exact ⟨Ψ₀, hle₀, hst₀, hnl₀, fun _ h => by cases h⟩
          | res r₁ =>
            rcases hres₀ r₁ rfl with ⟨ℓ, rfl, hcase⟩
            rcases hcase with ⟨D₀, qn, ts, hκeq, hΨo, hκinD₀⟩ | ⟨hval, _⟩
            · have ih₂ := evalExpr_safe hpt fuel hentry hst₀ (envTyped_mono hle₀ henv) ht₂
              try dsimp only
              cases he₂ : evalExpr fuel ct φ Δ entry ρ σ₀ e₂ with
              | outOfFuel => trivial
              | stuck m => simp [he₂] at ih₂
              | done p₂ =>
                rcases p₂ with ⟨o₂, σ₁⟩; simp only [he₂] at ih₂
                obtain ⟨Ψ₁, hle₁, hst₁, hnl₁, hres₁⟩ := ih₂
                cases o₂ with
                | err ε => exact ⟨Ψ₁, hle₀.trans hle₁, hst₁, hnl₀.trans hnl₁, fun _ h => by cases h⟩
                | res r₂ =>
                  have hres₂ := hres₁ r₂ rfl
                  rcases p with ⟨pname, ⟨pτ, pbr⟩⟩
                  cases hargAcc with
                  | byVal _ _ _ hvpτ hconv =>
                    have hnc : k₂ = .lv → isValidValueTy ct τ₂ = true := fun hk =>
                      converts_src_isValidValueTy hconv (hasType_lval_isValidTy hpt hΓV (hk ▸ ht₂))
                    have hrd₂ := rd_safe hst₁ hres₂ hnc
                    simp only [adaptArg, Bool.false_eq_true, ↓reduceIte]
                    try dsimp only
                    cases hr₂ : rd σ₁ r₂ with
                    | stuck => simp [hr₂] at hrd₂
                    | err ε => exact ⟨Ψ₁, hle₀.trans hle₁, hst₁, hnl₀.trans hnl₁, fun _ h => by cases h⟩
                    | ok v₂ =>
                      simp only [hr₂] at hrd₂
                      have hv₂' := valHasType_converts hpt hrd₂ hconv
                      try dsimp only
                      cases hlk : Store.lookup σ₁ ℓ with
                      | none => exact ⟨Ψ₁, hle₀.trans hle₁, hst₁, hnl₀.trans hnl₁, fun _ h => by cases h⟩
                      | some sv =>
                        cases sv with
                        | obj D₀' D ph fs =>
                          by_cases hch : S ∈ ct.chain D
                          · simp only [hch, ↓reduceIte]
                            obtain ⟨hΨo', _, hDinD₀', _, _⟩ := hst₁.obj_ok ℓ D₀' D ph fs hlk
                            have hSinD₀' : S ∈ ct.chain D₀' := chain_trans hpt hDinD₀' hch
                            have hamp : ArgsMatchParams ct Ψ₁ [.val v₂] fe.params := by
                              rw [hfep]; exact .consVal rfl hv₂' .nil
                            have hinv := invoke_safe hpt fuel hst₁ hφ hamp
                              (Or.inr ⟨S, ℓ, hfeOwner, rfl, D₀', hΨo', hSinD₀'⟩)
                            try dsimp only
                            cases hi : invoke fuel ct φ Δ (.method S .index md.paramTys) (some ℓ) [.val v₂] σ₁ with
                            | outOfFuel => trivial
                            | stuck m => simp [hi] at hinv
                            | done pi =>
                              rcases pi with ⟨oi, σ₂⟩; simp only [hi] at hinv
                              obtain ⟨Ψ₂, hle₂, hst₂, hnl₂, hreti⟩ := hinv
                              refine ⟨Ψ₂, (hle₀.trans hle₁).trans hle₂, hst₂, (hnl₀.trans hnl₁).trans hnl₂, ?_⟩
                              intro r hr; rw [← hfeRet]; exact hreti r hr
                          · simp only [hch, ↓reduceIte]
                            exact ⟨Ψ₁, hle₀.trans hle₁, hst₁, hnl₀.trans hnl₁, fun _ h => by cases h⟩
                        | val _ | uninit | arr _ =>
                          exact ⟨Ψ₁, hle₀.trans hle₁, hst₁, hnl₀.trans hnl₁, fun _ h => by cases h⟩
                  | byRef _ _ =>
                    rcases hres₂ with ⟨ℓ₂, rfl, hcase₂⟩
                    simp only [adaptArg, ↓reduceIte]
                    by_cases hlive₂ : (Store.lookup σ₁ ℓ₂).isSome = true
                    · simp only [hlive₂, ↓reduceIte]
                      try dsimp only
                      cases hlk : Store.lookup σ₁ ℓ with
                      | none => exact ⟨Ψ₁, hle₀.trans hle₁, hst₁, hnl₀.trans hnl₁, fun _ h => by cases h⟩
                      | some sv =>
                        cases sv with
                        | obj D₀' D ph fs =>
                          by_cases hch : S ∈ ct.chain D
                          · simp only [hch, ↓reduceIte]
                            obtain ⟨hΨo', _, hDinD₀', _, _⟩ := hst₁.obj_ok ℓ D₀' D ph fs hlk
                            have hSinD₀' : S ∈ ct.chain D₀' := chain_trans hpt hDinD₀' hch
                            have hamp : ArgsMatchParams ct Ψ₁ [.lval ℓ₂] fe.params := by
                              rw [hfep]; exact .consRef rfl ⟨ℓ₂, rfl, hcase₂⟩ .nil
                            have hinv := invoke_safe hpt fuel hst₁ hφ hamp
                              (Or.inr ⟨S, ℓ, hfeOwner, rfl, D₀', hΨo', hSinD₀'⟩)
                            try dsimp only
                            cases hi : invoke fuel ct φ Δ (.method S .index md.paramTys) (some ℓ) [.lval ℓ₂] σ₁ with
                            | outOfFuel => trivial
                            | stuck m => simp [hi] at hinv
                            | done pi =>
                              rcases pi with ⟨oi, σ₂⟩; simp only [hi] at hinv
                              obtain ⟨Ψ₂, hle₂, hst₂, hnl₂, hreti⟩ := hinv
                              refine ⟨Ψ₂, (hle₀.trans hle₁).trans hle₂, hst₂, (hnl₀.trans hnl₁).trans hnl₂, ?_⟩
                              intro r hr; rw [← hfeRet]; exact hreti r hr
                          · simp only [hch, ↓reduceIte]
                            exact ⟨Ψ₁, hle₀.trans hle₁, hst₁, hnl₀.trans hnl₁, fun _ h => by cases h⟩
                        | val _ | uninit | arr _ =>
                          exact ⟨Ψ₁, hle₀.trans hle₁, hst₁, hnl₀.trans hnl₁, fun _ h => by cases h⟩
                    · simp only [hlive₂]
                      exact ⟨Ψ₁, hle₀.trans hle₁, hst₁, hnl₀.trans hnl₁, fun _ h => by cases h⟩
            · simp [ClassKey.toTy, isValidValueTy] at hval
  | tNewObj τ κ ctor es argTys ι _ _ _ hctor _ hes haa hΔ =>
    have iha := evalArgs_safe hpt fuel hentry hst henv hes (show ArgsAccept ct entry.pos entry.ownerCls (ctor.params.map (·.pty)) argTys from haa)
    unfold evalExpr; simp only [hΔ, hctor]
    try dsimp only
    cases ha : evalArgs fuel ct φ Δ entry ρ σ es ctor.params with
    | outOfFuel => trivial
    | stuck m => simp [ha] at iha
    | done pa =>
      rcases pa with ⟨ao, σ₁⟩; simp only [ha] at iha
      obtain ⟨Ψ₁, hle₁, hst₁, hnl₁, hamp⟩ := iha
      cases ao with
      | err ε => exact ⟨Ψ₁, hle₁, hst₁, hnl₁, fun _ h => by cases h⟩
      | ok args =>
        -- Obtain ClassInfo for κ from effectiveCtor
        have ⟨ciκ, hlκ, hctorEq⟩ : ∃ ciκ, ct.lookup κ = some ciκ ∧ ciκ.ctor.getD ⟨.pub, [], []⟩ = ctor := by
          unfold ClassTable.effectiveCtor at hctor
          try dsimp only
          cases hlk : ct.lookup κ with
          | none => simp [hlk] at hctor
          | some ci => simp [hlk] at hctor; exact ⟨ci, rfl, hctor⟩
        obtain ⟨bs, hchκ⟩ := chain_head_eq hpt hlκ
        have hrev : (ct.chain κ).reverse = bs.reverse ++ [κ] := by rw [hchκ]; simp
        try dsimp only
        cases hrcList : (ct.chain κ).reverse with
        | nil => rw [hrev] at hrcList; simp at hrcList
        | cons C₁ rest =>
          have hC₁inκ : C₁ ∈ ct.chain κ := by
            have : C₁ ∈ (ct.chain κ).reverse := by rw [hrcList]; exact List.mem_cons_self ..
            exact List.mem_reverse.mp this
          have hfieldsVal : ∀ fi k, (fi, k) ∈ ct.fields κ → isValidValueTy ct fi.ty = true := by
            intro fi k hm
            unfold ClassTable.fields at hm
            rw [List.mem_flatMap] at hm
            rcases hm with ⟨ck, _, hkm⟩
            try dsimp only
            cases hlck : ct.lookup ck with
            | none => simp [hlck] at hkm
            | some cick =>
              simp only [hlck, List.mem_map] at hkm
              rcases hkm with ⟨fi', hfi', hpair⟩; cases hpair
              have ⟨hcick, _⟩ := ct_lookup_mem hlck
              exact (hpt.hwf.classesValid cick hcick).2.2.2.1 fi hfi'
          have hinitEq : ct.init κ = (ct.fields κ).map fun (f, _) =>
              (f.name, if ciκ.ctor.isNone then f.ty.initVal? else none) := by
            unfold ClassTable.init; simp [hlκ]
          have hndF := fields_names_nodup hpt hlκ
          have hafSafe := allocFields_safe (ct.fields κ) ciκ.ctor.isNone Ψ₁ σ₁ hst₁ hndF hfieldsVal
          rw [← hinitEq] at hafSafe
          try dsimp only
          cases haf : allocFields σ₁ (ct.init κ) with
          | mk fs σ₂ =>
            simp only [haf] at hafSafe
            obtain ⟨Ψ₂, hle₂, hst₂, hnl₂, hfs₂, hfv₂⟩ := hafSafe
            have haloSafe := storeTyped_alloc_obj hst₂ (by simp [hlκ]) hC₁inκ hfs₂ hfv₂
            try dsimp only
            cases hal : Store.alloc σ₂ (.obj κ C₁ .constructing fs) with
            | mk ℓ σ₃ =>
              simp only [hal] at haloSafe
              obtain ⟨hle₃, hst₃, hnl₃, hΨ₃⟩ := haloSafe
              have hobj₃ : Store.lookup σ₃ ℓ = some (.obj κ C₁ .constructing fs) := by
                have := Store.lookup_alloc_eq σ₂ (.obj κ C₁ .constructing fs)
                simpa [hal] using this
              have hle13 : Ψ₁.Le (Ψ₂.set ℓ (.objCell κ)) := hle₂.trans hle₃
              -- Verify constructor list properties for runCtors_safe
              have hlastEq : (C₁ :: rest).getLast (by simp) = κ := by
                have : (bs.reverse ++ [κ]).getLast (by simp) = κ := by simp
                simp [← hrcList, hrev]
              have hinitBases : ∀ C ∈ (C₁ :: rest).dropLast,
                  C ∈ ct.chain κ ∧ ∃ fe, φ.lookup (.ctor C []) = some fe ∧ fe.params = [] ∧ fe.ownerCls = some C := by
                intro C hC
                have hdl : (C₁ :: rest).dropLast = bs.reverse := by
                  rw [← hrcList, hrev, List.dropLast_concat]
                rw [hdl, List.mem_reverse] at hC
                have hCinκ : C ∈ ct.chain κ := by rw [hchκ]; exact List.mem_cons_of_mem κ hC
                obtain ⟨bc, hbc, hbp⟩ := chain_bases_zero_arg_ctor hpt ct.length [] κ (Nat.le_refl _)
                  (chain_acyc_of_lookup hpt hlκ) C (by
                    change C ∈ (ct.chain κ).drop 1
                    rw [hchκ]; simpa using hC)
                obtain ⟨ciC, hlC⟩ := chain_mem_lookup hpt hCinκ
                obtain ⟨feC, hφC, hfeCPs, _, hfeCOwn⟩ := phi_lookup_ctor_of_lookup hpt hlC
                have hbcEq : ciC.ctor.getD ⟨.pub, [], []⟩ = bc := by
                  unfold ClassTable.effectiveCtor at hbc; simpa [hlC] using hbc
                have hpt0 : (ciC.ctor.getD ⟨.pub, [], []⟩).paramTys = [] := by
                  simp [hbcEq, CtorInfo.paramTys, hbp]
                rw [hpt0] at hφC
                exact ⟨hCinκ, feC, hφC, by rw [hfeCPs, hbcEq, hbp], hfeCOwn⟩
              have hlastCtor : ∃ fe, φ.lookup (.ctor κ ctor.paramTys) = some fe ∧
                  fe.params = ctor.params ∧ fe.ownerCls = some κ := by
                obtain ⟨feκ, hφκ, hfePs, _, hfeOwn⟩ := phi_lookup_ctor_of_lookup hpt hlκ
                rw [hctorEq] at hφκ hfePs
                exact ⟨feκ, hφκ, hfePs, hfeOwn⟩
              have hrcSafe := runCtors_safe hpt fuel hst₃ hobj₃ (by simp) hlastEq hinitBases
                (by
                  obtain ⟨feκ, hφκ, hfePs, hfeOwn⟩ := hlastCtor
                  exact ⟨feκ, hφκ, hfeOwn, hfePs ▸ argsMatchParams_mono hle13 (hamp args rfl)⟩)
              try dsimp only
              cases hrc : runCtors fuel ct φ Δ (C₁ :: rest) ctor.paramTys ℓ args σ₃ with
              | outOfFuel => trivial
              | stuck m => simp [hrc] at hrcSafe
              | done prc =>
                rcases prc with ⟨orc, σ₄⟩; simp only [hrc] at hrcSafe
                obtain ⟨Ψ₄, hle₄, hst₄, hnlEx, D'', hobj₄⟩ := hrcSafe
                -- NonLivePreserved σ σ₄: ℓ was freshly allocated at σ₂.size, so every pre-existing non-live obj ≠ ℓ!
                have hnl14 : NonLivePreserved σ σ₄ := by
                  intro ℓ' D₀' D' ph' fs' hlk' hnl'
                  have hlk2 := (hnl₁.trans hnl₂) ℓ' D₀' D' ph' fs' hlk' hnl'
                  have hne : ℓ' ≠ ℓ := by
                    have hlt2 := Store.lookup_lt_size hlk2
                    have hℓeq : ℓ = σ₂.size := by simpa [Store.fst_alloc] using congrArg Prod.fst hal.symm
                    rw [hℓeq]; exact Nat.ne_of_lt hlt2
                  have hlk3 := hnl₃ ℓ' D₀' D' ph' fs' hlk2 hnl'
                  exact hnlEx ℓ' D₀' D' ph' fs' hne hlk3 hnl'
                cases orc with
                | err ε => exact ⟨Ψ₄, (hle₁.trans hle13).trans hle₄, hst₄, hnl14, fun _ h => by cases h⟩
                | res r =>
                  obtain ⟨hst₅, hnlEx₅⟩ := storeTyped_update_obj hst₄ hobj₄ (chain_self hpt hlκ).1 (phNew := .live)
                  have hnl15 : NonLivePreserved σ (Store.update σ₄ ℓ (.obj κ κ .live fs)) := by
                    intro ℓ' D₀' D' ph' fs' hlk' hnl'
                    have hlk2 := (hnl₁.trans hnl₂) ℓ' D₀' D' ph' fs' hlk' hnl'
                    have hne : ℓ' ≠ ℓ := by
                      have hlt2 := Store.lookup_lt_size hlk2
                      have hℓeq : ℓ = σ₂.size := by simpa [Store.fst_alloc] using congrArg Prod.fst hal.symm
                      rw [hℓeq]; exact Nat.ne_of_lt hlt2
                    exact hnlEx₅ ℓ' D₀' D' ph' fs' hne (hnl14 ℓ' D₀' D' ph' fs' hlk' hnl') hnl'
                  refine ⟨Ψ₄, (hle₁.trans hle13).trans hle₄, hst₅, hnl15, ?_⟩
                  intro r' hr'; cases hr'
                  refine ⟨.ptr ℓ, rfl, Or.inl ⟨κ, κ.qn, κ.targs, rfl, hle₄ _ _ hΨ₃, (chain_self hpt hlκ).1⟩⟩
  | tNewArr τ τ' iv size k₁ ι _ _ hvτ' hiv hts _ hΔ =>
    have ihs := evalExpr_safe hpt fuel hentry hst henv hts
    unfold evalExpr; simp only [hΔ]
    try dsimp only
    cases hs : evalExpr fuel ct φ Δ entry ρ σ size with
    | outOfFuel => trivial
    | stuck m => simp [hs] at ihs
    | done ps =>
      rcases ps with ⟨os, σ₁⟩; simp only [hs] at ihs
      obtain ⟨Ψ₁, hle₁, hst₁, hnl₁, hress⟩ := ihs
      cases os with
      | err ε => exact ⟨Ψ₁, hle₁, hst₁, hnl₁, fun _ h => by cases h⟩
      | res r =>
        have hrds := rd_safe hst₁ (hress r rfl) (fun _ => rfl)
        try dsimp only
        cases hr : rd σ₁ r with
        | stuck => simp [hr] at hrds
        | err ε => exact ⟨Ψ₁, hle₁, hst₁, hnl₁, fun _ h => by cases h⟩
        | ok v =>
          simp only [hr] at hrds
          cases v with
          | int z =>
            by_cases hneg : z < 0
            · simp only [hneg, ↓reduceIte]
              exact ⟨Ψ₁, hle₁, hst₁, hnl₁, fun _ h => by cases h⟩
            · simp only [hneg, ↓reduceIte]
              have haeSafe := allocArrayElemsAux_safe hvτ' hiv z.toNat #[] Ψ₁ σ₁ hst₁
                (fun _ hm => by simp at hm)
              try dsimp only
              cases hae : allocArrayElems σ₁ iv z.toNat with
              | mk elems σ₂ =>
                have hae' : allocArrayElemsAux σ₁ (initValToVal iv) #[] z.toNat = (elems, σ₂) := hae
                simp only [hae'] at haeSafe
                obtain ⟨Ψ₂, hle₂, hst₂, hnl₂, hel₂⟩ := haeSafe
                have halSafe := storeTyped_alloc_arr hst₂ hvτ' hel₂
                try dsimp only
                cases hal : Store.alloc σ₂ (.arr elems) with
                | mk ℓ σ₃ =>
                  simp only [hal] at halSafe
                  obtain ⟨hle₃, hst₃, hnl₃, hΨ₃⟩ := halSafe
                  refine ⟨Ψ₂.set ℓ (.arrCell τ'), (hle₁.trans hle₂).trans hle₃, hst₃,
                    (hnl₁.trans hnl₂).trans hnl₃, ?_⟩
                  intro r' hr'; cases hr'
                  exact ⟨.ptr ℓ, rfl, Or.inr ⟨hvτ', hΨ₃⟩⟩
          | _ => simp [ValHasType] at hrds
termination_by (fuel, 1, sizeOf e)

/-- Type safety of {name}`CoreCpp.Bare.Eval.evalArgs` by mutual well-founded
induction on {lit}`(fuel, 1, sizeOf es)`. -/
theorem evalArgs_safe {p insts ct φ Δ} (hpt : ProgTyped p insts ct φ Δ)
    (fuel : Nat) {entry : FunEntry} {Γ : TyEnv} {ρ : Env} {Ψ : StoreTy} {σ : Store}
    {es : List Expr} {ps : List Param} {argTys : List (Ty × ValCat)}
    (hentry : entry ∈ φ) (hst : StoreTyped ct Ψ σ)
    (henv : EnvTyped ct Ψ Γ ρ entry.ownerCls)
    (hes : ExprsType (flattenProgram p) ct Δ entry Γ es argTys)
    (haa : ArgsAccept ct entry.pos entry.ownerCls (ps.map (·.pty)) argTys) :
    match evalArgs fuel ct φ Δ entry ρ σ es ps with
    | .stuck _ => False
    | .outOfFuel => True
    | .done (ao, σ') =>
      ∃ Ψ', Ψ.Le Ψ' ∧ StoreTyped ct Ψ' σ' ∧ NonLivePreserved σ σ' ∧
        (∀ args, ao = .ok args → ArgsMatchParams ct Ψ' args ps) := by
  have hΓV : ΓValid ct Γ := envTyped_ΓValid hpt henv
  cases hes with
  | nil =>
    cases ps with
    | nil =>
      simp only [evalArgs]
      exact ⟨Ψ, StoreTy.Le.refl Ψ, hst, NonLivePreserved.refl σ, fun _ h => (by cases h; exact .nil)⟩
    | cons _ _ => cases haa
  | cons e es' τ k rest ht hrest =>
    cases ps with
    | nil => cases haa
    | cons p ps' =>
      cases haa with
      | @cons _ _ _ _ _ hacc hrestAcc =>
        have ihe := evalExpr_safe hpt fuel hentry hst henv ht
        unfold evalArgs
        try dsimp only
        cases he : evalExpr fuel ct φ Δ entry ρ σ e with
        | outOfFuel => trivial
        | stuck m => simp [he] at ihe
        | done pe =>
          rcases pe with ⟨oe, σ₁⟩; simp only [he] at ihe
          obtain ⟨Ψ₁, hle₁, hst₁, hnl₁, hres₁⟩ := ihe
          cases oe with
          | err ε => exact ⟨Ψ₁, hle₁, hst₁, hnl₁, fun _ h => by cases h⟩
          | res r =>
            have hresr := hres₁ r rfl
            rcases p with ⟨pname, ⟨pτ, pbr⟩⟩
            cases hacc with
            | byVal _ _ _ hvpτ hconv =>
              have hnc : k = .lv → isValidValueTy ct τ = true := fun hk =>
                converts_src_isValidValueTy hconv (hasType_lval_isValidTy hpt hΓV (hk ▸ ht))
              have hrd := rd_safe hst₁ hresr hnc
              simp only [adaptArg, Bool.false_eq_true, ↓reduceIte]
              try dsimp only
              cases hr : rd σ₁ r with
              | stuck => simp [hr] at hrd
              | err ε => exact ⟨Ψ₁, hle₁, hst₁, hnl₁, fun _ h => by cases h⟩
              | ok v =>
                simp only [hr] at hrd
                have hv' := valHasType_converts hpt hrd hconv
                have ihr := evalArgs_safe hpt fuel hentry hst₁ (envTyped_mono hle₁ henv) hrest hrestAcc
                try dsimp only
                cases ha : evalArgs fuel ct φ Δ entry ρ σ₁ es' ps' with
                | outOfFuel => trivial
                | stuck m => simp [ha] at ihr
                | done pr =>
                  rcases pr with ⟨aor, σ₂⟩; simp only [ha] at ihr
                  obtain ⟨Ψ₂, hle₂, hst₂, hnl₂, hamp⟩ := ihr
                  cases aor with
                  | err ε => exact ⟨Ψ₂, hle₁.trans hle₂, hst₂, hnl₁.trans hnl₂, fun _ h => by cases h⟩
                  | ok args' =>
                    refine ⟨Ψ₂, hle₁.trans hle₂, hst₂, hnl₁.trans hnl₂, ?_⟩
                    intro args h; cases h
                    exact .consVal rfl (valHasType_mono hle₂ hv') (hamp args' rfl)
            | byRef _ _ =>
              rcases hresr with ⟨ℓ, rfl, hcase⟩
              simp only [adaptArg, ↓reduceIte]
              by_cases hlive : (Store.lookup σ₁ ℓ).isSome = true
              · simp only [hlive, ↓reduceIte]
                have ihr := evalArgs_safe hpt fuel hentry hst₁ (envTyped_mono hle₁ henv) hrest hrestAcc
                try dsimp only
                cases ha : evalArgs fuel ct φ Δ entry ρ σ₁ es' ps' with
                | outOfFuel => trivial
                | stuck m => simp [ha] at ihr
                | done pr =>
                  rcases pr with ⟨aor, σ₂⟩; simp only [ha] at ihr
                  obtain ⟨Ψ₂, hle₂, hst₂, hnl₂, hamp⟩ := ihr
                  cases aor with
                  | err ε => exact ⟨Ψ₂, hle₁.trans hle₂, hst₂, hnl₁.trans hnl₂, fun _ h => by cases h⟩
                  | ok args' =>
                    refine ⟨Ψ₂, hle₁.trans hle₂, hst₂, hnl₁.trans hnl₂, ?_⟩
                    intro args h; cases h
                    exact .consRef rfl (resHasType_mono hle₂ ⟨ℓ, rfl, hcase⟩) (hamp args' rfl)
              · simp only [hlive]
                exact ⟨Ψ₁, hle₁, hst₁, hnl₁, fun _ h => by cases h⟩
termination_by (fuel, 1, sizeOf es)

/-- Type safety of {name}`CoreCpp.Bare.Eval.evalCmd` by mutual well-founded
induction on {lit}`(fuel, 1, sizeOf c)`. -/
theorem evalCmd_safe {p insts ct φ Δ} (hpt : ProgTyped p insts ct φ Δ)
    (fuel : Nat) {entry : FunEntry} {Γ Γ' : TyEnv} {ρ : Env} {Ψ : StoreTy} {σ : Store}
    {c : Cmd}
    (hentry : entry ∈ φ) (hst : StoreTyped ct Ψ σ)
    (henv : EnvTyped ct Ψ Γ ρ entry.ownerCls)
    (hc : CmdCheck (flattenProgram p) ct Δ entry Γ c Γ') :
    match evalCmd fuel ct φ Δ entry ρ σ c with
    | .stuck _ => False
    | .outOfFuel => True
    | .done (ctrl, ρ', σ', L) =>
      ∃ Ψ', Ψ.Le Ψ' ∧ StoreTyped ct Ψ' σ' ∧ NonLivePreserved σ σ' ∧
        (∀ ℓ ∈ L, ∃ τ, Ψ' ℓ = some (.valCell τ)) ∧
        (ctrl = .normal → EnvTyped ct Ψ' Γ' ρ' entry.ownerCls) ∧
        (∀ r, ctrl = .ret r → RetHasType ct Ψ' r entry.ret) := by
  have hΓV : ΓValid ct Γ := envTyped_ΓValid hpt henv
  cases hc with
  | tBlock _ Γ₁ cs hcs =>
    have ih := evalCmds_safe hpt fuel hentry hst henv hcs
    unfold evalCmd
    try dsimp only
    cases h : evalCmds fuel ct φ Δ entry ρ σ cs with
    | outOfFuel => trivial
    | stuck m => simp [h] at ih
    | done pcs =>
      rcases pcs with ⟨ctrl₁, ρ₁, σ₁, L₁⟩; simp only [h] at ih
      obtain ⟨Ψ₁, hle₁, hst₁, hnl₁, hL₁, _, hret₁⟩ := ih
      have hfreeNL : NonLivePreserved σ₁ (Store.free σ₁ L₁) :=
        free_nonObj_nonLivePreserved hst₁ fun ℓ hm D₀ hobj => by
          obtain ⟨τ, hΨ⟩ := hL₁ ℓ hm; rw [hΨ] at hobj; cases hobj
      cases ctrl₁ with
      | normal =>
        exact ⟨Ψ₁, hle₁, storeTyped_free hst₁, hnl₁.trans hfreeNL,
          fun _ hm => (by cases hm), fun _ => envTyped_mono hle₁ henv, fun _ hr => by cases hr⟩
      | ret r =>
        exact ⟨Ψ₁, hle₁, storeTyped_free hst₁, hnl₁.trans hfreeNL,
          fun _ hm => (by cases hm), fun hn => (by cases hn), fun r' hr => (by cases hr; exact hret₁ r rfl)⟩
      | err ε =>
        exact ⟨Ψ₁, hle₁, hst₁, hnl₁,
          fun _ hm => (by cases hm), fun hn => (by cases hn), fun _ hr => by cases hr⟩
  | tIte _ Γ₁ Γ₂ condExpr k t eBranch htc htt hte =>
    have ihc := evalExpr_safe hpt fuel hentry hst henv htc
    unfold evalCmd
    try dsimp only
    cases hce : evalExpr fuel ct φ Δ entry ρ σ condExpr with
    | outOfFuel => trivial
    | stuck m => simp [hce] at ihc
    | done pc =>
      rcases pc with ⟨oc, σ₁⟩; simp only [hce] at ihc
      obtain ⟨Ψ₁, hle₁, hst₁, hnl₁, hresc⟩ := ihc
      cases oc with
      | err ε =>
        exact ⟨Ψ₁, hle₁, hst₁, hnl₁, fun _ hm => (by cases hm), fun hn => (by cases hn), fun _ hr => by cases hr⟩
      | res rc =>
        have hrdc := rd_safe hst₁ (hresc rc rfl) (fun _ => rfl)
        try dsimp only
        cases hrc : rd σ₁ rc with
        | stuck => simp [hrc] at hrdc
        | err ε =>
          exact ⟨Ψ₁, hle₁, hst₁, hnl₁, fun _ hm => (by cases hm), fun hn => (by cases hn), fun _ hr => by cases hr⟩
        | ok vc =>
          simp only [hrc] at hrdc
          cases vc with
          | bool b =>
            cases b with
            | true =>
              simp only [↓reduceIte]
              have iht := evalCmds_safe hpt fuel hentry hst₁ (envTyped_mono hle₁ henv) htt
              try dsimp only
              cases ht' : evalCmds fuel ct φ Δ entry ρ σ₁ t with
              | outOfFuel => trivial
              | stuck m => simp [ht'] at iht
              | done pt =>
                rcases pt with ⟨ctrl₂, ρ₂, σ₂, L₂⟩; simp only [ht'] at iht
                obtain ⟨Ψ₂, hle₂, hst₂, hnl₂, hL₂, _, hret₂⟩ := iht
                have hfreeNL : NonLivePreserved σ₂ (Store.free σ₂ L₂) :=
                  free_nonObj_nonLivePreserved hst₂ fun ℓ hm D₀ hobj => by
                    obtain ⟨τ, hΨ⟩ := hL₂ ℓ hm; rw [hΨ] at hobj; cases hobj
                cases ctrl₂ with
                | normal =>
                  exact ⟨Ψ₂, hle₁.trans hle₂, storeTyped_free hst₂, (hnl₁.trans hnl₂).trans hfreeNL,
                    fun _ hm => (by cases hm), fun _ => envTyped_mono (hle₁.trans hle₂) henv, fun _ hr => by cases hr⟩
                | ret r =>
                  exact ⟨Ψ₂, hle₁.trans hle₂, storeTyped_free hst₂, (hnl₁.trans hnl₂).trans hfreeNL,
                    fun _ hm => (by cases hm), fun hn => (by cases hn), fun r' hr => (by cases hr; exact hret₂ r rfl)⟩
                | err ε =>
                  exact ⟨Ψ₂, hle₁.trans hle₂, hst₂, hnl₁.trans hnl₂,
                    fun _ hm => (by cases hm), fun hn => (by cases hn), fun _ hr => by cases hr⟩
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              have ihe := evalCmds_safe hpt fuel hentry hst₁ (envTyped_mono hle₁ henv) hte
              try dsimp only
              cases he' : evalCmds fuel ct φ Δ entry ρ σ₁ eBranch with
              | outOfFuel => trivial
              | stuck m => simp [he'] at ihe
              | done pe =>
                rcases pe with ⟨ctrl₂, ρ₂, σ₂, L₂⟩; simp only [he'] at ihe
                obtain ⟨Ψ₂, hle₂, hst₂, hnl₂, hL₂, _, hret₂⟩ := ihe
                have hfreeNL : NonLivePreserved σ₂ (Store.free σ₂ L₂) :=
                  free_nonObj_nonLivePreserved hst₂ fun ℓ hm D₀ hobj => by
                    obtain ⟨τ, hΨ⟩ := hL₂ ℓ hm; rw [hΨ] at hobj; cases hobj
                cases ctrl₂ with
                | normal =>
                  exact ⟨Ψ₂, hle₁.trans hle₂, storeTyped_free hst₂, (hnl₁.trans hnl₂).trans hfreeNL,
                    fun _ hm => (by cases hm), fun _ => envTyped_mono (hle₁.trans hle₂) henv, fun _ hr => by cases hr⟩
                | ret r =>
                  exact ⟨Ψ₂, hle₁.trans hle₂, storeTyped_free hst₂, (hnl₁.trans hnl₂).trans hfreeNL,
                    fun _ hm => (by cases hm), fun hn => (by cases hn), fun r' hr => (by cases hr; exact hret₂ r rfl)⟩
                | err ε =>
                  exact ⟨Ψ₂, hle₁.trans hle₂, hst₂, hnl₁.trans hnl₂,
                    fun _ hm => (by cases hm), fun hn => (by cases hn), fun _ hr => by cases hr⟩
          | _ => simp [ValHasType] at hrdc
  | tWhile _ Γ_b condExpr k body htc htb =>
    unfold evalCmd
    exact evalWhile_safe hpt fuel hentry hst henv htc htb
  | tRetVoid _ hret =>
    unfold evalCmd; simp only [hret, beq_self_eq_true, ↓reduceIte]
    exact ⟨Ψ, StoreTy.Le.refl Ψ, hst, NonLivePreserved.refl σ,
      fun _ hm => (by cases hm), fun hn => (by cases hn),
      fun r hr => (by cases hr; exact ⟨.unit, rfl, trivial⟩)⟩
  | tRetVal _ e τ τ' k hret hne hte hconv =>
    have hnc : k = .lv → isValidValueTy ct τ' = true := fun hk =>
      converts_src_isValidValueTy hconv (hasType_lval_isValidTy hpt hΓV (hk ▸ hte))
    have ihe := evalExpr_safe hpt fuel hentry hst henv hte
    unfold evalCmd; simp only [hret, Bool.false_eq_true, ↓reduceIte]
    try dsimp only
    cases he : evalExpr fuel ct φ Δ entry ρ σ e with
    | outOfFuel => trivial
    | stuck m => simp [he] at ihe
    | done pe =>
      rcases pe with ⟨oe, σ₁⟩; simp only [he] at ihe
      obtain ⟨Ψ₁, hle₁, hst₁, hnl₁, hres₁⟩ := ihe
      cases oe with
      | err ε => exact ⟨Ψ₁, hle₁, hst₁, hnl₁, fun _ hm => (by cases hm), fun hn => (by cases hn), fun _ hr => by cases hr⟩
      | res r =>
        have hrd := rd_safe hst₁ (hres₁ r rfl) hnc
        try dsimp only
        cases hr : rd σ₁ r with
        | stuck => simp [hr] at hrd
        | err ε => exact ⟨Ψ₁, hle₁, hst₁, hnl₁, fun _ hm => (by cases hm), fun hn => (by cases hn), fun _ hr => by cases hr⟩
        | ok v =>
          simp only [hr] at hrd
          exact ⟨Ψ₁, hle₁, hst₁, hnl₁, fun _ hm => (by cases hm), fun hn => (by cases hn),
            fun r' hr' => (by cases hr'; exact ⟨v, rfl, valHasType_converts hpt hrd hconv⟩)⟩
  | tRetRef _ e τ hret hte =>
    have ihe := evalExpr_safe hpt fuel hentry hst henv hte
    unfold evalCmd; simp only [hret, ↓reduceIte]
    try dsimp only
    cases he : evalExpr fuel ct φ Δ entry ρ σ e with
    | outOfFuel => trivial
    | stuck m => simp [he] at ihe
    | done pe =>
      rcases pe with ⟨oe, σ₁⟩; simp only [he] at ihe
      obtain ⟨Ψ₁, hle₁, hst₁, hnl₁, hres₁⟩ := ihe
      cases oe with
      | err ε => exact ⟨Ψ₁, hle₁, hst₁, hnl₁, fun _ hm => (by cases hm), fun hn => (by cases hn), fun _ hr => by cases hr⟩
      | res r =>
        rcases hres₁ r rfl with ⟨ℓ, rfl, hcase⟩
        by_cases hlive : (Store.lookup σ₁ ℓ).isSome = true
        · simp only [hlive, ↓reduceIte]
          exact ⟨Ψ₁, hle₁, hst₁, hnl₁, fun _ hm => (by cases hm), fun hn => (by cases hn),
            fun r' hr' => (by cases hr'; exact ⟨ℓ, rfl, hcase⟩)⟩
        · simp only [hlive]
          exact ⟨Ψ₁, hle₁, hst₁, hnl₁, fun _ hm => (by cases hm), fun hn => (by cases hn), fun _ hr => by cases hr⟩
  | tRetVoidExpr _ e k hret _ hte =>
    have hk : k = .pr := hasType_void_is_prval hpt hΓV hte
    subst hk
    have ihe := evalExpr_safe hpt fuel hentry hst henv hte
    unfold evalCmd; simp only [hret, Bool.false_eq_true, ↓reduceIte]
    try dsimp only
    cases he : evalExpr fuel ct φ Δ entry ρ σ e with
    | outOfFuel => trivial
    | stuck m => simp [he] at ihe
    | done pe =>
      rcases pe with ⟨oe, σ₁⟩; simp only [he] at ihe
      obtain ⟨Ψ₁, hle₁, hst₁, hnl₁, hres₁⟩ := ihe
      cases oe with
      | err ε => exact ⟨Ψ₁, hle₁, hst₁, hnl₁, fun _ hm => (by cases hm), fun hn => (by cases hn), fun _ hr => by cases hr⟩
      | res r =>
        rcases hres₁ r rfl with ⟨v, rfl, hv⟩
        simp only [rd]
        exact ⟨Ψ₁, hle₁, hst₁, hnl₁, fun _ hm => (by cases hm), fun hn => (by cases hn),
          fun r' hr' => (by cases hr'; exact ⟨v, rfl, hv⟩)⟩
  | tDecl _ τ τ' τₑ x e k _ _ hvτ' hte hconv =>
    have hnc : k = .lv → isValidValueTy ct τₑ = true := fun hk =>
      converts_src_isValidValueTy hconv (hasType_lval_isValidTy hpt hΓV (hk ▸ hte))
    have ihe := evalExpr_safe hpt fuel hentry hst henv hte
    unfold evalCmd
    try dsimp only
    cases he : evalExpr fuel ct φ Δ entry ρ σ e with
    | outOfFuel => trivial
    | stuck m => simp [he] at ihe
    | done pe =>
      rcases pe with ⟨oe, σ₁⟩; simp only [he] at ihe
      obtain ⟨Ψ₁, hle₁, hst₁, hnl₁, hres₁⟩ := ihe
      cases oe with
      | err ε => exact ⟨Ψ₁, hle₁, hst₁, hnl₁, fun _ hm => (by cases hm), fun hn => (by cases hn), fun _ hr => by cases hr⟩
      | res r =>
        have hrd := rd_safe hst₁ (hres₁ r rfl) hnc
        try dsimp only
        cases hr : rd σ₁ r with
        | stuck => simp [hr] at hrd
        | err ε => exact ⟨Ψ₁, hle₁, hst₁, hnl₁, fun _ hm => (by cases hm), fun hn => (by cases hn), fun _ hr => by cases hr⟩
        | ok v =>
          simp only [hr] at hrd
          have hv' := valHasType_converts hpt hrd hconv
          have halSafe := storeTyped_alloc_val hst₁ hvτ' hv'
          try dsimp only
          cases hal : Store.alloc σ₁ (.val v) with
          | mk ℓ σ₂ =>
            simp only [hal] at halSafe
            obtain ⟨hle₂, hst₂, hnl₂, hΨ₂⟩ := halSafe
            refine ⟨Ψ₁.set ℓ (.valCell τ'), hle₁.trans hle₂, hst₂, hnl₁.trans hnl₂, ?_, ?_, fun _ h => by cases h⟩
            · intro ℓ' hm; simp only [List.mem_singleton] at hm; subst hm; exact ⟨τ', hΨ₂⟩
            · intro _
              exact envTyped_extend (envTyped_mono (hle₁.trans hle₂) henv) ⟨ℓ, rfl, Or.inr ⟨hvτ', hΨ₂⟩⟩
  | tDeclAuto _ x e τ k hte hvτ =>
    have ihe := evalExpr_safe hpt fuel hentry hst henv hte
    unfold evalCmd
    try dsimp only
    cases he : evalExpr fuel ct φ Δ entry ρ σ e with
    | outOfFuel => trivial
    | stuck m => simp [he] at ihe
    | done pe =>
      rcases pe with ⟨oe, σ₁⟩; simp only [he] at ihe
      obtain ⟨Ψ₁, hle₁, hst₁, hnl₁, hres₁⟩ := ihe
      cases oe with
      | err ε => exact ⟨Ψ₁, hle₁, hst₁, hnl₁, fun _ hm => (by cases hm), fun hn => (by cases hn), fun _ hr => by cases hr⟩
      | res r =>
        have hrd := rd_safe hst₁ (hres₁ r rfl) (fun _ => hvτ)
        try dsimp only
        cases hr : rd σ₁ r with
        | stuck => simp [hr] at hrd
        | err ε => exact ⟨Ψ₁, hle₁, hst₁, hnl₁, fun _ hm => (by cases hm), fun hn => (by cases hn), fun _ hr => by cases hr⟩
        | ok v =>
          simp only [hr] at hrd
          have halSafe := storeTyped_alloc_val hst₁ hvτ hrd
          try dsimp only
          cases hal : Store.alloc σ₁ (.val v) with
          | mk ℓ σ₂ =>
            simp only [hal] at halSafe
            obtain ⟨hle₂, hst₂, hnl₂, hΨ₂⟩ := halSafe
            refine ⟨Ψ₁.set ℓ (.valCell τ), hle₁.trans hle₂, hst₂, hnl₁.trans hnl₂, ?_, ?_, fun _ h => by cases h⟩
            · intro ℓ' hm; simp only [List.mem_singleton] at hm; subst hm; exact ⟨τ, hΨ₂⟩
            · intro _
              exact envTyped_extend (envTyped_mono (hle₁.trans hle₂) henv) ⟨ℓ, rfl, Or.inr ⟨hvτ, hΨ₂⟩⟩
  | tDeclRef _ τ τ' x e _ _ _ hte =>
    have ihe := evalExpr_safe hpt fuel hentry hst henv hte
    unfold evalCmd
    try dsimp only
    cases he : evalExpr fuel ct φ Δ entry ρ σ e with
    | outOfFuel => trivial
    | stuck m => simp [he] at ihe
    | done pe =>
      rcases pe with ⟨oe, σ₁⟩; simp only [he] at ihe
      obtain ⟨Ψ₁, hle₁, hst₁, hnl₁, hres₁⟩ := ihe
      cases oe with
      | err ε => exact ⟨Ψ₁, hle₁, hst₁, hnl₁, fun _ hm => (by cases hm), fun hn => (by cases hn), fun _ hr => by cases hr⟩
      | res r =>
        rcases hres₁ r rfl with ⟨ℓ, rfl, hcase⟩
        by_cases hlive : (Store.lookup σ₁ ℓ).isSome = true
        · simp only [hlive, ↓reduceIte]
          refine ⟨Ψ₁, hle₁, hst₁, hnl₁, fun _ hm => (by cases hm), ?_, fun _ h => by cases h⟩
          intro _
          exact envTyped_extend (envTyped_mono hle₁ henv) ⟨ℓ, rfl, hcase⟩
        · simp only [hlive]
          exact ⟨Ψ₁, hle₁, hst₁, hnl₁, fun _ hm => (by cases hm), fun hn => (by cases hn), fun _ h => by cases h⟩
  | tAssign _ lhs rhs τ τ₂ k htl hvτ htr hconv =>
    have hnc : k = .lv → isValidValueTy ct τ₂ = true := fun hk =>
      converts_src_isValidValueTy hconv (hasType_lval_isValidTy hpt hΓV (hk ▸ htr))
    have ihr := evalExpr_safe hpt fuel hentry hst henv htr
    unfold evalCmd
    try dsimp only
    cases hr : evalExpr fuel ct φ Δ entry ρ σ rhs with
    | outOfFuel => trivial
    | stuck m => simp [hr] at ihr
    | done pr =>
      rcases pr with ⟨o₂, σ₁⟩; simp only [hr] at ihr
      obtain ⟨Ψ₁, hle₁, hst₁, hnl₁, hresr⟩ := ihr
      cases o₂ with
      | err ε => exact ⟨Ψ₁, hle₁, hst₁, hnl₁, fun _ hm => (by cases hm), fun hn => (by cases hn), fun _ h => by cases h⟩
      | res r₂ =>
        have hrd := rd_safe hst₁ (hresr r₂ rfl) hnc
        try dsimp only
        cases hrd' : rd σ₁ r₂ with
        | stuck => simp [hrd'] at hrd
        | err ε => exact ⟨Ψ₁, hle₁, hst₁, hnl₁, fun _ hm => (by cases hm), fun hn => (by cases hn), fun _ h => by cases h⟩
        | ok v =>
          simp only [hrd'] at hrd
          have hv' := valHasType_converts hpt hrd hconv
          have ihl := evalExpr_safe hpt fuel hentry hst₁ (envTyped_mono hle₁ henv) htl
          try dsimp only
          cases hl : evalExpr fuel ct φ Δ entry ρ σ₁ lhs with
          | outOfFuel => trivial
          | stuck m => simp [hl] at ihl
          | done pl =>
            rcases pl with ⟨o₁, σ₂⟩; simp only [hl] at ihl
            obtain ⟨Ψ₂, hle₂, hst₂, hnl₂, hresl⟩ := ihl
            cases o₁ with
            | err ε => exact ⟨Ψ₂, hle₁.trans hle₂, hst₂, hnl₁.trans hnl₂, fun _ hm => (by cases hm), fun hn => (by cases hn), fun _ h => by cases h⟩
            | res r₁ =>
              rcases hresl r₁ rfl with ⟨ℓ, rfl, hcase⟩
              have hΨl : Ψ₂ ℓ = some (.valCell τ) := by
                rcases hcase with ⟨_, _, _, rfl, _, _⟩ | ⟨_, hΨl⟩
                · simp [isValidValueTy] at hvτ
                · exact hΨl
              try dsimp only
              cases hlk : Store.lookup σ₂ ℓ with
              | none => exact ⟨Ψ₂, hle₁.trans hle₂, hst₂, hnl₁.trans hnl₂, fun _ hm => (by cases hm), fun hn => (by cases hn), fun _ h => by cases h⟩
              | some sv =>
                cases sv with
                | val _ =>
                  simp only [StoredVal.isValOrUninit, ↓reduceIte]
                  obtain ⟨hst₃, hnl₃⟩ := storeTyped_update_val hst₂ hΨl hvτ (valHasType_mono hle₂ hv')
                  exact ⟨Ψ₂, hle₁.trans hle₂, hst₃, (hnl₁.trans hnl₂).trans hnl₃,
                    fun _ hm => (by cases hm), fun _ => envTyped_mono (hle₁.trans hle₂) henv, fun _ h => by cases h⟩
                | uninit =>
                  simp only [StoredVal.isValOrUninit, ↓reduceIte]
                  obtain ⟨hst₃, hnl₃⟩ := storeTyped_update_val hst₂ hΨl hvτ (valHasType_mono hle₂ hv')
                  exact ⟨Ψ₂, hle₁.trans hle₂, hst₃, (hnl₁.trans hnl₂).trans hnl₃,
                    fun _ hm => (by cases hm), fun _ => envTyped_mono (hle₁.trans hle₂) henv, fun _ h => by cases h⟩
                | obj D₀ D ph fs => obtain ⟨hΨ', _⟩ := hst₂.obj_ok ℓ D₀ D ph fs hlk; rw [hΨl] at hΨ'; cases hΨ'
                | arr elems => obtain ⟨_, hΨ', _⟩ := hst₂.arr_ok ℓ elems hlk; rw [hΨl] at hΨ'; cases hΨ'
  | tExprStmt _ e τ k hte =>
    have ihe := evalExpr_safe hpt fuel hentry hst henv hte
    unfold evalCmd
    try dsimp only
    cases he : evalExpr fuel ct φ Δ entry ρ σ e with
    | outOfFuel => trivial
    | stuck m => simp [he] at ihe
    | done pe =>
      rcases pe with ⟨oe, σ₁⟩; simp only [he] at ihe
      obtain ⟨Ψ₁, hle₁, hst₁, hnl₁, _⟩ := ihe
      cases oe with
      | err ε => exact ⟨Ψ₁, hle₁, hst₁, hnl₁, fun _ hm => (by cases hm), fun hn => (by cases hn), fun _ h => by cases h⟩
      | res r => exact ⟨Ψ₁, hle₁, hst₁, hnl₁, fun _ hm => (by cases hm), fun _ => envTyped_mono hle₁ henv, fun _ h => by cases h⟩
  | tDelete _ e κ k dtor ι hte _ hdtor _ hΔ =>
    have hκValid : isValidTy ct κ.toTy = true := by
      unfold ClassTable.effectiveDtor at hdtor
      try dsimp only
      cases hlk : ct.lookup κ with
      | none => simp [hlk] at hdtor
      | some ci => exact ct_key_isValidTy hpt hlk
    have ihe := evalExpr_safe hpt fuel hentry hst henv hte
    unfold evalCmd
    try dsimp only
    cases he : evalExpr fuel ct φ Δ entry ρ σ e with
    | outOfFuel => trivial
    | stuck m => simp [he] at ihe
    | done pe =>
      rcases pe with ⟨oe, σ₁⟩; simp only [he] at ihe
      obtain ⟨Ψ₁, hle₁, hst₁, hnl₁, hres₁⟩ := ihe
      cases oe with
      | err ε => exact ⟨Ψ₁, hle₁, hst₁, hnl₁, fun _ hm => (by cases hm), fun hn => (by cases hn), fun _ h => by cases h⟩
      | res r =>
        have hrd := rd_safe hst₁ (hres₁ r rfl) (fun _ => by simpa [isValidValueTy] using hκValid)
        try dsimp only
        cases hr : rd σ₁ r with
        | stuck => simp [hr] at hrd
        | err ε => exact ⟨Ψ₁, hle₁, hst₁, hnl₁, fun _ hm => (by cases hm), fun hn => (by cases hn), fun _ h => by cases h⟩
        | ok v =>
          simp only [hr] at hrd
          cases v with
          | null =>
            exact ⟨Ψ₁, hle₁, hst₁, hnl₁, fun _ hm => (by cases hm), fun _ => envTyped_mono hle₁ henv, fun _ h => by cases h⟩
          | ptr ℓ =>
            try dsimp only
            cases hlk : Store.lookup σ₁ ℓ with
            | none => exact ⟨Ψ₁, hle₁, hst₁, hnl₁, fun _ hm => (by cases hm), fun hn => (by cases hn), fun _ h => by cases h⟩
            | some sv =>
              cases sv with
              | val _ | uninit | arr _ =>
                exact ⟨Ψ₁, hle₁, hst₁, hnl₁, fun _ hm => (by cases hm), fun hn => (by cases hn), fun _ h => by cases h⟩
              | obj D₀ D ph fs =>
                cases ph with
                | constructing | destroying =>
                  exact ⟨Ψ₁, hle₁, hst₁, hnl₁, fun _ hm => (by cases hm), fun hn => (by cases hn), fun _ h => by cases h⟩
                | live =>
                  simp only [hΔ]
                  by_cases hcond : (ct.vdtor κ || D₀ == κ) = true
                  · simp only [hcond, ↓reduceIte]
                    obtain ⟨hΨo, hclD₀, _, _, hfv⟩ := hst₁.obj_ok ℓ D₀ D .live fs hlk
                    have ⟨ciD₀, hlD₀⟩ : ∃ ciD₀, ct.lookup D₀ = some ciD₀ := by
                      try dsimp only
                      cases hl : ct.lookup D₀ with
                      | none => simp [hl] at hclD₀
                      | some ci => exact ⟨ci, rfl⟩
                    obtain ⟨hst₂, hnlEx₂⟩ := storeTyped_update_obj hst₁ hlk (chain_self hpt hlD₀).1 (phNew := .destroying)
                    have hobj₂ : Store.lookup (Store.update σ₁ ℓ (.obj D₀ D₀ .destroying fs)) ℓ =
                        some (.obj D₀ D₀ .destroying fs) :=
                      Store.lookup_update_eq σ₁ _ (Store.lookup_lt_size hlk)
                    have hdtSafe := runDtors_safe hpt fuel hst₂ hobj₂
                      (fun C hC => ⟨hC, let ⟨ciC, hlC⟩ := chain_mem_lookup hpt hC; by simp [hlC]⟩)
                    cases hdt : runDtors fuel ct φ Δ (ct.chain D₀) ℓ
                        (Store.update σ₁ ℓ (.obj D₀ D₀ .destroying fs)) with
                    | outOfFuel => trivial
                    | stuck m => simp [hdt] at hdtSafe
                    | done pdt =>
                      rcases pdt with ⟨odt, σ₃⟩; simp only [hdt] at hdtSafe
                      obtain ⟨Ψ₃, hle₃, hst₃, hnlEx₃, _, _⟩ := hdtSafe
                      -- Every pre-existing non-live object in σ₁ had phase ≠ .live, hence ≠ ℓ (which was .live in σ₁)!
                      have hnl13 : NonLivePreserved σ σ₃ := by
                        intro ℓ' D₀' D' ph' fs' hlk' hnl'
                        have hlk1 := hnl₁ ℓ' D₀' D' ph' fs' hlk' hnl'
                        have hne : ℓ' ≠ ℓ := by
                          intro heq; subst heq; rw [hlk] at hlk1; cases hlk1; exact hnl' rfl
                        exact hnlEx₃ ℓ' D₀' D' ph' fs' hne (hnlEx₂ ℓ' D₀' D' ph' fs' hne hlk1 hnl') hnl'
                      cases odt with
                      | err ε =>
                        exact ⟨Ψ₃, hle₁.trans hle₃, hst₃, hnl13,
                          fun _ hm => (by cases hm), fun hn => (by cases hn), fun _ h => by cases h⟩
                      | res r' =>
                        have hnl14 : NonLivePreserved σ (Store.free σ₃ (ℓ :: fs.map Prod.snd)) := by
                          intro ℓ' D₀' D' ph' fs' hlk' hnl'
                          have hlk1 := hnl₁ ℓ' D₀' D' ph' fs' hlk' hnl'
                          have hne : ℓ' ≠ ℓ := by
                            intro heq; subst heq; rw [hlk] at hlk1; cases hlk1; exact hnl' rfl
                          have hlk3 := hnl13 ℓ' D₀' D' ph' fs' hlk' hnl'
                          have hnotMem : ℓ' ∉ ℓ :: fs.map Prod.snd := by
                            intro hm
                            rcases List.mem_cons.mp hm with rfl | hfm
                            · exact hne rfl
                            · rw [List.mem_map] at hfm
                              rcases hfm with ⟨pf, hpf, rfl⟩
                              obtain ⟨τf, hΨf⟩ := hfv pf hpf
                              have hΨf3 := hle₃ _ _ hΨf
                              have hΨo3 := (hst₃.obj_ok pf.2 D₀' D' ph' fs' hlk3).1
                              rw [hΨf3] at hΨo3; cases hΨo3
                          rw [Store.lookup_free_not_mem σ₃ _ hnotMem]; exact hlk3
                        exact ⟨Ψ₃, hle₁.trans hle₃, storeTyped_free hst₃, hnl14,
                          fun _ hm => (by cases hm), fun _ => envTyped_mono (hle₁.trans hle₃) henv, fun _ h => by cases h⟩
                  · simp only [hcond]
                    exact ⟨Ψ₁, hle₁, hst₁, hnl₁, fun _ hm => (by cases hm), fun hn => (by cases hn), fun _ h => by cases h⟩
          | _ => simp [ValHasType] at hrd
  | tDeleteArr _ e τ k hte hvτ =>
    have ihe := evalExpr_safe hpt fuel hentry hst henv hte
    unfold evalCmd
    try dsimp only
    cases he : evalExpr fuel ct φ Δ entry ρ σ e with
    | outOfFuel => trivial
    | stuck m => simp [he] at ihe
    | done pe =>
      rcases pe with ⟨oe, σ₁⟩; simp only [he] at ihe
      obtain ⟨Ψ₁, hle₁, hst₁, hnl₁, hres₁⟩ := ihe
      cases oe with
      | err ε => exact ⟨Ψ₁, hle₁, hst₁, hnl₁, fun _ hm => (by cases hm), fun hn => (by cases hn), fun _ h => by cases h⟩
      | res r =>
        have hrd := rd_safe hst₁ (hres₁ r rfl) (fun _ => by simpa [isValidValueTy] using isValidValueTy_isValidTy hvτ)
        try dsimp only
        cases hr : rd σ₁ r with
        | stuck => simp [hr] at hrd
        | err ε => exact ⟨Ψ₁, hle₁, hst₁, hnl₁, fun _ hm => (by cases hm), fun hn => (by cases hn), fun _ h => by cases h⟩
        | ok v =>
          simp only [hr] at hrd
          cases v with
          | null =>
            exact ⟨Ψ₁, hle₁, hst₁, hnl₁, fun _ hm => (by cases hm), fun _ => envTyped_mono hle₁ henv, fun _ h => by cases h⟩
          | ptr ℓ =>
            try dsimp only
            cases hlk : Store.lookup σ₁ ℓ with
            | none => exact ⟨Ψ₁, hle₁, hst₁, hnl₁, fun _ hm => (by cases hm), fun hn => (by cases hn), fun _ h => by cases h⟩
            | some sv =>
              cases sv with
              | arr elems =>
                obtain ⟨τ', hΨa, _, hel⟩ := hst₁.arr_ok ℓ elems hlk
                have hfreeNL : NonLivePreserved σ₁ (Store.free σ₁ (ℓ :: elems.toList)) :=
                  free_nonObj_nonLivePreserved hst₁ fun ℓ' hm D₀ hobj => by
                    rcases List.mem_cons.mp hm with rfl | hmem
                    · rw [hΨa] at hobj; cases hobj
                    · rw [hel ℓ' hmem] at hobj; cases hobj
                exact ⟨Ψ₁, hle₁, storeTyped_free hst₁, hnl₁.trans hfreeNL,
                  fun _ hm => (by cases hm), fun _ => envTyped_mono hle₁ henv, fun _ h => by cases h⟩
              | val _ | uninit | obj _ _ _ _ =>
                exact ⟨Ψ₁, hle₁, hst₁, hnl₁, fun _ hm => (by cases hm), fun hn => (by cases hn), fun _ h => by cases h⟩
          | _ => simp [ValHasType] at hrd
termination_by (fuel, 1, sizeOf c)

/-- Type safety of {name}`CoreCpp.Bare.Eval.evalWhile` by mutual well-founded
induction on {lit}`(fuel, 1, sizeOf condExpr + sizeOf body)`. -/
theorem evalWhile_safe {p insts ct φ Δ} (hpt : ProgTyped p insts ct φ Δ)
    (fuel : Nat) {entry : FunEntry} {Γ Γ_b : TyEnv} {ρ : Env} {Ψ : StoreTy} {σ : Store}
    {condExpr : Expr} {k : ValCat} {body : List Cmd}
    (hentry : entry ∈ φ) (hst : StoreTyped ct Ψ σ)
    (henv : EnvTyped ct Ψ Γ ρ entry.ownerCls)
    (htc : HasType (flattenProgram p) ct Δ entry Γ condExpr .bool k)
    (htb : CmdsCheck (flattenProgram p) ct Δ entry Γ body Γ_b) :
    match evalWhile fuel ct φ Δ entry ρ σ condExpr body with
    | .stuck _ => False
    | .outOfFuel => True
    | .done (ctrl, ρ', σ', L) =>
      ∃ Ψ', Ψ.Le Ψ' ∧ StoreTyped ct Ψ' σ' ∧ NonLivePreserved σ σ' ∧
        (∀ ℓ ∈ L, ∃ τ, Ψ' ℓ = some (.valCell τ)) ∧
        (ctrl = .normal → EnvTyped ct Ψ' Γ ρ' entry.ownerCls) ∧
        (∀ r, ctrl = .ret r → RetHasType ct Ψ' r entry.ret) := by
  have ihc := evalExpr_safe hpt fuel hentry hst henv htc
  unfold evalWhile
  try dsimp only
  cases hc : evalExpr fuel ct φ Δ entry ρ σ condExpr with
  | outOfFuel => trivial
  | stuck m => simp [hc] at ihc
  | done pc =>
    rcases pc with ⟨oc, σ₁⟩; simp only [hc] at ihc
    obtain ⟨Ψ₁, hle₁, hst₁, hnl₁, hresc⟩ := ihc
    cases oc with
    | err ε =>
      exact ⟨Ψ₁, hle₁, hst₁, hnl₁, fun _ hm => (by cases hm), fun hn => (by cases hn), fun _ h => by cases h⟩
    | res rc =>
      have hrdc := rd_safe hst₁ (hresc rc rfl) (fun _ => rfl)
      try dsimp only
      cases hrc : rd σ₁ rc with
      | stuck => simp [hrc] at hrdc
      | err ε =>
        exact ⟨Ψ₁, hle₁, hst₁, hnl₁, fun _ hm => (by cases hm), fun hn => (by cases hn), fun _ h => by cases h⟩
      | ok vc =>
        simp only [hrc] at hrdc
        cases vc with
        | bool b =>
          cases b with
          | false =>
            exact ⟨Ψ₁, hle₁, hst₁, hnl₁, fun _ hm => (by cases hm),
              fun _ => envTyped_mono hle₁ henv, fun _ h => by cases h⟩
          | true =>
            have ihb := evalCmds_safe hpt fuel hentry hst₁ (envTyped_mono hle₁ henv) htb
            try dsimp only
            cases hb : evalCmds fuel ct φ Δ entry ρ σ₁ body with
            | outOfFuel => trivial
            | stuck m => simp [hb] at ihb
            | done pb =>
              rcases pb with ⟨ctrl₂, ρ₂, σ₂, L₂⟩; simp only [hb] at ihb
              obtain ⟨Ψ₂, hle₂, hst₂, hnl₂, hL₂, _, hret₂⟩ := ihb
              have hfreeNL : NonLivePreserved σ₂ (Store.free σ₂ L₂) :=
                free_nonObj_nonLivePreserved hst₂ fun ℓ hm D₀ hobj => by
                  obtain ⟨τ, hΨ⟩ := hL₂ ℓ hm; rw [hΨ] at hobj; cases hobj
              cases ctrl₂ with
              | ret r =>
                exact ⟨Ψ₂, hle₁.trans hle₂, storeTyped_free hst₂, (hnl₁.trans hnl₂).trans hfreeNL,
                  fun _ hm => (by cases hm), fun hn => (by cases hn), fun r' hr => (by cases hr; exact hret₂ r rfl)⟩
              | err ε =>
                exact ⟨Ψ₂, hle₁.trans hle₂, hst₂, hnl₁.trans hnl₂,
                  fun _ hm => (by cases hm), fun hn => (by cases hn), fun _ hr => by cases hr⟩
              | normal =>
                cases fuel with
                | zero => trivial
                | succ fuel' =>
                  have ihw := evalWhile_safe hpt fuel' hentry (storeTyped_free (ls := L₂) hst₂)
                    (envTyped_mono (hle₁.trans hle₂) henv) htc htb
                  try dsimp only
                  cases hw : evalWhile fuel' ct φ Δ entry ρ (Store.free σ₂ L₂) condExpr body with
                  | outOfFuel => trivial
                  | stuck m => simp [hw] at ihw
                  | done pw =>
                    rcases pw with ⟨ctrl₃, ρ₃, σ₃, L₃⟩; simp only [hw] at ihw
                    obtain ⟨Ψ₃, hle₃, hst₃, hnl₃, hL₃, henv₃, hret₃⟩ := ihw
                    exact ⟨Ψ₃, (hle₁.trans hle₂).trans hle₃, hst₃,
                      ((hnl₁.trans hnl₂).trans hfreeNL).trans hnl₃, hL₃, henv₃, hret₃⟩
        | _ => simp [ValHasType] at hrdc
termination_by (fuel, 1, sizeOf condExpr + sizeOf body)
decreasing_by
  all_goals
    simp_wf
    first
    | exact Prod.Lex.right _ (Prod.Lex.right _ (Nat.lt_add_of_pos_right (sizeOf_list_pos body)))
    | exact Prod.Lex.right _ (Prod.Lex.right _ (Nat.lt_add_of_pos_left (sizeOf_expr_pos condExpr)))
    | exact Prod.Lex.left _ _ (by omega)

/-- Type safety of {name}`CoreCpp.Bare.Eval.evalCmds` by mutual well-founded
induction on {lit}`(fuel, 1, sizeOf cs)`. -/
theorem evalCmds_safe {p insts ct φ Δ} (hpt : ProgTyped p insts ct φ Δ)
    (fuel : Nat) {entry : FunEntry} {Γ Γ' : TyEnv} {ρ : Env} {Ψ : StoreTy} {σ : Store}
    {cs : List Cmd}
    (hentry : entry ∈ φ) (hst : StoreTyped ct Ψ σ)
    (henv : EnvTyped ct Ψ Γ ρ entry.ownerCls)
    (hcs : CmdsCheck (flattenProgram p) ct Δ entry Γ cs Γ') :
    match evalCmds fuel ct φ Δ entry ρ σ cs with
    | .stuck _ => False
    | .outOfFuel => True
    | .done (ctrl, ρ', σ', L) =>
      ∃ Ψ', Ψ.Le Ψ' ∧ StoreTyped ct Ψ' σ' ∧ NonLivePreserved σ σ' ∧
        (∀ ℓ ∈ L, ∃ τ, Ψ' ℓ = some (.valCell τ)) ∧
        (ctrl = .normal → EnvTyped ct Ψ' Γ' ρ' entry.ownerCls) ∧
        (∀ r, ctrl = .ret r → RetHasType ct Ψ' r entry.ret) := by
  cases hcs with
  | nil =>
    simp only [evalCmds]
    exact ⟨Ψ, StoreTy.Le.refl Ψ, hst, NonLivePreserved.refl σ,
      fun _ hm => (by cases hm), fun _ => henv, fun _ h => by cases h⟩
  | cons _ Γ₁ Γ₂ c cs' hc hrest =>
    have ihc := evalCmd_safe hpt fuel hentry hst henv hc
    unfold evalCmds
    try dsimp only
    cases h1 : evalCmd fuel ct φ Δ entry ρ σ c with
    | outOfFuel => trivial
    | stuck m => simp [h1] at ihc
    | done pc =>
      rcases pc with ⟨ctrl₁, ρ₁, σ₁, L₁⟩; simp only [h1] at ihc
      obtain ⟨Ψ₁, hle₁, hst₁, hnl₁, hL₁, henv₁, hret₁⟩ := ihc
      cases ctrl₁ with
      | ret r =>
        exact ⟨Ψ₁, hle₁, hst₁, hnl₁, hL₁, fun hn => (by cases hn), fun r' hr => (by cases hr; exact hret₁ r rfl)⟩
      | err ε =>
        exact ⟨Ψ₁, hle₁, hst₁, hnl₁, hL₁, fun hn => (by cases hn), fun _ hr => by cases hr⟩
      | normal =>
        have ihr := evalCmds_safe hpt fuel hentry hst₁ (henv₁ rfl) hrest
        try dsimp only
        cases h2 : evalCmds fuel ct φ Δ entry ρ₁ σ₁ cs' with
        | outOfFuel => trivial
        | stuck m => simp [h2] at ihr
        | done pcs =>
          rcases pcs with ⟨ctrl₂, ρ₂, σ₂, L₂⟩; simp only [h2] at ihr
          obtain ⟨Ψ₂, hle₂, hst₂, hnl₂, hL₂, henv₂, hret₂⟩ := ihr
          refine ⟨Ψ₂, hle₁.trans hle₂, hst₂, hnl₁.trans hnl₂, ?_, henv₂, hret₂⟩
          intro ℓ hm
          rcases List.mem_append.mp hm with hm1 | hm2
          · obtain ⟨τ, hΨ⟩ := hL₁ ℓ hm1; exact ⟨τ, hle₂ _ _ hΨ⟩
          · exact hL₂ ℓ hm2
termination_by (fuel, 1, sizeOf cs)

/-- Type safety of {name}`CoreCpp.Bare.Eval.runCtors` by mutual well-founded
induction on {lit}`(fuel, 0, clsList.length + 1)`. -/
theorem runCtors_safe {p insts ct φ Δ} (hpt : ProgTyped p insts ct φ Δ)
    (fuel : Nat) {Ψ : StoreTy} {σ : Store} {D₀ D' : ClassKey} {fs : List (String × Loc)}
    {clsList : List ClassKey} {dCtorPs : List ParamTy} {ℓ : Loc} {args : List Result}
    (hst : StoreTyped ct Ψ σ)
    (hobj : Store.lookup σ ℓ = some (.obj D₀ D' .constructing fs))
    (hne : clsList ≠ [])
    (hlast : clsList.getLast hne = D₀)
    (hbases : ∀ C ∈ clsList.dropLast,
      C ∈ ct.chain D₀ ∧ ∃ fe, φ.lookup (.ctor C []) = some fe ∧ fe.params = [] ∧ fe.ownerCls = some C)
    (hlastCtor : ∃ fe, φ.lookup (.ctor D₀ dCtorPs) = some fe ∧ fe.ownerCls = some D₀ ∧
      ArgsMatchParams ct Ψ args fe.params) :
    match runCtors fuel ct φ Δ clsList dCtorPs ℓ args σ with
    | .stuck _ => False
    | .outOfFuel => True
    | .done (_, σ') =>
      ∃ Ψ', Ψ.Le Ψ' ∧ StoreTyped ct Ψ' σ' ∧ NonLivePreservedExcept ℓ σ σ' ∧
        ∃ D'', Store.lookup σ' ℓ = some (.obj D₀ D'' .constructing fs) := by
  obtain ⟨hΨo, hclD₀, _, _, _⟩ := hst.obj_ok ℓ D₀ D' .constructing fs hobj
  have ⟨ciD₀, hlD₀⟩ : ∃ ciD₀, ct.lookup D₀ = some ciD₀ := by
    try dsimp only
    cases hl : ct.lookup D₀ with
    | none => simp [hl] at hclD₀
    | some ci => exact ⟨ci, rfl⟩
  cases clsList with
  | nil => exact absurd rfl hne
  | cons C rest =>
    cases rest with
    | nil =>
      have hCD : C = D₀ := by simpa only [List.getLast_singleton] using hlast
      subst C
      unfold runCtors; simp only [hobj]
      obtain ⟨fe, hφ, hown, hamp⟩ := hlastCtor
      obtain ⟨hst₁, hnlEx₁⟩ := storeTyped_update_obj hst hobj (chain_self hpt hlD₀).1 (phNew := .constructing)
      have hobj₁ : Store.lookup (Store.update σ ℓ (.obj D₀ D₀ .constructing fs)) ℓ =
          some (.obj D₀ D₀ .constructing fs) :=
        Store.lookup_update_eq σ _ (Store.lookup_lt_size hobj)
      have hinv := invoke_safe hpt fuel hst₁ hφ hamp
        (Or.inr ⟨D₀, ℓ, hown, rfl, D₀, hΨo, (chain_self hpt hlD₀).1⟩)
      cases hi : invoke fuel ct φ Δ (.ctor D₀ dCtorPs) (some ℓ) args
          (Store.update σ ℓ (.obj D₀ D₀ .constructing fs)) with
      | outOfFuel => trivial
      | stuck m => simp [hi] at hinv
      | done pi =>
        rcases pi with ⟨oi, σ₂⟩; simp only [hi] at hinv
        obtain ⟨Ψ₂, hle₂, hst₂, hnl₂, _⟩ := hinv
        refine ⟨Ψ₂, hle₂, hst₂, ?_, D₀, hnl₂ ℓ D₀ D₀ .constructing fs hobj₁ (by decide)⟩
        intro ℓ' D₀' D'' ph' fs' hne' hlk' hnl'
        exact hnl₂ ℓ' D₀' D'' ph' fs' (hnlEx₁ ℓ' D₀' D'' ph' fs' hne' hlk' hnl') hnl'
    | cons C' tail =>
      unfold runCtors; simp only [hobj]
      have hCdl : C ∈ (C :: C' :: tail).dropLast := by simp
      obtain ⟨hCinD₀, fe, hφ, hfePs, hown⟩ := hbases C hCdl
      obtain ⟨hst₁, hnlEx₁⟩ := storeTyped_update_obj hst hobj hCinD₀ (phNew := .constructing)
      have hobj₁ : Store.lookup (Store.update σ ℓ (.obj D₀ C .constructing fs)) ℓ =
          some (.obj D₀ C .constructing fs) :=
        Store.lookup_update_eq σ _ (Store.lookup_lt_size hobj)
      have hamp0 : ArgsMatchParams ct Ψ [] fe.params := by rw [hfePs]; exact .nil
      have hinv := invoke_safe hpt fuel hst₁ hφ hamp0
        (Or.inr ⟨C, ℓ, hown, rfl, D₀, hΨo, hCinD₀⟩)
      cases hi : invoke fuel ct φ Δ (.ctor C []) (some ℓ) []
          (Store.update σ ℓ (.obj D₀ C .constructing fs)) with
      | outOfFuel => trivial
      | stuck m => simp [hi] at hinv
      | done pi =>
        rcases pi with ⟨oi, σ₂⟩; simp only [hi] at hinv
        obtain ⟨Ψ₂, hle₂, hst₂, hnl₂, _⟩ := hinv
        have hobj₂ : Store.lookup σ₂ ℓ = some (.obj D₀ C .constructing fs) :=
          hnl₂ ℓ D₀ C .constructing fs hobj₁ (by decide)
        have hnlEx12 : NonLivePreservedExcept ℓ σ σ₂ := fun ℓ' D₀' D'' ph' fs' hne' hlk' hnl' =>
          hnl₂ ℓ' D₀' D'' ph' fs' (hnlEx₁ ℓ' D₀' D'' ph' fs' hne' hlk' hnl') hnl'
        cases oi with
        | err ε => exact ⟨Ψ₂, hle₂, hst₂, hnlEx12, C, hobj₂⟩
        | res _ =>
          have hlast' : (C' :: tail).getLast (by simp) = D₀ := by simpa using hlast
          have hbases' : ∀ C'' ∈ (C' :: tail).dropLast,
              C'' ∈ ct.chain D₀ ∧ ∃ fe, φ.lookup (.ctor C'' []) = some fe ∧ fe.params = [] ∧ fe.ownerCls = some C'' :=
            fun C'' hC'' => hbases C'' (by simp [hC''])
          have hlastCtor' : ∃ fe, φ.lookup (.ctor D₀ dCtorPs) = some fe ∧ fe.ownerCls = some D₀ ∧
              ArgsMatchParams ct Ψ₂ args fe.params := by
            obtain ⟨fe', hφ', hown', hamp'⟩ := hlastCtor
            exact ⟨fe', hφ', hown', argsMatchParams_mono hle₂ hamp'⟩
          have ihr := runCtors_safe hpt fuel hst₂ hobj₂ (by simp) hlast' hbases' hlastCtor'
          try dsimp only
          cases hr : runCtors fuel ct φ Δ (C' :: tail) dCtorPs ℓ args σ₂ with
          | outOfFuel => trivial
          | stuck m => simp [hr] at ihr
          | done pr =>
            rcases pr with ⟨or, σ₃⟩; simp only [hr] at ihr
            obtain ⟨Ψ₃, hle₃, hst₃, hnlEx₃, D'', hobj₃⟩ := ihr
            refine ⟨Ψ₃, hle₂.trans hle₃, hst₃, ?_, D'', hobj₃⟩
            intro ℓ' D₀' D''' ph' fs' hne' hlk' hnl'
            exact hnlEx₃ ℓ' D₀' D''' ph' fs' hne' (hnlEx12 ℓ' D₀' D''' ph' fs' hne' hlk' hnl') hnl'
termination_by (fuel, 0, clsList.length + 1)

/-- Type safety of {name}`CoreCpp.Bare.Eval.runDtors` by mutual well-founded
induction on {lit}`(fuel, 0, clsList.length + 1)`. -/
theorem runDtors_safe {p insts ct φ Δ} (hpt : ProgTyped p insts ct φ Δ)
    (fuel : Nat) {Ψ : StoreTy} {σ : Store} {D₀ D' : ClassKey} {fs : List (String × Loc)}
    {clsList : List ClassKey} {ℓ : Loc}
    (hst : StoreTyped ct Ψ σ)
    (hobj : Store.lookup σ ℓ = some (.obj D₀ D' .destroying fs))
    (hcls : ∀ C ∈ clsList, C ∈ ct.chain D₀ ∧ (ct.lookup C).isSome = true) :
    match runDtors fuel ct φ Δ clsList ℓ σ with
    | .stuck _ => False
    | .outOfFuel => True
    | .done (_, σ') =>
      ∃ Ψ', Ψ.Le Ψ' ∧ StoreTyped ct Ψ' σ' ∧ NonLivePreservedExcept ℓ σ σ' ∧
        ∃ D'', Store.lookup σ' ℓ = some (.obj D₀ D'' .destroying fs) := by
  obtain ⟨hΨo, _, _, _, _⟩ := hst.obj_ok ℓ D₀ D' .destroying fs hobj
  cases clsList with
  | nil =>
    simp only [runDtors]
    exact ⟨Ψ, StoreTy.Le.refl Ψ, hst, fun _ _ _ _ _ _ h _ => h, D', hobj⟩
  | cons C rest =>
    unfold runDtors; simp only [hobj]
    obtain ⟨hCinD₀, hclC⟩ := hcls C (List.mem_cons_self ..)
    have ⟨ciC, hlC⟩ : ∃ ciC, ct.lookup C = some ciC := by
      try dsimp only
      cases hl : ct.lookup C with
      | none => simp [hl] at hclC
      | some ci => exact ⟨ci, rfl⟩
    obtain ⟨fe, hφ, hfePs, _, hown⟩ := phi_lookup_dtor_of_lookup hpt hlC
    obtain ⟨hst₁, hnlEx₁⟩ := storeTyped_update_obj hst hobj hCinD₀ (phNew := .destroying)
    have hobj₁ : Store.lookup (Store.update σ ℓ (.obj D₀ C .destroying fs)) ℓ =
        some (.obj D₀ C .destroying fs) :=
      Store.lookup_update_eq σ _ (Store.lookup_lt_size hobj)
    have hamp0 : ArgsMatchParams ct Ψ [] fe.params := by rw [hfePs]; exact .nil
    have hinv := invoke_safe hpt fuel hst₁ hφ hamp0
      (Or.inr ⟨C, ℓ, hown, rfl, D₀, hΨo, hCinD₀⟩)
    cases hi : invoke fuel ct φ Δ (.dtor C) (some ℓ) []
        (Store.update σ ℓ (.obj D₀ C .destroying fs)) with
    | outOfFuel => trivial
    | stuck m => simp [hi] at hinv
    | done pi =>
      rcases pi with ⟨oi, σ₂⟩; simp only [hi] at hinv
      obtain ⟨Ψ₂, hle₂, hst₂, hnl₂, _⟩ := hinv
      have hobj₂ : Store.lookup σ₂ ℓ = some (.obj D₀ C .destroying fs) :=
        hnl₂ ℓ D₀ C .destroying fs hobj₁ (by decide)
      have hnlEx12 : NonLivePreservedExcept ℓ σ σ₂ := fun ℓ' D₀' D'' ph' fs' hne' hlk' hnl' =>
        hnl₂ ℓ' D₀' D'' ph' fs' (hnlEx₁ ℓ' D₀' D'' ph' fs' hne' hlk' hnl') hnl'
      cases oi with
      | err ε => exact ⟨Ψ₂, hle₂, hst₂, hnlEx12, C, hobj₂⟩
      | res _ =>
        have ihr := runDtors_safe hpt fuel hst₂ hobj₂
          (fun C' hC' => hcls C' (List.mem_cons_of_mem C hC'))
        try dsimp only
        cases hr : runDtors fuel ct φ Δ rest ℓ σ₂ with
        | outOfFuel => trivial
        | stuck m => simp [hr] at ihr
        | done pr =>
          rcases pr with ⟨or, σ₃⟩; simp only [hr] at ihr
          obtain ⟨Ψ₃, hle₃, hst₃, hnlEx₃, D'', hobj₃⟩ := ihr
          refine ⟨Ψ₃, hle₂.trans hle₃, hst₃, ?_, D'', hobj₃⟩
          intro ℓ' D₀' D''' ph' fs' hne' hlk' hnl'
          exact hnlEx₃ ℓ' D₀' D''' ph' fs' hne' (hnlEx12 ℓ' D₀' D''' ph' fs' hne' hlk' hnl') hnl'
termination_by (fuel, 0, clsList.length + 1)

/-- Type safety of {name}`CoreCpp.Bare.Eval.invoke` by mutual well-founded
induction on {lit}`(fuel, 0, 0)`. -/
theorem invoke_safe {p insts ct φ Δ} (hpt : ProgTyped p insts ct φ Δ)
    (fuel : Nat) {Ψ : StoreTy} {σ : Store} {sig : Sig} {fe : FunEntry}
    {recv? : Option Loc} {args : List Result}
    (hst : StoreTyped ct Ψ σ)
    (hφ : φ.lookup sig = some fe)
    (hamp : ArgsMatchParams ct Ψ args fe.params)
    (hrecv : (fe.ownerCls = none ∧ recv? = none) ∨
      (∃ C ℓₜ, fe.ownerCls = some C ∧ recv? = some ℓₜ ∧
        ∃ D₀, Ψ ℓₜ = some (.objCell D₀) ∧ C ∈ ct.chain D₀)) :
    match invoke fuel ct φ Δ sig recv? args σ with
    | .stuck _ => False
    | .outOfFuel => True
    | .done (o, σ') =>
      ∃ Ψ', Ψ.Le Ψ' ∧ StoreTyped ct Ψ' σ' ∧ NonLivePreserved σ σ' ∧
        (∀ r, o = .res r → RetHasType ct Ψ' r fe.ret) := by
  have ⟨hfemem, hfesig⟩ := phi_lookup_mem hφ
  obtain ⟨Γ', hbody⟩ := hpt.hbodies fe hfemem
  have hvps := entry_params_valid hpt hfemem
  rw [invoke.eq_def]; simp only [hφ]
  -- Handle receiver liveness and bind
  have hbindAndRun :
      ∀ (ρ : Env) (σ₀ : Store) (L : List Loc) (Ψ₀ : StoreTy),
        bind σ recv? fe.params args = some (ρ, σ₀, L) →
        Ψ.Le Ψ₀ → StoreTyped ct Ψ₀ σ₀ → NonLivePreserved σ σ₀ →
        (∀ ℓ ∈ L, ∃ τ, Ψ₀ ℓ = some (.valCell τ)) →
        EnvTyped ct Ψ₀ (paramEnv fe.params) ρ fe.ownerCls →
        match
          match bind σ recv? fe.params args with
          | none => EvalRes.stuck "bind failed during invoke"
          | some (ρ, σ₀, L) =>
            match fuel with
            | 0 => EvalRes.outOfFuel
            | fuel' + 1 =>
              match evalCmds fuel' ct φ Δ fe ρ σ₀ fe.body with
              | EvalRes.outOfFuel => EvalRes.outOfFuel
              | EvalRes.stuck m => EvalRes.stuck m
              | EvalRes.done (.ret r, _, σ₁, L_blk) => EvalRes.done (Outcome.res r, Store.free (Store.free σ₁ L_blk) L)
              | EvalRes.done (.normal, _, σ₁, L_blk) => EvalRes.done (endResult fe, Store.free (Store.free σ₁ L_blk) L)
              | EvalRes.done (.err ε, _, σ₁, _) => EvalRes.done (Outcome.err ε, σ₁)
        with
        | .stuck _ => False
        | .outOfFuel => True
        | .done (o, σ') =>
          ∃ Ψ', Ψ.Le Ψ' ∧ StoreTyped ct Ψ' σ' ∧ NonLivePreserved σ σ' ∧
            (∀ r, o = Outcome.res r → RetHasType ct Ψ' r fe.ret) := by
    intro ρ σ₀ L Ψ₀ hbind hle₀ hst₀ hnl₀ hL₀ henv₀
    simp only [hbind]
    cases fuel with
    | zero => trivial
    | succ fuel' =>
      have ihb := evalCmds_safe hpt fuel' hfemem hst₀ henv₀ hbody
      try dsimp only
      cases hcs : evalCmds fuel' ct φ Δ fe ρ σ₀ fe.body with
      | outOfFuel => trivial
      | stuck m => simp [hcs] at ihb
      | done pcs =>
        rcases pcs with ⟨ctrl, ρ₁, σ₁, L_blk⟩; simp only [hcs] at ihb
        obtain ⟨Ψ₁, hle₁, hst₁, hnl₁, hLblk, _, hret₁⟩ := ihb
        have hfreeBlk : NonLivePreserved σ₁ (Store.free σ₁ L_blk) :=
          free_nonObj_nonLivePreserved hst₁ fun ℓ hm D₀ hobj => by
            obtain ⟨τ, hΨ⟩ := hLblk ℓ hm; rw [hΨ] at hobj; cases hobj
        have hfreeL : NonLivePreserved (Store.free σ₁ L_blk) (Store.free (Store.free σ₁ L_blk) L) :=
          free_nonObj_nonLivePreserved (storeTyped_free hst₁) fun ℓ hm D₀ hobj => by
            obtain ⟨τ, hΨ⟩ := hL₀ ℓ hm; rw [hle₁ _ _ hΨ] at hobj; cases hobj
        cases ctrl with
        | ret r =>
          exact ⟨Ψ₁, hle₀.trans hle₁, storeTyped_free (storeTyped_free hst₁),
            ((hnl₀.trans hnl₁).trans hfreeBlk).trans hfreeL,
            fun r' hr => (by injection hr with hrr; rw [← hrr]; exact hret₁ r rfl)⟩
        | err ε =>
          exact ⟨Ψ₁, hle₀.trans hle₁, hst₁, hnl₀.trans hnl₁, fun _ hr => by cases hr⟩
        | normal =>
          refine ⟨Ψ₁, hle₀.trans hle₁, storeTyped_free (storeTyped_free hst₁),
            ((hnl₀.trans hnl₁).trans hfreeBlk).trans hfreeL, ?_⟩
          intro r hr
          unfold endResult at hr
          by_cases hmain : (fe.sig == .fn "main" []) = true
          · simp only [hmain, ↓reduceIte, Outcome.res.injEq] at hr
            subst hr
            have hmsig : fe.sig = .fn "main" [] := eq_of_beq hmain
            obtain ⟨em, hlm, hretm⟩ := hpt.hwf.mainWellFormed.1
            rw [← hmsig, phi_lookup_of_mem hpt hfemem] at hlm; cases hlm
            rw [hretm]
            refine ⟨.int 0, rfl, ?_⟩
            simp only [ValHasType, int32Min, int32Max]; omega
          · simp only [hmain, Bool.false_eq_true, ↓reduceIte] at hr
            by_cases hvoid : (fe.ret == ⟨.void, false⟩) = true
            · simp only [hvoid, ↓reduceIte, Outcome.res.injEq] at hr
              subst hr
              have hv : fe.ret = ⟨.void, false⟩ := eq_of_beq hvoid
              rw [hv]; exact ⟨.unit, rfl, trivial⟩
            · simp only [hvoid, Bool.false_eq_true, ↓reduceIte] at hr; cases hr
  rcases hrecv with ⟨hown, rfl⟩ | ⟨C, ℓₜ, hown, rfl, D₀, hΨt, hCinD₀⟩
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨vars, σ₀, L, Ψ₀, hbp, hle₀, hst₀, hnl₀, hL₀, hvars₀⟩ := bindParams_safe hst hvps hamp
    exact hbindAndRun ⟨vars, none⟩ σ₀ L Ψ₀ (by simp [Dynamic.bind, hbp]) hle₀ hst₀ hnl₀ hL₀
      ⟨hvars₀, fun C' hC' => (by rw [hown] at hC'; cases hC')⟩
  · cases hlive : hasObjBool σ ℓₜ with
    | false =>
      simp only [hlive, Bool.not_false, ↓reduceIte]
      exact ⟨Ψ, StoreTy.Le.refl Ψ, hst, NonLivePreserved.refl σ, fun _ hr => by cases hr⟩
    | true =>
      simp only [hlive, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨ciC, hlC⟩ := chain_mem_lookup hpt hCinD₀
      have hptrVal : isValidValueTy ct (.ptr C.toTy) = true := by
        simpa [isValidValueTy] using ct_key_isValidTy hpt hlC
      have hvThis : ValHasType ct Ψ (.ptr ℓₜ) (.ptr C.toTy) :=
        Or.inl ⟨D₀, C.qn, C.targs, rfl, hΨt, hCinD₀⟩
      have hthStep := storeTyped_alloc_val hst hptrVal hvThis
      try dsimp only
      cases hal : Store.alloc σ (.val (.ptr ℓₜ)) with
      | mk ℓ_this σ_th =>
        simp only [hal] at hthStep
        obtain ⟨hleTh, hstTh, hnlTh, hΨTh⟩ := hthStep
        obtain ⟨vars, σ₀, L, Ψ₀, hbp, hleP, hst₀, hnlP, hLP, hvars₀⟩ :=
          bindParams_safe hstTh hvps (argsMatchParams_mono hleTh hamp)
        have hLall : ∀ ℓ ∈ ℓ_this :: L, ∃ τ, Ψ₀ ℓ = some (.valCell τ) := by
          intro ℓ hm
          rcases List.mem_cons.mp hm with rfl | hm'
          · exact ⟨.ptr C.toTy, hleP _ _ hΨTh⟩
          · exact hLP ℓ hm'
        have henv₀ : EnvTyped ct Ψ₀ (paramEnv fe.params) ⟨vars, some ℓ_this⟩ fe.ownerCls :=
          ⟨hvars₀, fun C' hC' => by
            rw [hown] at hC'; cases hC'
            exact ⟨ℓ_this, rfl, hleP _ _ hΨTh⟩⟩
        exact hbindAndRun ⟨vars, some ℓ_this⟩ σ₀ (ℓ_this :: L) Ψ₀ (by simp [Dynamic.bind, hal, hbp])
          (hleTh.trans hleP) hst₀ (hnlTh.trans hnlP) hLall henv₀
termination_by (fuel, 0, 0)

end

/-! ## Whole-program type soundness -/

private theorem empty_storeTyped (ct : ClassTable) :
    StoreTyped ct (fun _ => none) Store.empty where
  dom_sub _ _ h := by simp at h
  bound _ _ h := by cases h
  val_ok _ _ h := by simp at h
  uninit_ok _ h := by simp at h
  obj_ok _ _ _ _ _ h := by simp at h
  arr_ok _ _ h := by simp at h

/--
Type soundness of Bare Core C++: a well-typed program never reaches a
{lit}`.stuck` or {lit}`.staticError` state for any budget {lean}`fuel`, and
whenever {lit}`main()` returns a value it is a 32-bit signed integer.

$$`\dfrac{\vdash_B P \Rightarrow \Delta}{\forall \mathrm{fuel},\ \mathrm{eval}_B(\mathrm{fuel}, P) \neq \mathsf{stuck}\,m \land \mathrm{eval}_B(\mathrm{fuel}, P) \neq \mathsf{staticError}\,m \land (\mathrm{eval}_B(\mathrm{fuel}, P) = \mathsf{ok}\,r \to \exists n,\ r = \mathsf{val}\,n \land -2^{31} \le n \le 2^{31}-1)}\;\textsf{(Bare-Type-Soundness)}`

Proof. Invert $`\vdash_B P \Rightarrow \Delta` to obtain $`\mathrm{Inst}(P)`,
$`\mathcal{C}(P)`, $`\Phi(P)`, well formedness and checked function bodies. By
{name}`CoreCpp.Bare.CheckComplete.check_complete`, the executable checker
succeeds with some $`\Delta'` agreeing pointwise with $`\Delta`. Transporting
the checked bodies along {name}`CoreCpp.Bare.Eval.fastDelta_eq` constructs
{name}`ProgTyped`, and applying {name}`invoke_safe` to {lit}`main()` in the
empty store proves both non-stuckness and the 32-bit integer result invariant.
-/
theorem type_soundness {p : Program} {Δ : Delta}
    (hchk : ProgCheck p Δ) (fuel : Nat) :
    (∀ msg, evalProgram fuel p ≠ .stuck msg) ∧
    (∀ msg, evalProgram fuel p ≠ .staticError msg) ∧
    (∀ r, evalProgram fuel p = .ok (.res r) →
      ∃ n, r = .val (.int n) ∧ int32Min ≤ n ∧ n ≤ int32Max) := by
  cases hchk with
  | prog insts hinst hwf hbodies hdom hmain =>
    obtain ⟨Δ', hchk', hΔeq⟩ := CheckComplete.check_complete (.prog p Δ insts hinst hwf hbodies hdom hmain)
    let ct := buildClassTable p insts
    let φ := buildFunTable p ct
    let Δfast := fastDelta φ Δ'
    have hΔfun : Δfast = Δ := funext fun k => by
      dsimp only [Δfast]; rw [fastDelta_eq, hΔeq]
    have hpt : ProgTyped p insts ct φ Δfast :=
      ⟨hinst, rfl, rfl, hwf, hΔfun ▸ hbodies⟩
    obtain ⟨em, hlm, hretm⟩ := hmain
    have hownm : em.ownerCls = none := by
      have ⟨hmem, hsig⟩ := phi_lookup_mem hlm
      unfold buildFunTable at hmem
      rcases List.mem_append.mp hmem with htop | hcls
      · rw [List.mem_filterMap] at htop
        rcases htop with ⟨f, _, hfb⟩
        cases hb : f.body with
        | none => simp [hb] at hfb
        | some _ => simp [hb] at hfb; subst hfb; rfl
      · rw [List.mem_flatMap] at hcls
        rcases hcls with ⟨ci, _, hce⟩
        simp only [List.mem_append, List.mem_map, List.mem_cons, List.mem_nil_iff, or_false] at hce
        rcases hce with ⟨m, _, rfl⟩ | rfl | rfl <;> cases hsig
    have hparamsm : em.params = [] := by
      have ⟨hmem, hsig⟩ := phi_lookup_mem hlm
      unfold buildFunTable at hmem
      rcases List.mem_append.mp hmem with htop | hcls
      · rw [List.mem_filterMap] at htop
        rcases htop with ⟨f, _, hfb⟩
        cases hb : f.body with
        | none => simp [hb] at hfb
        | some _ =>
          simp only [hb, Option.map_some, Option.some.injEq] at hfb
          subst hfb
          simp only [Sig.fn.injEq] at hsig
          cases hps : f.params with
          | nil => rfl
          | cons _ _ => simp [hps] at hsig
      · rw [List.mem_flatMap] at hcls
        rcases hcls with ⟨ci, _, hce⟩
        simp only [List.mem_append, List.mem_map, List.mem_cons, List.mem_nil_iff, or_false] at hce
        rcases hce with ⟨m, _, rfl⟩ | rfl | rfl <;> cases hsig
    have hamp : ArgsMatchParams ct (fun _ => none) [] em.params := by
      rw [hparamsm]; exact .nil
    have hinv := invoke_safe hpt fuel (empty_storeTyped ct) hlm hamp (Or.inl ⟨hownm, rfl⟩)
    unfold evalProgram
    simp only [hchk', hinst]
    cases hi : invoke fuel ct φ Δfast (.fn "main" []) none [] Store.empty with
    | stuck m => simp [hi] at hinv
    | outOfFuel =>
      exact ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun _ h => by cases h⟩
    | done res =>
      rcases res with ⟨o, σ'⟩
      simp only [hi] at hinv
      obtain ⟨Ψ', _, _, _, hret⟩ := hinv
      refine ⟨fun _ h => (by cases h), fun _ h => (by cases h), ?_⟩
      intro r hr
      cases hr
      have hty := hret r rfl
      rw [RetHasType, hretm] at hty
      rcases hty with ⟨v, rfl, hv⟩
      cases v with
      | int n => exact ⟨n, rfl, hv⟩
      | _ => simp [ValHasType] at hv

/-- Never-stuck corollary of {name}`type_soundness`. -/
theorem never_stuck {p : Program} {Δ : Delta}
    (hchk : ProgCheck p Δ) (fuel : Nat) (msg : String) :
    evalProgram fuel p ≠ .stuck msg :=
  (type_soundness hchk fuel).1 msg

end CoreCpp.Bare.TypeSoundness
