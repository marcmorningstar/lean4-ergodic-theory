/-
Copyright (c) 2026 Marcel Morgenstern. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcel Morgenstern
-/
module

public import ErgodicTheory.Krieger.Coding.StageCode

/-!
# Measurability of the stage code and of the window decoders

* `measurable_stageCode`, `measurableSet_stageFree`: the stage code and the new free set are
  measurable, by splitting the space according to the height in the tower.
* `measurable_completion_of_window`: a function of the orbit word `(actWord x, symWord c' x)` that
  only depends on a finite window is measurable for the `μ`-completion of the two-sided
  saturation of `c'`, provided `F₀` is robustly decodable and `c'` agrees with `c₀` off `F₀`.
* `exists_measurable_ae_eq_of_completion`: a finite-valued function measurable for the completion
  agrees a.e. with a function measurable for the σ-algebra itself.
-/

@[expose] public section

open MeasureTheory Function Set Filter MeasurableSpace
open scoped ENNReal

namespace ErgodicTheory.Krieger

open ErgodicTheory.Entropy

variable {α : Type*} [MeasurableSpace α] {k : ℕ}

open Classical in
lemma measurable_decide_mem {F : Set α} (hF : MeasurableSet F) :
    Measurable fun x => decide (x ∈ F) := by
  classical
  refine measurable_to_countable' fun b => ?_
  cases b
  · convert hF.compl using 1; ext x; simp
  · convert hF using 1; ext x; simp

lemma measurable_actWord (e : α ≃ᵐ α) {F₀ : Set α} (hF₀ : MeasurableSet F₀) :
    Measurable (actWord e F₀) :=
  measurable_pi_iff.mpr fun j => (measurable_decide_mem hF₀).comp (measurable_ziter e j)

lemma measurable_cnt_zero (i : ℕ) : Measurable fun s : ℤ → Bool => cnt s 0 i :=
  measurable_of_window i fun s s' h => cnt_congr fun j hj1 hj2 => h j (by omega) hj2

/-- The pieces of the space according to the height in the tower. -/
def heightPiece (e : α ≃ᵐ α) (B : Set α) (N i : ℕ) : Set α :=
  if i < N then {x | ziter e (-(i : ℤ)) x ∈ B ∧ ∀ i' < i, ziter e (-(i' : ℤ)) x ∉ B}
  else {x | ∀ i' < N, ziter e (-(i' : ℤ)) x ∉ B}

lemma measurableSet_heightPiece (e : α ≃ᵐ α) {B : Set α} (hB : MeasurableSet B) (N i : ℕ) :
    MeasurableSet (heightPiece e B N i) := by
  have hall : ∀ m : ℕ, MeasurableSet {x | ∀ i' < m, ziter e (-(i' : ℤ)) x ∉ B} := by
    intro m
    have : {x | ∀ i' < m, ziter e (-(i' : ℤ)) x ∉ B} =
        ⋂ i' ∈ Finset.range m, (ziter e (-(i' : ℤ)) ⁻¹' B)ᶜ := by
      ext x; simp
    rw [this]
    exact MeasurableSet.biInter (Set.to_countable _) fun i' _ => (measurable_ziter e _ hB).compl
  unfold heightPiece
  split_ifs
  · exact MeasurableSet.inter (s₁ := {x | ziter e (-(i : ℤ)) x ∈ B}) (measurable_ziter e _ hB)
      (hall i)
  · exact hall N

lemma exists_heightPiece (e : α ≃ᵐ α) (B : Set α) (N : ℕ) (x : α) :
    ∃ i, x ∈ heightPiece e B N i := by
  classical
  by_cases h : InTower e B N x
  · refine ⟨Nat.find h, ?_⟩
    have hs := Nat.find_spec h
    simp only [heightPiece, ite_eq_left hs.1, Set.mem_ofPred_eq]
    exact ⟨hs.2, fun i' hi' hx => Nat.find_min h hi' ⟨by omega, hx⟩⟩
  · refine ⟨N, ?_⟩
    simp only [heightPiece, lt_irrefl, ite_false, Set.mem_ofPred_eq]
    exact fun i' hi' hx => h ⟨i', hi', hx⟩

lemma roleAt_colBase_of_heightPiece {e : α ≃ᵐ α} {F₀ B : Set α} {N r i : ℕ} {x : α}
    (hx : x ∈ heightPiece e B N i) :
    (i < N → roleAt e F₀ B N r x = role r (cnt (actWord e F₀ (ziter e (-(i : ℤ)) x)) 0 i) ∧
      colBase e B N x = ziter e (-(i : ℤ)) x) ∧
    (N ≤ i → roleAt e F₀ B N r x = .zero) := by
  classical
  unfold heightPiece at hx
  split_ifs at hx with hi
  · obtain ⟨h1, h2⟩ := hx
    have hT : InTower e B N x := ⟨i, hi, h1⟩
    have hfind : Nat.find hT = i := (Nat.find_eq_iff hT).mpr ⟨⟨hi, h1⟩,
      fun j hj hj' => h2 j hj hj'.2⟩
    have hh : colHeight e B N x = i := by simp only [colHeight, dite_eq_left hT, hfind]
    refine ⟨fun _ => ⟨?_, ?_⟩, fun h => absurd hi (by omega)⟩
    · simp only [roleAt, ite_eq_left hT, colBase, hh]
    · simp only [colBase, hh]
  · refine ⟨fun h => absurd h hi, fun _ => not_inTower fun ⟨i', hi', hx'⟩ => hx i' hi' hx'⟩

variable {e : α ≃ᵐ α} {F₀ B : Set α} {c₀ : α → Fin k} {N r D : ℕ} {z o : Fin k}
  {data : α → Fin D → Fin k}

/-- **The stage code is measurable.** -/
theorem measurable_stageCode (hF₀ : MeasurableSet F₀) (hB : MeasurableSet B)
    (hc₀ : Measurable c₀) (hdata : Measurable data) :
    Measurable (stageCode e F₀ B c₀ N r D z o data) := by
  classical
  refine measurable_of_pieces (measurableSet_heightPiece e hB N) (exists_heightPiece e B N)
    (g := fun i x => if i < N then
      (if x ∈ F₀ then roleSym z o (data (ziter e (-(i : ℤ)) x))
        (role r (cnt (actWord e F₀ (ziter e (-(i : ℤ)) x)) 0 i)) else c₀ x)
      else (if x ∈ F₀ then z else c₀ x)) ?_ ?_
  · intro i
    by_cases hi : i < N
    · simp only [hi, ite_true]
      have hm : Measurable fun x => (decide (x ∈ F₀), c₀ x, data (ziter e (-(i : ℤ)) x),
          cnt (actWord e F₀ (ziter e (-(i : ℤ)) x)) 0 i) :=
        (measurable_decide_mem hF₀).prodMk (hc₀.prodMk ((hdata.comp (measurable_ziter e _)).prodMk
          ((measurable_cnt_zero i).comp ((measurable_actWord e hF₀).comp (measurable_ziter e _)))))
      convert (measurable_of_countable (fun p : Bool × Fin k × (Fin D → Fin k) × ℕ =>
        if p.1 = true then roleSym z o p.2.2.1 (role r p.2.2.2) else p.2.1)).comp hm using 1
      funext x
      by_cases hx : x ∈ F₀ <;> simp [hx]
    · simp only [hi, ite_false]
      exact Measurable.ite hF₀ measurable_const hc₀
  · intro i x hx
    obtain ⟨h1, h2⟩ := roleAt_colBase_of_heightPiece (F₀ := F₀) (r := r) hx
    by_cases hi : i < N
    · obtain ⟨hr, hb⟩ := h1 hi
      simp only [stageCode, hi, ite_true, hr, hb]
    · simp only [stageCode, hi, ite_false, h2 (by omega)]
      rfl

/-- **The new free set is measurable.** -/
theorem measurableSet_stageFree (hF₀ : MeasurableSet F₀) (hB : MeasurableSet B) :
    MeasurableSet (stageFree e F₀ B N r D) := by
  classical
  have hmeas : Measurable fun x => decide (x ∈ stageFree e F₀ B N r D) := by
    refine measurable_of_pieces (measurableSet_heightPiece e hB N) (exists_heightPiece e B N)
      (g := fun i x => if i < N then decide (x ∈ F₀ ∧ ∃ j, D ≤ j ∧
        role r (cnt (actWord e F₀ (ziter e (-(i : ℤ)) x)) 0 i) = .slot j) else false) ?_ ?_
    · intro i
      by_cases hi : i < N
      · simp only [hi, ite_true]
        have hm : Measurable fun x => (decide (x ∈ F₀),
            cnt (actWord e F₀ (ziter e (-(i : ℤ)) x)) 0 i) :=
          (measurable_decide_mem hF₀).prodMk
            ((measurable_cnt_zero i).comp ((measurable_actWord e hF₀).comp (measurable_ziter e _)))
        convert (measurable_of_countable (fun p : Bool × ℕ =>
          decide (p.1 = true ∧ ∃ j, D ≤ j ∧ role r p.2 = .slot j))).comp hm using 1
        funext x
        simp
      · simp only [hi, ite_false]; exact measurable_const
    · intro i x hx
      obtain ⟨h1, h2⟩ := roleAt_colBase_of_heightPiece (F₀ := F₀) (r := r) hx
      by_cases hi : i < N
      · simp only [stageFree, Set.mem_ofPred_eq, hi, ite_true, (h1 hi).1]
      · simp only [stageFree, Set.mem_ofPred_eq, hi, ite_false, h2 (by omega)]
        simp
  convert hmeas (measurableSet_singleton true) using 1
  ext x; simp

/-! ### Measurability for the completion of the two-sided saturation -/

omit [MeasurableSpace α] in
lemma measurable_pi_of_coords (m : MeasurableSpace α) {β : Type*} [MeasurableSpace β]
    (g : α → ℤ → β) (h : ∀ j, Measurable[m] fun x => g x j) : Measurable[m] g :=
  measurable_pi_iff.mpr h

variable {μ : Measure α}

/-- The orbit word of `x` for the code `c'`. -/
noncomputable def orbitWord (e : α ≃ᵐ α) (F₀ : Set α) (c' : α → Fin k) (x : α) :
    ℤ → Bool × Fin k :=
  fun j => (actWord e F₀ x j, symWord e c' x j)

/-- The `μ`-completion of the two-sided saturation of a code. -/
@[reducible]
noncomputable def satCompletion (e : α ≃ᵐ α) (μ : Measure α) (c' : α → Fin k)
    (hc' : Measurable c') : MeasurableSpace α :=
  eventuallyMeasurableSpace (twoSidedSat e (codePartition (μ := μ) c' hc')) (ae μ)

/-- **Window functions of the orbit word are measurable for the completion.** -/
theorem measurable_completion_of_window (he : MeasurePreserving (e : α → α) μ μ)
    (hdec : RobustlyDecodes e μ c₀ F₀) {c' : α → Fin k} (hc' : Measurable c')
    (hagree : ∀ x ∉ F₀, c' x = c₀ x) [NeZero k] {γ : Type*} [MeasurableSpace γ] [Countable γ]
    (L : ℕ) {f : (ℤ → Bool × Fin k) → γ}
    (hf : ∀ ω ω', (∀ j, -(L : ℤ) ≤ j → j < L → ω j = ω' j) → f ω = f ω') :
    Measurable[eventuallyMeasurableSpace (twoSidedSat e (codePartition (μ := μ) c' hc')) (ae μ)]
      fun x => f (orbitWord e F₀ c' x) := by
  classical
  have hF : MeasurableSet[satCompletion e μ c' hc'] F₀ := hdec c' hc' hagree
  have hact : ∀ (j : ℤ) (b : Bool),
      MeasurableSet[satCompletion e μ c' hc'] {x | actWord e F₀ x j = b} := by
    intro j b
    have hpre : MeasurableSet[satCompletion e μ c' hc'] (ziter e j ⁻¹' F₀) :=
      comap_eventuallyMeasurableSpace_twoSidedSat_le e he _ j _ ⟨F₀, hF, rfl⟩
    cases b
    · convert hpre.compl using 1; ext x; simp [actWord]
    · convert hpre using 1; ext x; simp [actWord]
  have hsym : ∀ (j : ℤ) (a : Fin k),
      MeasurableSet[satCompletion e μ c' hc'] {x | symWord e c' x j = a} := by
    intro j a
    have h1 : MeasurableSet[MeasurableSpace.comap (ziter e j)
        (generatedSigmaAlgebra μ (codePartition (μ := μ) c' hc'))]
        {x | symWord e c' x j = a} :=
      ⟨c' ⁻¹' {a}, measurableSet_generateFrom ⟨a, rfl⟩, by ext x; simp [symWord]⟩
    exact le_eventuallyMeasurableSpace _ ((le_iSup (fun m : ℤ => MeasurableSpace.comap (ziter e m)
      (generatedSigmaAlgebra μ (codePartition (μ := μ) c' hc'))) j) _ h1)
  obtain ⟨b₀⟩ : Nonempty (Bool × Fin k) := inferInstance
  let ext : (Fin (2 * L) → Bool × Fin k) → (ℤ → Bool × Fin k) := fun ρ j =>
    if h : -(L : ℤ) ≤ j ∧ j < L then ρ ⟨(j + L).toNat, by omega⟩ else b₀
  have hfe : ∀ ω, f ω = f (ext (window L ω)) := by
    intro ω
    refine hf _ _ fun j hj1 hj2 => ?_
    simp only [ext, window, dite_eq_left (And.intro hj1 hj2)]
    congr 1
    omega
  refine @measurable_to_countable' γ α _ _ (satCompletion e μ c' hc') _ fun v => ?_
  have hset : (fun x => f (orbitWord e F₀ c' x)) ⁻¹' {v} =
      ⋃ ρ ∈ Finset.univ.filter (fun ρ : Fin (2 * L) → Bool × Fin k => f (ext ρ) = v),
        ⋂ i : Fin (2 * L), ({x | actWord e F₀ x ((i : ℤ) - L) = (ρ i).1} ∩
          {x | symWord e c' x ((i : ℤ) - L) = (ρ i).2}) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Finset.mem_filter,
      Finset.mem_univ, true_and, Set.mem_iInter, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · intro hx
      refine ⟨window L (orbitWord e F₀ c' x), by rw [← hfe]; exact hx, fun i => ⟨rfl, rfl⟩⟩
    · rintro ⟨ρ, hρ, hx⟩
      have : window L (orbitWord e F₀ c' x) = ρ := by
        funext i
        exact Prod.ext (hx i).1 (hx i).2
      rw [hfe, this, hρ]
  rw [hset]
  exact MeasurableSet.biUnion (Set.to_countable _) fun ρ _ =>
    MeasurableSet.iInter fun i => (hact _ _).inter (hsym _ _)

/-- **Completion-measurable finite-valued functions have measurable versions.** -/
theorem exists_measurable_ae_eq_of_completion {m₀ : MeasurableSpace α} {n : ℕ} (d₀ : Fin n)
    {f : α → Fin n} (hf : Measurable[eventuallyMeasurableSpace m₀ (ae μ)] f) :
    ∃ g : α → Fin n, Measurable[m₀] g ∧ g =ᵐ[μ] f := by
  classical
  have hset : ∀ v : Fin n, ∃ t, MeasurableSet[m₀] t ∧ f ⁻¹' {v} =ᵐ[μ] t :=
    fun v => hf (measurableSet_singleton v)
  choose t ht hft using hset
  let g : α → Fin n := fun x =>
    if h : (Finset.univ.filter fun v : Fin n => x ∈ t v).Nonempty then
      (Finset.univ.filter fun v : Fin n => x ∈ t v).min' h else d₀
  refine ⟨g, ?_, ?_⟩
  · refine @measurable_to_countable' (Fin n) α _ _ m₀ g fun v => ?_
    have : g ⁻¹' {v} = (t v ∩ ⋂ v' ∈ Finset.univ.filter (fun v' : Fin n => v' < v), (t v')ᶜ) ∪
        (if v = d₀ then ⋂ v', (t v')ᶜ else ∅) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_inter_iff,
        Set.mem_iInter, Set.mem_compl_iff, Finset.mem_filter, Finset.mem_univ, true_and, g]
      constructor
      · intro hx
        split_ifs at hx with hne
        · left
          have hmem := Finset.min'_mem _ hne
          rw [hx, Finset.mem_filter] at hmem
          refine ⟨hmem.2, fun v' hv' hv'x => ?_⟩
          have := Finset.min'_le _ v'
            (Finset.mem_filter.mpr ⟨Finset.mem_univ v', hv'x⟩ :
              v' ∈ Finset.univ.filter fun v : Fin n => x ∈ t v)
          rw [hx] at this
          exact absurd hv' (not_lt.mpr this)
        · right
          rw [ite_eq_left hx.symm]
          simp only [Set.mem_iInter, Set.mem_compl_iff]
          intro v' hv'
          exact hne ⟨v', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv'⟩⟩
      · rintro (⟨hxv, hmin⟩ | hx)
        · have hne : (Finset.univ.filter fun v : Fin n => x ∈ t v).Nonempty :=
            ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxv⟩⟩
          rw [dite_eq_left hne]
          refine le_antisymm (Finset.min'_le (Finset.univ.filter fun v' : Fin n => x ∈ t v') v
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxv⟩)) ?_
          by_contra hlt
          push Not at hlt
          have hmem := Finset.min'_mem _ hne
          exact hmin _ hlt (Finset.mem_filter.mp hmem).2
        · split_ifs at hx with hvd
          · have hne : ¬ (Finset.univ.filter fun v : Fin n => x ∈ t v).Nonempty := by
              rintro ⟨v', hv'⟩
              simp only [Set.mem_iInter, Set.mem_compl_iff] at hx
              exact hx v' (Finset.mem_filter.mp hv').2
            rw [dite_eq_right hne, hvd]
          · exact absurd hx (Set.notMem_empty x)
    rw [this]
    refine MeasurableSet.union ((ht v).inter (MeasurableSet.biInter (Set.to_countable _)
      fun v' _ => (ht v').compl)) ?_
    split_ifs
    · exact MeasurableSet.iInter fun v' => (ht v').compl
    · exact MeasurableSet.empty
  · have hall : ∀ᵐ x ∂μ, ∀ v, (x ∈ f ⁻¹' {v}) = (x ∈ t v) :=
      ae_all_iff.mpr fun v => (hft v).mono fun x hx => propext hx
    filter_upwards [hall] with x hx
    have hiff : ∀ v, x ∈ f ⁻¹' {v} ↔ x ∈ t v := fun v => Iff.of_eq (hx v)
    have hxf : x ∈ t (f x) := (hiff (f x)).mp rfl
    have hne : (Finset.univ.filter fun v : Fin n => x ∈ t v).Nonempty :=
      ⟨f x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxf⟩⟩
    simp only [g, dite_eq_left hne]
    exact ((hiff _).mpr (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2).symm

end ErgodicTheory.Krieger
