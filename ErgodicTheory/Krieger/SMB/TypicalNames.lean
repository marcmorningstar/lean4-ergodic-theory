/-
Copyright (c) 2026 Marcel Morgenstern. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcel Morgenstern
-/
module

public import ErgodicTheory.Krieger.SMB.BreimanTelescoping
public import ErgodicTheory.Krieger.CodeMap
public import ErgodicTheory.Ergodic.Birkhoff
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Typical names and conditional name counting

For a measurable code `p : α → β` the *block name* of `x` of length `N` is
`blockName e p N x = (p x, p (e x), …, p (e^{N-1} x))`. This file proves the two facts about block
names that the coding step of Krieger's theorem needs.

* **Conditional counting** (`card_filter_mul_le`): names whose cylinders all have measure at least
  `a` and project to a fixed name of measure at most `b` number at most `b / a`.
* **Typicality** (`tendsto_measure_compl_typicalSet`): for an ergodic `e`, the set of points whose
  `p`-cylinder has measure at least `exp(-N (h(p) + η))`, whose `m`-cylinder has measure at most
  `exp(-N (h(m) - η))`, and which visit `F₀` at least `N (μ F₀ - η)` times before time `N`, has
  complement of measure tending to `0`. This combines the pointwise Shannon–McMillan–Breiman
  theorem (`ae_tendsto_div_infoFun`) for `p` and for `m` with Birkhoff's ergodic theorem.
-/

@[expose] public section

open MeasureTheory Filter Set Function Topology
open scoped ENNReal

namespace ErgodicTheory.Krieger

open ErgodicTheory.Entropy

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- The block name of length `N` of `x` under the code `p`. -/
def blockName (e : α ≃ᵐ α) {β : Type*} (p : α → β) (N : ℕ) (x : α) : Fin N → β :=
  fun i => p ((e : α → α)^[i] x)

lemma measurable_blockName (e : α ≃ᵐ α) {β : Type*} [MeasurableSpace β] {p : α → β}
    (hp : Measurable p) (N : ℕ) : Measurable (blockName e p N) :=
  measurable_pi_iff.mpr fun i => hp.comp (e.measurable.iterate i)

lemma measurableSet_blockName_eq (e : α ≃ᵐ α) {β : Type*} [MeasurableSpace β]
    [MeasurableSingletonClass β] {p : α → β} (hp : Measurable p) (N : ℕ) (w : Fin N → β) :
    MeasurableSet {y | blockName e p N y = w} :=
  measurable_blockName e hp N (measurableSet_singleton w)

/-- A set of the form `{x | P (blockName e p N x)}` is measurable for a finite code. -/
lemma measurableSet_blockName_pred (e : α ≃ᵐ α) {β : Type*} [MeasurableSpace β] [Finite β]
    [MeasurableSingletonClass β] {p : α → β} (hp : Measurable p) (N : ℕ)
    (P : (Fin N → β) → Prop) : MeasurableSet {x | P (blockName e p N x)} :=
  measurable_blockName e hp N (Set.toFinite _).measurableSet

/-- The information function of a code partition is minus the logarithm of the measure of the
block-name cylinder. -/
lemma infoFun_codePartition {e : α ≃ᵐ α}
    (he : MeasurePreserving (e : α → α) μ μ) {M : ℕ} {p : α → Fin M} (hp : Measurable p)
    (N : ℕ) (x : α) :
    infoFun he (codePartition (μ := μ) p hp) N x =
      -Real.log (μ {y | blockName e p N y = blockName e p N x}).toReal := by
  rw [infoFun, atomOf]
  have hit : itinerary he (codePartition (μ := μ) p hp) N x = blockName e p N x := by
    funext i
    have := itinerary_spec he (codePartition (μ := μ) p hp) N x i
    simp only [codePartition_cells, Set.mem_preimage, Set.mem_singleton_iff] at this
    exact this.symm
  have hset : (ksJoin he (codePartition (μ := μ) p hp) N).cells (blockName e p N x) =
      {y | blockName e p N y = blockName e p N x} := by
    ext y
    simp only [ksJoin_cells, ksJoinCells_apply, codePartition_cells, Set.mem_iInter,
      Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, blockName, funext_iff]
  rw [hit, hset]

/-- **Conditional name counting.** If every name `w ∈ W` has a cylinder of measure at least `a`,
and the projected name `m` has a cylinder of measure at most `b`, then the names of `W` projecting
to `m` number at most `b / a`. -/
lemma card_filter_mul_le [IsFiniteMeasure μ] (e : α ≃ᵐ α) {β γ : Type*} [DecidableEq γ]
    [MeasurableSpace β]
    [MeasurableSingletonClass β] {p : α → β} (hp : Measurable p) (π : β → γ)
    {N : ℕ} (W : Finset (Fin N → β)) {a b : ℝ} (m : Fin N → γ)
    (hW : ∀ w ∈ W, a ≤ (μ {y | blockName e p N y = w}).toReal)
    (hm : (μ {y | blockName e (π ∘ p) N y = m}).toReal ≤ b) :
    ((W.filter fun w => π ∘ w = m).card : ℝ) * a ≤ b := by
  classical
  set W' := W.filter fun w => π ∘ w = m
  have hdisj : (W' : Set (Fin N → β)).PairwiseDisjoint fun w => {y | blockName e p N y = w} := by
    intro w _ w' _ hww'
    exact Set.disjoint_left.mpr fun y hy hy' => hww' (hy.symm.trans hy')
  have hsub : (⋃ w ∈ W', {y | blockName e p N y = w}) ⊆ {y | blockName e (π ∘ p) N y = m} := by
    intro y hy
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hy
    obtain ⟨w, hw, rfl⟩ := hy
    simp only [W', Finset.mem_filter] at hw
    simp only [Set.mem_ofPred_eq, ← hw.2]
    rfl
  have hsum : ∑ w ∈ W', (μ {y | blockName e p N y = w}).toReal ≤ b := by
    rw [← ENNReal.toReal_sum fun w _ => measure_ne_top μ _,
      ← measure_biUnion_finset hdisj fun w _ => measurableSet_blockName_eq e hp N w]
    exact (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hsub)).trans hm
  calc (W'.card : ℝ) * a = ∑ _w ∈ W', a := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ w ∈ W', (μ {y | blockName e p N y = w}).toReal :=
        Finset.sum_le_sum fun w hw => hW w (Finset.mem_of_mem_filter w hw)
    _ ≤ b := hsum

/-- The number of visits to `F₀` before time `N`. -/
noncomputable def visitCount (e : α ≃ᵐ α) (F₀ : Set α) (N : ℕ) (x : α) : ℕ := by
  classical
  exact (Finset.univ.filter fun i : Fin N => (e : α → α)^[i] x ∈ F₀).card

/-- The typical set: the `p`-cylinder is large, the `m`-cylinder is small, and `F₀` is visited
often. -/
def typicalSet (e : α ≃ᵐ α) (μ : Measure α) {β γ : Type*} (p : α → β) (m : α → γ) (F₀ : Set α)
    (N : ℕ) (H₁ H₂ η : ℝ) : Set α :=
  {x | Real.exp (-(N * (H₁ + η))) ≤ (μ {y | blockName e p N y = blockName e p N x}).toReal} ∩
  {x | (μ {y | blockName e m N y = blockName e m N x}).toReal ≤ Real.exp (-(N * (H₂ - η)))} ∩
  {x | N * ((μ F₀).toReal - η) ≤ visitCount e F₀ N x}

lemma visitCount_eq_birkhoff (e : α ≃ᵐ α) {F₀ : Set α} (N : ℕ) (x : α) :
    (visitCount e F₀ N x : ℝ) = birkhoffSum (e : α → α) (F₀.indicator (1 : α → ℝ)) N x := by
  classical
  rw [visitCount, birkhoffSum, Finset.card_filter, ← Fin.sum_univ_eq_sum_range]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : (e : α → α)^[i] x ∈ F₀ <;> simp [h]

lemma measurableSet_typicalSet (e : α ≃ᵐ α) {M K : ℕ} {p : α → Fin M} {m : α → Fin K}
    (hp : Measurable p) (hm : Measurable m) {F₀ : Set α} (hF₀ : MeasurableSet F₀) (N : ℕ)
    (H₁ H₂ η : ℝ) : MeasurableSet (typicalSet e μ p m F₀ N H₁ H₂ η) := by
  classical
  refine ((measurableSet_blockName_pred e hp N
    (fun w => Real.exp (-(N * (H₁ + η))) ≤ (μ {y | blockName e p N y = w}).toReal)).inter
    (measurableSet_blockName_pred e hm N
    (fun w => (μ {y | blockName e m N y = w}).toReal ≤ Real.exp (-(N * (H₂ - η)))))).inter ?_
  have hf : Measurable fun x => decide (x ∈ F₀) := measurable_to_countable' fun b => by
    cases b
    · convert hF₀.compl using 1; ext x; simp
    · convert hF₀ using 1; ext x; simp
  convert measurableSet_blockName_pred e hf N
    (fun w => N * ((μ F₀).toReal - η) ≤ ((Finset.univ.filter fun i => w i = true).card : ℝ))
    using 1
  ext x
  simp only [Set.mem_ofPred_eq, blockName, decide_eq_true_eq, visitCount]

/-- The points whose `p`-cylinder is null form a null set. -/
lemma measure_cylinder_null {e : α ≃ᵐ α} {M : ℕ} {p : α → Fin M} (N : ℕ) :
    μ {x | μ {y | blockName e p N y = blockName e p N x} = 0} = 0 := by
  have : {x | μ {y | blockName e p N y = blockName e p N x} = 0} =
      ⋃ w ∈ {w : Fin N → Fin M | μ {y | blockName e p N y = w} = 0},
        {y | blockName e p N y = w} := by
    ext x; simp
  rw [this, measure_biUnion_null_iff (Set.toFinite _).countable]
  exact fun w hw => hw

variable [IsProbabilityMeasure μ] [StandardBorelSpace α]

/-- Convergence in measure of the Shannon–McMillan–Breiman ratios. -/
lemma tendsto_measure_infoFun_far {e : α ≃ᵐ α} (herg : Ergodic (e : α → α) μ) {M : ℕ}
    {p : α → Fin M} (hp : Measurable p) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun N : ℕ => μ {x | η ≤ dist
      (infoFun herg.toMeasurePreserving (codePartition (μ := μ) p hp) N x / N)
      (ksEntropyPartition herg.toMeasurePreserving (codePartition (μ := μ) p hp))})
      atTop (𝓝 0) := by
  have : Nonempty α := nonempty_of_isProbabilityMeasure μ
  have : Nonempty (Fin M) := ⟨p (Classical.arbitrary α)⟩
  have h := tendstoInMeasure_iff_dist.mp <| tendstoInMeasure_of_tendsto_ae
    (fun N => ((measurable_infoFun herg.toMeasurePreserving _ N).div_const _).aestronglyMeasurable)
    (ae_tendsto_div_infoFun herg (codePartition (μ := μ) p hp))
  exact h η hη

omit [StandardBorelSpace α] in
/-- Convergence in measure of the visit frequencies. -/
lemma tendsto_measure_visit_far {e : α ≃ᵐ α} (herg : Ergodic (e : α → α) μ) {F₀ : Set α}
    (hF₀ : MeasurableSet F₀) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun N : ℕ => μ {x | η ≤ dist
      (birkhoffAverage ℝ (e : α → α) (F₀.indicator (1 : α → ℝ)) N x)
      (μ F₀).toReal}) atTop (𝓝 0) := by
  have hint : Integrable (F₀.indicator (1 : α → ℝ)) μ := (integrable_const 1).indicator hF₀
  have hae := tendsto_birkhoffAverage_ae_integral herg hint
  rw [integral_indicator_one hF₀] at hae
  have hmeas : ∀ N, AEStronglyMeasurable
      (fun x => birkhoffAverage ℝ (e : α → α) (F₀.indicator (1 : α → ℝ)) N x) μ := by
    intro N
    refine (Measurable.aestronglyMeasurable ?_)
    simp only [birkhoffAverage, birkhoffSum]
    exact (Finset.measurable_sum _ fun i _ =>
      ((measurable_const (a := (1 : ℝ))).indicator hF₀).comp
        (e.measurable.iterate i)).const_smul ((N : ℝ)⁻¹)
  have h := tendstoInMeasure_iff_dist.mp (tendstoInMeasure_of_tendsto_ae hmeas hae)
  simpa [measureReal_def] using h η hη

/-- **Typical points have full measure asymptotically.** -/
theorem tendsto_measure_compl_typicalSet {e : α ≃ᵐ α} (herg : Ergodic (e : α → α) μ) {M K : ℕ}
    {p : α → Fin M} {m : α → Fin K} (hp : Measurable p) (hm : Measurable m) {F₀ : Set α}
    (hF₀ : MeasurableSet F₀) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun N : ℕ => μ (typicalSet e μ p m F₀ N
      (ksEntropyPartition herg.toMeasurePreserving (codePartition (μ := μ) p hp))
      (ksEntropyPartition herg.toMeasurePreserving (codePartition (μ := μ) m hm)) η)ᶜ)
      atTop (𝓝 0) := by
  set hT := herg.toMeasurePreserving
  set H₁ := ksEntropyPartition hT (codePartition (μ := μ) p hp)
  set H₂ := ksEntropyPartition hT (codePartition (μ := μ) m hm)
  have h1 := tendsto_measure_infoFun_far herg hp hη
  have h2 := tendsto_measure_infoFun_far herg hm hη
  have h3 := tendsto_measure_visit_far herg hF₀ hη
  have hsum := (h1.add h2).add h3
  simp only [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  set A₁ := {x | η ≤ dist (infoFun hT (codePartition (μ := μ) p hp) N x / N) H₁}
  set A₂ := {x | η ≤ dist (infoFun hT (codePartition (μ := μ) m hm) N x / N) H₂}
  set A₃ := {x | η ≤ dist (birkhoffAverage ℝ (e : α → α) (F₀.indicator (1 : α → ℝ)) N x)
    (μ F₀).toReal}
  set Z := {x | μ {y | blockName e p N y = blockName e p N x} = 0}
  have hsub : (typicalSet e μ p m F₀ N H₁ H₂ η)ᶜ ⊆ ((A₁ ∪ A₂) ∪ A₃) ∪ Z := by
    intro x hx
    by_contra hcon
    simp only [Set.mem_union, not_or] at hcon
    obtain ⟨⟨⟨hx1, hx2⟩, hx3⟩, hxZ⟩ := hcon
    simp only [A₁, A₂, A₃, Z, Set.mem_ofPred_eq, not_le, Real.dist_eq] at hx1 hx2 hx3 hxZ
    apply hx
    rw [infoFun_codePartition] at hx1 hx2
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · set c := (μ {y | blockName e p N y = blockName e p N x}).toReal
      have hc : 0 < c := ENNReal.toReal_pos hxZ (measure_ne_top _ _)
      have h := (abs_lt.mp hx1).2
      rw [div_sub' hNpos.ne', div_lt_iff₀ hNpos] at h
      change Real.exp (-(N * (H₁ + η))) ≤ c
      rw [← Real.exp_log hc]
      exact Real.exp_le_exp.mpr (by nlinarith)
    · set c := (μ {y | blockName e m N y = blockName e m N x}).toReal
      change c ≤ Real.exp (-(N * (H₂ - η)))
      rcases (show 0 ≤ c from ENNReal.toReal_nonneg).eq_or_lt with hc | hc
      · rw [← hc]; exact (Real.exp_pos _).le
      · have h := (abs_lt.mp hx2).1
        rw [lt_sub_iff_add_lt, lt_div_iff₀ hNpos] at h
        rw [← Real.exp_log hc]
        exact Real.exp_le_exp.mpr (by nlinarith)
    · change N * ((μ F₀).toReal - η) ≤ visitCount e F₀ N x
      have h := (abs_lt.mp hx3).1
      rw [birkhoffAverage, visitCount_eq_birkhoff e N x |>.symm, smul_eq_mul] at h
      have : ((N : ℝ))⁻¹ * visitCount e F₀ N x * N = visitCount e F₀ N x := by
        field_simp
      nlinarith [inv_pos.mpr hNpos]
  calc μ (typicalSet e μ p m F₀ N H₁ H₂ η)ᶜ ≤ μ (((A₁ ∪ A₂) ∪ A₃) ∪ Z) := measure_mono hsub
    _ ≤ μ ((A₁ ∪ A₂) ∪ A₃) + μ Z := measure_union_le _ _
    _ ≤ μ A₁ + μ A₂ + μ A₃ + 0 := by
        rw [measure_cylinder_null (e := e) (p := p) N]
        gcongr
        exact (measure_union_le _ _).trans (by gcongr; exact measure_union_le _ _)
    _ = _ := add_zero _

end ErgodicTheory.Krieger
