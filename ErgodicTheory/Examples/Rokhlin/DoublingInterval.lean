/-
Copyright (c) 2026 Marcel Morgenstern. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcel Morgenstern
-/
module

public import ErgodicTheory.Examples.Rokhlin.DoublingPesin
public import ErgodicTheory.Examples.ChebyshevPesin
public import ErgodicTheory.Smooth.RokhlinExpanding

/-!
# Pesin's formula for the doubling map of the unit interval

This module applies the abstract Pesin formula for piecewise expanding maps,
`ErgodicTheory.pesin_formula_expanding`, to the doubling map of the unit interval,
`x ↦ 2x mod 1`, realised on `E := EuclideanSpace ℝ (Fin 1)` as
`doublingInterval v = emb (Int.fract (2 v₀))` with Lebesgue measure on `[0, 1)`
(`intervalMeasure`). The map is discontinuous at `1/2` and is not differentiable there, so the
partition `{[0, 1/2), [1/2, 1), rest}` and the constant derivative matrix `doublingGen = (2)` on
the pieces are used. The conclusion is `h(T) = ∑ λ⁺ = ∫ log |det A| dμ = log 2`.

The inputs: the section `circleSection : UnitAddCircle → E` (through the representative in
`[0, 1)`) carries Haar measure to `intervalMeasure` and intertwines the circle doubling map with
`doublingInterval`, which gives ergodicity (`ergodic_doublingInterval`). The binary partition of
the circle pulls back from the interval partition, so the generator property of the circle
partition (`binPartition_isGenerating`) gives generation mod 0 of the interval partition
(`isGeneratingMod0_of_semiconj`). On the two half-intervals the map is `v ↦ 2v` and
`v ↦ 2v - 1`, injective with derivative `2`.

## Main results

* `ErgodicTheory.Examples.Rokhlin.isGeneratingMod0_of_semiconj` — generation mod 0 transported
  along a measure-preserving semiconjugacy.
* `ErgodicTheory.Examples.Rokhlin.ergodic_doublingInterval` — ergodicity of the interval doubling
  map for Lebesgue measure on `[0, 1)`.
* `ErgodicTheory.Examples.Rokhlin.pesin_formula_doublingInterval` — the instance of
  `ErgodicTheory.pesin_formula_expanding`.
* `ErgodicTheory.Examples.Rokhlin.ksEntropy_doublingInterval` — `h(T) = log 2`.
-/

@[expose] public section

open MeasureTheory Function Set
open scoped ENNReal Matrix

namespace ErgodicTheory.Examples.Rokhlin

open ErgodicTheory ErgodicTheory.Entropy ErgodicTheory.Examples.Chebyshev

/-! ### Generation mod 0 along a semiconjugacy -/

/-- **Generation mod 0 along a measure-preserving semiconjugacy.** Let `φ : Y → X` carry `ν` to
`μ` and intertwine `S` with a measurable `T` (`φ ∘ S = T ∘ φ`). If `Q` is a generating partition
for `(Y, S, ν)` each of whose cells is the `φ`-preimage of a cell of the partition `P` of `X`, then
`P` generates mod 0 for `(X, T, μ)`: for a measurable `B ⊆ X` the generator property gives a set
`G` of the forward `P`-saturation with `φ⁻¹' G = φ⁻¹' B`, and then `μ (B ∆ G) = 0`. -/
theorem isGeneratingMod0_of_semiconj {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {T : X → X} {S : Y → Y} {φ : Y → X}
    (hφ : MeasurePreserving φ ν μ) (hT : Measurable T) (hsc : Semiconj φ S T)
    {ι κ : Type*} [Fintype ι] [Fintype κ] (P : MeasurePartition μ ι) (Q : MeasurePartition ν κ)
    (hQ : IsGenerating ν S Q) (hQP : ∀ j, ∃ i, Q.cells j = φ ⁻¹' P.cells i) :
    IsGeneratingMod0 μ T P := by
  have h𝒢 : (⨆ n : ℕ, MeasurableSpace.comap (T^[n]) (generatedSigmaAlgebra μ P))
      ≤ (inferInstance : MeasurableSpace X) :=
    iSup_le fun n => (MeasurableSpace.comap_mono (generatedSigmaAlgebra_le P)).trans
      (hT.iterate n).comap_le
  -- Every measurable set of `Y` is the `φ`-preimage of a set of the forward `P`-saturation.
  have hkey : (inferInstance : MeasurableSpace Y) ≤ MeasurableSpace.comap φ
      (⨆ n : ℕ, MeasurableSpace.comap (T^[n]) (generatedSigmaAlgebra μ P)) := by
    rw [← hQ.le]
    refine iSup_le fun n => ?_
    have hQle :
        generatedSigmaAlgebra ν Q ≤ MeasurableSpace.comap φ (generatedSigmaAlgebra μ P) := by
      refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨j, rfl⟩
      obtain ⟨i, hi⟩ := hQP j
      exact ⟨P.cells i, MeasurableSpace.measurableSet_generateFrom ⟨i, rfl⟩, hi.symm⟩
    calc MeasurableSpace.comap (S^[n]) (generatedSigmaAlgebra ν Q)
        ≤ MeasurableSpace.comap (S^[n])
            (MeasurableSpace.comap φ (generatedSigmaAlgebra μ P)) :=
          MeasurableSpace.comap_mono hQle
      _ = MeasurableSpace.comap φ
            (MeasurableSpace.comap (T^[n]) (generatedSigmaAlgebra μ P)) := by
          rw [MeasurableSpace.comap_comp, MeasurableSpace.comap_comp]
          congr 1
          funext y
          exact hsc.iterate_right n y
      _ ≤ _ := MeasurableSpace.comap_mono (le_iSup
            (fun n => MeasurableSpace.comap (T^[n]) (generatedSigmaAlgebra μ P)) n)
  intro B hB
  obtain ⟨G, hG, hGB⟩ := hkey _ (hφ.measurable hB)
  refine ⟨G, hG, ?_⟩
  have hGm : MeasurableSet G := h𝒢 _ hG
  refine ae_eq_set.2 ⟨?_, ?_⟩
  · rw [← hφ.measure_preimage (hB.diff hGm).nullMeasurableSet, preimage_sdiff, hGB, sdiff_self,
      measure_empty]
  · rw [← hφ.measure_preimage (hGm.diff hB).nullMeasurableSet, preimage_sdiff, hGB, sdiff_self,
      measure_empty]

/-! ### The doubling map of the unit interval -/

/-- The unit interval `[0, 1)` as a subset of `EuclideanSpace ℝ (Fin 1)`. -/
def unitIco : Set (EuclideanSpace ℝ (Fin 1)) := {v | v 0 ∈ Ico (0 : ℝ) 1}

/-- The unit interval `[0, 1)` is a measurable subset of `EuclideanSpace ℝ (Fin 1)`. -/
lemma measurableSet_unitIco : MeasurableSet unitIco :=
  measurableSet_Ico.preimage measurable_coord

/-- Lebesgue measure on the unit interval `[0, 1)` of `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def intervalMeasure : Measure (EuclideanSpace ℝ (Fin 1)) :=
  volume.restrict unitIco

/-- The doubling map `x ↦ 2x mod 1` on `EuclideanSpace ℝ (Fin 1)`:
`doublingInterval v = emb (Int.fract (2 v₀))`. -/
noncomputable def doublingInterval (v : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  emb (Int.fract (2 * v 0))

/-- The doubling map of the unit interval is measurable. -/
lemma measurable_doublingInterval : Measurable doublingInterval :=
  continuous_emb.measurable.comp (measurable_fract.comp (measurable_const.mul measurable_coord))

/-- `circleSection y` is the point `emb (rep y)` of `EuclideanSpace ℝ (Fin 1)`. -/
lemma circleSection_eq_emb (y : UnitAddCircle) : circleSection y = emb (rep y) := rfl

/-- The section `circleSection` of the circle into `[0, 1)` is measurable. -/
lemma measurable_circleSection : Measurable circleSection :=
  continuous_emb.measurable.comp measurable_rep

/-- The representative of the doubled point is the fractional part of the doubled representative.
-/
lemma rep_doublingMap_eq_fract (y : UnitAddCircle) :
    rep (doublingMap y) = Int.fract (2 * rep y) := by
  have hty : doublingMap y = QuotientAddGroup.mk (2 * rep y) := by
    conv_lhs => rw [← mk_rep y]
    rw [doublingMap_mk]
  rw [hty, rep, AddCircle.coe_equivIco_mk_apply, div_one, mul_one]

/-- `circleSection` intertwines the circle doubling map with `doublingInterval`. -/
lemma semiconj_circleSection : Semiconj circleSection doublingMap doublingInterval := by
  intro y
  rw [circleSection_eq_emb, circleSection_eq_emb, doublingInterval, emb_apply,
    rep_doublingMap_eq_fract]

/-- `circleSection` carries Haar measure on the circle to Lebesgue measure on `[0, 1)`. -/
lemma measurePreserving_circleSection :
    MeasurePreserving circleSection (volume : Measure UnitAddCircle) intervalMeasure := by
  refine ⟨measurable_circleSection, ?_⟩
  ext B hB
  have hsec : ∀ x ∈ Ico (0 : ℝ) 1, circleSection (QuotientAddGroup.mk x) = emb x := fun x hx => by
    rw [circleSection_eq_emb, rep_coe_of_mem hx]
  have hset : QuotientAddGroup.mk ⁻¹' (circleSection ⁻¹' B) ∩ Ico (0 : ℝ) 1
      = emb ⁻¹' (B ∩ unitIco) := by
    ext x
    simp only [mem_inter_iff, mem_preimage, unitIco]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by rwa [← hsec x h2], h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by rwa [hsec x h2], h2⟩
  rw [Measure.map_apply measurable_circleSection hB,
    volume_eq_preimage_inter_Ico (measurable_circleSection hB), hset,
    measurePreserving_emb.measure_preimage (hB.inter measurableSet_unitIco).nullMeasurableSet,
    intervalMeasure, Measure.restrict_apply hB]

/-- Lebesgue measure on `[0, 1)` is a probability measure. -/
instance : IsProbabilityMeasure intervalMeasure := by
  rw [← measurePreserving_circleSection.map_eq]
  exact (Measure.isProbabilityMeasure_map_iff measurable_circleSection.aemeasurable).2
    inferInstance

/-- **The doubling map of the unit interval is ergodic for Lebesgue measure**: it is conjugate
to the circle doubling map through `circleSection`. -/
theorem ergodic_doublingInterval : Ergodic doublingInterval intervalMeasure :=
  measurePreserving_circleSection.ergodic_of_ergodic_semiconj ergodic_doublingMap
    measurable_doublingInterval semiconj_circleSection

/-- Lebesgue measure on `[0, 1)` is absolutely continuous with respect to Lebesgue measure. -/
lemma intervalMeasure_ac : intervalMeasure ≪ volume :=
  Measure.absolutelyContinuous_of_le Measure.restrict_le_self

/-- The density `dμ/d volume` of Lebesgue measure on `[0, 1)` is `1` almost everywhere, so its
logarithm is integrable. -/
lemma integrable_log_rnDeriv_intervalMeasure :
    Integrable (fun x => Real.log ((intervalMeasure.rnDeriv volume) x).toReal) intervalMeasure := by
  have h1 : intervalMeasure.rnDeriv volume =ᵐ[volume] unitIco.indicator 1 := by
    rw [intervalMeasure, ← withDensity_indicator_one measurableSet_unitIco]
    exact Measure.rnDeriv_withDensity _ (measurable_one.indicator measurableSet_unitIco)
  have h3 : ∀ᵐ x ∂intervalMeasure, x ∈ unitIco := ae_restrict_mem measurableSet_unitIco
  refine (integrable_zero _ _ _).congr ?_
  filter_upwards [intervalMeasure_ac.ae_le h1, h3] with x hx hxU
  simp [hx, Set.indicator_of_mem hxU]

/-! ### The partition and the derivative -/

/-- The cell index of a point for the partition `{[0, 1/2), [1/2, 1), rest}`. -/
noncomputable def doublingCellIndex (v : EuclideanSpace ℝ (Fin 1)) : Fin 3 :=
  if v 0 ∈ Ico (0 : ℝ) 1 then (if v 0 < 1 / 2 then 0 else 1) else 2

/-- The cell index `doublingCellIndex` is measurable. -/
lemma measurable_doublingCellIndex : Measurable doublingCellIndex :=
  Measurable.ite (measurableSet_Ico.preimage measurable_coord)
    (Measurable.ite (measurableSet_lt measurable_coord measurable_const) measurable_const
      measurable_const) measurable_const

/-- A point has cell index `0` iff its coordinate lies in `[0, 1/2)`. -/
lemma doublingCellIndex_eq_zero_iff (v : EuclideanSpace ℝ (Fin 1)) :
    doublingCellIndex v = 0 ↔ v 0 ∈ Ico (0 : ℝ) (1 / 2) := by
  unfold doublingCellIndex
  by_cases h1 : v 0 ∈ Ico (0 : ℝ) 1
  · by_cases h2 : v 0 < 1 / 2
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h1),
        ite_eq_left_of_eq_true _ _ (eq_true h2)]
      exact ⟨fun _ => ⟨h1.1, h2⟩, fun _ => rfl⟩
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h1),
        ite_eq_right_of_eq_false _ _ (eq_false h2)]
      exact ⟨fun h => absurd h (by decide), fun h => absurd h.2 h2⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]
    exact ⟨fun h => absurd h (by decide), fun h => absurd ⟨h.1, by linarith [h.2]⟩ h1⟩

/-- A point has cell index `1` iff its coordinate lies in `[1/2, 1)`. -/
lemma doublingCellIndex_eq_one_iff (v : EuclideanSpace ℝ (Fin 1)) :
    doublingCellIndex v = 1 ↔ v 0 ∈ Ico (1 / 2 : ℝ) 1 := by
  unfold doublingCellIndex
  by_cases h1 : v 0 ∈ Ico (0 : ℝ) 1
  · by_cases h2 : v 0 < 1 / 2
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_left_of_eq_true _ _ (eq_true h2)]
      exact ⟨fun h => absurd h (by decide), fun h => absurd h2 (not_lt.2 h.1)⟩
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h1),
        ite_eq_right_of_eq_false _ _ (eq_false h2)]
      exact ⟨fun _ => ⟨not_lt.1 h2, h1.2⟩, fun _ => rfl⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]
    exact ⟨fun h => absurd h (by decide), fun h => absurd ⟨by linarith [h.1], h.2⟩ h1⟩

/-- A point has cell index `2` iff its coordinate lies outside `[0, 1)`. -/
lemma doublingCellIndex_eq_two_iff (v : EuclideanSpace ℝ (Fin 1)) :
    doublingCellIndex v = 2 ↔ v 0 ∉ Ico (0 : ℝ) 1 := by
  unfold doublingCellIndex
  by_cases h1 : v 0 ∈ Ico (0 : ℝ) 1
  · by_cases h2 : v 0 < 1 / 2
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h1),
        ite_eq_left_of_eq_true _ _ (eq_true h2)]
      exact ⟨fun h => absurd h (by decide), fun h => absurd h1 h⟩
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h1),
        ite_eq_right_of_eq_false _ _ (eq_false h2)]
      exact ⟨fun h => absurd h (by decide), fun h => absurd h1 h⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]; exact ⟨fun _ => h1, fun _ => rfl⟩

/-- The partition `{[0, 1/2), [1/2, 1), rest}` of `EuclideanSpace ℝ (Fin 1)`, as the fibres of
`doublingCellIndex`. -/
noncomputable def doublingIntervalPartition : MeasurePartition intervalMeasure (Fin 3) where
  cells i := doublingCellIndex ⁻¹' {i}
  measurable i := measurable_doublingCellIndex (measurableSet_singleton i)
  aedisjoint i j hij := (Disjoint.preimage _ (Set.disjoint_singleton.2 hij)).aedisjoint
  cover := by ext v; simp

/-- The cells of `doublingIntervalPartition` are the fibres of `doublingCellIndex`. -/
lemma doublingIntervalPartition_cells (i : Fin 3) :
    doublingIntervalPartition.cells i = doublingCellIndex ⁻¹' {i} := rfl

/-- `emb` commutes with subtraction. -/
lemma emb_sub (a b : ℝ) : emb (a - b) = emb a - emb b := by
  ext i; simp

/-- The matrix `doublingGen = (2)` acts on `EuclideanSpace ℝ (Fin 1)` as multiplication by `2`. -/
lemma toEuclideanCLM_doublingGen_apply (v : EuclideanSpace ℝ (Fin 1)) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) doublingGen v = emb (2 * v 0) := by
  have hlift : WithLp.ofLp (Matrix.toEuclideanCLM (𝕜 := ℝ) doublingGen v)
      = doublingGen *ᵥ WithLp.ofLp v := Matrix.ofLp_toEuclideanCLM doublingGen v
  rw [← emb_coord (Matrix.toEuclideanCLM (𝕜 := ℝ) doublingGen v)]
  congr 1
  change (WithLp.ofLp (Matrix.toEuclideanCLM (𝕜 := ℝ) doublingGen v) : Fin 1 → ℝ) 0 = _
  rw [congrFun hlift 0]
  simp [Matrix.mulVec, dotProduct, doublingGen]

/-- On `[0, 1/2)` the doubling map is `v ↦ 2v`. -/
lemma doublingInterval_of_mem_left {v : EuclideanSpace ℝ (Fin 1)}
    (h : v 0 ∈ Ico (0 : ℝ) (1 / 2)) : doublingInterval v = emb (2 * v 0) := by
  rw [doublingInterval, Int.fract_eq_self.2 ⟨by linarith [h.1], by linarith [h.2]⟩]

/-- On `[1/2, 1)` the doubling map is `v ↦ 2v - 1`. -/
lemma doublingInterval_of_mem_right {v : EuclideanSpace ℝ (Fin 1)}
    (h : v 0 ∈ Ico (1 / 2 : ℝ) 1) : doublingInterval v = emb (2 * v 0 - 1) := by
  have hf : Int.fract (2 * v 0) = 2 * v 0 - 1 :=
    Int.fract_eq_iff.2 ⟨by linarith [h.1], by linarith [h.2], 1, by push_cast; ring⟩
  rw [doublingInterval, hf]

/-- `emb : ℝ → EuclideanSpace ℝ (Fin 1)` is injective. -/
lemma emb_injective : Injective emb := fun a b h => by
  simpa using congrArg (fun u : EuclideanSpace ℝ (Fin 1) => u 0) h

/-- The partition `{[0, 1/2), [1/2, 1), rest}` is a piecewise differentiable injectivity partition
for the doubling map, with the constant derivative `doublingGen = (2)` and `U = [0, 1)`. -/
theorem isPiecewiseDiffPartition_doublingInterval :
    IsPiecewiseDiffPartition intervalMeasure doublingInterval
      (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) ((fun _ => doublingGen) x)) unitIco
      doublingIntervalPartition where
  measurableSet := measurableSet_unitIco
  ae_mem := ae_restrict_mem measurableSet_unitIco
  injOn i := by
    fin_cases i
    · intro v hv w hw h
      have hv0 := (doublingCellIndex_eq_zero_iff v).1 hv.1
      have hw0 := (doublingCellIndex_eq_zero_iff w).1 hw.1
      rw [doublingInterval_of_mem_left hv0, doublingInterval_of_mem_left hw0] at h
      have h' : v 0 = w 0 := by have := emb_injective h; linarith
      rw [← emb_coord v, ← emb_coord w, h']
    · intro v hv w hw h
      have hv1 := (doublingCellIndex_eq_one_iff v).1 hv.1
      have hw1 := (doublingCellIndex_eq_one_iff w).1 hw.1
      rw [doublingInterval_of_mem_right hv1, doublingInterval_of_mem_right hw1] at h
      have h' : v 0 = w 0 := by have := emb_injective h; linarith
      rw [← emb_coord v, ← emb_coord w, h']
    · intro v hv
      exact absurd hv.2 ((doublingCellIndex_eq_two_iff v).1 hv.1)
  hasFDerivWithinAt i x hx := by
    change HasFDerivWithinAt doublingInterval (Matrix.toEuclideanCLM (𝕜 := ℝ) doublingGen) _ x
    fin_cases i
    · have hEq : EqOn doublingInterval (Matrix.toEuclideanCLM (𝕜 := ℝ) doublingGen)
          (doublingIntervalPartition.cells 0 ∩ unitIco) := fun y hy => by
        rw [doublingInterval_of_mem_left ((doublingCellIndex_eq_zero_iff y).1 hy.1),
          toEuclideanCLM_doublingGen_apply]
      exact (Matrix.toEuclideanCLM (𝕜 := ℝ) doublingGen).hasFDerivAt.hasFDerivWithinAt.congr
        hEq (hEq hx)
    · have hEq : EqOn doublingInterval
          (fun y => Matrix.toEuclideanCLM (𝕜 := ℝ) doublingGen y - emb 1)
          (doublingIntervalPartition.cells 1 ∩ unitIco) := fun y hy => by
        rw [doublingInterval_of_mem_right ((doublingCellIndex_eq_one_iff y).1 hy.1)]
        change _ = Matrix.toEuclideanCLM (𝕜 := ℝ) doublingGen y - emb 1
        rw [toEuclideanCLM_doublingGen_apply, ← emb_sub]
      exact ((Matrix.toEuclideanCLM (𝕜 := ℝ) doublingGen).hasFDerivAt.sub_const
        (emb 1)).hasFDerivWithinAt.congr hEq (hEq hx)
    · exact absurd hx.2 ((doublingCellIndex_eq_two_iff x).1 hx.1)

/-- The partition `{[0, 1/2), [1/2, 1), rest}` generates mod 0 for the doubling map: it pulls back
under `circleSection` to the binary generator of the circle doubling map. -/
theorem isGeneratingMod0_doublingInterval :
    IsGeneratingMod0 intervalMeasure doublingInterval doublingIntervalPartition := by
  refine isGeneratingMod0_of_semiconj measurePreserving_circleSection measurable_doublingInterval
    semiconj_circleSection doublingIntervalPartition binPartition binPartition_isGenerating ?_
  intro j
  fin_cases j
  · refine ⟨0, ?_⟩
    ext y
    simp only [binPartition_cells, doublingIntervalPartition_cells, mem_preimage,
      mem_singleton_iff]
    rw [mem_binCell_iff, doublingCellIndex_eq_zero_iff, circleSection_eq_emb, emb_apply]
    simp [binLift]
  · refine ⟨1, ?_⟩
    ext y
    simp only [binPartition_cells, doublingIntervalPartition_cells, mem_preimage,
      mem_singleton_iff]
    rw [mem_binCell_iff, doublingCellIndex_eq_one_iff, circleSection_eq_emb, emb_apply]
    simp [binLift]

/-- The derivative matrix `doublingGen = (2)` expands every vector by the factor `2`. -/
lemma two_mul_norm_le_toEuclideanCLM_doublingGen (v : EuclideanSpace ℝ (Fin 1)) :
    2 * ‖v‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) doublingGen v‖ := by
  rw [toEuclideanCLM_doublingGen_apply, norm_emb, abs_mul, abs_two]
  conv_lhs => rw [← emb_coord v, norm_emb]

/-! ### Pesin's formula for the interval doubling map -/

/-- **Pesin's formula for the doubling map of the unit interval**, as an instance of
`ErgodicTheory.pesin_formula_expanding`: for `x ↦ 2x mod 1` with Lebesgue measure on `[0, 1)` and
the constant derivative matrix `(2)` on the pieces `[0, 1/2)`, `[1/2, 1)`,
`h(T) = ∑ λ⁺ = ∫ log |det (2)| dμ`. -/
theorem pesin_formula_doublingInterval :
    ksEntropy ergodic_doublingInterval.toMeasurePreserving
        = ((sumPosExp ergodic_doublingInterval (const_det_ne_zero doublingGen_det_ne_zero)
            (const_measurable doublingGen) (const_integrableLogNorm doublingGen)
            (const_integrableLogNorm_inv doublingGen) : ℝ) : EReal) ∧
      sumPosExp ergodic_doublingInterval (const_det_ne_zero doublingGen_det_ne_zero)
          (const_measurable doublingGen) (const_integrableLogNorm doublingGen)
          (const_integrableLogNorm_inv doublingGen)
        = ∫ _, Real.log |doublingGen.det| ∂intervalMeasure :=
  pesin_formula_expanding ergodic_doublingInterval intervalMeasure_ac _ _ _ _
    isPiecewiseDiffPartition_doublingInterval isGeneratingMod0_doublingInterval one_lt_two
    (Filter.Eventually.of_forall fun _ => two_mul_norm_le_toEuclideanCLM_doublingGen)
    integrable_log_rnDeriv_intervalMeasure

/-- **The Kolmogorov–Sinai entropy of the doubling map of the unit interval is `log 2`**, obtained
from `pesin_formula_doublingInterval` and `det doublingGen = 2`. -/
theorem ksEntropy_doublingInterval :
    ksEntropy ergodic_doublingInterval.toMeasurePreserving = ((Real.log 2 : ℝ) : EReal) := by
  rw [pesin_formula_doublingInterval.1, pesin_formula_doublingInterval.2, det_doublingGen,
    abs_of_pos two_pos, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one,
    one_smul]

end ErgodicTheory.Examples.Rokhlin
