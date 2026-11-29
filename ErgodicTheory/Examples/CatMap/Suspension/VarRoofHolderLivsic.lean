/-
Copyright (c) 2026 Marcel Morgenstern. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcel Morgenstern
-/
module

public import ErgodicTheory.Livsic.Flow.HolderVarRoof
public import ErgodicTheory.Examples.CatMap.Closing
public import ErgodicTheory.Examples.CatMap.Suspension.HolderLivsic

/-!
# The classical (Hölder) Livšic theorem on a *variable-roof* Arnold cat-map suspension flow

This module applies the abstract `ErgodicTheory.livsic_holderFlow_varRoof` to a variable roof over
the cat map (the constant-roof case is
`ErgodicTheory/Examples/CatMap/Suspension/HolderLivsic.lean`). Over the Arnold cat base
`catTorus : 𝕋² → 𝕋²` we equip the suspension with the non-constant Lipschitz roof

`catVarRoof x = 2 + 4⁻¹ · ‖x 0‖`

(where `‖·‖` is the `UnitAddCircle` norm of the first coordinate, which ranges over `[0, 1/2]`): the
roof is `(1/4)`-Lipschitz, measurable, and takes values in `[2, 2 + 1/8] ⊆ [7/4, 9/4]` — in
particular value `2` at the origin (`x 0 = 0`) and `2 + 1/8` at a half-period coordinate, so it is
*not* constant. It satisfies the classical Bowen–Walters roof hypotheses (`ρmin = 7/4`,
`ρmax = 9/4`, `Cρ = 1/4`); together with the cat base-system hypotheses (diameter, Lipschitz
constant, continuity, the summed exponential closing property, a dense forward orbit), this gives
the variable-roof Hölder flow-Livšic equivalence.

## Main results

* `ErgodicTheory.CatMapToral.catVarRoof` — the non-constant Lipschitz roof, with
  `measurable_catVarRoof`, `catVarRoof_lb`/`catVarRoof_ub` (the `[7/4, 9/4]` bounds) and
  `lipschitzWith_catVarRoof`.
* `ErgodicTheory.CatMapToral.livsic_catVarRoofHolderFlow` — the variable-roof
  Hölder flow-Livšic equivalence for the cat-map suspension flow (general observable `F`).
* `ErgodicTheory.CatMapToral.isHolderFlowCoboundaryVar_zero_catVarRoof` — the zero observable is a
  variable-roof Hölder flow coboundary.

## References

* A. N. Livšic, *Cohomology of dynamical systems*, Math. USSR-Izv. **6** (1972) 1278–1301.
* R. Bowen, P. Walters, *Expansive one-parameter flows*, J. Diff. Eq. **12** (1972) 180–193.
* L. Barreira, C. Radu, C. Wolf, *Dimension of measures for suspension flows*, Dyn. Syst. **19**
  (2004) §2.1.
-/

@[expose] public section

open MeasureTheory Function Matrix
open scoped NNReal

noncomputable section

/-- Normalise the circle measure to total mass `1` (`AddCircle.haarAddCircle`), matching the
`MeasureSpace UnitAddCircle` convention of the other cat-map modules so that the ambient `volume`
here is *the same* product Haar probability measure for which `ergodic_catTorus` is stated.
(Uniquely named to avoid colliding with the identical local instances of the other modules.) -/
noncomputable local instance instMeasureSpaceUnitAddCircleVarRoofHolderLivsic :
    MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance instIsAddHaarUnitAddCircleVarRoofHolderLivsic :
    Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

local instance instIsProbabilityUnitAddCircleVarRoofHolderLivsic :
    IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

namespace ErgodicTheory.CatMapToral

open ErgodicTheory

/-! ### The non-constant Lipschitz roof -/

/-- **A non-constant Lipschitz roof over `𝕋²`.** `catVarRoof x = 2 + 4⁻¹ · ‖x 0‖`, where
`‖x 0‖ ∈ [0, 1/2]` is the `UnitAddCircle` norm of the first coordinate. Its range is
`[2, 2 + 1/8] ⊆ [7/4, 9/4]`; it is `2` at the origin and `2 + 1/8` at a half-period coordinate. -/
def catVarRoof : T2 → ℝ := fun x => 2 + 4⁻¹ * ‖x 0‖

/-- `catVarRoof` is continuous (hence measurable): a constant plus a scalar multiple of the
continuous coordinate norm `x ↦ ‖x 0‖`. -/
theorem continuous_catVarRoof : Continuous catVarRoof := by
  have h : Continuous fun x : T2 => ‖x 0‖ := (continuous_apply 0).norm
  exact continuous_const.add (continuous_const.mul h)

/-- `catVarRoof` is measurable. -/
theorem measurable_catVarRoof : Measurable catVarRoof := continuous_catVarRoof.measurable

/-- The roof lower bound `ρmin = 7/4` is positive (the `hρpos` hypothesis of the abstract
theorem). -/
theorem catVarRoof_pos : (0 : ℝ) < 7 / 4 := by norm_num

/-- **Roof lower bound.** `7/4 ≤ catVarRoof x`, since `catVarRoof x = 2 + 4⁻¹ · ‖x 0‖ ≥ 2`. -/
theorem catVarRoof_lb : ∀ x, (7 / 4 : ℝ) ≤ catVarRoof x := by
  intro x
  have h : (0 : ℝ) ≤ 4⁻¹ * ‖x 0‖ := mul_nonneg (by norm_num) (norm_nonneg _)
  simp only [catVarRoof]; linarith

/-- **Roof upper bound.** `catVarRoof x ≤ 9/4`, since `‖x 0‖ ≤ 1/2` gives
`catVarRoof x ≤ 2 + 1/8 = 17/8 ≤ 9/4`. -/
theorem catVarRoof_ub : ∀ x, catVarRoof x ≤ (9 / 4 : ℝ) := by
  intro x
  have h : ‖x 0‖ ≤ (1 : ℝ) / 2 := by
    have := (AddCircle.norm_le_half_period (1 : ℝ) one_ne_zero : ‖x 0‖ ≤ |(1 : ℝ)| / 2)
    simpa using this
  have hmul : (4 : ℝ)⁻¹ * ‖x 0‖ ≤ 4⁻¹ * (1 / 2) := mul_le_mul_of_nonneg_left h (by norm_num)
  simp only [catVarRoof]; linarith

/-- **The roof is `(1/4)`-Lipschitz.** `catVarRoof x − catVarRoof y = 4⁻¹ · (‖x 0‖ − ‖y 0‖)`, and
`|‖x 0‖ − ‖y 0‖| ≤ dist (x 0) (y 0) ≤ dist x y` (the coordinate projection is `1`-Lipschitz for the
sup metric, the norm is `1`-Lipschitz). -/
theorem lipschitzWith_catVarRoof : LipschitzWith 4⁻¹ catVarRoof := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq]
  have hsub : catVarRoof x - catVarRoof y = 4⁻¹ * (‖x 0‖ - ‖y 0‖) := by
    simp only [catVarRoof]; ring
  rw [hsub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4⁻¹)]
  have hb : |‖x 0‖ - ‖y 0‖| ≤ dist x y := by
    refine (abs_norm_sub_norm_le (x 0) (y 0)).trans ?_
    rw [← dist_eq_norm]; exact dist_le_pi_dist x y 0
  have hcoe : ((4⁻¹ : ℝ≥0) : ℝ) = (4 : ℝ)⁻¹ := by rw [NNReal.coe_inv]; norm_num
  rw [hcoe]
  exact mul_le_mul_of_nonneg_left hb (by norm_num)

/-! ### The variable-roof Hölder flow-Livšic equivalence -/

/-- **The Livšic theorem for the *variable-roof* cat-map suspension flow.**
For an `embDistVar`-`r`-Hölder flow observable `F`, `F` is a variable-roof Hölder flow
coboundary of the suspension flow over the Arnold cat map with the non-constant roof
`catVarRoof` iff every periodic Birkhoff sum of its induced base observable vanishes. The
base-system hypotheses of `livsic_holderFlow_varRoof` are verified as in the
constant-roof case (`catTorus_dist_le_one`, `lipschitzWith_catTorus`, `expClosing_catTorus`, a
dense orbit from `ergodic_catTorus`); the roof hypotheses are `catVarRoof_pos`,
`catVarRoof_lb`, `lipschitzWith_catVarRoof`. -/
theorem livsic_catVarRoofHolderFlow {CF rr : ℝ≥0} (hrr0 : 0 < rr) (hrr1 : rr ≤ 1)
    (F : SuspensionSpace catTorusEquiv measurable_catVarRoof → ℝ)
    (hF : ∀ p q, |F p - F q| ≤ (CF : ℝ) *
      embDistVar catTorusEquiv measurable_catVarRoof catVarRoof_pos catVarRoof_lb
        catTorus_dist_le_one p q ^ (rr : ℝ)) :
    IsHolderFlowCoboundaryVar catTorusEquiv measurable_catVarRoof catVarRoof_pos catVarRoof_lb
        catTorus_dist_le_one (suspensionFlowMap catTorusEquiv measurable_catVarRoof) F ↔
      HasVanishingPeriodicSums (⇑catTorusEquiv)
        (inducedBaseCocycle catTorusEquiv measurable_catVarRoof F) := by
  obtain ⟨x₀, hdense⟩ := ergodic_exists_denseRange_iterate ergodic_catTorus
  have hcoe : (⇑catTorusEquiv : T2 → T2) = catTorus := funext catTorusEquiv_apply
  have hr0' : (0 : ℝ) < (rr : ℝ) := by exact_mod_cast hrr0
  have hθα1 : θ ^ (rr : ℝ) < 1 := Real.rpow_lt_one θ_pos.le θ_lt_one hr0'
  have hK : (0 : ℝ) ≤ 2 * Cshadow ^ (rr : ℝ) / (1 - θ ^ (rr : ℝ)) :=
    div_nonneg (by nlinarith [Real.rpow_nonneg Cshadow_pos.le (rr : ℝ)]) (by linarith)
  have hcl : ExpClosing catTorus (rr : ℝ) 1 (2 * Cshadow ^ (rr : ℝ) / (1 - θ ^ (rr : ℝ))) :=
    expClosing_catTorus hr0' (by exact_mod_cast hrr1)
  refine livsic_holderFlow_varRoof catTorusEquiv measurable_catVarRoof catVarRoof_pos catVarRoof_lb
    catTorus_dist_le_one lipschitzWith_catTorus F hrr0 hrr1 hF
    lipschitzWith_catVarRoof one_pos hK ?_ (x₀ := x₀) ?_
  · rw [hcoe]; exact hcl
  · rw [hcoe]; exact hdense

/-! ### Example: the zero observable -/

/-- **The zero observable.** The zero observable is a variable-roof Hölder flow coboundary of the
cat-map suspension flow with the non-constant roof `catVarRoof`: it has vanishing induced base
observable (`∫ 0 = 0`), so `livsic_catVarRoofHolderFlow` yields a Hölder flow transfer
function. -/
theorem isHolderFlowCoboundaryVar_zero_catVarRoof :
    IsHolderFlowCoboundaryVar catTorusEquiv measurable_catVarRoof catVarRoof_pos catVarRoof_lb
      catTorus_dist_le_one (suspensionFlowMap catTorusEquiv measurable_catVarRoof)
      (fun _ => (0 : ℝ)) := by
  refine (livsic_catVarRoofHolderFlow (CF := 0) (rr := 1) one_pos le_rfl
    (fun _ => (0 : ℝ)) ?_).mpr ?_
  · intro p q; simp
  · intro n p _
    have hzero : inducedBaseCocycle catTorusEquiv measurable_catVarRoof (fun _ => (0 : ℝ))
        = fun _ => (0 : ℝ) := by
      funext x; simp [inducedBaseCocycle]
    rw [hzero]; simp [birkhoffSum]

end ErgodicTheory.CatMapToral

end
