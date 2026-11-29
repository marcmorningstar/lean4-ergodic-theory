/-
Copyright (c) 2026 Marcel Morgenstern. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcel Morgenstern
-/
module

public import ErgodicTheory.Continuous.Suspension.Livsic.PeriodicObstruction
public import ErgodicTheory.Examples.CatMap.Suspension.Flow
public import ErgodicTheory.Examples.CatMap.Closing

/-!
# The constant `1` is not a flow coboundary of the cat-map suspension flow

This module gives an example for the periodic-orbit obstruction of the
flow-Livšic theory (`ErgodicTheory.Continuous.Suspension.Livsic.PeriodicObstruction`): the constant
observable `1` is *not* a flow coboundary of the suspension (special) flow over the Arnold
cat map `catTorus : 𝕋² → 𝕋²` under the unit roof `τ ≡ 1`.

The relevant periodic orbit is the fixed point `0` of the cat map (`catTorus_zero_fixed`): its base
period is `1`, so the induced base observable summed around it is the single lap integral
`∫₀^{τ 0} 1 ds = catRoof 0 = 1 ≠ 0`. By the obstruction
`ErgodicTheory.not_isFlowCoboundary_suspensionFlow_of_inducedPeriodicSum_ne_zero` there is no
transfer function.

## Main results

* `ErgodicTheory.CatMapToral.const_one_not_isFlowCoboundary_catSuspension` — the constant observable
  `1` is not a flow coboundary of the cat-map suspension flow.
-/

@[expose] public section

open Function MeasureTheory

/-- Normalise the circle measure to total mass `1` (`AddCircle.haarAddCircle`), matching the
`MeasureSpace UnitAddCircle` convention of `ErgodicTheory/Examples/CatMap/Toral.lean` so that the
ambient `volume : Measure T2` here is *the same* product Haar probability measure for which
`measurePreserving_catTorusEquiv` is stated. (Uniquely named to avoid colliding with the identical
local instances of the other cat-map modules.) -/
noncomputable local instance instMeasureSpaceUnitAddCircleFlowCob :
    MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance instIsAddHaarUnitAddCircleFlowCob :
    Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

local instance instIsProbabilityUnitAddCircleFlowCob :
    IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

namespace ErgodicTheory.CatMapToral

/-- **The constant `1` is not a flow coboundary.** The constant observable `1` is *not* a flow
coboundary of the suspension (special) flow over the Arnold cat map under the unit roof. Its induced
base observable summed around the period-`1` fixed point `0` of `catTorus` is the single lap
integral `∫₀^{catRoof 0} 1 ds = catRoof 0 = 1 ≠ 0`, so by the obstruction
`not_isFlowCoboundary_suspensionFlow_of_inducedPeriodicSum_ne_zero` there is no transfer
function. -/
theorem const_one_not_isFlowCoboundary_catSuspension :
    ¬ IsFlowCoboundary (⇑(suspensionFlow catTorusEquiv measurable_catRoof
        measurePreserving_catTorusEquiv catRoof_ge_one one_pos)) (fun _ => (1 : ℝ)) := by
  refine not_isFlowCoboundary_suspensionFlow_of_inducedPeriodicSum_ne_zero
    catTorusEquiv measurable_catRoof measurePreserving_catTorusEquiv catRoof_ge_one one_pos
    (n := 1) (p := 0) ?_ (fun _ => (1 : ℝ)) ?_
  · -- `0` is a period-`1` point of the cat map.
    rw [Function.iterate_one, catTorusEquiv_apply]
    exact catTorus_zero_fixed
  · -- The period-`1` induced sum is the single lap integral `∫₀^{catRoof 0} 1 = catRoof 0 = 1 ≠ 0`.
    have hone : birkhoffSum (⇑catTorusEquiv)
        (inducedBaseCocycle catTorusEquiv measurable_catRoof (fun _ => (1 : ℝ))) 1 0 = 1 := by
      rw [birkhoffSum, Finset.sum_range_one, Function.iterate_zero_apply, inducedBaseCocycle]
      simp only [catRoof, intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero]
    rw [hone]
    norm_num

end ErgodicTheory.CatMapToral
