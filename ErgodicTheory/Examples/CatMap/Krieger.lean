/-
Copyright (c) 2026 Marcel Morgenstern. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcel Morgenstern
-/
module

public import ErgodicTheory.Examples.CatMap.Entropy
public import ErgodicTheory.Krieger.GeneratorEntropy

/-!
# A three-cell generator for the Arnold cat map

The Arnold cat map `catTorus` is an ergodic automorphism of the two-torus with Kolmogorov–Sinai
entropy `log((3 + √5)/2) < log 3` (`catTorus_ksEntropy_eq`). Haar measure on the torus has no atoms,
so Krieger's finite generator theorem (`krieger_finite_generator_of_nullSingleton`) applies with
`k = 3`: the cat map has a two-sided generator mod 0 with three cells. The Adler–Weiss Markov
partition `catAWPartition` used to compute the entropy has six cells.

## Main results

* `ErgodicTheory.CatMapToral.catTorus_ksEntropy_lt_log_three`: `h(catTorus) < log 3`.
* `ErgodicTheory.CatMapToral.exists_isGeneratingTwoSidedMod0_fin_three`: the cat map has a
  three-cell two-sided generator mod 0, which computes its entropy.
-/

@[expose] public section

open MeasureTheory

noncomputable section

/-- The normalised circle measure, matching the cat-map modules. -/
noncomputable local instance instMeasureSpaceUnitAddCircleCatKrieger :
    MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance instIsAddHaarMeasureVolume_catKrieger :
    Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

local instance instIsProbabilityMeasureVolume_catKrieger :
    IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

local instance instNullSingletonClassVolume_catKrieger :
    NullSingletonClass (volume : Measure UnitAddCircle) :=
  inferInstanceAs (NullSingletonClass AddCircle.haarAddCircle)

namespace ErgodicTheory.CatMapToral

/-- The entropy of the cat map is less than `log 3`, since `(3 + √5)/2 < 3`. -/
theorem catTorus_ksEntropy_lt_log_three :
    Entropy.ksEntropy measurePreserving_catTorusEquiv < ((Real.log (3 : ℕ) : ℝ) : EReal) := by
  have h5 : Real.sqrt 5 < 3 := by
    rw [show (3 : ℝ) = Real.sqrt 9 by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hpos : 0 < (3 + Real.sqrt 5) / 2 := by positivity
  change Entropy.ksEntropy measurePreserving_catTorus < _
  rw [catTorus_ksEntropy_eq, EReal.coe_lt_coe_iff, Nat.cast_ofNat]
  exact Real.log_lt_log hpos (by linarith)

/-- **A three-cell generator for the cat map.** The cat map has a two-sided generator mod 0 with
three cells, and its entropy is the entropy relative to that generator. This is Krieger's finite
generator theorem applied to `catTorusEquiv` with `k = 3`. -/
theorem exists_isGeneratingTwoSidedMod0_fin_three :
    ∃ P : Entropy.MeasurePartition (volume : Measure T2) (Fin 3),
      Krieger.IsGeneratingTwoSidedMod0 catTorusEquiv P ∧
        Entropy.ksEntropy measurePreserving_catTorusEquiv =
          ((Entropy.ksEntropyPartition measurePreserving_catTorusEquiv P : ℝ) : EReal) := by
  have herg : Ergodic (catTorusEquiv : T2 → T2) volume := ergodic_catTorus
  obtain ⟨P, hP, hent, -⟩ := Krieger.krieger_finite_generator_entropy
    measurePreserving_catTorusEquiv herg
    (Krieger.aperiodic_of_ergodic measurePreserving_catTorusEquiv herg)
    catTorus_ksEntropy_lt_log_three
  exact ⟨P, hP, hent⟩

end ErgodicTheory.CatMapToral

end
