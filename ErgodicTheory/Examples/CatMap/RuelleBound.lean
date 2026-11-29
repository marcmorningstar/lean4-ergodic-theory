/-
Copyright (c) 2026 Marcel Morgenstern. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcel Morgenstern
-/
module

public import ErgodicTheory.Examples.CatMap.Toral
public import ErgodicTheory.Entropy.Ruelle.Crude

/-!
# The per-partition Ruelle bound for the Arnold cat map

This module applies the entropy bound
`ErgodicTheory.Entropy.ksEntropyPartition_le_of_atomCount_growth` to the Arnold cat map
`catTorus : 𝕋² → 𝕋²` (`ErgodicTheory/Examples/CatMap/Toral.lean`, the hyperbolic toral
automorphism with matrix `M = !![2,1;1,1]`), at the rate `log λ₊ = log((3 + √5)/2)`.

It is the cat-map analogue of the doubling-map theorem
`ErgodicTheory.doublingMap_ksEntropyPartition_le_sumPosExp`
(`ErgodicTheory/Examples/RuelleDoubling.lean`). The geometric input, the atom-count growth bound,
is a hypothesis.

## The rate

The rate `log((3 + √5)/2)` is the top Lyapunov exponent `λ₊` of the cat map:
`(3 + √5)/2` is the larger eigenvalue of `M = !![2,1;1,1]`, and
`ErgodicTheory/Examples/CatMap/DerivativeCocycle.lean` proves that the top Lyapunov
exponent of the derivative cocycle of the cat map's ℝ²-linear lift `catLift`, over the ergodic
base `catTorus`, is `log((3 + √5)/2) > 0`
(`ErgodicTheory.CatMapToral.catLift_derivativeCocycle_topExponent_pos`).

## Hypotheses

`catTorus_ksEntropyPartition_le_logLambda` is
`ErgodicTheory.Entropy.ksEntropyPartition_le_of_atomCount_growth` at the rate
`R = log((3 + √5)/2)`, over the ergodic base via
`ErgodicTheory.CatMapToral.measurePreserving_catTorus`. Its hypotheses are:

* `hC : 1 ≤ C` — the constant in the atom-count bound;
* `hgrow` — the Ruelle atom-count growth bound: the `n`-fold refinement
  `⋁ₖ₌₀ⁿ⁻¹ catTorus⁻ᵏ P` has eventually at most `C · exp(n · log λ₊)` non-empty atoms, as in
  `ErgodicTheory.Entropy.Ruelle.Crude`.

The conclusion is the per-partition bound `h(α, catTorus) ≤ log λ₊` for a *single* partition
`α`. The system entropy is computed in `ErgodicTheory.Examples.CatMap.Entropy`:
`h(catTorus) = log λ₊` (`ErgodicTheory.CatMapToral.catTorus_ksEntropy_eq`), using the Adler–Weiss
generator.

## Main results

* `ErgodicTheory.CatMapToral.log_lambda_cat_pos` — positivity of the rate: `0 < log((3 + √5)/2)`
  (hyperbolicity, `(3 + √5)/2 > 1`).
* `ErgodicTheory.CatMapToral.catTorus_ksEntropyPartition_le_logLambda` — the per-partition
  Ruelle bound `h(α, catTorus) ≤ log((3 + √5)/2) = log λ₊` for the cat map, given the
  Ruelle atom-count growth `hgrow` at rate `log λ₊`.

## References

* M. Viana, *Lectures on Lyapunov Exponents*, Cambridge Studies in Adv. Math. **145** (2014).
* Maryam Contractor, *The Pesin Entropy Formula*, UChicago REU 2023, §7.
* François Le Maître, *Notes on the Kolmogorov–Sinai theorem* (2017), §1.
-/

@[expose] public section

open MeasureTheory Filter Topology

/-- Normalise the circle measure to total mass `1` (`AddCircle.haarAddCircle`), matching the
`MeasureSpace UnitAddCircle` convention of `ErgodicTheory/Examples/CatMap/Toral.lean` so that
the ambient `volume : Measure T2` here is *the same* product Haar probability measure for which
`measurePreserving_catTorus` is stated.  (Importing `ErgodicTheory/Examples/Elementary.lean`,
which uses the default `AddCircle.measureSpace 1`, would make `volume : Measure T2` ambiguous.) -/
noncomputable local instance instMeasureSpaceUnitAddCircleCatPerPartition :
    MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance instIsAddHaarMeasureUnitAddCircleCatPerPartition :
    Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

local instance instIsProbabilityMeasureUnitAddCircleCatPerPartition :
    IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

namespace ErgodicTheory.CatMapToral

/-- **The cat-map rate is positive: `0 < log((3 + √5)/2)`.**  This is the hyperbolicity of the
Arnold cat map: the larger eigenvalue `(3 + √5)/2` of `M = !![2,1;1,1]` exceeds `1` (since
`√5 ≥ 0`), so its logarithm is positive.  It is `log λ₊`, the top Lyapunov exponent
(`catLift_derivativeCocycle_topExponent_pos`). -/
theorem log_lambda_cat_pos : 0 < Real.log ((3 + Real.sqrt 5) / 2) := by
  apply Real.log_pos
  have h5 : (0 : ℝ) ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  linarith

/-- **The per-partition Ruelle bound for the Arnold cat map.**

For any finite measurable partition `P` of the 2-torus `𝕋²` whose `n`-fold refinement
`⋁ₖ₌₀ⁿ⁻¹ catTorus⁻ᵏ P` under the cat map has eventually at most `C · exp(n · log λ₊)`
non-empty atoms (`hgrow`, with `C ≥ 1`), the Kolmogorov–Sinai entropy *relative to that single
partition* is bounded by the top Lyapunov exponent `log λ₊ = log((3 + √5)/2)`:

`h(α, catTorus) ≤ log((3 + √5)/2)`.

This is the per-partition Ruelle bound, not the system statement; the system entropy is
`ErgodicTheory.CatMapToral.catTorus_ksEntropy_eq`. The rate `log((3 + √5)/2)` is the top Lyapunov
exponent of the cat map (`ErgodicTheory.CatMapToral.catLift_derivativeCocycle_topExponent_pos`).

The atom-count growth `hgrow` is a hypothesis, as in `ErgodicTheory.Entropy.Ruelle.Crude` and in
the doubling-map theorem `ErgodicTheory.doublingMap_ksEntropyPartition_le_sumPosExp`. The proof
is `ErgodicTheory.Entropy.ksEntropyPartition_le_of_atomCount_growth`. -/
theorem catTorus_ksEntropyPartition_le_logLambda {ι : Type*} [Fintype ι]
    (P : Entropy.MeasurePartition (volume : Measure T2) ι) {C : ℝ} (hC : 1 ≤ C)
    (hgrow : ∀ᶠ n : ℕ in atTop,
      (Entropy.atomCount measurePreserving_catTorus P n : ℝ)
        ≤ C * Real.exp (n * Real.log ((3 + Real.sqrt 5) / 2))) :
    Entropy.ksEntropyPartition measurePreserving_catTorus P
      ≤ Real.log ((3 + Real.sqrt 5) / 2) :=
  Entropy.ksEntropyPartition_le_of_atomCount_growth measurePreserving_catTorus P hC hgrow

end ErgodicTheory.CatMapToral
