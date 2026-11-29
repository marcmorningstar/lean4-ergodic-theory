/-
Copyright (c) 2026 Marcel Morgenstern. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcel Morgenstern
-/
module

public import ErgodicTheory.Continuous.Suspension.TimeOne.Ergodic
public import ErgodicTheory.Multifractal.Bernoulli.TwoSided.Mixing
public import ErgodicTheory.Ergodic.EigenvalueMixing
public import Mathlib.Analysis.Real.Sqrt

/-!
# Ergodicity of the time-`1` map of the constant-irrational-roof Bernoulli suspension flow

This module proves that the time-`1` map of the constant-roof
suspension flow over the two-sided Bernoulli shift is ergodic, provided the roof height `r` is a
positive irrational.

It applies the abstract ergodicity theorem
`ErgodicTheory.ergodic_suspensionFlowMap_one_const_roof`, whose hypotheses are:

* **base ergodicity** — `ergodic_biShiftEquiv_bernZ` (ergodicity of the invertible two-sided
  Bernoulli shift);
* **spectral rigidity** — the base shift has *no nontrivial unimodular eigenfunctions*: strong
  mixing (`tendsto_measureReal_inter_preimage_iterate`) kills every eigenvalue `≠ 1` on unit
  circle (`eigenfunction_ae_zero_of_mixing`). The two are bridged by
  `coe_biShiftEquiv : ⇑biShiftEquiv = biShiftMap`, which makes the mixing lemma's `biShiftMap^[k]`
  and the eigen lemma's `f^[k]` (with `f = ⇑biShiftEquiv`) definitionally the same.

The Fourier analysis along the fibres is carried out in `ergodic_suspensionFlowMap_one_const_roof`.

## Contrast with the unit roof

For the unit roof `τ ≡ 1` the time-`1` map is *not* ergodic
(`not_ergodic_bernSuspensionFlow_one`): it merely re-bases the height and fixes the fractional
section coordinate, so the saturated half-section `{[x, s] | Int.fract s < 1/2}` is a nontrivial
invariant set. An *irrational* roof breaks this: the invariance period stays `1`, but the deck
translation now advances the fibre by the *irrational* `r`, so the fibre Fourier coefficients pick
up the unimodular twist `e^{2πi n r} ≠ 1`, which base mixing annihilates. This is the constant-roof
special-flow dichotomy of Cornfeld–Fomin–Sinai (*Ergodic Theory*, Grundlehren 245, Ch. 11): the
transform window is the *invariance period* `1`, not the roof `r`, so no lap decomposition is
needed.

The Kolmogorov–Sinai entropy of the same time-`1` map is `h(ζ^{(r)}_1) = Hnu ν / r` for every
`r > 0` (`ksEntropy_bernConstSuspension_time_one` in
`ErgodicTheory.Continuous.Entropy.Abramov`; the rational case is
`ksEntropy_bernConstSuspension_time_one_of_eq_div` in
`ErgodicTheory.Continuous.Suspension.TimeOne.Entropy`).
In particular a rational-roof time-`1` map has entropy `Hnu ν / r` but is not ergodic.

## Main results

* `ergodic_suspensionFlow_timeOne_const_irrational` — the main theorem, stated against the raw
  `suspensionFlowMap`.
* `ergodic_suspensionFlow_packaged_timeOne_const_irrational` — the same result phrased against the
  packaged `MeasurePreservingFlow` `suspensionFlow`, applied at time `1`.
* `ergodic_suspensionFlow_timeOne_sqrtTwo` — the example `r := √2` (via `irrational_sqrt_two`).
-/

@[expose] public section

open MeasureTheory

namespace ErgodicTheory

namespace Multifractal

/-- **The time-`1` map of the constant-irrational-roof Bernoulli suspension flow is ergodic.**
For the invertible two-sided Bernoulli shift `biShiftEquiv` with i.i.d. measure
`bernZ ν`, and any positive irrational roof height `r`, the time-`1` map
`suspensionFlowMap biShiftEquiv (τ ≡ r) 1` is ergodic for the invariant suspension probability
measure.

The proof applies the abstract theorem `ergodic_suspensionFlowMap_one_const_roof` with:
* base ergodicity `ergodic_biShiftEquiv_bernZ`;
* the *no-nontrivial-eigenfunctions* spectral input: strong mixing of the Bernoulli shift
  (`tendsto_measureReal_inter_preimage_iterate`) forces every measurable eigenfunction with a
  unimodular eigenvalue `≠ 1` to vanish a.e. (`eigenfunction_ae_zero_of_mixing`); the two are joined
  by `coe_biShiftEquiv`, making `biShiftMap^[k]` and `(⇑biShiftEquiv)^[k]` definitionally equal.

Contrast the unit roof, whose time-`1` map is *not* ergodic
(`not_ergodic_bernSuspensionFlow_one`). See Cornfeld–Fomin–Sinai, Ch. 11 (special flows): the
fibre-Fourier transform window is the invariance period `1`, not the roof `r`. -/
theorem ergodic_suspensionFlow_timeOne_const_irrational
    {α₀ : Type*} [MeasurableSpace α₀]
    (ν : Measure α₀) [IsProbabilityMeasure ν] {r : ℝ} (hr0 : 0 < r) (hr : Irrational r) :
    Ergodic (suspensionFlowMap (biShiftEquiv (α₀ := α₀))
        (measurable_const : Measurable (fun _ : BiShift α₀ => r)) 1)
      (suspensionMeasure (biShiftEquiv (α₀ := α₀))
        (measurable_const : Measurable (fun _ : BiShift α₀ => r)) (bernZ ν)) := by
  refine ergodic_suspensionFlowMap_one_const_roof (biShiftEquiv (α₀ := α₀)) hr0 hr
    (measurePreserving_biShiftEquiv_bernZ ν) (ergodic_biShiftEquiv_bernZ ν) ?_
  -- Spectral rigidity: no nontrivial unimodular eigenfunctions, from base mixing.
  intro g l hg heig hl hl1
  refine eigenfunction_ae_zero_of_mixing
    (f := (⇑(biShiftEquiv (α₀ := α₀)) : BiShift α₀ → BiShift α₀)) ?_
    hg heig hl hl1
  -- The mixing input; `⇑biShiftEquiv` and `biShiftMap` are defeq (`coe_biShiftEquiv`).
  intro A hA
  exact tendsto_measureReal_inter_preimage_iterate ν hA hA

/-- **Packaged form** of `ergodic_suspensionFlow_timeOne_const_irrational`: the same ergodicity of
the time-`1` map, phrased against the bundled `MeasurePreservingFlow`
`suspensionFlow biShiftEquiv (τ ≡ r) …` applied at time `1`. This is definitionally the raw
`suspensionFlowMap` statement, since the flow's `CoeFun` is its `toFun` field. -/
theorem ergodic_suspensionFlow_packaged_timeOne_const_irrational
    {α₀ : Type*} [MeasurableSpace α₀]
    (ν : Measure α₀) [IsProbabilityMeasure ν] {r : ℝ} (hr0 : 0 < r) (hr : Irrational r) :
    Ergodic
      ((suspensionFlow (T := biShiftEquiv (α₀ := α₀))
          (τ := fun _ => r) measurable_const
          (measurePreserving_biShiftEquiv_bernZ ν)
          (c := r) (fun _ => le_rfl) hr0) 1)
      (suspensionMeasure (biShiftEquiv (α₀ := α₀))
        (τ := fun _ => r) measurable_const (bernZ ν)) :=
  ergodic_suspensionFlow_timeOne_const_irrational ν hr0 hr

/-- **Example** for `ergodic_suspensionFlow_timeOne_const_irrational`: the
irrational roof `r := √2` (via `irrational_sqrt_two`) yields an ergodic time-`1` map. -/
theorem ergodic_suspensionFlow_timeOne_sqrtTwo
    {α₀ : Type*} [MeasurableSpace α₀]
    (ν : Measure α₀) [IsProbabilityMeasure ν] :
    Ergodic (suspensionFlowMap (biShiftEquiv (α₀ := α₀))
        (measurable_const : Measurable (fun _ : BiShift α₀ => Real.sqrt 2)) 1)
      (suspensionMeasure (biShiftEquiv (α₀ := α₀))
        (measurable_const : Measurable (fun _ : BiShift α₀ => Real.sqrt 2)) (bernZ ν)) :=
  ergodic_suspensionFlow_timeOne_const_irrational ν
    (Real.sqrt_pos.mpr (by norm_num)) irrational_sqrt_two

end Multifractal

end ErgodicTheory
