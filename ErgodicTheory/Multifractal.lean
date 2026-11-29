/-
Copyright (c) 2026 Marcel Morgenstern. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcel Morgenstern
-/
module

public import ErgodicTheory.Multifractal.Defs
public import ErgodicTheory.Multifractal.Degeneracy
public import ErgodicTheory.Multifractal.LogConvex
public import ErgodicTheory.Multifractal.Monotone
public import ErgodicTheory.Multifractal.Measure
public import ErgodicTheory.Multifractal.RefiningLimit
public import ErgodicTheory.Multifractal.LocalDimension
public import ErgodicTheory.Multifractal.HausdorffDimension
public import ErgodicTheory.Multifractal.SymbolicDimension
public import ErgodicTheory.Multifractal.Bernoulli.SymbolicDimension
public import ErgodicTheory.Multifractal.Flow.Empirical
public import ErgodicTheory.Multifractal.Flow.Partition
public import ErgodicTheory.Multifractal.Bernoulli.Ergodic
public import ErgodicTheory.Multifractal.Bernoulli.Entropy
public import ErgodicTheory.Multifractal.Bernoulli.Dimension
public import ErgodicTheory.Multifractal.Bernoulli.TwoSided.Basic
public import ErgodicTheory.Multifractal.Bernoulli.TwoSided.Entropy
public import ErgodicTheory.Multifractal.Bernoulli.TwoSided.Ergodic
public import ErgodicTheory.Multifractal.Bernoulli.Heterogeneous
public import ErgodicTheory.Multifractal.Bernoulli.Suspension.FlowEntropy
public import ErgodicTheory.Multifractal.Bernoulli.Suspension.FlowErgodic
public import ErgodicTheory.Multifractal.Bernoulli.Suspension.RenyiDimension
public import ErgodicTheory.Multifractal.Bernoulli.TwoSided.Generating
public import ErgodicTheory.Multifractal.Bernoulli.TwoSided.SystemEntropy
public import ErgodicTheory.Multifractal.Bernoulli.Suspension.TimeOneEntropy
public import ErgodicTheory.Multifractal.Bernoulli.Suspension.CondEntropy
public import ErgodicTheory.Multifractal.Bernoulli.TwoSided.Mixing
public import ErgodicTheory.Multifractal.Bernoulli.Suspension.TimeOneErgodic
public import ErgodicTheory.Multifractal.Renyi.Entropy
public import ErgodicTheory.Multifractal.Renyi.Rate
public import ErgodicTheory.Multifractal.Renyi.Bernoulli

/-!
# Coarse-grained multifractal analysis of an invariant measure

This is the aggregator module for the **coarse-grained (finite-resolution) multifractal analysis**
of an invariant probability measure of a measure-preserving map or flow. It collects
the finite-partition core: the generalized partition function `Z_q`, the mass exponent `τ(q)`, the
Rényi / generalized dimensions `D_q` (with the `q = 1` information-dimension branch), and the
singularity spectrum `f(α)` (the Legendre transform of `τ`), together with their basic theory.

## Layout

* `ErgodicTheory.Multifractal.Defs` — the four core definitions `partitionFunction` (`Z_q`),
  `massExponent` (`τ`), `renyiDim` (`D_q`), `singularitySpectrum` (`f(α)`) on an abstract weight
  family `p : ι → ℝ`, plus elementary lemmas (`Z_1 = 1`, `τ(1) = 0`, positivity, the `0 < p i`
  guard).
* `ErgodicTheory.Multifractal.Degeneracy` — the equal-measure (uniform / monofractal) degeneracy
  `Z_q = N^{1-q}`, `D_q ≡ log N / (-log ε)`.
* `ErgodicTheory.Multifractal.LogConvex` — log-convexity of `Z_q`
  (the Hölder / cumulant-convexity argument) and concavity of `τ`.
* `ErgodicTheory.Multifractal.Monotone` — the monotonicity `D_q` is non-increasing in `q`
 , over all of `ℝ`.
* `ErgodicTheory.Multifractal.Measure` — the measure/flow layer: the same quantities for an actual
  invariant probability measure `μ` and a finite `MeasurePartition`, the `q = 1` information
  dimension as Shannon entropy `/ (-log ε)`, and the connector to a `MeasurePreservingFlow`'s
  invariant measure.
* `ErgodicTheory.Multifractal.RefiningLimit` — the degenerate (uniform / monofractal) case of the
  refining-partition limit: for a uniform family with `N = ε^{-d}` cells,
  `D_q(P_ε) = d` at every resolution, so the `ε → 0` limit is `d`.
* `ErgodicTheory.Multifractal.LocalDimension` — the pointwise local dimension
  `d_μ(x) = lim_{r→0} log μ(B(x,r)) / log r`, with the **absolutely-continuous
  case** proved: for `μ ≪` Haar on a finite-dimensional real inner-product space, `d_μ(x) = finrank`
  a.e. (exact-dimensionality in the a.c. case).

Not formalised: exact-dimensionality of singular measures (a.e.-constancy of `d_μ` for an SRB or
hyperbolic measure and the Ledrappier–Young identity `d_μ = h_μ · (1/λ₁ − …)`) and the general
non-uniform refining limit. Both need absolute continuity of conditional measures on unstable
manifolds, which is not available in Mathlib.
-/

@[expose] public section
