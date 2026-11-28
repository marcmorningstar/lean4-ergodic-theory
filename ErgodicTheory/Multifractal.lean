/-
Copyright (c) 2026 Marcel Morgenstern. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcel Morgenstern
-/
import ErgodicTheory.Multifractal.Defs
import ErgodicTheory.Multifractal.Degeneracy
import ErgodicTheory.Multifractal.LogConvex
import ErgodicTheory.Multifractal.Monotone
import ErgodicTheory.Multifractal.Measure
import ErgodicTheory.Multifractal.RefiningLimit
import ErgodicTheory.Multifractal.LocalDimension
import ErgodicTheory.Multifractal.HausdorffDimension
import ErgodicTheory.Multifractal.SymbolicDimension
import ErgodicTheory.Multifractal.Bernoulli.SymbolicDimension
import ErgodicTheory.Multifractal.Flow.Empirical
import ErgodicTheory.Multifractal.Flow.Partition
import ErgodicTheory.Multifractal.Bernoulli.Ergodic
import ErgodicTheory.Multifractal.Bernoulli.Entropy
import ErgodicTheory.Multifractal.Bernoulli.Dimension
import ErgodicTheory.Multifractal.Bernoulli.TwoSided.Basic
import ErgodicTheory.Multifractal.Bernoulli.TwoSided.Entropy
import ErgodicTheory.Multifractal.Bernoulli.TwoSided.Ergodic
import ErgodicTheory.Multifractal.Bernoulli.Heterogeneous
import ErgodicTheory.Multifractal.Bernoulli.Suspension.FlowEntropy
import ErgodicTheory.Multifractal.Bernoulli.Suspension.FlowErgodic
import ErgodicTheory.Multifractal.Bernoulli.Suspension.MultifractalWitness
import ErgodicTheory.Multifractal.Bernoulli.TwoSided.Generating
import ErgodicTheory.Multifractal.Bernoulli.TwoSided.SystemEntropy
import ErgodicTheory.Multifractal.Bernoulli.Suspension.TimeOneEntropy
import ErgodicTheory.Multifractal.Bernoulli.Suspension.CondEntropy
import ErgodicTheory.Multifractal.Bernoulli.TwoSided.Mixing
import ErgodicTheory.Multifractal.Bernoulli.Suspension.TimeOneErgodic
import ErgodicTheory.Multifractal.Renyi.Entropy
import ErgodicTheory.Multifractal.Renyi.Rate
import ErgodicTheory.Multifractal.Renyi.Bernoulli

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
* `ErgodicTheory.Multifractal.LogConvex` — the mathematical heart: log-convexity of `Z_q`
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

The finite-resolution core is self-contained, as are the
uniform case of the refining limit (item 6) and the absolutely-continuous case of the local
dimension (item 5). What remains the genuine frontier is the **general (singular) exact-
dimensionality** — a.e.-constancy of `d_μ` for an SRB / hyperbolic measure and the Young /
Ledrappier–Young identity `d_μ = h_μ · (1/λ₁ − …)` — together with the general non-uniform refining
limit. These need the absolute continuity of conditional measures on unstable manifolds (the
Ledrappier–Young core), the same Mathlib-absent ingredient that blocks the library's Pesin–SRB work;
the Lyapunov exponents, KS entropy, the Margulis–Ruelle inequality, and a pointwise
Birkhoff theorem are all already present in this library.
-/
