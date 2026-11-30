/-
Copyright (c) 2026 Marcel Morgenstern. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcel Morgenstern
-/
module

public import ErgodicTheory.Entropy.Ruelle.MargulisRuelleSharp

/-!
# Pesin's entropy formula: SRB hypothesis (volume case)

This file sets up the hypotheses for Pesin's entropy formula `h_μ(T) = ∑_i λ_i⁺`, the converse of
the Margulis–Ruelle inequality `h_μ(T) ≤ ∑_i λ_i⁺` (`ErgodicTheory.margulisRuelle_sharp`). The
proof is split over three files:

```
  SRBData          (this file)  — the SRB hypothesis and the unstable-Jacobian rate
  ManeLowerBound                — Rokhlin's inequality ⇒ ∑ λ⁺ ≤ h_μ(T)
  PesinFormula                  — h_μ(T) = ∑ λ⁺ = ∫ ∑ λ⁺ dμ
```

## Implementation notes

Pesin's formula holds exactly for SRB measures: those whose conditional measures on unstable
manifolds are absolutely continuous with respect to leaf volume (Ledrappier–Strelcyn–Young). Stating
this in general requires the Pesin unstable-manifold theorem, the disintegration of `μ` along the
unstable foliation and leaf volume, none of which are available in Mathlib.

We treat the *volume case*, in which the whole space is a single unstable leaf, so that the SRB
condition becomes `μ ≪ volume`. This is a proper restriction: an SRB measure on a fractal attractor
is typically singular with respect to ambient volume.

## Main definitions

* `ErgodicTheory.SRBProperty` — the volume-case SRB property `μ ≪ volume`.
* `ErgodicTheory.UnstableJacobianRate` — the Pesin integrand `χ` is `μ`-a.e. equal to the
  a.e.-constant positive-exponent sum `sumPosExp`, so `∫ χ dμ = sumPosExp`.

## References

* V. A. Rokhlin, *Lectures on the entropy theory of measure-preserving transformations*, Russian
  Math. Surveys **22** (1967), no. 5, 1–52, §9.
* Ya. B. Pesin, *Characteristic Lyapunov exponents and smooth ergodic theory*, Russian Math.
  Surveys **32** (1977) 55–114.
* F. Ledrappier, J.-M. Strelcyn, *A proof of the estimation from below in Pesin's entropy formula*,
  Ergodic Theory Dynam. Systems **2** (1982) 203–219.
* F. Ledrappier, L.-S. Young, *The metric entropy of diffeomorphisms I*, Ann. of Math. **122**
  (1985) 509–539.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace ErgodicTheory

variable {d : ℕ}

/-! ## The SRB property (volume case) -/

/-- **The SRB property, volume case.** `μ` is absolutely continuous with respect to ambient
Lebesgue volume, `μ ≪ volume`.

This is the Ledrappier–Strelcyn–Young SRB condition (absolute continuity of the conditional
measures of `μ` on unstable manifolds) in the case where the whole space is a single unstable leaf,
so that leaf volume is ambient volume. -/
structure SRBProperty (T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (μ : Measure (EuclideanSpace ℝ (Fin d))) : Prop where
  /-- The measure is absolutely continuous with respect to ambient Lebesgue volume. -/
  absolutelyContinuous : μ ≪ volume

/-- Lebesgue measure satisfies `SRBProperty`; a Dirac mass does not. -/
example : SRBProperty (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) volume :=
  ⟨Measure.AbsolutelyContinuous.rfl⟩

/-! ## The unstable-Jacobian bridge object -/

section Bridge

variable [NeZero d]

/-- **The unstable-Jacobian growth rate.**

For an ergodic differentiable self-map `T` of `EuclideanSpace ℝ (Fin d)` with nonsingular,
log-integrable derivative cocycle, `UnstableJacobianRate hT hdet hint hint' χ` states that `χ` is
`μ`-a.e. equal to the positive-exponent sum `∑_i λ_i⁺ = sumPosExp`.

In Pesin theory `χ(x)` is the growth rate of the unstable Jacobian `log|det (D_x T^[n])|Eᵘ(x)|`,
which is a.e. equal to `∑_i λ_i⁺`; this predicate records only the resulting a.e. identity. It is
used to state the integral form `pesin_entropy_formula`, `h_μ(T) = ∫ χ dμ`, since a probability
measure integrates the a.e.-constant `χ` to `sumPosExp`.

The predicate is satisfied by `unstableJacobianGrowthRate (derivativeCocycle T) T`, the growth
rate of the volume expansion `∑ᵢ log⁺ σᵢ(D T^[n])`
(`unstableJacobianRate_unstableJacobianGrowthRate` in
`ErgodicTheory.Smooth.Pesin.UnstableJacobian`). -/
def UnstableJacobianRate {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    {T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hT : Ergodic T μ)
    (hdet : ∀ x, (derivativeCocycle T x).det ≠ 0)
    (hint : IntegrableLogNorm (derivativeCocycle T) μ)
    (hint' : IntegrableLogNorm (fun x => (derivativeCocycle T x)⁻¹) μ)
    (χ : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ᵐ x ∂μ, χ x = sumPosExp hT hdet (measurable_derivativeCocycle T) hint hint'

end Bridge

end ErgodicTheory
