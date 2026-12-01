/-
Copyright (c) 2026 Marcel Morgenstern. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcel Morgenstern
-/
module

public import ErgodicTheory.Smooth.Pesin.PesinFormula

/-!
# The unstable-Jacobian growth rate

For a matrix cocycle `A` over `T`, the largest factor by which `A⁽ⁿ⁾(x)` expands the volume of a
parallelepiped of any dimension `0 ≤ k ≤ d` (the factor is `1` for `k = 0`) is the product of its
singular values that exceed `1`, with logarithm `∑ᵢ log⁺ σᵢ(A⁽ⁿ⁾(x))`. When the Oseledets
splitting exists this is, for almost every `x` and up to a subexponential factor, the Jacobian of
`A⁽ⁿ⁾(x)` along the unstable subspace. Its exponential
growth rate

`unstableJacobianGrowthRate A T x = limsup (1/n) ∑ᵢ log⁺ σᵢ(A⁽ⁿ⁾(x))`

is defined for every cocycle and every point (with the junk value of `Filter.limsup` when the
sequence is unbounded). For an ergodic system and an invertible cocycle with
`log⁺‖A‖, log⁺‖A⁻¹‖ ∈ L¹(μ)` the `limsup` is almost everywhere a limit and equals the sum of the
positive Lyapunov exponents.

## Main definitions

* `ErgodicTheory.unstableJacobianGrowthRate` — the growth rate above.

## Main results

* `ErgodicTheory.ae_tendsto_sum_posLog_singularValues` — almost everywhere,
  `(1/n) ∑ᵢ log⁺ σᵢ(A⁽ⁿ⁾(x)) → ∑ᵢ λᵢ⁺`.
* `ErgodicTheory.ae_unstableJacobianGrowthRate_eq_sumPosExp` — almost everywhere,
  `unstableJacobianGrowthRate A T x = ∑ᵢ λᵢ⁺`.
* `ErgodicTheory.unstableJacobianRate_unstableJacobianGrowthRate` — the rate of the derivative
  cocycle satisfies `UnstableJacobianRate`.
* `ErgodicTheory.pesin_entropy_formula_unstableJacobianGrowthRate` — Pesin's formula in integral
  form, `h_μ(T) = ∫ unstableJacobianGrowthRate (DT) T dμ`, under the hypotheses of
  `pesin_entropy_formula_spectral`.
* `ErgodicTheory.pesin_entropy_formula_unstableJacobianGrowthRate_of_ae_eq` — the same for a
  cocycle `A` agreeing with the derivative almost everywhere, so that `T` may have critical points
  on a null set; this covers the Chebyshev maps.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace ErgodicTheory

variable {X : Type*} [MeasurableSpace X] {d : ℕ}

/-- The exponential growth rate of the unstable Jacobian of the cocycle `A` over `T` at `x`:
`limsup (1/n) ∑ᵢ log⁺ σᵢ(A⁽ⁿ⁾(x))`, where `σᵢ` are the singular values. The sum is the logarithm of
the largest volume expansion of `A⁽ⁿ⁾(x)` over parallelepipeds of all dimensions `0 ≤ k ≤ d`. -/
noncomputable def unstableJacobianGrowthRate (A : X → Matrix (Fin d) (Fin d) ℝ) (T : X → X)
    (x : X) : ℝ :=
  limsup (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i : Fin d,
    Real.posLog ((Matrix.toEuclideanLin (cocycle A T n x)).singularValues (i : ℕ))) atTop

section Ergodic

variable [NeZero d] {μ : Measure X} {T : X → X} [IsProbabilityMeasure μ] (hT : Ergodic T μ)
    {A : X → Matrix (Fin d) (Fin d) ℝ} (hA : ∀ x, (A x).det ≠ 0) (hAmeas : Measurable A)
    (hint : IntegrableLogNorm A μ) (hint' : IntegrableLogNorm (fun x => (A x)⁻¹) μ)

omit [NeZero d] [IsProbabilityMeasure μ] in
/-- The sum of the positive Lyapunov exponents is the sum of the positive parts of all
exponents. -/
theorem sumPosExp_eq_sum_max :
    sumPosExp μ T A = ∑ i, max 0 (exponents μ T A i) := by
  rw [sumPosExp, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with h
  · exact (max_eq_right h.le).symm
  · exact (max_eq_left (not_lt.mp h)).symm

include hT hA hAmeas hint hint' in
/-- Almost everywhere, `(1/n) ∑ᵢ log⁺ σᵢ(A⁽ⁿ⁾(x))` converges to the sum of the positive Lyapunov
exponents. -/
theorem ae_tendsto_sum_posLog_singularValues :
    ∀ᵐ x ∂μ, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i : Fin d,
        Real.posLog ((Matrix.toEuclideanLin (cocycle A T n x)).singularValues (i : ℕ)))
      atTop (𝓝 (sumPosExp μ T A)) := by
  have h := ae_all_iff.2 fun i : Fin d =>
    exponents_tendsto_log_singularValue hT hA hAmeas hint hint' i
  filter_upwards [h] with x hx
  rw [sumPosExp_eq_sum_max]
  have hterm (n : ℕ) (r : ℝ) : (n : ℝ)⁻¹ * Real.posLog r = max 0 ((n : ℝ)⁻¹ * Real.log r) := by
    rw [Real.posLog_apply, mul_max_of_nonneg _ _ (inv_nonneg.2 n.cast_nonneg), mul_zero]
  simp_rw [Finset.mul_sum, hterm]
  exact tendsto_finsetSum _ fun i _ => tendsto_const_nhds.max (hx i)

include hT hA hAmeas hint hint' in
/-- Almost everywhere, the unstable-Jacobian growth rate equals the sum of the positive Lyapunov
exponents. -/
theorem ae_unstableJacobianGrowthRate_eq_sumPosExp :
    ∀ᵐ x ∂μ, unstableJacobianGrowthRate A T x = sumPosExp μ T A := by
  filter_upwards [ae_tendsto_sum_posLog_singularValues hT hA hAmeas hint hint'] with x hx
  exact hx.limsup_eq

include hT hA hAmeas hint hint' in
/-- The unstable-Jacobian growth rate integrates to the sum of the positive Lyapunov exponents. -/
theorem integral_unstableJacobianGrowthRate :
    ∫ x, unstableJacobianGrowthRate A T x ∂μ = sumPosExp μ T A := by
  rw [integral_congr_ae (ae_unstableJacobianGrowthRate_eq_sumPosExp hT hA hAmeas hint hint'),
    integral_const, probReal_univ, one_smul]

end Ergodic

section Pesin

variable [NeZero d] {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    {T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {m : ℕ} (hT : Ergodic T μ)
    (hdet : ∀ x, (derivativeCocycle T x).det ≠ 0)
    (hint : IntegrableLogNorm (derivativeCocycle T) μ)
    (hint' : IntegrableLogNorm (fun x => (derivativeCocycle T x)⁻¹) μ)

include hT hint hint' hdet in
/-- The unstable-Jacobian growth rate of the derivative cocycle satisfies
`UnstableJacobianRate`. -/
theorem unstableJacobianRate_unstableJacobianGrowthRate :
    UnstableJacobianRate μ T (unstableJacobianGrowthRate (derivativeCocycle T) T) :=
  ae_unstableJacobianGrowthRate_eq_sumPosExp hT hdet (measurable_derivativeCocycle T) hint hint'

include hT hint hint' hdet in
/-- **Pesin's entropy formula, integral form**, with the unstable-Jacobian growth rate of the
derivative cocycle as integrand: `h_μ(T) = ∫ limsup (1/n) ∑ᵢ log⁺ σᵢ(D T^[n]) dμ`, under the
hypotheses of `pesin_entropy_formula_spectral`. -/
theorem pesin_entropy_formula_unstableJacobianGrowthRate (hT1 : ContDiff ℝ 1 T)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) (hμK : μ Kᶜ = 0)
    (hSRB : SRBProperty T μ) {ξ : Entropy.MeasurePartition μ (Fin m)}
    (hξ : IsInjectivityPartition μ T ξ)
    (hspec : ∀ i, 0 ≤ exponents μ T (derivativeCocycle T) i)
    (hlogρ : Integrable (fun x => Real.log ((μ.rnDeriv volume) x).toReal) μ) :
    Entropy.ksEntropy μ T
      = ((∫ x, unstableJacobianGrowthRate (derivativeCocycle T) T x ∂μ : ℝ) : EReal) :=
  pesin_entropy_formula hT hdet hint hint' hT1 hK hμK hSRB
    (unstableJacobianRate_unstableJacobianGrowthRate hT hdet hint hint') hξ hspec hlogρ

end Pesin

section AEEq

variable [NeZero d] {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    {T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {m : ℕ} (hT : Ergodic T μ)
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} (hA : ∀ x, (A x).det ≠ 0)
    (hAm : Measurable A) (hint : IntegrableLogNorm A μ)
    (hint' : IntegrableLogNorm (fun x => (A x)⁻¹) μ)

include hT hA hAm hint hint' in
/-- **Pesin's entropy formula, integral form**, for a cocycle `A` agreeing with the derivative
almost everywhere: `h_μ(T) = ∫ limsup (1/n) ∑ᵢ log⁺ σᵢ(A⁽ⁿ⁾) dμ`, under the hypotheses of
`pesin_entropy_formula_of_ae_eq`. The map `T` may have critical points on a `μ`-null set. -/
theorem pesin_entropy_formula_unstableJacobianGrowthRate_of_ae_eq (hT1 : ContDiff ℝ 1 T)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) (hμK : μ Kᶜ = 0)
    (hAT : ∀ᵐ x ∂μ, A x = derivativeCocycle T x) (hSRB : SRBProperty T μ)
    {ξ : Entropy.MeasurePartition μ (Fin m)} (hξ : IsInjectivityPartition μ T ξ)
    (hspec : ∀ i, 0 ≤ exponents μ T A i)
    (hlogρ : Integrable (fun x => Real.log ((μ.rnDeriv volume) x).toReal) μ) :
    Entropy.ksEntropy μ T
      = ((∫ x, unstableJacobianGrowthRate A T x ∂μ : ℝ) : EReal) := by
  rw [integral_unstableJacobianGrowthRate hT hA hAm hint hint']
  exact pesin_entropy_formula_of_ae_eq hT hA hAm hint hint' hT1 hK hμK hAT hSRB hξ hspec hlogρ

end AEEq

end ErgodicTheory
