/-
Copyright (c) 2026 Marcel Morgenstern. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcel Morgenstern
-/
import ErgodicTheory.Smooth.Pesin.ManeLowerBound
import ErgodicTheory.Entropy.Ruelle.MargulisRuelleSharp

/-!
# Pesin's entropy formula `h_μ(T) = ∫ ∑ λᵢ⁺ dμ` (absolutely continuous case)

For a `C¹` self-map `T` of `EuclideanSpace ℝ (Fin d)` and an ergodic invariant probability measure
`μ` that is supported on a compact set and absolutely continuous with respect to Lebesgue measure,
Pesin's entropy formula

`h_μ(T) = ∑ᵢ λᵢ⁺ = ∫ (∑ᵢ λᵢ⁺) dμ`

holds provided the Lyapunov spectrum is nonnegative (the last equality because the spectrum is
ergodic, so the integrand is a.e. the constant `sumPosExp`).

It is assembled by `le_antisymm` from two theorems:

* **`≤` (Margulis–Ruelle).** `h_μ(T) ≤ ∑ λᵢ⁺` is
  `ErgodicTheory.margulisRuelle_of_ae_eq_derivativeCocycle`, proved for every ergodic invariant
  measure supported on a compact set; it needs `T ∈ C¹` and no absolute continuity.
* **`≥` (Rokhlin).** `∑ λᵢ⁺ ≤ h_μ(T)` is `ErgodicTheory.sumPosExp_le_ksEntropy_of_ae_eq`:
  Rokhlin's inequality `∫ log|det DT| dμ ≤ h_μ(T)` for `μ ≪ volume` with a finite partition into
  injectivity domains, combined with `∑ λᵢ = ∫ log|det DT| dμ` and the nonnegativity of the
  spectrum (`hspec`). For a mixed spectrum, Rokhlin's inequality only gives `∑ λᵢ ≤ h_μ(T)`; the
  general reverse inequality needs the Ledrappier–Young theory of conditional measures on unstable
  manifolds, which is not formalized here.

The Lyapunov exponents are those of a measurable invertible matrix cocycle `A` that agrees with the
derivative matrix `μ`-almost everywhere (`pesin_entropy_formula_of_ae_eq`), so `T` may have critical
points on a `μ`-null set. When `det DT ≠ 0` everywhere one may take `A = derivativeCocycle T`
(`pesin_entropy_formula_spectral`, `pesin_entropy_formula`).

## Instances

The hypotheses of `pesin_entropy_formula_of_ae_eq` are met by the Chebyshev map `x ↦ 2x² - 1` with
the arcsine law: `ErgodicTheory.Examples.Chebyshev.pesin_formula_cheb` derives
`h_μ(T) = ∑ λᵢ⁺ = log 2` from it. Allowing critical points is essential here: in dimension `1` a
`C¹` map with `T' ≠ 0` everywhere is monotone, and a monotone map has no absolutely continuous
ergodic invariant probability measure, so the everywhere-nonsingular forms can only be instantiated
for `d ≥ 2`.

## Main results

* `ErgodicTheory.pesin_entropy_formula_of_ae_eq` — Pesin's formula for a cocycle agreeing with the
  derivative almost everywhere.
* `ErgodicTheory.pesin_entropy_formula_spectral` — Pesin's formula, spectral form
  `h_μ(T) = (∑_i λ_i⁺ : EReal)`, for the derivative cocycle.
* `ErgodicTheory.pesin_entropy_formula` — Pesin's formula, integral form
  `h_μ(T) = (∫ χ dμ : EReal)`.

## References

* V. A. Rokhlin, *Lectures on the entropy theory of measure-preserving transformations*, Russian
  Math. Surveys **22** (1967), no. 5, 1–52, §9.
* Ya. B. Pesin, *Characteristic Lyapunov exponents and smooth ergodic theory*, Russian Math.
  Surveys **32** (1977) 55–114.
* D. Ruelle, *An inequality for the entropy of differentiable maps*, Bol. Soc. Bras. Mat. **9**
  (1978) 83–87.
* R. Mañé, *A proof of Pesin's formula*, Ergodic Theory Dynam. Systems **1** (1981) 95–102.
* F. Ledrappier, L.-S. Young, *The metric entropy of diffeomorphisms I*, Ann. of Math. **122**
  (1985) 509–539.
-/

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace ErgodicTheory

open ErgodicTheory.Entropy

variable {d : ℕ} [NeZero d]

section General

variable {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    {T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {m : ℕ} (hT : Ergodic T μ)
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} (hA : ∀ x, (A x).det ≠ 0)
    (hAm : Measurable A) (hint : IntegrableLogNorm A μ)
    (hint' : IntegrableLogNorm (fun x => (A x)⁻¹) μ)

include hA hint hint' in
/-- **Pesin's entropy formula for a cocycle agreeing a.e. with the derivative.**
`h_μ(T) = ∑_i λ_i⁺`.

Let `T` be a `C¹` self-map of `EuclideanSpace ℝ (Fin d)` and `μ` an ergodic `T`-invariant
probability measure such that

* `μ Kᶜ = 0` for a compact set `K`,
* `μ ≪ volume` (`hSRB`) with integrable `log` density (`hlogρ`),
* `T` is injective on each cell of a finite measurable partition `ξ` (`hξ`),

and let `A` be a measurable invertible matrix cocycle with log-integrable `‖A‖` and `‖A⁻¹‖` that
agrees with the derivative matrix `μ`-almost everywhere (`hAT`; so `T` may have critical points on
a `μ`-null set). If the Lyapunov spectrum of `A` is nonnegative (`hspec`), then the
Kolmogorov–Sinai entropy equals the sum of the positive Lyapunov exponents. -/
theorem pesin_entropy_formula_of_ae_eq (hT1 : ContDiff ℝ 1 T)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) (hμK : μ Kᶜ = 0)
    (hAT : ∀ᵐ x ∂μ, A x = derivativeCocycle T x) (hSRB : SRBProperty T μ)
    {ξ : Entropy.MeasurePartition μ (Fin m)} [Nonempty (Fin m)]
    (hξ : IsInjectivityPartition μ T ξ)
    (hspec : ∀ i, 0 ≤ exponents hT hA hAm hint hint' i)
    (hlogρ : Integrable (fun x => Real.log ((μ.rnDeriv volume) x).toReal) μ) :
    Entropy.ksEntropy hT.toMeasurePreserving = ((sumPosExp hT hA hAm hint hint' : ℝ) : EReal) :=
  le_antisymm
    (margulisRuelle_of_ae_eq_derivativeCocycle hT hT1 hK hμK hA hAm hint hint' hAT)
    (sumPosExp_le_ksEntropy_of_ae_eq hT hA hAm hint hint' hAT (hT1.differentiable one_ne_zero)
      hSRB hξ hspec hlogρ)

end General

section Pesin

variable {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    {T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {m : ℕ} (hT : Ergodic T μ)
    (hdet : ∀ x, (derivativeCocycle T x).det ≠ 0)
    (hint : IntegrableLogNorm (derivativeCocycle T) μ)
    (hint' : IntegrableLogNorm (fun x => (derivativeCocycle T x)⁻¹) μ)

/-- **Pesin's entropy formula, spectral form.** `h_μ(T) = ∑_i λ_i⁺`.

Let `T` be a `C¹` self-map of `EuclideanSpace ℝ (Fin d)` with everywhere invertible derivative and
`μ` an ergodic `T`-invariant probability measure such that

* `μ Kᶜ = 0` for a compact set `K`,
* `μ ≪ volume` (`hSRB`) with integrable `log` density (`hlogρ`),
* `T` is injective on each cell of a finite measurable partition `ξ` (`hξ`),
* the Lyapunov spectrum of the derivative cocycle is nonnegative (`hspec`).

Then the Kolmogorov–Sinai entropy equals the sum of the positive Lyapunov exponents. This is the
special case `A = derivativeCocycle T` of `pesin_entropy_formula_of_ae_eq`. -/
theorem pesin_entropy_formula_spectral (hT1 : ContDiff ℝ 1 T)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) (hμK : μ Kᶜ = 0)
    (hSRB : SRBProperty T μ)
    {ξ : Entropy.MeasurePartition μ (Fin m)} [Nonempty (Fin m)]
    (hξ : IsInjectivityPartition μ T ξ)
    (hspec : ∀ i, 0 ≤ exponents hT hdet (measurable_derivativeCocycle T) hint hint' i)
    (hlogρ : Integrable (fun x => Real.log ((μ.rnDeriv volume) x).toReal) μ) :
    Entropy.ksEntropy hT.toMeasurePreserving
      = ((sumPosExp hT hdet (measurable_derivativeCocycle T) hint hint' : ℝ) : EReal) :=
  pesin_entropy_formula_of_ae_eq hT hdet (measurable_derivativeCocycle T) hint hint' hT1 hK hμK
    (Eventually.of_forall fun _ => rfl) hSRB hξ hspec hlogρ

/-- **Pesin's entropy formula, integral form** `h_μ(T) = ∫ ∑_i λ_i⁺ dμ`.

Under the hypotheses of `pesin_entropy_formula_spectral`, the system entropy equals the integral
of the positive-exponent-sum integrand `χ` (`UnstableJacobianRate`: `χ` is `μ`-a.e. equal to the
constant `sumPosExp`, so `∫ χ dμ = sumPosExp`). -/
theorem pesin_entropy_formula (hT1 : ContDiff ℝ 1 T)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) (hμK : μ Kᶜ = 0)
    {χ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hSRB : SRBProperty T μ) (hχ : UnstableJacobianRate hT hdet hint hint' χ)
    {ξ : Entropy.MeasurePartition μ (Fin m)} [Nonempty (Fin m)]
    (hξ : IsInjectivityPartition μ T ξ)
    (hspec : ∀ i, 0 ≤ exponents hT hdet (measurable_derivativeCocycle T) hint hint' i)
    (hlogρ : Integrable (fun x => Real.log ((μ.rnDeriv volume) x).toReal) μ) :
    Entropy.ksEntropy hT.toMeasurePreserving = ((∫ x, χ x ∂μ : ℝ) : EReal) := by
  have hbridge : (∫ x, χ x ∂μ)
      = sumPosExp hT hdet (measurable_derivativeCocycle T) hint hint' := by
    rw [integral_congr_ae hχ, integral_const, probReal_univ, one_smul]
  rw [hbridge]
  exact pesin_entropy_formula_spectral hT hdet hint hint' hT1 hK hμK hSRB hξ hspec hlogρ

end Pesin

end ErgodicTheory
