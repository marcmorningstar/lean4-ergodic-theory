/-
Copyright (c) 2026 Marcel Morgenstern. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcel Morgenstern
-/
module

public import ErgodicTheory.Lyapunov.Extensions.Inverse
public import ErgodicTheory.Lyapunov.Extensions.DetIdentity
public import ErgodicTheory.Lyapunov.Singular.ExponentTop
public import ErgodicTheory.Cocycle.FurstenbergKestenLimit

/-!
# The bottom Lyapunov exponent and nonnegativity of the spectrum

The smallest Lyapunov exponent `λ_d` of an ergodic invertible log-integrable cocycle `A` is minus
the top exponent of the inverse matrix cocycle `n ↦ (A⁽ⁿ⁾)⁻¹`, and the latter is identified by
the Furstenberg–Kesten theorem with an infimum of integrals. Hence

`λ_d = - ⨅ n, (1/(n+1)) ∫ log ‖(A⁽ⁿ⁺¹⁾)⁻¹‖ dμ`,

and the whole spectrum is nonnegative if and only if this infimum is `≤ 0`. This turns the
spectral hypothesis "all exponents are `≥ 0`" into conditions on the cocycle itself, such as
`∫ log ‖A⁻¹‖ dμ ≤ 0` or `‖A⁻¹‖ ≤ 1` almost everywhere.

## Main results

* `ErgodicTheory.tendsto_log_norm_inv_cocycle` — `(1/n) log ‖(A⁽ⁿ⁾)⁻¹‖ → -λ_d` almost everywhere.
* `ErgodicTheory.exponents_bot_eq_neg_iInf` — `λ_d = - ⨅ n, (1/(n+1)) ∫ log ‖(A⁽ⁿ⁺¹⁾)⁻¹‖`.
* `ErgodicTheory.exponents_nonneg_iff_iInf_nonpos` — every exponent is `≥ 0` iff that infimum
  is `≤ 0`.
* `ErgodicTheory.exponents_nonneg_of_integral_logNorm_inv_cocycle_nonpos` — a single
  `n` with `∫ log ‖(A⁽ⁿ⁺¹⁾)⁻¹‖ dμ ≤ 0` suffices.
* `ErgodicTheory.exponents_nonneg_of_integral_logNorm_inv_nonpos` — the case `n = 0`:
  `∫ log ‖A⁻¹‖ dμ ≤ 0`.
* `ErgodicTheory.exponents_nonneg_of_ae_norm_inv_le_one` — `‖A⁻¹‖ ≤ 1` almost everywhere.
* `ErgodicTheory.exponents_nonneg_iff_of_dim_one` — in dimension one, the exponent is `≥ 0` iff
  `∫ log |det A| dμ ≥ 0`.
* `ErgodicTheory.sumAllExp_eq_sumPosExp_add_sumNegExp` — `∑ λᵢ = ∑ λᵢ⁺ + ∑ λᵢ⁻`.

## References

* H. Furstenberg and H. Kesten, *Products of random matrices*,
  Ann. Math. Statist. **31** (1960), 457–469.
* M. Viana, *Lectures on Lyapunov Exponents*, Cambridge Studies in Adv. Math. **145** (2014).
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator

namespace ErgodicTheory

variable {X : Type*} [MeasurableSpace X] {d : ℕ} [NeZero d]
variable {μ : Measure X} {T : X → X}
variable [IsProbabilityMeasure μ] (hT : Ergodic T μ)
    {A : X → Matrix (Fin d) (Fin d) ℝ} (hA : ∀ x, (A x).det ≠ 0) (hAmeas : Measurable A)
    (hint : IntegrableLogNorm A μ) (hint' : IntegrableLogNorm (fun x => (A x)⁻¹) μ)

/-- **The bottom exponent as a pointwise limit.** For `μ`-a.e. `x`,
`(1/n) log ‖(A⁽ⁿ⁾ x)⁻¹‖ → -λ_d`, where `λ_d = exponents … ⟨d - 1, _⟩` is the smallest Lyapunov
exponent. This is `topExponent_inv_eq_neg_bot` with the top singular value written as the operator
norm (`top_singularValue_eq_opNorm`). -/
theorem tendsto_log_norm_inv_cocycle :
    ∀ᵐ x ∂μ, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * Real.log ‖(cocycle A T n x)⁻¹‖) atTop
      (𝓝 (- exponents hT hA hAmeas hint hint'
        ⟨d - 1, Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne d)) one_pos⟩)) := by
  filter_upwards [topExponent_inv_eq_neg_bot hT hA hAmeas hint hint'] with x hx
  simpa only [top_singularValue_eq_opNorm] using hx

/-- **The bottom exponent as an infimum of integrals.** The smallest Lyapunov exponent
`λ_d = exponents … ⟨d - 1, _⟩` equals `- ⨅ n, (1/(n+1)) ∫ log ‖(A⁽ⁿ⁺¹⁾)⁻¹‖ dμ`.

Both sides are a.e. limits of `(1/n) log ‖(A⁽ⁿ⁾ x)⁻¹‖`: the left one by
`topExponent_inv_eq_neg_bot` (the top singular value is the operator norm,
`top_singularValue_eq_opNorm`), the right one by `furstenbergKesten_norm_inv_eq_iInf`. -/
theorem exponents_bot_eq_neg_iInf :
    exponents hT hA hAmeas hint hint'
        ⟨d - 1, Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne d)) one_pos⟩
      = - ⨅ n : ℕ, (∫ x, Real.log ‖(cocycle A T (n + 1) x)⁻¹‖ ∂μ) / (n + 1) := by
  obtain ⟨x, h1, h2⟩ := ((tendsto_log_norm_inv_cocycle hT hA hAmeas hint hint').and
    (furstenbergKesten_norm_inv_eq_iInf hT hA hAmeas hint hint').2).exists
  rw [← tendsto_nhds_unique h1 h2, neg_neg]

/-- **Nonnegative spectrum, characterised.** All Lyapunov exponents are `≥ 0` if and only if the
top exponent of the inverse cocycle, `⨅ n, (1/(n+1)) ∫ log ‖(A⁽ⁿ⁺¹⁾)⁻¹‖ dμ`, is `≤ 0`. -/
theorem exponents_nonneg_iff_iInf_nonpos :
    (∀ i, 0 ≤ exponents hT hA hAmeas hint hint' i)
      ↔ ⨅ n : ℕ, (∫ x, Real.log ‖(cocycle A T (n + 1) x)⁻¹‖ ∂μ) / (n + 1) ≤ 0 := by
  have hbot := exponents_bot_eq_neg_iInf hT hA hAmeas hint hint'
  constructor
  · intro h
    have := h ⟨d - 1, Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne d)) one_pos⟩
    linarith
  · intro h i
    have hle : exponents hT hA hAmeas hint hint'
          ⟨d - 1, Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne d)) one_pos⟩
        ≤ exponents hT hA hAmeas hint hint' i :=
      exponents_antitone hT hA hAmeas hint hint' (Fin.le_iff_val_le_val.2 (by simp only; omega))
    linarith

/-- **A single averaged non-contraction bound gives a nonnegative spectrum.** If
`∫ log ‖(A⁽ⁿ⁺¹⁾)⁻¹‖ dμ ≤ 0` for one `n`, then every Lyapunov exponent is `≥ 0`. -/
theorem exponents_nonneg_of_integral_logNorm_inv_cocycle_nonpos (n : ℕ)
    (h : ∫ x, Real.log ‖(cocycle A T (n + 1) x)⁻¹‖ ∂μ ≤ 0) (i : Fin d) :
    0 ≤ exponents hT hA hAmeas hint hint' i := by
  refine (exponents_nonneg_iff_iInf_nonpos hT hA hAmeas hint hint').2 ?_ i
  have hbdd := (furstenbergKesten_norm_inv_eq_iInf hT hA hAmeas hint hint').1.bddBelow_range
  refine (ciInf_le hbdd n).trans ?_
  exact div_nonpos_of_nonpos_of_nonneg h (by positivity)

/-- **Averaged non-contraction gives a nonnegative spectrum.** If `∫ log ‖A⁻¹‖ dμ ≤ 0`, then every
Lyapunov exponent is `≥ 0`. -/
theorem exponents_nonneg_of_integral_logNorm_inv_nonpos
    (h : ∫ x, Real.log ‖(A x)⁻¹‖ ∂μ ≤ 0) (i : Fin d) :
    0 ≤ exponents hT hA hAmeas hint hint' i :=
  exponents_nonneg_of_integral_logNorm_inv_cocycle_nonpos hT hA hAmeas hint hint' 0
    (by simpa only [zero_add, cocycle_one] using h) i

/-- **Pointwise non-contraction gives a nonnegative spectrum.** If `‖(A x)⁻¹‖ ≤ 1` for `μ`-a.e.
`x` (that is, `‖A x v‖ ≥ ‖v‖` for all `v`), then every Lyapunov exponent is `≥ 0`. -/
theorem exponents_nonneg_of_ae_norm_inv_le_one (h : ∀ᵐ x ∂μ, ‖(A x)⁻¹‖ ≤ 1) (i : Fin d) :
    0 ≤ exponents hT hA hAmeas hint hint' i := by
  refine exponents_nonneg_of_integral_logNorm_inv_nonpos hT hA hAmeas hint hint' ?_ i
  refine integral_nonpos_of_ae ?_
  filter_upwards [h] with x hx
  exact Real.log_nonpos (norm_nonneg _) hx

/-- **Exponent sum decomposition.** `∑ λᵢ = ∑ λᵢ⁺ + ∑ λᵢ⁻`: the sum of all exponents is the sum of
the strictly positive ones plus the sum of the strictly negative ones (zero exponents contribute
nothing). -/
theorem sumAllExp_eq_sumPosExp_add_sumNegExp :
    sumAllExp hT hA hAmeas hint hint'
      = sumPosExp hT hA hAmeas hint hint' + sumNegExp hT hA hAmeas hint hint' := by
  classical
  rw [sumAllExp, sumPosExp, sumNegExp, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun i => 0 < exponents hT hA hAmeas hint hint' i)]
  congr 1
  rw [← Finset.sum_filter_add_sum_filter_not
    (Finset.univ.filter fun i => ¬0 < exponents hT hA hAmeas hint hint' i)
    (fun i => exponents hT hA hAmeas hint hint' i < 0)]
  have hzero : ∑ i ∈ (Finset.univ.filter fun i => ¬0 < exponents hT hA hAmeas hint hint' i).filter
      (fun i => ¬exponents hT hA hAmeas hint hint' i < 0),
      exponents hT hA hAmeas hint hint' i = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact le_antisymm (not_lt.1 hi.1) (not_lt.1 hi.2)
  rw [hzero, add_zero, Finset.filter_filter]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · exact fun h => h.2
  · exact fun h => ⟨not_lt.2 h.le, h⟩

omit [NeZero d] in
/-- **Dimension one.** For a scalar cocycle (`d = 1`) the single Lyapunov exponent is
`∫ log |det A| dμ`, so it is `≥ 0` iff `∫ log |det A| dμ ≥ 0`. -/
theorem exponents_nonneg_iff_of_dim_one {A : X → Matrix (Fin 1) (Fin 1) ℝ}
    (hA : ∀ x, (A x).det ≠ 0) (hAmeas : Measurable A) (hint : IntegrableLogNorm A μ)
    (hint' : IntegrableLogNorm (fun x => (A x)⁻¹) μ) :
    (∀ i, 0 ≤ exponents hT hA hAmeas hint hint' i) ↔ 0 ≤ ∫ x, Real.log |(A x).det| ∂μ := by
  have h := sumAllExp_eq_integral_log_abs_det hT hA hAmeas hint hint'
  rw [sumAllExp, Fin.sum_univ_one] at h
  rw [← h]
  exact ⟨fun hi => hi 0, fun h0 i => by rwa [Subsingleton.elim i 0]⟩

end ErgodicTheory
