/-
Copyright (c) 2026 Marcel Morgenstern. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcel Morgenstern
-/
module

public import ErgodicTheory.Lyapunov.Singular.Exponent
public import ErgodicTheory.Lyapunov.Extensions.DetIdentity

/-!
# The top (`k = d`) singular exponent `γ_d` and the determinant growth

The full singular-value product is the absolute determinant, `sprod A T d n x = |det(A⁽ⁿ⁾ x)|`
(`ErgodicTheory.sprod_d_eq_abs_det`, invertibility-free). Hence the top cumulative forward singular
exponent `γ_d` is the exponential growth rate of `|det A⁽ⁿ⁾(x)|`, in `[-∞, ∞]` with `log 0 = -∞`
(`forwardSingularExponent_full_eq`), and for ergodic `T` and `log⁺‖A‖ ∈ L¹` the normalized log
determinants `(1/n) log |det A⁽ⁿ⁾(x)|` converge a.e. in `EReal` to a constant `Γ_d < ⊤`
(`tendsto_log_abs_det_cocycle_ereal`), with no invertibility hypothesis.

## Main results

* `ErgodicTheory.forwardSingularExponent_full_eq` — `γ_d(x) = limsup (1/n) log|det(A⁽ⁿ⁾ x)|`.
* `ErgodicTheory.tendsto_log_abs_det_cocycle_ereal` — a.e. convergence of `(1/n) log |det A⁽ⁿ⁾|`.

## References

* M. Viana, *Lectures on Lyapunov Exponents*, Cambridge Studies in Adv. Math. **145** (2014).
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace ErgodicTheory

variable {X : Type*} [MeasurableSpace X] {T : X → X} {d : ℕ}

omit [MeasurableSpace X] in
/-- **`γ_d` is the determinant growth rate** (deterministic, every `x`). -/
theorem forwardSingularExponent_full_eq (A : X → Matrix (Fin d) (Fin d) ℝ) (T : X → X)
    (x : X) :
    forwardSingularExponent A T d x
      = Filter.limsup (fun n : ℕ => (((n : ℝ)⁻¹ : ℝ) : EReal)
          * ENNReal.log (ENNReal.ofReal |(cocycle A T n x).det|)) atTop := by
  rw [forwardSingularExponent]
  refine Filter.limsup_congr (Filter.Eventually.of_forall fun n => ?_)
  rw [logSprodTermE, sprod_d_eq_abs_det n x]

/-- **Determinant growth of a singular cocycle.** For ergodic `T` on a probability space and a
measurable, possibly singular, generator with `log⁺‖A‖ ∈ L¹`, there is a constant
`Γ_d ∈ [-∞, ∞)` such that `(1/n) log |det A⁽ⁿ⁾(x)| → Γ_d` in `EReal` for `μ`-a.e. `x` (with
`log 0 = -∞`), and `γ_d = Γ_d` a.e. -/
theorem tendsto_log_abs_det_cocycle_ereal {μ : Measure X} [IsProbabilityMeasure μ]
    (hT : Ergodic T μ) {A : X → Matrix (Fin d) (Fin d) ℝ} (hAmeas : Measurable A)
    (hint : IntegrableLogNorm A μ) :
    ∃ Γ : EReal, Γ < ⊤ ∧ ∀ᵐ x ∂μ,
      Tendsto (fun n : ℕ => (((n : ℝ)⁻¹ : ℝ) : EReal)
          * ENNReal.log (ENNReal.ofReal |(cocycle A T n x).det|)) atTop (𝓝 Γ) ∧
        forwardSingularExponent A T d x = Γ := by
  obtain ⟨Γ, hΓ, hae⟩ := tendsto_forwardSingularExponent hT hAmeas hint d
  refine ⟨Γ, hΓ, hae.mono fun x hx => ⟨hx.1.congr fun n => ?_, hx.2⟩⟩
  rw [logSprodTermE, sprod_d_eq_abs_det n x]

end ErgodicTheory
