/-
Copyright (c) 2026 Marcel Morgenstern. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcel Morgenstern
-/
module

public import ErgodicTheory.Continuous.Suspension.Exponent.ReturnTime
public import ErgodicTheory.Lyapunov.Extensions.Corollaries

/-!
# The return-time exponent for the top Lyapunov exponent

`ErgodicTheory.returnTime_tendsto_exponent`
(`ErgodicTheory.Continuous.Suspension.Exponent.ReturnTime`) takes the base growth rate `lam` as a
hypothesis `hgrow`. This module supplies it from the multiplicative ergodic theorem: by
`ErgodicTheory.IsOseledetsFiltration.tendsto_log_opNorm_cocycle`
(`ErgodicTheory.Lyapunov.Extensions.Corollaries`), for an Oseledets filtration `(k, lam, V)` of an
invertible cocycle, `n⁻¹ · log ‖A⁽ⁿ⁾(x)‖ → lam ⟨0, hk⟩` a.e. Together with
`ErgodicTheory.tendsto_roofAverage_ae` and `ErgodicTheory.integral_roof_pos` this gives

`log ‖A⁽ⁿ⁾(x)‖ / roofSum n x → lam ⟨0, hk⟩ / ∫ τ`  (`μ`-a.e.).

## Main results

* `ErgodicTheory.IsOseledetsFiltration.returnTime_tendsto_topExponent`: the above limit.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator

namespace ErgodicTheory

variable {X : Type*} [MeasurableSpace X] {d : ℕ}
  {A : X → Matrix (Fin d) (Fin d) ℝ}
  {k : ℕ} {lam : Fin k → ℝ}
  {V : Fin (k + 1) → X → Submodule ℝ (EuclideanSpace ℝ (Fin d))}

/-- Let `T : X ≃ᵐ X` be ergodic for a probability measure `μ`, let `A` be an invertible cocycle
generator (`(A x).det ≠ 0`) with an Oseledets filtration `(k, lam, V)`, `0 < k`, and let `τ` be a
measurable integrable roof with `0 < c ≤ τ`. Then `log ‖A⁽ⁿ⁾(x)‖ / roofSum n x` converges `μ`-a.e.
to `lam ⟨0, hk⟩ / ∫ τ`, the top Lyapunov exponent divided by the mean roof. -/
theorem IsOseledetsFiltration.returnTime_tendsto_topExponent
    {μ : Measure X} [IsProbabilityMeasure μ] (T : X ≃ᵐ X) (hT : Ergodic (⇑T) μ)
    (hA : ∀ x, (A x).det ≠ 0)
    (hV : IsOseledetsFiltration μ (⇑T) A k lam V) (hk : 0 < k)
    {τ : X → ℝ} (hτ : Measurable τ) (hτint : Integrable τ μ)
    {c : ℝ} (hc : ∀ x, c ≤ τ x) (hcpos : 0 < c) :
    ∀ᵐ x ∂μ, Tendsto
      (fun n : ℕ => Real.log ‖cocycle A (⇑T) n x‖ / roofSum T hτ (n : ℤ) x) atTop
      (𝓝 (lam ⟨0, hk⟩ / ∫ y, τ y ∂μ)) := by
  -- the MET top-exponent limit discharges the base-growth hypothesis (rate `lam ⟨0, hk⟩`)
  have hgrow := hV.tendsto_log_opNorm_cocycle hA hk
  have hroof := tendsto_roofAverage_ae T hτ hT hτint
  have hτne : (∫ y, τ y ∂μ) ≠ 0 :=
    ne_of_gt (integral_roof_pos hc hcpos hτint)
  exact returnTime_tendsto_exponent T hτ hgrow hroof hτne

end ErgodicTheory
