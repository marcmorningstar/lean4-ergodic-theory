/-
Copyright (c) 2026 Marcel Morgenstern. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcel Morgenstern
-/
module

public import ErgodicTheory.Continuous.Suspension.Cocycle.LapNorm
public import ErgodicTheory.Continuous.Suspension.Cocycle.Return
public import ErgodicTheory.Continuous.Suspension.Exponent.ReturnTimeTop

/-!
# The special-flow Lyapunov exponent along return times

This module proves the special-flow Lyapunov exponent formula `λ_flow = λ_base / ∫ τ` along the
subsequence of return times to the cross-section. On the base section, the cover flow cocycle
`coverCocycle` at the `n`-th return time `returnTime n x` has the same operator norm as the base
cocycle `cocycle A T n x` (`coverCocycle_returnTime_norm_eq`,
`ErgodicTheory.Continuous.Suspension.Cocycle.LapNorm`), and `returnTime n x = roofSum (n : ℤ) x`.
So the statement reduces to the base return-time exponent `returnTime_tendsto_exponent`
(`ErgodicTheory.Continuous.Suspension.Exponent.ReturnTime`).

For special flows see Cornfeld–Fomin–Sinai, *Ergodic Theory* (Springer 1982), Ch. 11; the entropy
analogue is Abramov's formula `h(flow) = h(base)/∫τ` (L.M. Abramov, *On the entropy of a flow*,
Dokl. Akad. Nauk SSSR **128** (1959) 873–875). Lyapunov exponents of suspension flows are treated
by Bessa–Varandas.

## Main results

* `ErgodicTheory.coverCocycle_returnTime_tendsto_exponent`: given a base log-norm growth rate `lam`
  (a hypothesis, as in `returnTime_tendsto_exponent`), convergence of the roof average, and
  `∫ τ ≠ 0`, for `μ`-a.e. `x`,
  `Real.log ‖coverCocycle (x,0) (returnTime n x)‖ / returnTime n x → lam / ∫ τ`.
* `ErgodicTheory.IsOseledetsFiltration.coverCocycle_returnTime_tendsto_topExponent`: the top
  exponent case, with the base growth rate supplied by the multiplicative ergodic theorem, giving
  the rate `lam ⟨0, hk⟩ / ∫ τ`.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator

namespace ErgodicTheory

section FlowExponent

variable {X : Type*} [MeasurableSpace X] {d : ℕ} (A : X → Matrix (Fin d) (Fin d) ℝ)
  (T : X ≃ᵐ X) {τ : X → ℝ} (hτ : Measurable τ) {c : ℝ}

/-- **Special-flow exponent along return times.** Suppose the base cocycle `A` has a `μ`-a.e.
log-norm growth rate `lam` (`n⁻¹ · log ‖cocycle A T n x‖ → lam` a.e.; taken as a hypothesis so the
lemma applies to the top exponent or any other rate), the roof average converges a.e. to `∫ τ`,
and `∫ τ ≠ 0`. Then the cover flow cocycle log-norm, sampled on the base section at the `n`-th
return time and divided by that return time, converges `μ`-a.e. to `lam / ∫ τ`.

The proof rewrites the norm by `coverCocycle_returnTime_norm_eq` and unfolds
`returnTime n x = roofSum (n : ℤ) x`, reducing to `returnTime_tendsto_exponent`. -/
theorem coverCocycle_returnTime_tendsto_exponent (hc : ∀ x, c ≤ τ x) (hcpos : 0 < c)
    {μ : Measure X} {lam : ℝ}
    (hgrow : ∀ᵐ x ∂μ,
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * Real.log ‖cocycle A (⇑T) n x‖) atTop (𝓝 lam))
    (hroof : ∀ᵐ x ∂μ,
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * roofSum T hτ (n : ℤ) x) atTop (𝓝 (∫ y, τ y ∂μ)))
    (hτne : (∫ y, τ y ∂μ) ≠ 0) :
    ∀ᵐ x ∂μ, Tendsto
      (fun n : ℕ =>
        Real.log ‖coverCocycle A T hτ hc hcpos (x, 0) (returnTime T hτ n x)‖
          / returnTime T hτ n x)
      atTop (𝓝 (lam / ∫ y, τ y ∂μ)) := by
  have hbase := returnTime_tendsto_exponent T hτ hgrow hroof hτne
  refine hbase.mono fun x hx => ?_
  refine hx.congr (fun n => ?_)
  rw [coverCocycle_returnTime_norm_eq A T hτ hc hcpos n x]
  rfl

end FlowExponent

section TopExponent

variable {X : Type*} [MeasurableSpace X] {d : ℕ}
  {A : X → Matrix (Fin d) (Fin d) ℝ}
  {k : ℕ} {lam : Fin k → ℝ}
  {V : Fin (k + 1) → X → Submodule ℝ (EuclideanSpace ℝ (Fin d))}

/-- Let `T` be ergodic for a probability measure `μ`, let `A` be an invertible cocycle generator
with an Oseledets filtration `(k, lam, V)`, `0 < k`, and let `τ` be a measurable integrable roof
with `0 < c ≤ τ`. Then the cover flow cocycle log-norm, sampled on the base section at the `n`-th
return time and divided by that return time, converges `μ`-a.e. to `lam ⟨0, hk⟩ / ∫ τ`, the top
Lyapunov exponent divided by the mean roof.

The proof combines `IsOseledetsFiltration.returnTime_tendsto_topExponent` with
`coverCocycle_returnTime_norm_eq`. -/
theorem IsOseledetsFiltration.coverCocycle_returnTime_tendsto_topExponent
    {μ : Measure X} [IsProbabilityMeasure μ] (T : X ≃ᵐ X) (hT : Ergodic (⇑T) μ)
    (hA : ∀ x, (A x).det ≠ 0)
    (hV : IsOseledetsFiltration μ (⇑T) A k lam V) (hk : 0 < k)
    {τ : X → ℝ} (hτ : Measurable τ) (hτint : Integrable τ μ)
    {c : ℝ} (hc : ∀ x, c ≤ τ x) (hcpos : 0 < c) :
    ∀ᵐ x ∂μ, Tendsto
      (fun n : ℕ =>
        Real.log ‖coverCocycle A T hτ hc hcpos (x, 0) (returnTime T hτ n x)‖
          / returnTime T hτ n x)
      atTop (𝓝 (lam ⟨0, hk⟩ / ∫ y, τ y ∂μ)) := by
  have hbase :=
    hV.returnTime_tendsto_topExponent T hT hA hk hτ hτint hc hcpos
  refine hbase.mono fun x hx => ?_
  refine hx.congr (fun n => ?_)
  rw [coverCocycle_returnTime_norm_eq A T hτ hc hcpos n x]
  rfl

end TopExponent

end ErgodicTheory
