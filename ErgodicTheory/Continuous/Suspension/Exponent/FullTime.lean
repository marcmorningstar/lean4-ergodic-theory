/-
Copyright (c) 2026 Marcel Morgenstern. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcel Morgenstern
-/
module

public import ErgodicTheory.Continuous.Suspension.Cocycle.BetweenReturns
public import ErgodicTheory.Continuous.Suspension.Exponent.AlongReturns

/-!
# Reduction of the full-time special-flow exponent to the lap count

This module proves two identities used to pass from the special-flow Lyapunov exponent along return
times (`ErgodicTheory.coverCocycle_returnTime_tendsto_exponent`,
`ErgodicTheory.Continuous.Suspension.Exponent.AlongReturns`) to the exponent along all real times
`t → ∞` (`ErgodicTheory.Continuous.Suspension.Exponent.BoundedRoof`).

By the between-returns constancy (`ErgodicTheory.Continuous.Suspension.Cocycle.BetweenReturns`),
evaluated at the lap count `n = lapCount t x`
(`ErgodicTheory.Continuous.Suspension.Cocycle.LapCount`), for every `t ≥ 0`
`‖coverCocycle (x,0) t‖ = ‖cocycle A T (lapCount t x) x‖`. Hence the full-time ratio factors as a
time-distortion factor `returnTime (lapCount t x) x / t` times the return-time exponent ratio
`log‖cocycle A T (lapCount t x) x‖ / returnTime (lapCount t x) x`. The factorization does not
depend on the sign of the logarithm.

For special flows see Cornfeld–Fomin–Sinai, *Ergodic Theory* (Springer 1982), Ch. 11.

## Main results

* `ErgodicTheory.coverCocycle_norm_eq_lapCount`: for every `0 ≤ t`,
  `‖coverCocycle (x,0) t‖ = ‖cocycle A T (lapCount t x) x‖`.
* `ErgodicTheory.log_coverCocycle_div_eq_lapCount`: for `0 < returnTime (lapCount t x) x`,
  `log‖coverCocycle (x,0) t‖ / t
     = (returnTime (lapCount t x) x / t) · (log‖cocycle A T (lapCount t x) x‖ / returnTime
       (lapCount t x) x)`.

## Implementation notes

The time-distortion factor tends to `1` only under an upper bound on the roof: the factor lies in
`(returnTime n x / returnTime (n+1) x, 1]` with `n = lapCount t x`, and a uniform lower bound
`c ≤ τ` does not force `τ (Tⁿ x) = o(returnTime n x)`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace ErgodicTheory

section FullTimeExponent

variable {X : Type*} [MeasurableSpace X] {d : ℕ} (A : X → Matrix (Fin d) (Fin d) ℝ)
  (T : X ≃ᵐ X) {τ : X → ℝ} (hτ : Measurable τ) {c : ℝ}

/-- For every flow time `t ≥ 0`, the operator norm of the cover cocycle starting on the base section
at `x` equals the base cocycle norm at the lap count:
`‖coverCocycle (x, 0) t‖ = ‖cocycle A T (lapCount t x) x‖`. This is
`coverCocycle_norm_const_between_returns` on the lap interval containing `t`
(`lapCount_returnTime_le`, `lapCount_lt_returnTime_succ`). -/
theorem coverCocycle_norm_eq_lapCount (hc : ∀ x, c ≤ τ x) (hcpos : 0 < c) {t : ℝ} (ht : 0 ≤ t)
    (x : X) :
    ‖coverCocycle A T hτ hc hcpos (x, 0) t‖
      = ‖cocycle A (⇑T) (lapCount T hτ hc hcpos t x) x‖ := by
  have hlo := lapCount_returnTime_le T hτ hc hcpos ht x
  have hhi := lapCount_lt_returnTime_succ T hτ hc hcpos ht x
  exact coverCocycle_norm_const_between_returns A T hτ hc hcpos
    (lapCount T hτ hc hcpos t x) x ht hlo hhi

/-- If `0 < returnTime (lapCount t x) x` (which forces `t > 0`), the full-time log-norm ratio is
the time-distortion factor times the return-time exponent ratio:
`log‖coverCocycle (x, 0) t‖ / t = (returnTime (lapCount t x) x / t) ·
(log‖cocycle A T (lapCount t x) x‖ / returnTime (lapCount t x) x)`.
The proof rewrites the norm by `coverCocycle_norm_eq_lapCount` and cancels
`returnTime (lapCount t x) x`. -/
theorem log_coverCocycle_div_eq_lapCount (hc : ∀ x, c ≤ τ x) (hcpos : 0 < c) {t : ℝ} (ht : 0 ≤ t)
    (x : X) (hrt : returnTime T hτ (lapCount T hτ hc hcpos t x) x ≠ 0) :
    Real.log ‖coverCocycle A T hτ hc hcpos (x, 0) t‖ / t
      = (returnTime T hτ (lapCount T hτ hc hcpos t x) x / t)
        * (Real.log ‖cocycle A (⇑T) (lapCount T hτ hc hcpos t x) x‖
            / returnTime T hτ (lapCount T hτ hc hcpos t x) x) := by
  rw [coverCocycle_norm_eq_lapCount A T hτ hc hcpos ht x, div_mul_div_cancel₀' hrt]

end FullTimeExponent

end ErgodicTheory
