/-
Copyright (c) 2026 Marcel Morgenstern. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcel Morgenstern
-/
module

public import ErgodicTheory.Continuous.Suspension.Cocycle.CoverFlow

/-!
# The special-flow cocycle is constant between base returns

On the `n`-th lap interval `returnTime n x ≤ t < returnTime (n + 1) x`, the matrix accumulated by
the suspension flow starting on the base section at `x` is constant, equal to the discrete base
cocycle `cocycle A T n x`: the special flow acts by the identity between base returns and by the
base matrix `A` only at each return. This is used to pass from the Lyapunov exponent along the
discrete return times to the exponent along all flow times (Cornfeld–Fomin–Sinai, *Ergodic Theory*,
Springer 1982, Ch. 11).

The proof combines `coverCocycle_base` (`ErgodicTheory.Continuous.Suspension.Cocycle.CoverFlow`),
which reduces `coverCocycle (x, 0) t` to `flowCocycleSection t x`, the definition of
`flowCocycleSection` as `suspensionCocycleReturn A T (lapCount t x) x`, the uniqueness of the
sandwiched lap index `lapCount_unique` (`ErgodicTheory.Continuous.Suspension.Cocycle.Cover`), and
`suspensionCocycleReturn_returnTime` (`ErgodicTheory.Continuous.Suspension.Cocycle.Return`).

## Main results

* `ErgodicTheory.coverCocycle_const_between_returns`: on the lap interval
  `returnTime n x ≤ t < returnTime (n + 1) x` (with `0 ≤ t`) the cover cocycle from the base section
  is constant, `coverCocycle (x, 0) t = cocycle A T n x`.
* `ErgodicTheory.coverCocycle_norm_const_between_returns`: the norm version,
  `‖coverCocycle (x, 0) t‖ = ‖cocycle A T n x‖` on the same lap interval.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace ErgodicTheory

section BetweenReturns

variable {X : Type*} [MeasurableSpace X] {d : ℕ} (A : X → Matrix (Fin d) (Fin d) ℝ)
  (T : X ≃ᵐ X) {τ : X → ℝ} (hτ : Measurable τ) {c : ℝ}

/-- **The special-flow cocycle is constant between base returns.** Starting on the base section at
`x`, for any flow time `t` in the `n`-th lap interval `returnTime n x ≤ t < returnTime (n + 1) x`
(with `0 ≤ t`), the cover cocycle equals the discrete base cocycle of the `n` completed laps,
`coverCocycle (x, 0) t = cocycle A T n x`.

The proof reduces the cover cocycle to the section cocycle (`coverCocycle_base`), unfolds
`flowCocycleSection` to the return cocycle at the lap count, identifies `lapCount t x = n` by
`lapCount_unique`, and applies `suspensionCocycleReturn_returnTime`. -/
theorem coverCocycle_const_between_returns (hc : ∀ x, c ≤ τ x) (hcpos : 0 < c) (n : ℕ) (x : X)
    {t : ℝ} (ht : 0 ≤ t) (hlo : returnTime T hτ n x ≤ t)
    (hhi : t < returnTime T hτ (n + 1) x) :
    coverCocycle A T hτ hc hcpos (x, 0) t = cocycle A (⇑T) n x := by
  rw [coverCocycle_base]
  -- The section flow cocycle is the return cocycle at the lap count; pin the lap count to `n`.
  simp only [flowCocycleSection, lapCount_unique T hτ hc hcpos ht x hlo hhi,
    suspensionCocycleReturn_returnTime]

/-- On the `n`-th lap interval `returnTime n x ≤ t < returnTime (n + 1) x` (with `0 ≤ t`), the
operator norm of the cover cocycle from the base section equals the norm of the base cocycle of
the completed laps, `‖coverCocycle (x, 0) t‖ = ‖cocycle A T n x‖`. -/
theorem coverCocycle_norm_const_between_returns (hc : ∀ x, c ≤ τ x) (hcpos : 0 < c) (n : ℕ) (x : X)
    {t : ℝ} (ht : 0 ≤ t) (hlo : returnTime T hτ n x ≤ t)
    (hhi : t < returnTime T hτ (n + 1) x) :
    ‖coverCocycle A T hτ hc hcpos (x, 0) t‖ = ‖cocycle A (⇑T) n x‖ := by
  rw [coverCocycle_const_between_returns A T hτ hc hcpos n x ht hlo hhi]

end BetweenReturns

end ErgodicTheory
