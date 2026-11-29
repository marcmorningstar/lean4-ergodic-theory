/-
Copyright (c) 2026 Marcel Morgenstern. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcel Morgenstern
-/
module

public import ErgodicTheory.Continuous.Suspension.Cocycle.CoverFlow
public import ErgodicTheory.Cocycle.Norm

/-!
# The one-lap descent identity of the cover cocycle

This module proves the one-lap height-reduction identity of the cover flow cocycle `coverCocycle`
of `ErgodicTheory.Continuous.Suspension.Cocycle.CoverFlow`, the matrix-level counterpart of the
orbit identification `(x, τ x) ∼ (T x, 0)` that defines `SuspensionSpace T hτ` (the quotient of
`X × ℝ` by the `ℤ`-action `G (x, s) = (T x, s − τ x)` of
`ErgodicTheory.Continuous.Suspension.Basic`). See Cornfeld–Fomin–Sinai, *Ergodic Theory*
(Springer 1982), Ch. 11, for special flows.

The two representatives `(x, τ x)` and `(T x, 0)` of the same suspension point carry accumulated
matrices that differ by one base factor `A x`. So the cover cocycle does not descend to a matrix on
the quotient, but its growth rate `lim (1/t) log ‖·‖` does: the bounded discrepancy `log ‖A x‖`
disappears after division by `t`. This is the approach of Bessa–Varandas to Lyapunov exponents of
suspension flows.

## Main results

* `ErgodicTheory.returnTime_one`: the first return time is the roof value,
  `returnTime T hτ 1 x = τ x`.
* `ErgodicTheory.coverCocycle_one_lap`: advancing from the base section at `x` past one full lap
  `τ x` and then a residual `r ≥ 0` equals advancing from `T x` by `r`, post-multiplied by `A x`:
  `coverCocycle (x, 0) (τ x + r) = coverCocycle (T x, 0) r * A x`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace ErgodicTheory

section Descent

variable {X : Type*} [MeasurableSpace X] {d : ℕ} (A : X → Matrix (Fin d) (Fin d) ℝ)
  (T : X ≃ᵐ X) {τ : X → ℝ} (hτ : Measurable τ) {c : ℝ}

/-- The first return time is the roof value: `returnTime T hτ 1 x = τ x`. -/
theorem returnTime_one (x : X) : returnTime T hτ 1 x = τ x := by
  rw [returnTime_eq_birkhoffSum, birkhoffSum_one]

/-- **One-lap descent identity.** Starting on the base section at `x`, advancing the suspension
flow past one full lap `τ x` and then a residual time `r ≥ 0` equals advancing from the next base
section point `T x` by `r`, post-multiplied by the single base step `A x`:
`coverCocycle (x, 0) (τ x + r) = coverCocycle (T x, 0) r * A x`.

This is `coverCocycle_section_returnTime` at `n = 1`, with `returnTime_one` and `cocycle_one`. -/
theorem coverCocycle_one_lap (hc : ∀ x, c ≤ τ x) (hcpos : 0 < c) {r : ℝ} (hr : 0 ≤ r) (x : X) :
    coverCocycle A T hτ hc hcpos (x, 0) (τ x + r)
      = coverCocycle A T hτ hc hcpos (T x, 0) r * A x := by
  have h := coverCocycle_section_returnTime A T hτ hc hcpos 1 hr x
  rw [returnTime_one T hτ x] at h
  rw [h, Function.iterate_one, cocycle_one]

end Descent

end ErgodicTheory
