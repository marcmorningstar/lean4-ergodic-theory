/-
Copyright (c) 2026 Marcel Morgenstern. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcel Morgenstern
-/
module

public import ErgodicTheory.Continuous.Suspension.Cocycle.Descent

/-!
# Operator-norm control of the cover cocycle at return times

This module iterates the one-lap identity of `ErgodicTheory.Continuous.Suspension.Cocycle.Descent`
across `n` laps: on the base section, the cover cocycle `coverCocycle` at the `n`-th return time
equals the discrete base cocycle `cocycle A T n x`. In particular there is no bounded discrepancy
along return times, and
`(1/returnTime n x)·log‖coverCocycle (x,0) (returnTime n x)‖` is the rescaled base growth
`(n/returnTime n x)·(1/n)·log‖cocycle A T n x‖`. See Cornfeld–Fomin–Sinai, *Ergodic Theory*
(Springer 1982), Ch. 11, for special flows.

## Main results

* `ErgodicTheory.coverCocycle_returnTime_opNorm_le`: for a residual `r ≥ 0`,
  `‖coverCocycle (x,0) (returnTime n x + r)‖ ≤ ‖coverCocycle (Tⁿ x, 0) r‖ * ‖cocycle A T n x‖`.
* `ErgodicTheory.coverCocycle_returnTime_eq`:
  `coverCocycle (x,0) (returnTime n x) = cocycle A T n x`.
* `ErgodicTheory.coverCocycle_returnTime_norm_eq`:
  `‖coverCocycle (x,0) (returnTime n x)‖ = ‖cocycle A T n x‖`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace ErgodicTheory

section ReturnTimeNorm

variable {X : Type*} [MeasurableSpace X] {d : ℕ} (A : X → Matrix (Fin d) (Fin d) ℝ)
  (T : X ≃ᵐ X) {τ : X → ℝ} (hτ : Measurable τ) {c : ℝ}

/-- The cover-cocycle norm past `n` completed laps and a residual `r ≥ 0` is bounded by the norm
at the re-based point `Tⁿ x` times the base cocycle norm:
`‖coverCocycle (x,0) (returnTime n x + r)‖ ≤ ‖coverCocycle (Tⁿ x, 0) r‖ * ‖cocycle A T n x‖`.
This is `coverCocycle_section_returnTime` combined with `Matrix.l2_opNorm_mul`. -/
theorem coverCocycle_returnTime_opNorm_le (hc : ∀ x, c ≤ τ x) (hcpos : 0 < c) (n : ℕ) {r : ℝ}
    (hr : 0 ≤ r) (x : X) :
    ‖coverCocycle A T hτ hc hcpos (x, 0) (returnTime T hτ n x + r)‖
      ≤ ‖coverCocycle A T hτ hc hcpos ((⇑T)^[n] x, 0) r‖ * ‖cocycle A (⇑T) n x‖ := by
  rw [coverCocycle_section_returnTime A T hτ hc hcpos n hr x]
  exact Matrix.l2_opNorm_mul _ _

/-- On the base section, the cover cocycle at the `n`-th return time is the base cocycle:
`coverCocycle (x,0) (returnTime n x) = cocycle A T n x`. This follows from `coverCocycle_base` and
`flowCocycleSection_returnTime`. -/
theorem coverCocycle_returnTime_eq (hc : ∀ x, c ≤ τ x) (hcpos : 0 < c) (n : ℕ) (x : X) :
    coverCocycle A T hτ hc hcpos (x, 0) (returnTime T hτ n x) = cocycle A (⇑T) n x := by
  rw [coverCocycle_base, flowCocycleSection_returnTime]

/-- On the base section, the cover-cocycle operator norm at the `n`-th return time equals the base
cocycle norm: `‖coverCocycle (x,0) (returnTime n x)‖ = ‖cocycle A T n x‖`. -/
theorem coverCocycle_returnTime_norm_eq (hc : ∀ x, c ≤ τ x) (hcpos : 0 < c) (n : ℕ) (x : X) :
    ‖coverCocycle A T hτ hc hcpos (x, 0) (returnTime T hτ n x)‖ = ‖cocycle A (⇑T) n x‖ := by
  rw [coverCocycle_returnTime_eq A T hτ hc hcpos n x]

end ReturnTimeNorm

end ErgodicTheory
