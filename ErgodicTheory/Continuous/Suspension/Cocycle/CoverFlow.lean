/-
Copyright (c) 2026 Marcel Morgenstern. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcel Morgenstern
-/
module

public import ErgodicTheory.Continuous.Suspension.Cocycle.Cover

/-!
# The cover flow cocycle on `X × ℝ`

This module lifts the cross-section flow cocycle `flowCocycleSection` of
`ErgodicTheory.Continuous.Suspension.Cocycle.Section` to the cover `X × ℝ` of the suspension. A
cover point `p = (x, h)` is a base point `x` with a height coordinate `h` along the flow direction;
advancing the suspension flow for time `t` from `p` is the same as advancing the cross-section flow
from `x` for the total elapsed time `h + t` (Cornfeld–Fomin–Sinai, *Ergodic Theory*, Springer 1982,
Ch. 11).

## Main definitions

* `ErgodicTheory.coverCocycle`: `coverCocycle A T hτ hc hcpos p t` is the matrix accumulated by the
  suspension flow over flow time `t` from the cover point `p = (x, h)`, namely the cross-section
  flow cocycle `flowCocycleSection` read at the total elapsed time `h + t` from the base point `x`.

## Main results

* `ErgodicTheory.coverCocycle_base`: on the base section (`h = 0`) the cover cocycle agrees with the
  cross-section flow cocycle, `coverCocycle (x, 0) t = flowCocycleSection t x`.
* `ErgodicTheory.coverCocycle_section_returnTime`: multiplicativity at a return boundary,
  `coverCocycle (x, 0) (returnTime n x + r) = coverCocycle (Tⁿ x, 0) r * cocycle A T n x`
  for `0 ≤ r`.

## Implementation notes

`coverCocycle` lives on `X × ℝ`, before the identification `(x, τ x) ∼ (T x, 0)` defining
`SuspensionSpace`. It is not constant on orbit classes (see
`ErgodicTheory.Continuous.Suspension.Cocycle.Descent`); only its growth rate descends to the
quotient.
-/

@[expose] public section

namespace ErgodicTheory

section CoverFlow

variable {X : Type*} [MeasurableSpace X] {d : ℕ} (A : X → Matrix (Fin d) (Fin d) ℝ)
  (T : X ≃ᵐ X) {τ : X → ℝ} (hτ : Measurable τ) {c : ℝ}

/-- The cover flow cocycle on `X × ℝ`: for a cover point `p = (x, h)` (base point `x` at height `h`
along the flow direction), the matrix accumulated by the suspension flow over flow time `t` is the
cross-section flow cocycle `flowCocycleSection` read at the total elapsed time `h + t` from the
base point `x`. -/
noncomputable def coverCocycle (hc : ∀ x, c ≤ τ x) (hcpos : 0 < c) (p : X × ℝ) (t : ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  flowCocycleSection A T hτ hc hcpos (p.2 + t) p.1

/-- At height `0` the cover cocycle is the cross-section flow cocycle:
`coverCocycle (x, 0) t = flowCocycleSection t x`. -/
theorem coverCocycle_base (hc : ∀ x, c ≤ τ x) (hcpos : 0 < c) (t : ℝ) (x : X) :
    coverCocycle A T hτ hc hcpos (x, 0) t = flowCocycleSection A T hτ hc hcpos t x := by
  simp only [coverCocycle, zero_add]

/-- Starting on the base section at `x`, the cover cocycle over flow time `returnTime n x + r`
(for `0 ≤ r`) factors as the residual flow over time `r` started from `Tⁿ x`, composed on the left
of the base cocycle of the `n` completed laps:
`coverCocycle (x, 0) (returnTime n x + r) = coverCocycle (Tⁿ x, 0) r * cocycle A T n x`.

The lap counter splits at the return boundary (`lapCount_returnTime_add`), the return cocycle is
multiplicative across that split (`suspensionCocycleReturn_add`), and the first `n` laps give
`cocycle A T n x` (`suspensionCocycleReturn_returnTime`). -/
theorem coverCocycle_section_returnTime (hc : ∀ x, c ≤ τ x) (hcpos : 0 < c) (n : ℕ) {r : ℝ}
    (hr : 0 ≤ r) (x : X) :
    coverCocycle A T hτ hc hcpos (x, 0) (returnTime T hτ n x + r)
      = coverCocycle A T hτ hc hcpos ((⇑T)^[n] x, 0) r * cocycle A (⇑T) n x := by
  -- Reduce both cover cocycles to the cross-section flow cocycle (heights are `0`).
  rw [coverCocycle_base, coverCocycle_base]
  -- Unfold the section cocycle and split the lap counter at the return boundary.
  simp only [flowCocycleSection,
    lapCount_returnTime_add T hτ hc hcpos n hr x]
  -- The return cocycle is multiplicative across `n + (lapCount r (Tⁿ x))` laps; reorder so that the
  -- first `n` laps sit on the right and the residual laps on the left.
  rw [Nat.add_comm n (lapCount T hτ hc hcpos r ((⇑T)^[n] x)),
    suspensionCocycleReturn_add A (⇑T) (lapCount T hτ hc hcpos r ((⇑T)^[n] x)) n x,
    suspensionCocycleReturn_returnTime T A n x]

end CoverFlow

end ErgodicTheory
