/-
Copyright (c) 2026 Marcel Morgenstern. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcel Morgenstern
-/
module

public import ErgodicTheory.Continuous.Suspension.Cocycle.Descent
public import ErgodicTheory.Continuous.Suspension.Exponent.ReturnTime
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Orbit re-basing of the cover cocycle

The cover flow cocycle `coverCocycle` of `ErgodicTheory.Continuous.Suspension.Cocycle.CoverFlow`
does not descend to a matrix on the orbit quotient `SuspensionSpace T hτ`, but its growth rate
does. This module generalizes the single-lap identity `coverCocycle_one_lap` of
`ErgodicTheory.Continuous.Suspension.Cocycle.Descent` (on points `(x, 0)`) to arbitrary height `s`
and `n` laps of the orbit action `suspensionAct (n : ℤ)`, and derives two-sided operator-norm
bounds with constants independent of the flow time. See Cornfeld–Fomin–Sinai, *Ergodic Theory*
(Springer 1982), Ch. 11, for special flows, and Bessa–Varandas for Lyapunov exponents of
suspension flows.

The orbit action is `suspensionAct (n : ℤ) (x, s) = (baseIter n x, s − roofSum n x)`
(`suspensionAct_eq`), which for natural `n` is `((⇑T)^[n] x, s − returnTime n x)`. If
`returnTime n x ≤ s + t`, advancing the suspension flow for time `t` from `(x, s)` equals advancing
for time `t` from `suspensionAct (n : ℤ) (x, s)`, post-multiplied by `cocycle A T n x`. After taking
`log` and dividing by `t`, this fixed factor does not affect the growth rate.

## Main results

* `ErgodicTheory.coverCocycle_suspensionAct_rebasing`: for `n : ℕ`, height `s` and flow time `t`
  with `returnTime n x ≤ s + t`,
  `coverCocycle (x, s) t = coverCocycle (suspensionAct (n : ℤ) (x, s)) t * cocycle A T n x`.
* `ErgodicTheory.coverCocycle_suspensionAct_opNorm_le`:
  `‖coverCocycle (x, s) t‖ ≤ ‖coverCocycle (suspensionAct (n : ℤ) (x, s)) t‖ * ‖cocycle A T n x‖`.
* `ErgodicTheory.coverCocycle_suspensionAct_rebasing_inv`: if `IsUnit (cocycle A T n x).det`,
  `coverCocycle (suspensionAct (n : ℤ) (x, s)) t = coverCocycle (x, s) t * (cocycle A T n x)⁻¹`.
* `ErgodicTheory.coverCocycle_suspensionAct_opNorm_ge`: under the same hypothesis,
  `‖coverCocycle (suspensionAct (n : ℤ) (x, s)) t‖
      ≤ ‖coverCocycle (x, s) t‖ * ‖(cocycle A T n x)⁻¹‖`.

## Implementation notes

To turn the multiplicative bounds into an additive bound on `log ‖coverCocycle · t‖`, both norms
must be positive (otherwise `Real.log` of a zero norm is `0`); this holds when the matrices `A x`
are invertible.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace ErgodicTheory

section GrowthDescent

variable {X : Type*} [MeasurableSpace X] {d : ℕ} (A : X → Matrix (Fin d) (Fin d) ℝ)
  (T : X ≃ᵐ X) {τ : X → ℝ} (hτ : Measurable τ) {c : ℝ}

/-- **Orbit re-basing identity.** If `returnTime n x ≤ s + t`, advancing the suspension flow for
time `t` from the cover point `(x, s)` equals advancing for time `t` from the orbit point
`suspensionAct (n : ℤ) (x, s) = ((⇑T)^[n] x, s − returnTime n x)`, post-multiplied by
`cocycle A T n x`:
`coverCocycle (x, s) t = coverCocycle (suspensionAct (n : ℤ) (x, s)) t * cocycle A T n x`.

Both sides unfold to `flowCocycleSection` at the total elapsed heights `s + t` and
`(s − returnTime n x) + t`; the claim is then `coverCocycle_section_returnTime`. -/
theorem coverCocycle_suspensionAct_rebasing (hc : ∀ x, c ≤ τ x) (hcpos : 0 < c) (n : ℕ) (x : X)
    (s t : ℝ) (hst : returnTime T hτ n x ≤ s + t) :
    coverCocycle A T hτ hc hcpos (x, s) t
      = coverCocycle A T hτ hc hcpos (suspensionAct T hτ (n : ℤ) (x, s)) t
          * cocycle A (⇑T) n x := by
  -- The residual flow time left after clearing the `n` laps.
  set r : ℝ := s + t - returnTime T hτ n x with hr_def
  have hr : 0 ≤ r := by rw [hr_def]; linarith
  -- Re-base the orbit point: `suspensionAct n (x, s) = ((⇑T)^[n] x, s − returnTime n x)`.
  have hact : suspensionAct T hτ (n : ℤ) (x, s)
      = ((⇑T)^[n] x, s - returnTime T hτ n x) := by
    rw [suspensionAct_eq, baseIter_natCast]
    simp only [returnTime]
  rw [hact]
  -- Both cover cocycles unfold to `flowCocycleSection` of their total elapsed heights:
  -- LHS height `s + t`; RHS height `(s − returnTime n x) + t`.
  simp only [coverCocycle]
  -- Rewrite the two elapsed heights as `returnTime n x + r` and `r` respectively.
  have hheightL : s + t = returnTime T hτ n x + r := by rw [hr_def]; ring
  have hheightR : s - returnTime T hτ n x + t = r := by rw [hr_def]; ring
  rw [hheightL, hheightR]
  -- This is the section return identity, in cover form.
  have hsec := coverCocycle_section_returnTime A T hτ hc hcpos n hr x
  simp only [coverCocycle, zero_add] at hsec
  exact hsec

/-- Operator-norm form of `coverCocycle_suspensionAct_rebasing`:
`‖coverCocycle (x, s) t‖ ≤ ‖coverCocycle (suspensionAct (n : ℤ) (x, s)) t‖ * ‖cocycle A T n x‖`. -/
theorem coverCocycle_suspensionAct_opNorm_le (hc : ∀ x, c ≤ τ x) (hcpos : 0 < c) (n : ℕ) (x : X)
    (s t : ℝ) (hst : returnTime T hτ n x ≤ s + t) :
    ‖coverCocycle A T hτ hc hcpos (x, s) t‖
      ≤ ‖coverCocycle A T hτ hc hcpos (suspensionAct T hτ (n : ℤ) (x, s)) t‖
          * ‖cocycle A (⇑T) n x‖ := by
  rw [coverCocycle_suspensionAct_rebasing A T hτ hc hcpos n x s t hst]
  exact Matrix.l2_opNorm_mul _ _

/-- If the base cocycle `cocycle A T n x` is invertible, the re-basing identity can be solved for
the re-based cover cocycle:
`coverCocycle (suspensionAct (n : ℤ) (x, s)) t = coverCocycle (x, s) t * (cocycle A T n x)⁻¹`. -/
theorem coverCocycle_suspensionAct_rebasing_inv (hc : ∀ x, c ≤ τ x) (hcpos : 0 < c) (n : ℕ) (x : X)
    (s t : ℝ) (hst : returnTime T hτ n x ≤ s + t)
    (hU : IsUnit (cocycle A (⇑T) n x).det) :
    coverCocycle A T hτ hc hcpos (suspensionAct T hτ (n : ℤ) (x, s)) t
      = coverCocycle A T hτ hc hcpos (x, s) t * (cocycle A (⇑T) n x)⁻¹ := by
  rw [coverCocycle_suspensionAct_rebasing A T hτ hc hcpos n x s t hst,
    Matrix.mul_nonsing_inv_cancel_right _ _ hU]

/-- Operator-norm form of `coverCocycle_suspensionAct_rebasing_inv`:
`‖coverCocycle (suspensionAct (n : ℤ) (x, s)) t‖ ≤ ‖coverCocycle (x, s) t‖ * ‖(cocycle A T n x)⁻¹‖`.
Together with `coverCocycle_suspensionAct_opNorm_le` this bounds each norm by the other up to
constants independent of `t`. -/
theorem coverCocycle_suspensionAct_opNorm_ge (hc : ∀ x, c ≤ τ x) (hcpos : 0 < c) (n : ℕ) (x : X)
    (s t : ℝ) (hst : returnTime T hτ n x ≤ s + t)
    (hU : IsUnit (cocycle A (⇑T) n x).det) :
    ‖coverCocycle A T hτ hc hcpos (suspensionAct T hτ (n : ℤ) (x, s)) t‖
      ≤ ‖coverCocycle A T hτ hc hcpos (x, s) t‖ * ‖(cocycle A (⇑T) n x)⁻¹‖ := by
  rw [coverCocycle_suspensionAct_rebasing_inv A T hτ hc hcpos n x s t hst hU]
  exact Matrix.l2_opNorm_mul _ _

end GrowthDescent

end ErgodicTheory
