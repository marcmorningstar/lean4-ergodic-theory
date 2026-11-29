/-
Copyright (c) 2026 Marcel Morgenstern. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcel Morgenstern
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Flow coboundaries and the periodic-orbit obstruction

This module defines flow coboundaries for the flow version of the Livšic (Livshits) cohomological
rigidity theory, with a regularity-free definition analogous to the discrete
`ErgodicTheory.IsCoboundary`, together
with its measurable and continuous refinements (transfer function measurable, resp. continuous).

For a one-parameter flow `Φ : ℝ → Q → Q` and an observable `F : Q → ℝ`, we say `F` is a
flow coboundary if it is the time-derivative (along the flow) of a *transfer function*
`u : Q → ℝ`, read integrally:

`u (Φ t q) − u q = ∫₀ᵗ F (Φ s q) ds`   for all `q` and `t`.

No integrability or regularity is assumed; the interval integral is just a real number. This is the
flow analogue of `IsCoboundary Φ F`.

The easy direction of the flow Livšic theorem is proved here in full generality: if the integral of
`F` around some periodic orbit does not vanish, then `F` is not a flow coboundary. This is the
fundamental-theorem-of-calculus telescoping around a closed orbit and holds for any flow
`Φ : ℝ → Q → Q`.

## Main definitions

* `ErgodicTheory.IsFlowCoboundary` — `F` has a transfer function `u` along `Φ`.
* `ErgodicTheory.IsMeasurableFlowCoboundary`, `ErgodicTheory.IsContinuousFlowCoboundary` — the
  same with a measurable, resp. continuous, transfer function.

## Main results

* `ErgodicTheory.isFlowCoboundary_zero` — the zero observable is a flow coboundary of every flow
  (with `u = 0`).
* `ErgodicTheory.not_isFlowCoboundary_of_periodicOrbitIntegral_ne_zero` — the periodic-orbit
  obstruction: a nonzero orbit integral over a closed orbit forbids `F` from being a flow
  coboundary.

Reference: Katok–Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems*, §19.2
(the flow version of the Livšic obstruction).
-/

@[expose] public section

open MeasureTheory

namespace ErgodicTheory

/-- `F` is a flow coboundary for the flow `Φ : ℝ → Q → Q` if it is the flow-time derivative
(read integrally) of some transfer function `u : Q → ℝ`:
`u (Φ t q) − u q = ∫₀ᵗ F (Φ s q) ds` for all `q` and `t`. This is analogous to `IsCoboundary`; no
integrability is assumed.

By Mathlib's convention the interval integral of a non-integrable integrand is `0`, so for an `F`
that is non-integrable along all of its orbits the predicate holds trivially with `u = 0`, and the
periodic-orbit obstruction below says nothing in that case; it applies exactly when the
closed-orbit integral is nonzero. -/
def IsFlowCoboundary {Q : Type*} (Φ : ℝ → Q → Q) (F : Q → ℝ) : Prop :=
  ∃ u : Q → ℝ, ∀ (q : Q) (t : ℝ), u (Φ t q) - u q = ∫ s in (0 : ℝ)..t, F (Φ s q)

/-- `F` is a measurable flow coboundary for `Φ` if it is a flow coboundary with a measurable
transfer function. -/
def IsMeasurableFlowCoboundary {Q : Type*} [MeasurableSpace Q] (Φ : ℝ → Q → Q) (F : Q → ℝ) :
    Prop :=
  ∃ u : Q → ℝ, Measurable u ∧
    ∀ (q : Q) (t : ℝ), u (Φ t q) - u q = ∫ s in (0 : ℝ)..t, F (Φ s q)

/-- `F` is a continuous flow coboundary for `Φ` if it is a flow coboundary with a continuous
transfer function. -/
def IsContinuousFlowCoboundary {Q : Type*} [TopologicalSpace Q] (Φ : ℝ → Q → Q) (F : Q → ℝ) :
    Prop :=
  ∃ u : Q → ℝ, Continuous u ∧
    ∀ (q : Q) (t : ℝ), u (Φ t q) - u q = ∫ s in (0 : ℝ)..t, F (Φ s q)

/-- A measurable flow coboundary is a flow coboundary. -/
theorem IsMeasurableFlowCoboundary.isFlowCoboundary {Q : Type*} [MeasurableSpace Q]
    {Φ : ℝ → Q → Q} {F : Q → ℝ} (h : IsMeasurableFlowCoboundary Φ F) : IsFlowCoboundary Φ F :=
  let ⟨u, _, hu⟩ := h; ⟨u, hu⟩

/-- A continuous flow coboundary is a flow coboundary. -/
theorem IsContinuousFlowCoboundary.isFlowCoboundary {Q : Type*} [TopologicalSpace Q]
    {Φ : ℝ → Q → Q} {F : Q → ℝ} (h : IsContinuousFlowCoboundary Φ F) : IsFlowCoboundary Φ F :=
  let ⟨u, _, hu⟩ := h; ⟨u, hu⟩

/-- The zero observable is a flow coboundary of every flow, with the constant-`0` transfer
function: `u (Φ t q) − u q = 0 = ∫₀ᵗ 0 ds` (`intervalIntegral.integral_zero`). -/
theorem isFlowCoboundary_zero {Q : Type*} (Φ : ℝ → Q → Q) :
    IsFlowCoboundary Φ (fun _ => (0 : ℝ)) :=
  ⟨fun _ => 0, fun _ _ => by simp [intervalIntegral.integral_zero]⟩

/-- **Periodic-orbit obstruction (flow Livšic, easy direction).** If `q` is a periodic point of
period `P` (`Φ P q = q`) and the integral of `F` around that closed orbit does not vanish, then `F`
is not a flow coboundary of any transfer function. This is the fundamental-theorem-of-calculus
telescoping around a periodic orbit: a transfer function would force the orbit integral to equal
`u (Φ P q) − u q = u q − u q = 0`. It holds for any flow `Φ : ℝ → Q → Q`. -/
theorem not_isFlowCoboundary_of_periodicOrbitIntegral_ne_zero {Q : Type*}
    {Φ : ℝ → Q → Q} {F : Q → ℝ} {q : Q} {P : ℝ}
    (hper : Φ P q = q) (hI : (∫ s in (0 : ℝ)..P, F (Φ s q)) ≠ 0) :
    ¬ IsFlowCoboundary Φ F := by
  rintro ⟨u, hu⟩
  exact hI (by rw [← hu q P, hper, sub_self])

end ErgodicTheory
