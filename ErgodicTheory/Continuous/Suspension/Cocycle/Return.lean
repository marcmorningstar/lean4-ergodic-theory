/-
Copyright (c) 2026 Marcel Morgenstern. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcel Morgenstern
-/
module

public import ErgodicTheory.Continuous.Suspension.Exponent.ReturnTime

/-!
# The suspension return cocycle

This module defines the linear cocycle of a suspension sampled at base-return times. On the
suspension of a base map `T` under a roof function `τ`, the flow `ζ_t` advances the time coordinate,
and the linear action is the identity between base returns and the base matrix `A` at each return.
After `n` returns starting from a base point `x` on the cross-section, the accumulated linear action
is the iterated cocycle `cocycle A T n x`, and the elapsed flow time is the roof Birkhoff sum
`roofSum T hτ n x` (`returnTime`).

## Main definitions

* `ErgodicTheory.suspensionCocycleReturn`: the return cocycle `n ↦ cocycle A T n x`,
  the linear action accumulated over `n` base returns from the cross-section point `x`.
* `ErgodicTheory.returnTime`: the flow time `roofSum T hτ n x` elapsed over `n` returns from `x`.

## Main results

* `ErgodicTheory.suspensionCocycleReturn_add`: multiplicativity,
  `suspensionCocycleReturn A T (m + n) x = suspensionCocycleReturn A T m (T^[n] x)
  * suspensionCocycleReturn A T n x`.
* `ErgodicTheory.returnTime_add`: additivity of the return time along the cross-section orbit,
  `returnTime (m + n) x = returnTime m (T^[n] x) + returnTime n x`.
* `ErgodicTheory.measurable_suspensionCocycleReturn`: each return level is measurable.
* `ErgodicTheory.suspensionCocycleReturn_returnTime`: at the `n`-th return the accumulated linear
  action is `cocycle A T n x`.

## Implementation notes

No `ErgodicTheory.FlowCocycle` over `ErgodicTheory.SuspensionSpace T hτ` is constructed. Such a
cocycle `Ψ t [x, s]` would have to count the base returns crossed by the flow of duration `t` from
the representative `(x, s)`, i.e. descend the first-return structure
(`suspension_exists_unique_act_mem`) to the quotient. The flow-time exponent is instead stated on
the cover `X × ℝ` (`ErgodicTheory.coverCocycle`) and transferred to the quotient as a growth rate.
-/

@[expose] public section

open MeasureTheory

namespace ErgodicTheory

variable {X : Type*} {d : ℕ}

section ReturnCocycle

/-- The suspension return cocycle: the linear action accumulated over `n` base returns of the
suspension flow starting from the cross-section point `x`, i.e. the iterated cocycle
`cocycle A T n x`. -/
noncomputable def suspensionCocycleReturn (A : X → Matrix (Fin d) (Fin d) ℝ) (T : X → X)
    (n : ℕ) (x : X) : Matrix (Fin d) (Fin d) ℝ :=
  cocycle A T n x

@[simp] theorem suspensionCocycleReturn_zero (A : X → Matrix (Fin d) (Fin d) ℝ) (T : X → X)
    (x : X) : suspensionCocycleReturn A T 0 x = 1 := rfl

@[simp] theorem suspensionCocycleReturn_one (A : X → Matrix (Fin d) (Fin d) ℝ) (T : X → X)
    (x : X) : suspensionCocycleReturn A T 1 x = A x := cocycle_one A T x

/-- Over `m + n` base returns the accumulated linear action is the action over the last `m`
returns (started from `T^[n] x`) times the action over the first `n` returns. This is
`cocycle_add`. -/
theorem suspensionCocycleReturn_add (A : X → Matrix (Fin d) (Fin d) ℝ) (T : X → X)
    (m n : ℕ) (x : X) :
    suspensionCocycleReturn A T (m + n) x
      = suspensionCocycleReturn A T m (T^[n] x) * suspensionCocycleReturn A T n x :=
  cocycle_add A T m n x

/-- Each return level of the suspension return cocycle is measurable, given a measurable generator
`A` and measurable base dynamics `T`. -/
theorem measurable_suspensionCocycleReturn [MeasurableSpace X]
    {A : X → Matrix (Fin d) (Fin d) ℝ} (hA : Measurable A) {T : X → X} (hT : Measurable T)
    (n : ℕ) : Measurable (fun x => suspensionCocycleReturn A T n x) :=
  measurable_cocycle hA hT n

end ReturnCocycle

section ReturnTime

variable {X : Type*} [MeasurableSpace X] (T : X ≃ᵐ X) {τ : X → ℝ} (hτ : Measurable τ)

/-- The return time of the suspension flow after `n` base returns from the cross-section point
`x`: the roof Birkhoff sum `roofSum T hτ n x = τ x + τ (T x) + ⋯ + τ (T^[n-1] x)`, i.e. the flow
time between `[x, 0]` and its `n`-th return to the cross-section. -/
noncomputable def returnTime (n : ℕ) (x : X) : ℝ := roofSum T hτ (n : ℤ) x

@[simp] theorem returnTime_zero (x : X) : returnTime T hτ 0 x = 0 := by
  simp [returnTime, roofSum_zero]

/-- The return time as a Birkhoff sum of the roof along the base map. -/
theorem returnTime_eq_birkhoffSum (n : ℕ) (x : X) :
    returnTime T hτ n x = birkhoffSum (⇑T) τ n x :=
  roofSum_natCast_eq_birkhoffSum T hτ n x

/-- **Return-time additivity.** The flow time over `m + n` returns is the time over the last `m`
returns (from `T^[n] x`) plus the time over the first `n` returns. -/
theorem returnTime_add (m n : ℕ) (x : X) :
    returnTime T hτ (m + n) x
      = returnTime T hτ m ((⇑T)^[n] x) + returnTime T hτ n x := by
  simp only [returnTime_eq_birkhoffSum]
  rw [add_comm m n, birkhoffSum_add_right_apply]
  ring

end ReturnTime

section ReturnIdentity

variable {X : Type*} [MeasurableSpace X] (T : X ≃ᵐ X) {τ : X → ℝ} (hτ : Measurable τ)

/-- At flow time `returnTime T hτ n x` (the `n`-th return), the return cocycle along the
cross-section orbit of `x` is the iterated base cocycle `cocycle A T n x`. -/
theorem suspensionCocycleReturn_returnTime (A : X → Matrix (Fin d) (Fin d) ℝ) (n : ℕ) (x : X) :
    suspensionCocycleReturn A (⇑T) n x = cocycle A (⇑T) n x :=
  rfl

end ReturnIdentity

end ErgodicTheory
