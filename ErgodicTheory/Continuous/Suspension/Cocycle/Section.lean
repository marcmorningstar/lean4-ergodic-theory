/-
Copyright (c) 2026 Marcel Morgenstern. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcel Morgenstern
-/
module

public import ErgodicTheory.Continuous.Suspension.Cocycle.LapCount

/-!
# The special-flow cocycle on the base section

On the suspension of a base map `T` under a strictly positive roof `τ`, the flow advances the time
coordinate and acts linearly by the base matrix `A` once per completed lap (base return) and by the
identity between laps (Cornfeld–Fomin–Sinai, *Ergodic Theory*, Springer 1982, Ch. 11). So the matrix
accumulated by flow time `t` starting on the base section at `x` is the return cocycle
`suspensionCocycleReturn` evaluated at the lap count `lapCount T hτ hc hcpos t x`
(`ErgodicTheory.Continuous.Suspension.Cocycle.LapCount`).

## Main definitions

* `ErgodicTheory.flowCocycleSection`: `flowCocycleSection A T hτ hc hcpos t x` is the matrix
  accumulated by flow time `t` starting on the base section at `x`, namely the return cocycle at
  `lapCount t x`.

## Main results

* `ErgodicTheory.lapCount_returnTime_eq`: the lap count at the `n`-th return time is `n`.
* `ErgodicTheory.flowCocycleSection_returnTime`: at `t = returnTime n x` the flow cocycle on the
  section equals the base cocycle `cocycle A T n x`.
* `ErgodicTheory.flowCocycleSection_zero`: at flow time `0` the flow cocycle on the section is the
  identity matrix.

## Implementation notes

Measurability in `x` at fixed flow time `t` is not proved here: `lapCount t x` is a
`Nat.findGreatest` of an `x`-dependent predicate whose bound also depends on `x`.
-/

@[expose] public section

namespace ErgodicTheory

section FlowCocycleSection

variable {X : Type*} [MeasurableSpace X] {d : ℕ} (A : X → Matrix (Fin d) (Fin d) ℝ)
  (T : X ≃ᵐ X) {τ : X → ℝ} (hτ : Measurable τ) {c : ℝ}

/-- The special-flow cocycle on the base section: the matrix accumulated by the suspension flow
over flow time `t` starting from the cross-section point `x`, namely the return cocycle
`suspensionCocycleReturn A T n x` at the number `n = lapCount t x` of completed laps. -/
noncomputable def flowCocycleSection (hc : ∀ x, c ≤ τ x) (hcpos : 0 < c) (t : ℝ) (x : X) :
    Matrix (Fin d) (Fin d) ℝ :=
  suspensionCocycleReturn A (⇑T) (lapCount T hτ hc hcpos t x) x

/-- At the flow time `returnTime n x`, the number of completed laps is `n`. The lower half of the
first-passage sandwich gives `lapCount … ≤ n` by strict monotonicity of the return times; the upper
half gives `n ≤ lapCount …`. -/
theorem lapCount_returnTime_eq (hc : ∀ x, c ≤ τ x) (hcpos : 0 < c) (n : ℕ) (x : X) :
    lapCount T hτ hc hcpos (returnTime T hτ n x) x = n := by
  have hmono : StrictMono (fun m : ℕ => returnTime T hτ m x) :=
    returnTime_strictMono T hτ hc hcpos x
  have ht : 0 ≤ returnTime T hτ n x := by
    have := hmono.monotone (Nat.zero_le n)
    simpa only [returnTime_zero] using this
  -- Lower-bound half: `returnTime (lapCount …) x ≤ returnTime n x`, so `lapCount … ≤ n`.
  have hle : lapCount T hτ hc hcpos (returnTime T hτ n x) x ≤ n := by
    have hsand := lapCount_returnTime_le T hτ hc hcpos ht x
    exact hmono.le_iff_le.mp hsand
  -- Upper-bound half: `returnTime n x < returnTime (lapCount … + 1) x`, so `n < lapCount … + 1`.
  have hge : n ≤ lapCount T hτ hc hcpos (returnTime T hτ n x) x := by
    have hsand := lapCount_lt_returnTime_succ T hτ hc hcpos ht x
    have : n < lapCount T hτ hc hcpos (returnTime T hτ n x) x + 1 := hmono.lt_iff_lt.mp hsand
    exact Nat.lt_succ_iff.mp this
  exact le_antisymm hle hge

/-- At `t = returnTime n x` the section flow cocycle is the base cocycle `cocycle A T n x`, by
`lapCount_returnTime_eq`. -/
theorem flowCocycleSection_returnTime (hc : ∀ x, c ≤ τ x) (hcpos : 0 < c) (n : ℕ) (x : X) :
    flowCocycleSection A T hτ hc hcpos (returnTime T hτ n x) x = cocycle A (⇑T) n x := by
  simp only [flowCocycleSection, lapCount_returnTime_eq T hτ hc hcpos n x,
    suspensionCocycleReturn_returnTime]

/-- At flow time `0` the section flow cocycle is the identity matrix, since
`lapCount 0 x = 0`. -/
theorem flowCocycleSection_zero (hc : ∀ x, c ≤ τ x) (hcpos : 0 < c) (x : X) :
    flowCocycleSection A T hτ hc hcpos 0 x = 1 := by
  have h0 : lapCount T hτ hc hcpos (returnTime T hτ 0 x) x = 0 :=
    lapCount_returnTime_eq T hτ hc hcpos 0 x
  rw [returnTime_zero] at h0
  simp only [flowCocycleSection, h0, suspensionCocycleReturn_zero]

end FlowCocycleSection

end ErgodicTheory
