/-
Copyright (c) 2026 Marcel Morgenstern. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcel Morgenstern
-/
module

public import ErgodicTheory.Continuous.Suspension.Cocycle.Section

/-!
# Lap counts of the special flow

This module proves how the lap counter `lapCount` of
`ErgodicTheory.Continuous.Suspension.Cocycle.LapCount` behaves when the elapsed flow time grows and
when the starting base point is shifted past a whole number of completed laps (the special-flow
bookkeeping of Cornfeld–Fomin–Sinai, *Ergodic Theory*, Springer 1982, Ch. 11):

* **monotonicity in time**: more elapsed flow time completes at least as many laps;
* **additivity at a return boundary**: the laps completed by time `returnTime n x + r` starting
  from `x` are the `n` laps already finished plus the laps completed by the residual time `r`
  starting from `Tⁿ x`.

Both follow from the first-passage sandwich
`returnTime (lapCount t x) x ≤ t < returnTime (lapCount t x + 1) x` and return-time additivity
(`returnTime_add` of `ErgodicTheory.Continuous.Suspension.Cocycle.Return`), via uniqueness of the
sandwiched index.

## Main results

* `ErgodicTheory.lapCount_unique`: the lap count is the unique index sandwiched by the strictly
  increasing return times, `returnTime m x ≤ t < returnTime (m + 1) x → lapCount t x = m`.
* `ErgodicTheory.lapCount_mono`: `lapCount s x ≤ lapCount t x` whenever `0 ≤ s ≤ t`.
* `ErgodicTheory.lapCount_returnTime_add`: the lap count at a return boundary splits additively,
  `lapCount (returnTime n x + r) x = n + lapCount r (Tⁿ x)` for `0 ≤ r`.
-/

@[expose] public section

namespace ErgodicTheory

section CoverCocycle

variable {X : Type*} [MeasurableSpace X] (T : X ≃ᵐ X) {τ : X → ℝ} (hτ : Measurable τ) {c : ℝ}

/-- The flow time `returnTime n x` to the `n`-th base return is nonnegative, since
`returnTime 0 x = 0` and the return times are monotone under a positive roof. -/
theorem returnTime_nonneg (hc : ∀ x, c ≤ τ x) (hcpos : 0 < c) (n : ℕ) (x : X) :
    0 ≤ returnTime T hτ n x := by
  have hmono : StrictMono (fun m : ℕ => returnTime T hτ m x) :=
    returnTime_strictMono T hτ hc hcpos x
  have := hmono.monotone (Nat.zero_le n)
  simpa only [returnTime_zero] using this

/-- Because the return times strictly increase, any index `m` with
`returnTime m x ≤ t < returnTime (m + 1) x` is the lap count `lapCount t x`. -/
theorem lapCount_unique (hc : ∀ x, c ≤ τ x) (hcpos : 0 < c) {t : ℝ} (ht : 0 ≤ t) (x : X) {m : ℕ}
    (hlo : returnTime T hτ m x ≤ t) (hhi : t < returnTime T hτ (m + 1) x) :
    lapCount T hτ hc hcpos t x = m := by
  have hmono : StrictMono (fun k : ℕ => returnTime T hτ k x) :=
    returnTime_strictMono T hτ hc hcpos x
  -- Compare the two sandwiches `returnTime (lapCount …) ≤ t < returnTime (lapCount … + 1)`
  -- and `returnTime m ≤ t < returnTime (m + 1)` through strict monotonicity of the return times.
  have hsand_lo := lapCount_returnTime_le T hτ hc hcpos ht x
  have hsand_hi := lapCount_lt_returnTime_succ T hτ hc hcpos ht x
  -- `lapCount ≤ m`: else `m + 1 ≤ lapCount`, so `returnTime (m+1) ≤ returnTime (lapCount) ≤ t`.
  have hle : lapCount T hτ hc hcpos t x ≤ m := by
    by_contra h
    rw [not_le] at h
    have : returnTime T hτ (m + 1) x ≤ t :=
      le_trans (hmono.monotone (Nat.succ_le_of_lt h)) hsand_lo
    linarith
  -- `m ≤ lapCount`: else `lapCount + 1 ≤ m`, so `returnTime m ≤ t` and the strict upper bound
  -- `t < returnTime (lapCount + 1) x` collide via `returnTime (lapCount + 1) ≤ returnTime m`.
  have hge : m ≤ lapCount T hτ hc hcpos t x := by
    by_contra h
    rw [not_le] at h
    have : returnTime T hτ (lapCount T hτ hc hcpos t x + 1) x ≤ t :=
      le_trans (hmono.monotone (Nat.succ_le_of_lt h)) hlo
    linarith
  exact le_antisymm hle hge

/-- For `0 ≤ s ≤ t`, the flow completes at least as many laps by time `t` as by time `s`:
`lapCount s x ≤ lapCount t x`. Proved from the first-passage sandwich at `s` (lower half) and at
`t` (upper half) through the strict monotonicity of the return times. -/
theorem lapCount_mono (hc : ∀ x, c ≤ τ x) (hcpos : 0 < c) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (x : X) : lapCount T hτ hc hcpos s x ≤ lapCount T hτ hc hcpos t x := by
  have ht : 0 ≤ t := le_trans hs hst
  have hmono : StrictMono (fun k : ℕ => returnTime T hτ k x) :=
    returnTime_strictMono T hτ hc hcpos x
  -- `returnTime (lapCount s x) x ≤ s ≤ t < returnTime (lapCount t x + 1) x`.
  have hlo := lapCount_returnTime_le T hτ hc hcpos hs x
  have hhi := lapCount_lt_returnTime_succ T hτ hc hcpos ht x
  have hchain : returnTime T hτ (lapCount T hτ hc hcpos s x) x
      < returnTime T hτ (lapCount T hτ hc hcpos t x + 1) x := by linarith
  have := hmono.lt_iff_lt.mp hchain
  exact Nat.lt_succ_iff.mp this

/-- Starting on the cross-section at `x`, the laps completed by flow time `returnTime n x + r`
(for `0 ≤ r`) are the `n` laps finished by the `n`-th return plus the laps completed by the
residual time `r` started from `Tⁿ x`: `lapCount (returnTime n x + r) x = n + lapCount r (Tⁿ x)`.
The candidate index `n + lapCount r (Tⁿ x)` satisfies the first-passage sandwich for the boundary
time by `returnTime_add`, so the claim follows from `lapCount_unique`. -/
theorem lapCount_returnTime_add (hc : ∀ x, c ≤ τ x) (hcpos : 0 < c) (n : ℕ) {r : ℝ} (hr : 0 ≤ r)
    (x : X) :
    lapCount T hτ hc hcpos (returnTime T hτ n x + r) x
      = n + lapCount T hτ hc hcpos r ((⇑T)^[n] x) := by
  set y := (⇑T)^[n] x with hy
  -- The boundary time is nonnegative.
  have htn : 0 ≤ returnTime T hτ n x := returnTime_nonneg T hτ hc hcpos n x
  have ht : 0 ≤ returnTime T hτ n x + r := by linarith
  -- Residual sandwich at the shifted base point `y`.
  have hrlo := lapCount_returnTime_le T hτ hc hcpos hr y
  have hrhi := lapCount_lt_returnTime_succ T hτ hc hcpos hr y
  -- Lower half of the boundary sandwich, via `returnTime ((lapCount r y) + n) x`.
  have hlo : returnTime T hτ (n + lapCount T hτ hc hcpos r y) x
      ≤ returnTime T hτ n x + r := by
    have hsplit : returnTime T hτ (lapCount T hτ hc hcpos r y + n) x
        = returnTime T hτ (lapCount T hτ hc hcpos r y) y + returnTime T hτ n x :=
      returnTime_add T hτ (lapCount T hτ hc hcpos r y) n x
    rw [Nat.add_comm n (lapCount T hτ hc hcpos r y), hsplit]
    linarith
  -- Upper half of the boundary sandwich, via `returnTime ((lapCount r y + 1) + n) x`.
  have hhi : returnTime T hτ n x + r
      < returnTime T hτ (n + lapCount T hτ hc hcpos r y + 1) x := by
    have hsplit : returnTime T hτ (lapCount T hτ hc hcpos r y + 1 + n) x
        = returnTime T hτ (lapCount T hτ hc hcpos r y + 1) y + returnTime T hτ n x :=
      returnTime_add T hτ (lapCount T hτ hc hcpos r y + 1) n x
    have hreorder : n + lapCount T hτ hc hcpos r y + 1
        = lapCount T hτ hc hcpos r y + 1 + n := by ring
    rw [hreorder, hsplit]
    linarith
  exact lapCount_unique T hτ hc hcpos ht x hlo hhi

end CoverCocycle

end ErgodicTheory
