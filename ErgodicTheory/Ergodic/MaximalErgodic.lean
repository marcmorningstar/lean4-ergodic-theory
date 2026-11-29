/-
Copyright (c) 2026 Marcel Morgenstern. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcel Morgenstern
-/
module

public import Mathlib.Dynamics.BirkhoffSum.Maximal

/-!
# The maximal ergodic inequality (Hopf/Garsia)

For an integrable `f` and a measure-preserving `T`, on the set where some forward
Birkhoff sum is positive the integral of `f` is nonnegative:
`0 ≤ ∫_{ {x | ∃ n, 0 < birkhoffSum T f (n+1) x} } f dμ`. This inequality is the
analytic gateway to the pointwise (Birkhoff) ergodic theorem.

Mathlib proves this inequality (via Garsia's maximal function `birkhoffMax`) as
`setIntegral_birkhoffSumSup_nonneg`, phrased with the `EReal`-valued supremum
`birkhoffSumSup`. This file restates it in the form used by the pointwise ergodic theorem,
with the set described by an existential over the positive Birkhoff sums.

## Main results

* `ErgodicTheory.setOf_exists_birkhoffSum_pos_eq`: the set where some positive-length Birkhoff
  sum is positive is the set where `birkhoffSumSup` is positive.
* `ErgodicTheory.setIntegral_birkhoffSum_pos_nonneg`: the maximal ergodic inequality.

## References

* A. M. Garsia, *A simple proof of E. Hopf's maximal ergodic theorem*,
  J. Math. Mech. 14 (1965), 381–382.
-/

@[expose] public section

open MeasureTheory

namespace ErgodicTheory

variable {X : Type*} {T : X → X}

/-- The set where some Birkhoff sum of positive length is positive coincides with the set where
the supremum `birkhoffSumSup T g` of all Birkhoff sums is positive (the length-`0` sum vanishes). -/
theorem setOf_exists_birkhoffSum_pos_eq (g : X → ℝ) :
    {x | ∃ n : ℕ, 0 < birkhoffSum T g (n + 1) x} = {x | 0 < birkhoffSumSup T g x} := by
  ext x
  simp only [Set.mem_ofPred_eq, birkhoffSumSup, lt_iSup_iff, EReal.coe_pos]
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n + 1, hn⟩
  · rintro ⟨n, hn⟩
    cases n with
    | zero => simp at hn
    | succ n => exact ⟨n, hn⟩

/-- **Maximal ergodic inequality** (Hopf/Garsia). For a measure-preserving `T` and an
integrable `f`, the integral of `f` over the set where some forward Birkhoff partial
sum is positive is nonnegative. This is Mathlib's `setIntegral_birkhoffSumSup_nonneg`,
with the set rewritten by `setOf_exists_birkhoffSum_pos_eq`. -/
theorem setIntegral_birkhoffSum_pos_nonneg [MeasurableSpace X] {μ : Measure X}
    (hT : MeasurePreserving T μ μ) {f : X → ℝ} (hf : Integrable f μ) :
    0 ≤ ∫ x in {x | ∃ n : ℕ, 0 < birkhoffSum T f (n + 1) x}, f x ∂μ := by
  rw [setOf_exists_birkhoffSum_pos_eq]
  exact setIntegral_birkhoffSumSup_nonneg μ hT hf

end ErgodicTheory
