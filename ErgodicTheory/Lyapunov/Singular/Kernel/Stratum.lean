/-
Copyright (c) 2026 Marcel Morgenstern. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcel Morgenstern
-/
module

public import ErgodicTheory.Lyapunov.Singular.Exponent

/-!
# The `−∞` volume stratum of a singular cocycle

For a possibly singular cocycle, the cumulative forward singular exponent
`γ_k = ErgodicTheory.forwardSingularExponent A T k ∈ [-∞, ∞]` can be `-∞`: the top-`k` volumes
`sprod_k(A⁽ⁿ⁾ x)` decay super-exponentially, in particular whenever they vanish eventually (rank
drop below `k`). This module records the corresponding stratum

`singularKernelSet A T k = {x | γ_k(x) = -∞}`

and its measurability. Under ergodicity `γ_k` is a.e. constant
(`ErgodicTheory.tendsto_forwardSingularExponent`), so this set is null or conull.

## Main results

* `ErgodicTheory.measurableSet_singularKernelSet` and its complement
  `ErgodicTheory.measurableSet_finiteSingularExponent`.
* `ErgodicTheory.mem_singularKernelSet_of_eventually_sprod_eq_zero` — exact eventual collapse of
  `k`-volumes puts `x` in the stratum.

## References

* M. S. Raghunathan, *A proof of Oseledec's multiplicative ergodic theorem*, Israel J. Math. **32**
  (1979), 356–362.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace ErgodicTheory

variable {X : Type*} [MeasurableSpace X] {T : X → X} {d : ℕ}

/-- The `-∞` stratum of the top-`k` volume growth: `{x | γ_k(x) = -∞}`. -/
def singularKernelSet (A : X → Matrix (Fin d) (Fin d) ℝ) (T : X → X) (k : ℕ) : Set X :=
  {x | forwardSingularExponent A T k x = ⊥}

omit [MeasurableSpace X] in
theorem mem_singularKernelSet {A : X → Matrix (Fin d) (Fin d) ℝ} {T : X → X} {k : ℕ} {x : X} :
    x ∈ singularKernelSet A T k ↔ forwardSingularExponent A T k x = ⊥ :=
  Iff.rfl

/-- The `-∞` stratum is measurable. -/
theorem measurableSet_singularKernelSet {A : X → Matrix (Fin d) (Fin d) ℝ}
    (hAmeas : Measurable A) (hTmeas : Measurable T) (k : ℕ) :
    MeasurableSet (singularKernelSet A T k) :=
  (measurableSet_singleton (⊥ : EReal)).preimage
    (measurable_forwardSingularExponent hAmeas hTmeas k)

/-- The complementary finite-exponent set `{x | -∞ < γ_k(x)}` is measurable. -/
theorem measurableSet_finiteSingularExponent {A : X → Matrix (Fin d) (Fin d) ℝ}
    (hAmeas : Measurable A) (hTmeas : Measurable T) (k : ℕ) :
    MeasurableSet {x | ⊥ < forwardSingularExponent A T k x} :=
  measurableSet_Ioi.preimage (measurable_forwardSingularExponent hAmeas hTmeas k)

omit [MeasurableSpace X] in
/-- **Exact collapse gives `-∞`.** If the top-`k` volumes of `A⁽ⁿ⁾(x)` vanish for all large `n`
(rank of `A⁽ⁿ⁾(x)` eventually `< k`), then `x` lies in the `-∞` stratum. -/
theorem mem_singularKernelSet_of_eventually_sprod_eq_zero {A : X → Matrix (Fin d) (Fin d) ℝ}
    {k : ℕ} {x : X} (h : ∀ᶠ n in atTop, sprod A T k n x = 0) :
    x ∈ singularKernelSet A T k := by
  have h' : ∀ᶠ n in atTop, logSprodTermE A T k n x = ⊥ := by
    filter_upwards [h, eventually_ge_atTop 1] with n hn hn1
    have hpos : (0 : ℝ) < (n : ℝ)⁻¹ := inv_pos.2 (by exact_mod_cast hn1)
    rw [logSprodTermE, hn, ENNReal.ofReal_zero, ENNReal.log_zero,
      EReal.mul_bot_of_pos (EReal.coe_pos.2 hpos)]
  rw [mem_singularKernelSet, forwardSingularExponent, limsup_congr h', limsup_const]

omit [MeasurableSpace X] in
/-- The complement of the `-∞` stratum is the finite-exponent set. -/
theorem singularKernelSet_compl_eq (A : X → Matrix (Fin d) (Fin d) ℝ) (T : X → X) (k : ℕ) :
    (singularKernelSet A T k)ᶜ = {x | ⊥ < forwardSingularExponent A T k x} := by
  ext x
  simp only [Set.mem_compl_iff, mem_singularKernelSet, Set.mem_ofPred_eq, bot_lt_iff_ne_bot]

end ErgodicTheory
