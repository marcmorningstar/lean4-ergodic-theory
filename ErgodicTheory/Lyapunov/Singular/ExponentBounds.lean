/-
Copyright (c) 2026 Marcel Morgenstern. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcel Morgenstern
-/
module

public import ErgodicTheory.Lyapunov.Singular.Exponent

/-!
# The linear-in-`k` ceiling for the forward singular exponent `γ_k`

Each singular value of `A⁽ⁿ⁾(x)` is at most `‖A⁽ⁿ⁾(x)‖` (`ErgodicTheory.sigma_le_opNorm`), so
`sprod_k ≤ ‖A⁽ⁿ⁾‖^k` and `log sprod_k ≤ k · log ‖A⁽ⁿ⁾‖` in `[-∞, ∞)`. Passing to the `EReal`
`limsup` gives the bound

`γ_k(x) ≤ k · limsup_n (1/n) log ‖A⁽ⁿ⁾(x)‖`

for every `x`, with no ergodicity, integrability or invertibility hypothesis (the `EReal`
analogue of `γ_k ≤ k λ₁`).

## Main results

* `ErgodicTheory.forwardLogNormLimsup` — `limsup_n (1/n) log ‖A⁽ⁿ⁾(x)‖ ∈ [-∞, ∞]`.
* `ErgodicTheory.forwardSingularExponent_le_natCast_mul` — `γ_k(x) ≤ k · forwardLogNormLimsup`.

## References

* M. Viana, *Lectures on Lyapunov Exponents*, Cambridge Studies in Adv. Math. **145** (2014).
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator

namespace ErgodicTheory

variable {X : Type*} {T : X → X} {d : ℕ}

/-- The top forward growth rate `limsup_n (1/n) log ‖A⁽ⁿ⁾(x)‖ ∈ [-∞, ∞]` (`log 0 = -∞`). -/
noncomputable def forwardLogNormLimsup (A : X → Matrix (Fin d) (Fin d) ℝ) (T : X → X)
    (x : X) : EReal :=
  Filter.limsup (fun n : ℕ => (((n : ℝ)⁻¹ : ℝ) : EReal)
    * ENNReal.log (ENNReal.ofReal ‖cocycle A T n x‖)) atTop

/-- Linear-in-`k` upper bound: `γ_k(x) ≤ k · forwardLogNormLimsup A T x` for every `x`. -/
theorem forwardSingularExponent_le_natCast_mul (A : X → Matrix (Fin d) (Fin d) ℝ) (T : X → X)
    (k : ℕ) (x : X) :
    forwardSingularExponent A T k x ≤ (k : EReal) * forwardLogNormLimsup A T x := by
  have hterm : ∀ n : ℕ, logSprodTermE A T k n x
      ≤ (k : EReal) * ((((n : ℝ)⁻¹ : ℝ) : EReal)
        * ENNReal.log (ENNReal.ofReal ‖cocycle A T n x‖)) := by
    intro n
    have hle : sprod A T k n x ≤ ‖cocycle A T n x‖ ^ k := by
      rw [sprod]
      calc ∏ i ∈ Finset.range k,
            (Matrix.toEuclideanLin (cocycle A T n x)).singularValues i
          ≤ ∏ _i ∈ Finset.range k, ‖cocycle A T n x‖ :=
            Finset.prod_le_prod₀
              (fun i _ => (Matrix.toEuclideanLin (cocycle A T n x)).singularValues_nonneg i)
              (fun i _ => sigma_le_opNorm _ i)
        _ = ‖cocycle A T n x‖ ^ k := by rw [Finset.prod_const, Finset.card_range]
    have hlog : ENNReal.log (ENNReal.ofReal (sprod A T k n x))
        ≤ (k : EReal) * ENNReal.log (ENNReal.ofReal ‖cocycle A T n x‖) := by
      rw [← ENNReal.log_pow, ← ENNReal.ofReal_pow (norm_nonneg _)]
      exact ENNReal.log_monotone (ENNReal.ofReal_le_ofReal hle)
    rw [logSprodTermE, mul_left_comm]
    exact mul_le_mul_of_nonneg_left hlog (EReal.coe_nonneg.2 (by positivity))
  calc forwardSingularExponent A T k x
      ≤ Filter.limsup (fun n : ℕ => ((k : ℝ) : EReal) * ((((n : ℝ)⁻¹ : ℝ) : EReal)
          * ENNReal.log (ENNReal.ofReal ‖cocycle A T n x‖))) atTop :=
        Filter.limsup_le_limsup (Filter.Eventually.of_forall fun n => by
          rw [EReal.coe_natCast]; exact hterm n)
    _ = ((k : ℝ) : EReal) * forwardLogNormLimsup A T x :=
        EReal.limsup_const_mul_of_nonneg_of_ne_top (by positivity) (EReal.coe_ne_top _)
    _ = (k : EReal) * forwardLogNormLimsup A T x := by rw [EReal.coe_natCast]

end ErgodicTheory
