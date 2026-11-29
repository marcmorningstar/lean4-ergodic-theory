/-
Copyright (c) 2026 Marcel Morgenstern. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcel Morgenstern
-/
module

public import ErgodicTheory.Continuous.Suspension.Exponent.BoundedRoof
public import ErgodicTheory.Continuous.Suspension.Exponent.ReturnTimeMeasurable

/-!
# The full-time special-flow exponent set: return-time description and measurability

For a fixed value `L : ℝ` and a bounded roof `c ≤ τ ≤ C`, the set of base points carrying the
full-time cover-cocycle growth rate `L`,

`{x | Real.log ‖coverCocycle A T hτ hc hcpos (x, 0) t‖ / t → L  as t → ∞}`,

coincides with the set of base points carrying the discrete return-time growth rate `L`,

`{x | Real.log ‖cocycle A (⇑T) n x‖ / returnTime T hτ n x → L  as n → ∞}`.

The two inclusions are pointwise versions of the arguments in
`ErgodicTheory.Continuous.Suspension.Exponent.BoundedRoof`:

* **Full ⟹ discrete** (`tendsto_returnTimeExp_of_coverCocycle`): sample the full-time limit along
  the return times `t = returnTime T hτ n x → ∞` and use `coverCocycle_returnTime_norm_eq`. This
  direction needs only the lower roof bound.
* **Discrete ⟹ full** (`tendsto_coverCocycle_of_returnTimeExp`): factor the full-time ratio by
  `log_coverCocycle_div_eq_lapCount` as the time-distortion factor (which `→ 1` by
  `lapCount_returnTime_div_tendsto_one`) times the discrete ratio at the lap count. This direction
  needs the upper roof bound `τ ≤ C`.

The discrete set is a limit set of an `ℕ`-indexed sequence of measurable functions, so the
full-time exponent set is measurable (`measurableSet_coverCocycle_exponent`).

For special flows see Cornfeld–Fomin–Sinai, *Ergodic Theory* (Springer 1982), Ch. 11.

## Main results

* `ErgodicTheory.tendsto_returnTimeExp_of_coverCocycle`: full-time exponent ⟹ discrete return-time
  exponent.
* `ErgodicTheory.tendsto_coverCocycle_of_returnTimeExp`: discrete return-time exponent ⟹ full-time
  exponent, under a bounded roof.
* `ErgodicTheory.coverCocycle_exponent_set_eq`: the two exponent sets coincide, for every value `L`.
* `ErgodicTheory.measurableSet_coverCocycle_exponent`: the full-time exponent set is measurable.

## Implementation notes

The discrete set is written as `Real.log ‖cocycle A (⇑T) n x‖ / returnTime T hτ n x` so that it
matches `MeasureTheory.measurableSet_tendsto` with `measurable_logNorm_div_returnTime`.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator

namespace ErgodicTheory

section ExponentSetEquiv

variable {X : Type*} [MeasurableSpace X] {d : ℕ} (A : X → Matrix (Fin d) (Fin d) ℝ)
  (T : X ≃ᵐ X) {τ : X → ℝ} (hτ : Measurable τ) {c C : ℝ}

/-- If `Real.log ‖coverCocycle (x, 0) t‖ / t → L` as the real `t → ∞`, then
`Real.log ‖cocycle A (⇑T) n x‖ / returnTime T hτ n x → L` as `n → ∞`. The discrete ratio is the
full-time ratio sampled along `t = returnTime T hτ n x → ∞`, by `coverCocycle_returnTime_norm_eq`.
Only the lower roof bound `0 < c ≤ τ` is needed. -/
theorem tendsto_returnTimeExp_of_coverCocycle (hc : ∀ x, c ≤ τ x) (hcpos : 0 < c) (x : X) {L : ℝ}
    (hfull : Tendsto (fun t : ℝ => Real.log ‖coverCocycle A T hτ hc hcpos (x, 0) t‖ / t)
      atTop (𝓝 L)) :
    Tendsto (fun n : ℕ => Real.log ‖cocycle A (⇑T) n x‖ / returnTime T hτ n x) atTop (𝓝 L) := by
  -- Sample the full-time limit along the return-time subsequence `t = returnTime n x → ∞`.
  have hrt : Tendsto (fun n : ℕ => returnTime T hτ n x) atTop atTop :=
    returnTime_tendsto_atTop T hτ hc hcpos x
  have hcomp := hfull.comp hrt
  -- Rewrite the sampled ratio: the cover-cocycle norm at the return time is the base cocycle norm.
  refine hcomp.congr (fun n => ?_)
  simp only [Function.comp_apply]
  rw [coverCocycle_returnTime_norm_eq A T hτ hc hcpos n x]

/-- If `Real.log ‖cocycle A (⇑T) n x‖ / returnTime T hτ n x → L` as `n → ∞`, then under a bounded
roof `c ≤ τ ≤ C`, `Real.log ‖coverCocycle (x, 0) t‖ / t → L` as the real `t → ∞`. The full-time
ratio factors (`log_coverCocycle_div_eq_lapCount`) as `returnTime (lapCount t x) x / t`, which
tends to `1` (`lapCount_returnTime_div_tendsto_one`), times the discrete ratio at the lap count,
which tends to `L` (`lapCount_tendsto_atTop`). -/
theorem tendsto_coverCocycle_of_returnTimeExp (hc : ∀ x, c ≤ τ x) (hcpos : 0 < c)
    (hC : ∀ x, τ x ≤ C) (x : X) {L : ℝ}
    (hdisc : Tendsto (fun n : ℕ => Real.log ‖cocycle A (⇑T) n x‖ / returnTime T hτ n x)
      atTop (𝓝 L)) :
    Tendsto (fun t : ℝ => Real.log ‖coverCocycle A T hτ hc hcpos (x, 0) t‖ / t) atTop (𝓝 L) := by
  set N : ℝ → ℕ := fun t => lapCount T hτ hc hcpos t x with hN
  -- The lap count diverges as the flow time grows.
  have hNtop : Tendsto N atTop atTop := lapCount_tendsto_atTop T hτ hc hcpos x
  -- Factor 2: the discrete exponent ratio sampled at the lap count, `→ L`.
  have hfac2 : Tendsto
      (fun t : ℝ => Real.log ‖cocycle A (⇑T) (N t) x‖ / returnTime T hτ (N t) x)
      atTop (𝓝 L) := hdisc.comp hNtop
  -- Factor 1: the time-distortion factor `→ 1`.
  have hfac1 : Tendsto (fun t : ℝ => returnTime T hτ (N t) x / t) atTop (𝓝 1) :=
    lapCount_returnTime_div_tendsto_one T hτ hc hcpos hC x
  -- The product of the two factors tends to `1 · L = L`.
  have hprod : Tendsto
      (fun t : ℝ => (returnTime T hτ (N t) x / t)
        * (Real.log ‖cocycle A (⇑T) (N t) x‖ / returnTime T hτ (N t) x))
      atTop (𝓝 L) := by
    have := hfac1.mul hfac2
    simpa only [one_mul] using this
  -- Rewrite the cover-cocycle ratio as that product, eventually for `t > 0` with a positive lap
  -- return time (so that `log_coverCocycle_div_eq_lapCount` applies).
  refine hprod.congr' ?_
  filter_upwards [(hNtop.eventually_gt_atTop 0), eventually_gt_atTop (0 : ℝ)]
    with t hNt htpos
  have ht : 0 ≤ t := le_of_lt htpos
  have hrt : returnTime T hτ (N t) x ≠ 0 := by
    have hpos : 0 < returnTime T hτ (N t) x := by
      have hmono : StrictMono (fun k : ℕ => returnTime T hτ k x) :=
        returnTime_strictMono T hτ hc hcpos x
      have := hmono (Nat.pos_of_ne_zero (Nat.pos_iff_ne_zero.mp hNt))
      simpa only [returnTime_zero] using this
    exact ne_of_gt hpos
  exact (log_coverCocycle_div_eq_lapCount A T hτ hc hcpos ht x hrt).symm

/-- For a fixed value `L` and a bounded roof `c ≤ τ ≤ C`, the set of base points whose full-time
cover-cocycle growth rate is `L` equals the set of base points whose discrete return-time growth
rate is `L`:

`{x | log ‖coverCocycle (x, 0) t‖ / t → L} = {x | log ‖cocycle A (⇑T) n x‖ / returnTime n x → L}`.
-/
theorem coverCocycle_exponent_set_eq (hc : ∀ x, c ≤ τ x) (hcpos : 0 < c) (hC : ∀ x, τ x ≤ C)
    (L : ℝ) :
    {x | Tendsto (fun t : ℝ => Real.log ‖coverCocycle A T hτ hc hcpos (x, 0) t‖ / t) atTop (𝓝 L)}
      = {x | Tendsto (fun n : ℕ => Real.log ‖cocycle A (⇑T) n x‖ / returnTime T hτ n x)
          atTop (𝓝 L)} := by
  ext x
  simp only [Set.mem_ofPred_eq]
  constructor
  · exact tendsto_returnTimeExp_of_coverCocycle A T hτ hc hcpos x
  · exact tendsto_coverCocycle_of_returnTimeExp A T hτ hc hcpos hC x

end ExponentSetEquiv

end ErgodicTheory

/-!
## Measurability of the full-time special-flow exponent set

The full-time exponent set is rewritten by `coverCocycle_exponent_set_eq` as the discrete
return-time exponent set, which is measurable by `MeasureTheory.measurableSet_tendsto` and
`measurable_logNorm_div_returnTime`
(`ErgodicTheory.Continuous.Suspension.Exponent.ReturnTimeMeasurable`).
-/

open MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator

namespace ErgodicTheory

section ExponentSetMeasurable

variable {X : Type*} [MeasurableSpace X] {d : ℕ}

/-- For a measurable generator `A`, a measurable roof with `c ≤ τ ≤ C` and a fixed value `L`, the
set of base points `x` with `Real.log ‖coverCocycle (x, 0) t‖ / t → L` as `t → ∞` is measurable.
It equals the discrete return-time exponent set (`coverCocycle_exponent_set_eq`), which is
measurable by `MeasureTheory.measurableSet_tendsto` applied to the measurable functions
`x ↦ Real.log ‖cocycle A (⇑T) n x‖ / returnTime T hτ n x` (`measurable_logNorm_div_returnTime`). -/
theorem measurableSet_coverCocycle_exponent {A : X → Matrix (Fin d) (Fin d) ℝ}
    (hA : Measurable A) (T : X ≃ᵐ X) {τ : X → ℝ} (hτ : Measurable τ) {c C : ℝ}
    (hc : ∀ x, c ≤ τ x) (hcpos : 0 < c) (hC : ∀ x, τ x ≤ C) (L : ℝ) :
    MeasurableSet {x : X |
      Tendsto (fun t : ℝ => Real.log ‖coverCocycle A T hτ hc hcpos (x, 0) t‖ / t)
        atTop (𝓝 L)} := by
  rw [coverCocycle_exponent_set_eq A T hτ hc hcpos hC L]
  exact measurableSet_tendsto (𝓝 L)
    (fun n => measurable_logNorm_div_returnTime hA T hτ n)

end ExponentSetMeasurable

end ErgodicTheory
