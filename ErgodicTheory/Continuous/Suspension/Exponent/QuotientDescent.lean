/-
Copyright (c) 2026 Marcel Morgenstern. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcel Morgenstern
-/
module

public import ErgodicTheory.Continuous.Suspension.Exponent.GrowthDescent
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Growth-rate descent of the cover cocycle to the orbit quotient

This module turns the two-sided operator-norm bounds of
`ErgodicTheory.Continuous.Suspension.Exponent.GrowthDescent` (for the re-basing
`coverCocycle (x, s) t = coverCocycle (suspensionAct n (x, s)) t * cocycle A T n x`) into a limit
transfer: the growth rate `lim (1/t) log ‖coverCocycle p t‖` is the same for a cover point `(x, s)`
and the orbit point `suspensionAct (n : ℤ) (x, s)`. The fixed matrix factor `cocycle A T n x`
becomes a fixed additive shift of `log ‖·‖`, which vanishes after division by `t`.

See Cornfeld–Fomin–Sinai, *Ergodic Theory* (Springer 1982), Ch. 11, for special flows, and
Bessa–Varandas for Lyapunov exponents of suspension flows.

## Main results

* `ErgodicTheory.norm_pos_of_isUnit_det`: a matrix with unit determinant over a nonempty index type
  has positive operator norm.
* `ErgodicTheory.coverCocycle_suspensionAct_log_discrepancy`: under invertibility of the base
  cocycle and positivity of the two cover-cocycle norms, for `returnTime n x ≤ s + t`,
  `|log ‖coverCocycle (suspensionAct n (x, s)) t‖ − log ‖coverCocycle (x, s) t‖|`
  `≤ |log ‖cocycle A T n x‖| + |log ‖(cocycle A T n x)⁻¹‖|`,
  a bound independent of `t`.
* `ErgodicTheory.coverCocycle_suspensionAct_tendsto_exponent`: if
  `(1/t) log ‖coverCocycle (x, s) t‖ → L`, the base cocycle is invertible and both cover-cocycle
  norms are eventually positive, then
  `(1/t) log ‖coverCocycle (suspensionAct (n : ℤ) (x, s)) t‖ → L`.

## Implementation notes

The positivity of the two cover-cocycle norms is a hypothesis here; it holds when the matrices
`A x` are invertible (`coverCocycle_norm_pos`).
-/

@[expose] public section

open Filter Topology
open scoped Matrix.Norms.L2Operator

namespace ErgodicTheory

section ExponentDescent

variable {X : Type*} [MeasurableSpace X] {d : ℕ} (A : X → Matrix (Fin d) (Fin d) ℝ)
  (T : X ≃ᵐ X) {τ : X → ℝ} (hτ : Measurable τ) {c : ℝ}

/-- If `M.det` is a unit then `M ≠ 0`, so its L2 operator norm is positive. `NeZero d` provides
the `Nonempty (Fin d)` needed for `Matrix.det_zero`. -/
theorem norm_pos_of_isUnit_det [NeZero d] {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : IsUnit M.det) : 0 < ‖M‖ := by
  have hne : M ≠ 0 := by
    rintro rfl
    rw [Matrix.det_zero] at hM
    exact (not_isUnit_zero) hM
  rwa [norm_pos_iff]

/-- Under invertibility of the base cocycle and positivity of both cover-cocycle norms, for
`returnTime n x ≤ s + t`,
`|log ‖coverCocycle (suspensionAct n (x, s)) t‖ − log ‖coverCocycle (x, s) t‖|`
`≤ |log ‖cocycle A T n x‖| + |log ‖(cocycle A T n x)⁻¹‖|`.
The proof takes `Real.log` of `coverCocycle_suspensionAct_opNorm_le` and
`coverCocycle_suspensionAct_opNorm_ge`. Absolute values are needed on the right since an operator
norm can be less than `1`. -/
theorem coverCocycle_suspensionAct_log_discrepancy [NeZero d] (hc : ∀ x, c ≤ τ x) (hcpos : 0 < c)
    (n : ℕ) (x : X) (s t : ℝ) (hst : returnTime T hτ n x ≤ s + t)
    (hU : IsUnit (cocycle A (⇑T) n x).det)
    (hp : 0 < ‖coverCocycle A T hτ hc hcpos (x, s) t‖)
    (hq : 0 < ‖coverCocycle A T hτ hc hcpos (suspensionAct T hτ (n : ℤ) (x, s)) t‖) :
    |Real.log ‖coverCocycle A T hτ hc hcpos (suspensionAct T hτ (n : ℤ) (x, s)) t‖
        - Real.log ‖coverCocycle A T hτ hc hcpos (x, s) t‖|
      ≤ |Real.log ‖cocycle A (⇑T) n x‖| + |Real.log ‖(cocycle A (⇑T) n x)⁻¹‖| := by
  -- Strict positivity of the two fixed factors, from invertibility.
  have hcocpos : 0 < ‖cocycle A (⇑T) n x‖ := norm_pos_of_isUnit_det hU
  have hcocinvpos : 0 < ‖(cocycle A (⇑T) n x)⁻¹‖ := by
    refine norm_pos_of_isUnit_det (M := (cocycle A (⇑T) n x)⁻¹) (Ne.isUnit ?_)
    intro h0
    have := Matrix.det_nonsing_inv_mul_det (cocycle A (⇑T) n x) hU
    rw [h0, zero_mul] at this
    exact zero_ne_one this
  -- Upper bound on `log ‖q‖`: from `‖p‖ ≤ ‖q‖ * ‖cocycle‖` (opNorm_le).
  have hup : Real.log ‖coverCocycle A T hτ hc hcpos (x, s) t‖
      ≤ Real.log ‖coverCocycle A T hτ hc hcpos (suspensionAct T hτ (n : ℤ) (x, s)) t‖
          + Real.log ‖cocycle A (⇑T) n x‖ := by
    have hle := coverCocycle_suspensionAct_opNorm_le A T hτ hc hcpos n x s t hst
    calc Real.log ‖coverCocycle A T hτ hc hcpos (x, s) t‖
        ≤ Real.log (‖coverCocycle A T hτ hc hcpos (suspensionAct T hτ (n : ℤ) (x, s)) t‖
            * ‖cocycle A (⇑T) n x‖) := Real.log_le_log hp hle
      _ = Real.log ‖coverCocycle A T hτ hc hcpos (suspensionAct T hτ (n : ℤ) (x, s)) t‖
            + Real.log ‖cocycle A (⇑T) n x‖ := Real.log_mul (ne_of_gt hq) (ne_of_gt hcocpos)
  -- Upper bound on `log ‖p‖` reversed: from `‖q‖ ≤ ‖p‖ * ‖cocycle⁻¹‖` (opNorm_ge).
  have hge : Real.log ‖coverCocycle A T hτ hc hcpos (suspensionAct T hτ (n : ℤ) (x, s)) t‖
      ≤ Real.log ‖coverCocycle A T hτ hc hcpos (x, s) t‖
          + Real.log ‖(cocycle A (⇑T) n x)⁻¹‖ := by
    have hle := coverCocycle_suspensionAct_opNorm_ge A T hτ hc hcpos n x s t hst hU
    calc Real.log ‖coverCocycle A T hτ hc hcpos (suspensionAct T hτ (n : ℤ) (x, s)) t‖
        ≤ Real.log (‖coverCocycle A T hτ hc hcpos (x, s) t‖
            * ‖(cocycle A (⇑T) n x)⁻¹‖) := Real.log_le_log hq hle
      _ = Real.log ‖coverCocycle A T hτ hc hcpos (x, s) t‖
            + Real.log ‖(cocycle A (⇑T) n x)⁻¹‖ :=
          Real.log_mul (ne_of_gt hp) (ne_of_gt hcocinvpos)
  -- Assemble the two-sided bound. `Q - P ≤ log‖inv‖ ≤ |log‖inv‖|` (from `hge`) gives the upper
  -- side; `P - Q ≤ log‖cocycle‖ ≤ |log‖cocycle‖|` (from `hup`) gives the lower side. Each `log`
  -- factor is bounded by its absolute value (`le_abs_self`, `neg_abs_le`), so the sum dominates.
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · have h1 : Real.log ‖cocycle A (⇑T) n x‖ ≤ |Real.log ‖cocycle A (⇑T) n x‖| := le_abs_self _
    have h2 : (0 : ℝ) ≤ |Real.log ‖(cocycle A (⇑T) n x)⁻¹‖| := abs_nonneg _
    linarith [hup]
  · have h1 : Real.log ‖(cocycle A (⇑T) n x)⁻¹‖ ≤ |Real.log ‖(cocycle A (⇑T) n x)⁻¹‖| :=
      le_abs_self _
    have h2 : (0 : ℝ) ≤ |Real.log ‖cocycle A (⇑T) n x‖| := abs_nonneg _
    linarith [hge]

/-- **Growth-rate transfer along the orbit action.** If `(1/t) log ‖coverCocycle (x, s) t‖ → L` as
`t → ∞`, the base cocycle `cocycle A T n x` is invertible, and both cover-cocycle norms are
eventually positive, then the growth rate at `suspensionAct (n : ℤ) (x, s)` also tends to `L`:
`Tendsto (fun t ↦ log ‖coverCocycle (x, s) t‖ / t) atTop (𝓝 L)`
`→ Tendsto (fun t ↦ log ‖coverCocycle (suspensionAct (n : ℤ) (x, s)) t‖ / t) atTop (𝓝 L)`.

The two averages differ by at most `C / t` with `C` as in
`coverCocycle_suspensionAct_log_discrepancy`. -/
theorem coverCocycle_suspensionAct_tendsto_exponent [NeZero d] (hc : ∀ x, c ≤ τ x) (hcpos : 0 < c)
    (n : ℕ) (x : X) (s : ℝ) (hU : IsUnit (cocycle A (⇑T) n x).det)
    (hret : ∀ᶠ t : ℝ in atTop, returnTime T hτ n x ≤ s + t)
    (hp : ∀ᶠ t : ℝ in atTop, 0 < ‖coverCocycle A T hτ hc hcpos (x, s) t‖)
    (hq : ∀ᶠ t : ℝ in atTop,
        0 < ‖coverCocycle A T hτ hc hcpos (suspensionAct T hτ (n : ℤ) (x, s)) t‖)
    {L : ℝ}
    (hL : Tendsto (fun t : ℝ => Real.log ‖coverCocycle A T hτ hc hcpos (x, s) t‖ / t)
        atTop (𝓝 L)) :
    Tendsto (fun t : ℝ =>
        Real.log ‖coverCocycle A T hτ hc hcpos (suspensionAct T hτ (n : ℤ) (x, s)) t‖ / t)
      atTop (𝓝 L) := by
  set C : ℝ := |Real.log ‖cocycle A (⇑T) n x‖| + |Real.log ‖(cocycle A (⇑T) n x)⁻¹‖| with hCdef
  -- Abbreviate the two `log`-norm functions.
  set P : ℝ → ℝ := fun t => Real.log ‖coverCocycle A T hτ hc hcpos (x, s) t‖ with hPdef
  set Q : ℝ → ℝ := fun t =>
    Real.log ‖coverCocycle A T hτ hc hcpos (suspensionAct T hτ (n : ℤ) (x, s)) t‖ with hQdef
  -- The two squeezing functions: `(P t - C)/t` and `(P t + C)/t`, both → `L`.
  have hConst : Tendsto (fun t : ℝ => C / t) atTop (𝓝 0) :=
    Tendsto.div_atTop tendsto_const_nhds tendsto_id
  have hLo : Tendsto (fun t : ℝ => P t / t - C / t) atTop (𝓝 L) := by
    have := hL.sub hConst
    simpa using this
  have hUp : Tendsto (fun t : ℝ => P t / t + C / t) atTop (𝓝 L) := by
    have := hL.add hConst
    simpa using this
  -- The eventual two-sided sandwich `(P t - C)/t ≤ Q t / t ≤ (P t + C)/t`.
  have hsand : ∀ᶠ t : ℝ in atTop,
      P t / t - C / t ≤ Q t / t ∧ Q t / t ≤ P t / t + C / t := by
    filter_upwards [hret, hp, hq, eventually_gt_atTop (0 : ℝ)]
      with t htret htp htq htpos
    have hdisc := coverCocycle_suspensionAct_log_discrepancy
      A T hτ hc hcpos n x s t htret hU htp htq
    rw [abs_le] at hdisc
    obtain ⟨hd1, hd2⟩ := hdisc
    -- `hd1 : -C ≤ Q t - P t`, `hd2 : Q t - P t ≤ C` (P, Q as set above).
    have hinv : 0 < t⁻¹ := inv_pos.2 htpos
    refine ⟨?_, ?_⟩
    · have : (P t - C) * t⁻¹ ≤ Q t * t⁻¹ :=
        mul_le_mul_of_nonneg_right (by linarith [hd1]) (le_of_lt hinv)
      rw [sub_mul] at this
      simpa only [div_eq_mul_inv] using this
    · have : Q t * t⁻¹ ≤ (P t + C) * t⁻¹ :=
        mul_le_mul_of_nonneg_right (by linarith [hd2]) (le_of_lt hinv)
      rw [add_mul] at this
      simpa only [div_eq_mul_inv] using this
  -- Split the conjunction into the two one-sided eventual bounds and squeeze.
  have hlow : ∀ᶠ t : ℝ in atTop, P t / t - C / t ≤ Q t / t := hsand.mono fun _ h => h.1
  have hupp : ∀ᶠ t : ℝ in atTop, Q t / t ≤ P t / t + C / t := hsand.mono fun _ h => h.2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hLo hUp hlow hupp

end ExponentDescent

end ErgodicTheory
