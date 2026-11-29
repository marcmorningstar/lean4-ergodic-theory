/-
Copyright (c) 2026 Marcel Morgenstern. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcel Morgenstern
-/
module

public import ErgodicTheory.Continuous.Suspension.Exponent.FullTime

/-!
# The full-time special-flow exponent under a bounded roof

This module proves the special-flow Lyapunov exponent formula `λ_flow = λ_base / ∫τ` along all real
times `t → ∞`, starting on the base section, for a roof with `c ≤ τ ≤ C`. By
`ErgodicTheory.log_coverCocycle_div_eq_lapCount`
(`ErgodicTheory.Continuous.Suspension.Exponent.FullTime`),

`log‖coverCocycle (x,0) t‖ / t
   = (returnTime (lapCount t x) x / t) · (log‖cocycle A T (lapCount t x) x‖ / returnTime (lapCount
     t x) x)`,

a product of a time-distortion factor and a return-time exponent ratio. With the upper bound
`τ ≤ C` the lap width `returnTime (n+1) x − returnTime n x = τ (Tⁿ x)` is at most `C`, so

`returnTime (lapCount t x) x ≤ t < returnTime (lapCount t x) x + C`,

and the time-distortion factor tends to `1`. (With only the lower bound `c ≤ τ` this squeeze is
not available.)

For special flows see Cornfeld–Fomin–Sinai, *Ergodic Theory* (Springer 1982), Ch. 11; the entropy
analogue is Abramov's formula `h(flow) = h(base)/∫τ` (L.M. Abramov, *On the entropy of a flow*,
Dokl. Akad. Nauk SSSR **128** (1959) 873–875). Lyapunov exponents of suspension flows are treated
by Bessa–Varandas.

## Main results

* `ErgodicTheory.returnTime_succ_eq`: the return-time step
  `returnTime (n + 1) x = returnTime n x + τ (baseIter T hτ n x)`.
* `ErgodicTheory.lapCount_returnTime_lt_add_C`: under `τ ≤ C`,
  `t < returnTime (lapCount t x) x + C`.
* `ErgodicTheory.lapCount_returnTime_div_tendsto_one`: `returnTime (lapCount t x) x / t → 1` as
  `t → ∞`.
* `ErgodicTheory.lapCount_tendsto_atTop`: `lapCount t x → ∞` as `t → ∞`.
* `ErgodicTheory.coverCocycle_tendsto_exponent_of_bddRoof`: under the base growth, roof-average and
  bounded-roof hypotheses, for `μ`-a.e. `x`,
  `Real.log ‖coverCocycle (x,0) t‖ / t → lam / ∫τ` as `t → ∞`.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator

namespace ErgodicTheory

section BddRoofExponent

variable {X : Type*} [MeasurableSpace X] {d : ℕ} (A : X → Matrix (Fin d) (Fin d) ℝ)
  (T : X ≃ᵐ X) {τ : X → ℝ} (hτ : Measurable τ) {c C : ℝ}

/-- Advancing one lap adds the roof value at the shifted base point:
`returnTime (n + 1) x = returnTime n x + τ (baseIter T hτ n x)`. -/
theorem returnTime_succ_eq (n : ℕ) (x : X) :
    returnTime T hτ (n + 1) x = returnTime T hτ n x + τ (baseIter T hτ (n : ℤ) x) := by
  simp only [returnTime]
  rw [show ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 by norm_cast, roofSum_add_one]

/-- Under a roof bounded above by `C`, one lap takes flow time at most `C`:
`returnTime (n + 1) x ≤ returnTime n x + C`. -/
theorem returnTime_succ_le_add_C (hC : ∀ x, τ x ≤ C) (n : ℕ) (x : X) :
    returnTime T hτ (n + 1) x ≤ returnTime T hτ n x + C := by
  have hstep := returnTime_succ_eq T hτ n x
  have hbd := hC (baseIter T hτ (n : ℤ) x)
  rw [hstep]; linarith

/-- Under `τ ≤ C` the next return overshoots `t` by at most `C`:
`t < returnTime (lapCount t x) x + C`. This combines `lapCount_lt_returnTime_succ` with
`returnTime_succ_le_add_C`. -/
theorem lapCount_returnTime_lt_add_C (hc : ∀ x, c ≤ τ x) (hcpos : 0 < c) (hC : ∀ x, τ x ≤ C)
    {t : ℝ} (ht : 0 ≤ t) (x : X) :
    t < returnTime T hτ (lapCount T hτ hc hcpos t x) x + C := by
  have hhi := lapCount_lt_returnTime_succ T hτ hc hcpos ht x
  have hwidth := returnTime_succ_le_add_C T hτ hC (lapCount T hτ hc hcpos t x) x
  linarith

/-- If `returnTime n x ≤ t`, then the flow has completed at least `n` laps: `n ≤ lapCount t x`. -/
theorem le_lapCount_of_returnTime_le (hc : ∀ x, c ≤ τ x) (hcpos : 0 < c) {n : ℕ} {t : ℝ}
    (x : X) (hnt : returnTime T hτ n x ≤ t) :
    n ≤ lapCount T hτ hc hcpos t x := by
  have hmono : StrictMono (fun k : ℕ => returnTime T hτ k x) :=
    returnTime_strictMono T hτ hc hcpos x
  have ht : 0 ≤ t := le_trans (returnTime_nonneg T hτ hc hcpos n x) hnt
  have hhi := lapCount_lt_returnTime_succ T hτ hc hcpos ht x
  have hchain : returnTime T hτ n x < returnTime T hτ (lapCount T hτ hc hcpos t x + 1) x := by
    linarith
  exact Nat.lt_succ_iff.mp (hmono.lt_iff_lt.mp hchain)

/-- As the flow time `t → ∞`, the number of completed laps tends to `+∞`: `lapCount t x → ∞`. -/
theorem lapCount_tendsto_atTop (hc : ∀ x, c ≤ τ x) (hcpos : 0 < c) (x : X) :
    Tendsto (fun t : ℝ => lapCount T hτ hc hcpos t x) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro n
  refine ⟨returnTime T hτ n x, fun t ht => ?_⟩
  exact le_lapCount_of_returnTime_le T hτ hc hcpos x ht

/-- Under the bounded roof `τ ≤ C`, `returnTime (lapCount t x) x / t → 1` as `t → ∞`. The sandwich
`returnTime (lapCount t x) x ≤ t < returnTime (lapCount t x) x + C` gives
`1 − C/t < returnTime (lapCount t x) x / t ≤ 1`. -/
theorem lapCount_returnTime_div_tendsto_one (hc : ∀ x, c ≤ τ x) (hcpos : 0 < c) (hC : ∀ x, τ x ≤ C)
    (x : X) :
    Tendsto (fun t : ℝ => returnTime T hτ (lapCount T hτ hc hcpos t x) x / t) atTop (𝓝 1) := by
  -- Lower envelope `1 − C·t⁻¹ → 1`.
  have hinv : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hClow : Tendsto (fun t : ℝ => C * t⁻¹) atTop (𝓝 0) := by
    have := Filter.Tendsto.const_mul C hinv
    simpa only [mul_zero] using this
  have hlow : Tendsto (fun t : ℝ => 1 - C * t⁻¹) atTop (𝓝 1) := by
    have h1 : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    simpa only [sub_zero] using h1.sub hClow
  -- Squeeze the factor between the lower envelope and the constant `1`.
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · -- Lower bound, eventually for `t > 0`.
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t htpos
    have ht : 0 ≤ t := le_of_lt htpos
    have hupper := lapCount_returnTime_lt_add_C T hτ hc hcpos hC ht x
    have hnum : t - C ≤ returnTime T hτ (lapCount T hτ hc hcpos t x) x := by linarith
    have hdiv : (t - C) / t ≤ returnTime T hτ (lapCount T hτ hc hcpos t x) x / t :=
      div_le_div_of_nonneg_right hnum ht
    have htne : t ≠ 0 := ne_of_gt htpos
    have heq : (t - C) / t = 1 - C * t⁻¹ := by
      rw [sub_div, div_self htne, div_eq_mul_inv]
    rw [heq] at hdiv; exact hdiv
  · -- Upper bound, eventually for `t > 0`.
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t htpos
    have hlo := lapCount_returnTime_le T hτ hc hcpos (le_of_lt htpos) x
    exact (div_le_one htpos).mpr hlo

end BddRoofExponent

section RealTimeExponent

variable {X : Type*} [MeasurableSpace X] {d : ℕ} (A : X → Matrix (Fin d) (Fin d) ℝ)
  (T : X ≃ᵐ X) {τ : X → ℝ} (hτ : Measurable τ) {c C : ℝ}

/-- **Special-flow exponent under a bounded roof.** Suppose the base cocycle `A` has a `μ`-a.e.
log-norm growth rate `lam` (`n⁻¹·log‖cocycle A T n x‖ → lam` a.e.; taken as a hypothesis so the
lemma applies to any rate), the roof average converges a.e. to `∫τ`, `∫τ ≠ 0`, and `c ≤ τ ≤ C`.
Then for `μ`-a.e. `x`, `Real.log ‖coverCocycle (x, 0) t‖ / t → lam / ∫τ` as the real `t → ∞`.

By `log_coverCocycle_div_eq_lapCount` the ratio factors as the time-distortion factor, which tends
to `1` by `lapCount_returnTime_div_tendsto_one`, times the return-time exponent ratio at the lap
count, which tends to `lam / ∫τ` by `coverCocycle_returnTime_tendsto_exponent`,
`lapCount_tendsto_atTop` and `coverCocycle_returnTime_norm_eq`. -/
theorem coverCocycle_tendsto_exponent_of_bddRoof (hc : ∀ x, c ≤ τ x) (hcpos : 0 < c)
    (hC : ∀ x, τ x ≤ C) {μ : Measure X} {lam : ℝ}
    (hgrow : ∀ᵐ x ∂μ,
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * Real.log ‖cocycle A (⇑T) n x‖) atTop (𝓝 lam))
    (hroof : ∀ᵐ x ∂μ,
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * roofSum T hτ (n : ℤ) x) atTop (𝓝 (∫ y, τ y ∂μ)))
    (hτne : (∫ y, τ y ∂μ) ≠ 0) :
    ∀ᵐ x ∂μ, Tendsto
      (fun t : ℝ => Real.log ‖coverCocycle A T hτ hc hcpos (x, 0) t‖ / t)
      atTop (𝓝 (lam / ∫ y, τ y ∂μ)) := by
  have hret := coverCocycle_returnTime_tendsto_exponent A T hτ hc hcpos hgrow hroof hτne
  filter_upwards [hret] with x hx
  -- Abbreviation for the integral mean (roof-average denominator).
  set I := ∫ y, τ y ∂μ with hI
  set N : ℝ → ℕ := fun t => lapCount T hτ hc hcpos t x with hN
  -- Factor 2: the return-time exponent ratio at the lap count, `→ lam / I`.
  -- `hx` is the discrete return-time exponent; compose with `N · → atTop` and rewrite the
  -- cover-cocycle norm to the base cocycle norm via `coverCocycle_returnTime_norm_eq`.
  have hNtop : Tendsto N atTop atTop := lapCount_tendsto_atTop T hτ hc hcpos x
  have hfac2base : Tendsto
      (fun n : ℕ => Real.log ‖cocycle A (⇑T) n x‖ / returnTime T hτ n x)
      atTop (𝓝 (lam / I)) := by
    refine hx.congr (fun n => ?_)
    rw [coverCocycle_returnTime_norm_eq A T hτ hc hcpos n x]
  have hfac2 : Tendsto
      (fun t : ℝ => Real.log ‖cocycle A (⇑T) (N t) x‖ / returnTime T hτ (N t) x)
      atTop (𝓝 (lam / I)) := hfac2base.comp hNtop
  -- Factor 1: the time-distortion factor `→ 1`.
  have hfac1 : Tendsto (fun t : ℝ => returnTime T hτ (N t) x / t) atTop (𝓝 1) :=
    lapCount_returnTime_div_tendsto_one T hτ hc hcpos hC x
  -- The product of the two factors tends to `(lam / I)·1 = lam / I`.
  have hprod : Tendsto
      (fun t : ℝ => (returnTime T hτ (N t) x / t)
        * (Real.log ‖cocycle A (⇑T) (N t) x‖ / returnTime T hτ (N t) x))
      atTop (𝓝 (lam / I)) := by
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

end RealTimeExponent

end ErgodicTheory
