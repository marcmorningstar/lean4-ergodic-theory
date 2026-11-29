/-
Copyright (c) 2026 Marcel Morgenstern. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcel Morgenstern
-/
module

public import ErgodicTheory.Continuous.Suspension.Basic
public import ErgodicTheory.Ergodic.Birkhoff
public import ErgodicTheory.Cocycle.Basic
public import ErgodicTheory.Cocycle.Norm

/-!
# The return-time exponent of a suspension

This module proves the base-level part of the formula `λ_flow = λ_base / ∫ τ` for suspension
flows: the rescaling of the base index `n` by the roof Birkhoff sum `roofSum n` (the return time
after `n` base steps). It shows `n / roofSum n x → 1 / ∫ τ` a.e. and combines this with an
arbitrary base growth rate to obtain `λ_base / ∫ τ`.

## Main results

* `ErgodicTheory.tendsto_div_of_tendsto_div`: if `n⁻¹ · a n → L` and `n⁻¹ · r n → R ≠ 0` then
  `a n / r n → L / R`.
* `ErgodicTheory.roofSum_natCast_eq_birkhoffSum`: the integer-indexed `roofSum`, restricted to `ℕ`,
  is Mathlib's `Function.birkhoffSum` of the roof along the base map.
* `ErgodicTheory.tendsto_roofAverage_ae`: under ergodicity and integrability of `τ`, the roof
  average `n⁻¹ · roofSum n x` converges `μ`-a.e. to `∫ τ`.
* `ErgodicTheory.integral_roof_pos`: `0 < ∫ τ` for a probability measure and a roof bounded below
  by a positive constant.
* `ErgodicTheory.returnTime_tendsto_exponent`: given a base log-norm growth rate `lam` (a
  hypothesis, so the lemma applies to the top exponent, a `k`-th exponent, etc.), the cocycle
  log-norm divided by the return time `roofSum n x` converges `μ`-a.e. to `lam / ∫ τ`.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal Matrix.Norms.L2Operator

namespace ErgodicTheory

/-! ### A pure real-analysis ratio lemma -/

/-- If `n⁻¹ · a n → L` and `n⁻¹ · r n → R` with `R ≠ 0`, then `a n / r n → L / R`. -/
theorem tendsto_div_of_tendsto_div {a r : ℕ → ℝ} {L R : ℝ} (hR : R ≠ 0)
    (ha : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * a n) atTop (𝓝 L))
    (hr : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * r n) atTop (𝓝 R)) :
    Tendsto (fun n => a n / r n) atTop (𝓝 (L / R)) := by
  have hdiv : Tendsto
      (fun n : ℕ => ((n : ℝ)⁻¹ * a n) / ((n : ℝ)⁻¹ * r n)) atTop (𝓝 (L / R)) :=
    Tendsto.div ha hr hR
  refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  rw [mul_div_mul_left _ _ (ne_of_gt (inv_pos.2 hnpos))]

/-! ### Reconciling `roofSum` with the Birkhoff sum of the roof -/

section Reconcile

variable {X : Type*} [MeasurableSpace X] (T : X ≃ᵐ X) {τ : X → ℝ} (hτ : Measurable τ)

/-- The base iterate `baseIter (n : ℤ) x`, at a natural index `n`, is the `n`-th iterate of the
base map `T` applied to `x`. Proved by induction from the one-step form of `suspensionAct`. -/
theorem baseIter_natCast (n : ℕ) (x : X) :
    baseIter T hτ (n : ℤ) x = (⇑T)^[n] x := by
  induction n with
  | zero => simp [baseIter]
  | succ k ih =>
    have hstep : baseIter T hτ ((k : ℤ) + 1) x = T (baseIter T hτ (k : ℤ) x) := by
      have h : suspensionAct T hτ ((k : ℤ) + 1) (x, (0 : ℝ))
          = suspensionGen T hτ (suspensionAct T hτ (k : ℤ) (x, (0 : ℝ))) := by
        rw [add_comm, suspensionAct_add, suspensionAct_one]
      simp only [baseIter, h, suspensionGen_apply]
    rw [show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by push_cast; ring, hstep, ih,
      Function.iterate_succ_apply']

/-- For a natural index `n`, the suspension roof sum `roofSum (n : ℤ) x` equals the Birkhoff sum
`birkhoffSum (⇑T) τ n x = ∑_{k<n} τ ((⇑T)^[k] x)`. Both satisfy `F 0 = 0` and
`F (n+1) = F n + τ ((⇑T)^[n] x)` (`roofSum_add_one`, `baseIter_natCast`). -/
theorem roofSum_natCast_eq_birkhoffSum (n : ℕ) (x : X) :
    roofSum T hτ (n : ℤ) x = birkhoffSum (⇑T) τ n x := by
  induction n with
  | zero => simp [birkhoffSum_zero]
  | succ k ih =>
    rw [show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by push_cast; ring,
      roofSum_add_one, baseIter_natCast, ih, birkhoffSum_succ_apply]

end Reconcile

/-! ### The roof average converges a.e. to `∫ τ` -/

/-- **Roof average.** When `T` is ergodic for a probability measure `μ` and the roof `τ` is
integrable, `n⁻¹ · roofSum n x` converges `μ`-a.e. to `∫ τ ∂μ`. This is Birkhoff's ergodic theorem
`tendsto_birkhoffAverage_ae_integral` applied to the roof. -/
theorem tendsto_roofAverage_ae {X : Type*} [MeasurableSpace X] (T : X ≃ᵐ X) {τ : X → ℝ}
    (hτ : Measurable τ) {μ : Measure X} [IsProbabilityMeasure μ] (hT : Ergodic (⇑T) μ)
    (hτint : Integrable τ μ) :
    ∀ᵐ x ∂μ, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * roofSum T hτ (n : ℤ) x) atTop
      (𝓝 (∫ y, τ y ∂μ)) := by
  filter_upwards [tendsto_birkhoffAverage_ae_integral hT hτint] with x hx
  refine hx.congr (fun n => ?_)
  rw [roofSum_natCast_eq_birkhoffSum, birkhoffAverage, smul_eq_mul]

/-! ### Positivity of the roof integral -/

/-- A uniform lower bound `c ≤ τ` with `0 < c` on a probability measure gives `0 < ∫ τ ∂μ`. -/
theorem integral_roof_pos {X : Type*} [MeasurableSpace X] {τ : X → ℝ} {μ : Measure X}
    [IsProbabilityMeasure μ] {c : ℝ} (hc : ∀ x, c ≤ τ x) (hcpos : 0 < c)
    (hτint : Integrable τ μ) :
    0 < ∫ y, τ y ∂μ := by
  have hle : ∫ _y, c ∂μ ≤ ∫ y, τ y ∂μ :=
    integral_mono (integrable_const c) hτint hc
  rw [integral_const, probReal_univ, one_smul] at hle
  linarith

/-! ### The return-time exponent -/

/-- **Return-time exponent.** Suppose the base cocycle `A` has a `μ`-a.e. log-norm growth rate
`lam`, i.e. `n⁻¹ · log ‖cocycle A T n x‖ → lam` a.e. (a hypothesis, so the lemma applies to the
top exponent, a `k`-th exponent, or any other rate), the roof average converges a.e. to `∫ τ`, and
`∫ τ ≠ 0`. Then the cocycle log-norm divided by the return time `roofSum n x` converges `μ`-a.e. to
`lam / ∫ τ`. This is `tendsto_div_of_tendsto_div` applied pointwise. -/
theorem returnTime_tendsto_exponent {X : Type*} [MeasurableSpace X] {d : ℕ}
    (T : X ≃ᵐ X) {τ : X → ℝ} (hτ : Measurable τ) {μ : Measure X}
    {A : X → Matrix (Fin d) (Fin d) ℝ} {lam : ℝ}
    (hgrow : ∀ᵐ x ∂μ,
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * Real.log ‖cocycle A (⇑T) n x‖) atTop (𝓝 lam))
    (hroof : ∀ᵐ x ∂μ,
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * roofSum T hτ (n : ℤ) x) atTop (𝓝 (∫ y, τ y ∂μ)))
    (hτne : (∫ y, τ y ∂μ) ≠ 0) :
    ∀ᵐ x ∂μ, Tendsto
      (fun n : ℕ => Real.log ‖cocycle A (⇑T) n x‖ / roofSum T hτ (n : ℤ) x) atTop
      (𝓝 (lam / ∫ y, τ y ∂μ)) := by
  filter_upwards [hgrow, hroof] with x hgx hrx
  exact tendsto_div_of_tendsto_div hτne hgx hrx

end ErgodicTheory
