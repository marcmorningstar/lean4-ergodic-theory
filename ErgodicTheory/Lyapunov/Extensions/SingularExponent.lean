/-
Copyright (c) 2026 Marcel Morgenstern. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcel Morgenstern
-/
import ErgodicTheory.Lyapunov.Extensions.Singular

import ErgodicTheory.Cocycle.FurstenbergKestenLimit
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp

/-!
# The forward singular Lyapunov exponent `γ_k` (`EReal`-valued, invertibility-free)

For a **possibly-singular** matrix cocycle generator `A : X → Matrix (Fin d) (Fin d) ℝ` — no
`det A ≠ 0`, no inverse integrability, only `log⁺‖A‖ ∈ L¹` — this module studies the cumulative
**forward singular exponent**

`γ_k(x) = limsup_n (1/n) log sprod_k(A⁽ⁿ⁾ x) ∈ [-∞, ∞]`,

where `sprod_k` is the product of the top `k` singular values (the growth of `k`-volumes) and
`log 0 = -∞` (`ENNReal.log`). It is the genuine exponent: it can be negative and it is `-∞` when
`k`-volumes collapse (for instance when `A⁽ⁿ⁾` eventually has rank `< k`).

The main theorem `tendsto_forwardSingularExponent` is the Furstenberg–Kesten theorem for the
exterior powers of a singular cocycle: for ergodic `T`, the normalized log volumes
`(1/n) log sprod_k(A⁽ⁿ⁾ x)` converge `μ`-a.e. in `EReal` to a constant `Γ_k ∈ [-∞, ∞)`, which is
therefore the a.e. value of `γ_k`. The proof applies the `EReal` Kingman principle
`ae_tendsto_ereal_of_truncations` to the truncated subadditive cocycles
`log max(sprod_k(A⁽ⁿ⁾ x), e^{-n M})`.

## Main definitions

* `ErgodicTheory.forwardSingularExponent` — `γ_k`, an `EReal`-valued `limsup`, defined for every
  `x` with no invertibility hypothesis.

## Main results

* `ErgodicTheory.measurable_forwardSingularExponent` — `γ_k` is measurable.
* `ErgodicTheory.forwardSingularExponent_zero` — `γ_0 = 0`.
* `ErgodicTheory.tendsto_forwardSingularExponent` — a.e. convergence in `EReal` to a constant
  `Γ_k < ⊤`, which is a.e. the value of `γ_k`.

## References

* H. Furstenberg and H. Kesten, *Products of random matrices*,
  Ann. Math. Statist. **31** (1960), 457–469.
* M. Viana, *Lectures on Lyapunov Exponents*, Cambridge Studies in Adv. Math. **145** (2014).
-/

open MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator

namespace ErgodicTheory

variable {X : Type*} [MeasurableSpace X] {T : X → X} {d : ℕ} {μ : Measure X}

/-- The `n`-th term `(1/n) log sprod_k(A⁽ⁿ⁾ x) ∈ [-∞, ∞)` of the normalized `k`-volume growth. -/
noncomputable def logSprodTermE (A : X → Matrix (Fin d) (Fin d) ℝ) (T : X → X) (k n : ℕ)
    (x : X) : EReal :=
  (((n : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (ENNReal.ofReal (sprod A T k n x))

/-- **The forward singular Lyapunov exponent `γ_k`** of a possibly-singular cocycle generator:
`γ_k(x) = limsup_n (1/n) log sprod_k(A⁽ⁿ⁾ x) ∈ [-∞, ∞]`, with `log 0 = -∞`. -/
noncomputable def forwardSingularExponent (A : X → Matrix (Fin d) (Fin d) ℝ) (T : X → X)
    (k : ℕ) (x : X) : EReal :=
  Filter.limsup (fun n : ℕ => logSprodTermE A T k n x) atTop

/-- **`γ_k` is measurable.** -/
theorem measurable_forwardSingularExponent [NeZero d] {A : X → Matrix (Fin d) (Fin d) ℝ}
    (hAmeas : Measurable A) (hTmeas : Measurable T) (k : ℕ) :
    Measurable (forwardSingularExponent A T k) :=
  Measurable.limsup fun n => measurable_const.mul
    (ENNReal.measurable_log.comp (ENNReal.measurable_ofReal.comp
      (measurable_sprod hAmeas hTmeas k n)))

omit [MeasurableSpace X] in
/-- **`γ_0 = 0` everywhere**: the empty singular-value product is `1`. -/
theorem forwardSingularExponent_zero (A : X → Matrix (Fin d) (Fin d) ℝ) (T : X → X) (x : X) :
    forwardSingularExponent A T 0 x = 0 := by
  have hterm : (fun n : ℕ => logSprodTermE A T 0 n x) = fun _ : ℕ => (0 : EReal) := by
    funext n
    simp [logSprodTermE, sprod]
  rw [forwardSingularExponent, hterm, Filter.limsup_const]

/-! ### The truncated log-volume cocycles -/

/-- The truncated log-volume cocycle `log max(sprod_k(A⁽ⁿ⁾ x), e^{-n·M})`, a real stand-in for
`log sprod_k ∈ [-∞, ∞)` bounded below by `-n·M`. -/
noncomputable def truncLogSprod (A : X → Matrix (Fin d) (Fin d) ℝ) (T : X → X) (k M n : ℕ)
    (x : X) : ℝ :=
  Real.log (max (sprod A T k n x) (Real.exp (-((n : ℝ) * M))))

omit [MeasurableSpace X] in
lemma neg_le_truncLogSprod (A : X → Matrix (Fin d) (Fin d) ℝ) (k M n : ℕ) (x : X) :
    -((n : ℝ) * M) ≤ truncLogSprod A T k M n x := by
  calc -((n : ℝ) * M) = Real.log (Real.exp (-((n : ℝ) * M))) := (Real.log_exp _).symm
    _ ≤ truncLogSprod A T k M n x := Real.log_le_log (Real.exp_pos _) (le_max_right _ _)

omit [MeasurableSpace X] in
lemma truncLogSprod_le_posLog (A : X → Matrix (Fin d) (Fin d) ℝ) (k M n : ℕ) (x : X) :
    truncLogSprod A T k M n x ≤ Real.posLog (sprod A T k n x) := by
  rw [truncLogSprod]
  rcases le_total (sprod A T k n x) (Real.exp (-((n : ℝ) * M))) with h | h
  · rw [max_eq_right h, Real.log_exp]
    have : (0 : ℝ) ≤ (n : ℝ) * M := by positivity
    linarith [Real.posLog_nonneg (x := sprod A T k n x)]
  · rw [max_eq_left h, Real.posLog_def]
    exact le_max_right _ _

omit [MeasurableSpace X] in
/-- The truncated log-volume cocycle is subadditive (no invertibility needed). -/
theorem isSubadditiveCocycle_truncLogSprod (A : X → Matrix (Fin d) (Fin d) ℝ) (k M : ℕ) :
    IsSubadditiveCocycle T (truncLogSprod A T k M) := by
  refine ⟨fun m n x => ?_⟩
  set a := sprod A T k n (T^[m] x)
  set b := sprod A T k m x
  set p := Real.exp (-((m : ℝ) * M))
  set q := Real.exp (-((n : ℝ) * M))
  have hp : 0 < p := Real.exp_pos _
  have hq : 0 < q := Real.exp_pos _
  have hbp : 0 < max b p := lt_max_of_lt_right hp
  have haq : 0 < max a q := lt_max_of_lt_right hq
  have hsub : sprod A T k (m + n) x ≤ a * b := by
    have := sprod_submul A T k n m x
    rwa [show n + m = m + n by ring] at this
  have hkey : max (sprod A T k (m + n) x) (Real.exp (-(((m + n : ℕ) : ℝ) * M)))
      ≤ max b p * max a q := by
    refine max_le ?_ ?_
    · calc sprod A T k (m + n) x ≤ a * b := hsub
        _ = b * a := mul_comm _ _
        _ ≤ max b p * max a q := mul_le_mul (le_max_left _ _) (le_max_left _ _)
            (sprod_nonneg A k n _) hbp.le
    · have : Real.exp (-(((m + n : ℕ) : ℝ) * M)) = p * q := by
        rw [← Real.exp_add]; push_cast; ring_nf
      rw [this]
      exact mul_le_mul (le_max_right _ _) (le_max_right _ _) hq.le hbp.le
  calc truncLogSprod A T k M (m + n) x
      ≤ Real.log (max b p * max a q) :=
        Real.log_le_log (lt_max_of_lt_right (Real.exp_pos _)) hkey
    _ = truncLogSprod A T k M m x + truncLogSprod A T k M n (T^[m] x) := by
        rw [Real.log_mul hbp.ne' haq.ne']
        rfl

theorem integrable_truncLogSprod [NeZero d] (hT : MeasurePreserving T μ μ) [IsFiniteMeasure μ]
    {A : X → Matrix (Fin d) (Fin d) ℝ} (hAmeas : Measurable A) (hint : IntegrableLogNorm A μ)
    (k M n : ℕ) : Integrable (truncLogSprod A T k M n) μ := by
  have hmeas : Measurable (truncLogSprod A T k M n) :=
    Real.measurable_log.comp ((measurable_sprod hAmeas hT.measurable k n).max measurable_const)
  refine Integrable.mono' (((integrable_birkhoffSum (n := n) hT hint).const_mul (k : ℝ)).add
      (integrable_const ((n : ℝ) * M))) hmeas.aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  have h1 := neg_le_truncLogSprod (T := T) A k M n x
  have h2 := (truncLogSprod_le_posLog (T := T) A k M n x).trans
    (posLogSprod_le_birkhoffSum A k n x)
  have hB : 0 ≤ (k : ℝ) * birkhoffSum T (fun y => Real.posLog ‖A y‖) n x :=
    mul_nonneg (Nat.cast_nonneg k) (Finset.sum_nonneg fun k _ => Real.posLog_nonneg)
  have hnM : (0 : ℝ) ≤ (n : ℝ) * M := by positivity
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> simp only [Pi.add_apply] <;> linarith

omit [MeasurableSpace X] in
/-- The normalized truncated cocycle is the truncation of the `EReal` normalized log volume. -/
lemma truncLogSprod_div_eq_max (A : X → Matrix (Fin d) (Fin d) ℝ) (k M n : ℕ) (x : X) :
    ((truncLogSprod A T k M (n + 1) x / (n + 1) : ℝ) : EReal)
      = max (logSprodTermE A T k (n + 1) x) (-(M : ℝ)) := by
  have hk : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hkE : (0 : EReal) < (((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ)) : EReal) :=
    EReal.coe_pos.mpr (by positivity)
  have hexp : Real.log (Real.exp (-(((n + 1 : ℕ) : ℝ) * M))) / (n + 1) = -(M : ℝ) := by
    rw [Real.log_exp]; push_cast; field_simp
  rw [logSprodTermE]
  rcases (sprod_nonneg (T := T) A k (n + 1) x).eq_or_lt with h0 | hpos
  · rw [← h0, ENNReal.ofReal_zero, ENNReal.log_zero, EReal.mul_bot_of_pos hkE,
      max_eq_right bot_le, truncLogSprod, ← h0, max_eq_right (Real.exp_pos _).le, hexp]
    rfl
  · rw [ENNReal.log_ofReal_of_pos hpos, ← EReal.coe_mul, truncLogSprod]
    rw [← EReal.coe_neg, ← Monotone.map_max EReal.coe_strictMono.monotone, EReal.coe_eq_coe_iff]
    rcases le_total (sprod A T k (n + 1) x) (Real.exp (-(((n + 1 : ℕ) : ℝ) * M))) with h | h
    · rw [max_eq_right h, hexp, max_eq_right]
      have hl := Real.log_le_log hpos h
      rw [Real.log_exp] at hl
      push_cast at hl ⊢
      rw [inv_mul_eq_div, div_le_iff₀ hk]
      linarith
    · rw [max_eq_left h, max_eq_left, inv_mul_eq_div]
      · push_cast; rfl
      have hl := Real.log_le_log (Real.exp_pos _) h
      rw [Real.log_exp] at hl
      push_cast at hl ⊢
      rw [inv_mul_eq_div, le_div_iff₀ hk]
      linarith

/-! ### The forward singular exponents of a singular cocycle -/

/-- **Furstenberg–Kesten for the exterior powers of a singular cocycle.** For an ergodic
measure-preserving `T` on a probability space and a measurable — possibly singular — generator `A`
with `log⁺‖A‖ ∈ L¹`, for every `k` there is a constant `Γ_k ∈ [-∞, ∞)` such that for `μ`-a.e.
`x` the normalized log volumes `(1/n) log sprod_k(A⁽ⁿ⁾ x)` converge to `Γ_k` in `EReal` (with
`log 0 = -∞`); in particular `γ_k(x) = Γ_k`. Explicitly
`Γ_k = ⨅ M, ⨅ n, (1/(n+1)) ∫ log max(sprod_k(A⁽ⁿ⁺¹⁾), e^{-(n+1)M})`. -/
theorem tendsto_forwardSingularExponent [IsProbabilityMeasure μ] [NeZero d] (hT : Ergodic T μ)
    {A : X → Matrix (Fin d) (Fin d) ℝ} (hAmeas : Measurable A) (hint : IntegrableLogNorm A μ)
    (k : ℕ) :
    ∃ Γ : EReal, Γ < ⊤ ∧ ∀ᵐ x ∂μ,
      Tendsto (fun n : ℕ => logSprodTermE A T k n x) atTop (𝓝 Γ) ∧
        forwardSingularExponent A T k x = Γ := by
  have hmp : MeasurePreserving T μ μ := hT.toMeasurePreserving
  have h := ae_tendsto_ereal_of_truncations hT (fun n x => logSprodTermE A T k n x)
    (truncLogSprod A T k) (isSubadditiveCocycle_truncLogSprod A k)
    (integrable_truncLogSprod hmp hAmeas hint k) (neg_le_truncLogSprod A k)
    (truncLogSprod_div_eq_max A k)
  refine ⟨_, ?_, h.mono fun x hx => ⟨hx, hx.limsup_eq⟩⟩
  exact (iInf_le_of_le 0 (iInf_le (fun n : ℕ =>
    (((∫ x, truncLogSprod A T k 0 (n + 1) x ∂μ) / (n + 1) : ℝ) : EReal)) 0)).trans_lt
    (EReal.coe_lt_top _)

end ErgodicTheory
