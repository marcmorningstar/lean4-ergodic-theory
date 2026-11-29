/-
Copyright (c) 2026 Marcel Morgenstern. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcel Morgenstern
-/
module

public import ErgodicTheory.Lyapunov.Singular.Exponent
public import ErgodicTheory.Lyapunov.Singular.SpectralValues

/-!
# Per-index singular exponents of a possibly singular cocycle

For an ergodic measure-preserving `T` on a probability space and a measurable generator
`A : X → Matrix (Fin d) (Fin d) ℝ` with `log⁺‖A‖ ∈ L¹` (neither invertibility nor
integrability of `log‖A⁻¹‖` is assumed), the normalized logarithms of the individual singular
values of the cocycle iterates converge almost everywhere, in `EReal` and with the convention
`log 0 = −∞`:

  `(1/n) log σⱼ(A⁽ⁿ⁾ x) ⟶ λⱼ ∈ [−∞, ∞)`,

where the constants `λ₀ ≥ λ₁ ≥ ⋯` do not depend on `x`. Writing `Γₖ` for the a.e. limit of
`(1/n) log (σ₀ ⋯ σₖ₋₁)(A⁽ⁿ⁾ x)` (`ErgodicTheory.tendsto_forwardSingularExponent`), one has
`λⱼ = Γⱼ₊₁ − Γⱼ` as long as `Γⱼ > −∞`, and `λⱼ = −∞` from the first index on where the volume
exponent collapses.

## Main definitions

* `ErgodicTheory.logSingularTermE` — the `n`-th term `(1/n) log σⱼ(A⁽ⁿ⁾ x) ∈ [−∞, ∞)`.

## Main results

* `ErgodicTheory.exists_tendsto_logSingularTermE` — the a.e. convergence of every
  `(1/n) log σⱼ(A⁽ⁿ⁾ x)` to an antitone family of constants `λⱼ < ⊤`.
* `ErgodicTheory.eventually_singularValue_le_exp`,
  `ErgodicTheory.eventually_exp_lt_singularValue` — the real-valued windows
  `σⱼ(A⁽ⁿ⁾ x) ≤ e^{n r}` (for `λⱼ < r`) and `e^{n r} < σⱼ(A⁽ⁿ⁾ x)` (for `r < λⱼ`) read off from
  the `EReal` limit.

## References

* M. S. Raghunathan, *A proof of Oseledec's multiplicative ergodic theorem*,
  Israel J. Math. **32** (1979), 356–362.
* M. Viana, *Lectures on Lyapunov Exponents*, Cambridge Studies in Adv. Math. **145** (2014).
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace ErgodicTheory

variable {X : Type*} [MeasurableSpace X] {T : X → X} {d : ℕ} {μ : Measure X}

/-- The `n`-th term `(1/n) log σⱼ(A⁽ⁿ⁾ x) ∈ [−∞, ∞)` of the normalized growth of the `j`-th
singular value, with the `−∞`-aware logarithm `ENNReal.log` (so `σⱼ = 0` reads as `⊥`). -/
noncomputable def logSingularTermE (A : X → Matrix (Fin d) (Fin d) ℝ) (T : X → X) (j n : ℕ)
    (x : X) : EReal :=
  (((n : ℝ)⁻¹ : ℝ) : EReal) *
    ENNReal.log (ENNReal.ofReal ((Matrix.toEuclideanLin (cocycle A T n x)).singularValues j))

omit [MeasurableSpace X] in
/-- The terms are antitone in the index: `σⱼ₊₁ ≤ σⱼ`. -/
theorem logSingularTermE_succ_le (A : X → Matrix (Fin d) (Fin d) ℝ) (T : X → X) (j n : ℕ)
    (x : X) : logSingularTermE A T (j + 1) n x ≤ logSingularTermE A T j n x := by
  refine mul_le_mul_of_nonneg_left (ENNReal.log_monotone (ENNReal.ofReal_le_ofReal ?_))
    (EReal.coe_nonneg.mpr (by positivity))
  exact (Matrix.toEuclideanLin (cocycle A T n x)).singularValues_antitone (Nat.le_succ j)

omit [MeasurableSpace X] in
/-- The volume term of index `0` vanishes identically. -/
theorem logSprodTermE_zero (A : X → Matrix (Fin d) (Fin d) ℝ) (T : X → X) (n : ℕ) (x : X) :
    logSprodTermE A T 0 n x = 0 := by
  simp [logSprodTermE, sprod]

omit [MeasurableSpace X] in
/-- If the volume `sprod_k(A⁽ⁿ⁾ x)` vanishes and `n ≥ 1`, its normalized log is `⊥`. -/
theorem logSprodTermE_eq_bot_of_sprod_eq_zero (A : X → Matrix (Fin d) (Fin d) ℝ) (T : X → X)
    {k n : ℕ} (hn : 1 ≤ n) {x : X} (h : sprod A T k n x = 0) :
    logSprodTermE A T k n x = ⊥ := by
  have hpos : (0 : EReal) < (((n : ℝ)⁻¹ : ℝ) : EReal) :=
    EReal.coe_pos.mpr (inv_pos.mpr (by exact_mod_cast hn))
  rw [logSprodTermE, h, ENNReal.ofReal_zero, ENNReal.log_zero, EReal.mul_bot_of_pos hpos]

omit [MeasurableSpace X] in
/-- **Telescoping.** When `sprod_j(A⁽ⁿ⁾ x) > 0` the `j`-th singular term is the difference of two
consecutive volume terms. -/
theorem logSingularTermE_eq_sub (A : X → Matrix (Fin d) (Fin d) ℝ) (T : X → X) {j n : ℕ}
    (hn : 1 ≤ n) {x : X} (hpos : 0 < sprod A T j n x) :
    logSingularTermE A T j n x = logSprodTermE A T (j + 1) n x - logSprodTermE A T j n x := by
  have hr : (0 : ℝ) < (n : ℝ)⁻¹ := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    positivity
  rw [logSingularTermE, log_singularValue_eq_sub_sprod, logSprodTermE, logSprodTermE,
    ENNReal.log_ofReal_of_pos hpos]
  generalize ENNReal.log (ENNReal.ofReal (sprod A T (j + 1) n x)) = a
  induction a using EReal.rec with
  | bot =>
    rw [EReal.bot_sub, EReal.mul_bot_of_pos (EReal.coe_pos.mpr hr), EReal.bot_sub]
  | top =>
    rw [EReal.top_sub_coe, EReal.mul_top_of_pos (EReal.coe_pos.mpr hr), ← EReal.coe_mul,
      EReal.top_sub_coe]
  | coe a =>
    rw [← EReal.coe_sub, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_sub]
    congr 1
    ring

omit [MeasurableSpace X] in
/-- If the volume terms of indices `j` and `j + 1` converge to `Γⱼ ≠ ⊥` and `Γⱼ₊₁`, the `j`-th
singular term converges to `Γⱼ₊₁ − Γⱼ`. -/
theorem tendsto_logSingularTermE_of_ne_bot (A : X → Matrix (Fin d) (Fin d) ℝ) (T : X → X)
    {x : X} {j : ℕ} {Γj Γj1 : EReal} (hj : Tendsto (fun n => logSprodTermE A T j n x) atTop (𝓝 Γj))
    (hj1 : Tendsto (fun n => logSprodTermE A T (j + 1) n x) atTop (𝓝 Γj1))
    (hbot : Γj ≠ ⊥) (htop : Γj ≠ ⊤) :
    Tendsto (fun n => logSingularTermE A T j n x) atTop (𝓝 (Γj1 - Γj)) := by
  have hsub : Tendsto (fun n => logSprodTermE A T (j + 1) n x - logSprodTermE A T j n x) atTop
      (𝓝 (Γj1 - Γj)) := by
    have hneg := (continuous_neg.tendsto Γj).comp hj
    have hadd := (EReal.continuousAt_add (p := (Γj1, -Γj)) (Or.inr (by simpa using htop))
      (Or.inr (by simpa using hbot))).tendsto.comp (hj1.prodMk_nhds hneg)
    simpa [sub_eq_add_neg, Function.comp_def] using hadd
  refine hsub.congr' ?_
  have hev : ∀ᶠ n in atTop, ⊥ < logSprodTermE A T j n x :=
    hj.eventually (eventually_gt_nhds (bot_lt_iff_ne_bot.mpr hbot))
  filter_upwards [hev, eventually_ge_atTop 1] with n hn hn1
  have hpos : 0 < sprod A T j n x := by
    rcases (sprod_nonneg A j n x).eq_or_lt with h | h
    · rw [logSprodTermE_eq_bot_of_sprod_eq_zero A T hn1 h.symm] at hn
      exact absurd hn (lt_irrefl _)
    · exact h
  exact (logSingularTermE_eq_sub A T hn1 hpos).symm

/-- **Per-index singular exponents.** For an ergodic `T` on a probability space and a measurable,
possibly singular generator with `log⁺‖A‖ ∈ L¹`, there are constants `λ₀ ≥ λ₁ ≥ ⋯` in
`[−∞, ∞)` such that for `μ`-a.e. `x` and every index `j`, `(1/n) log σⱼ(A⁽ⁿ⁾ x) → λⱼ` in `EReal`
(with `log 0 = −∞`). -/
theorem exists_tendsto_logSingularTermE [IsProbabilityMeasure μ] (hT : Ergodic T μ)
    {A : X → Matrix (Fin d) (Fin d) ℝ} (hAmeas : Measurable A) (hint : IntegrableLogNorm A μ) :
    ∃ lam : ℕ → EReal, Antitone lam ∧ (∀ j, lam j < ⊤) ∧ ∀ᵐ x ∂μ, ∀ j,
      Tendsto (fun n => logSingularTermE A T j n x) atTop (𝓝 (lam j)) := by
  choose Γ hΓtop hΓ using fun k => tendsto_forwardSingularExponent hT hAmeas hint (A := A) k
  have hall : ∀ᵐ x ∂μ, ∀ k, Tendsto (fun n => logSprodTermE A T k n x) atTop (𝓝 (Γ k)) :=
    ae_all_iff.2 fun k => (hΓ k).mono fun x hx => hx.1
  -- `Γ 0 = 0`: the index-`0` volume term is identically `0`.
  have hΓ0 : Γ 0 = 0 := by
    obtain ⟨x, hx⟩ := hall.exists
    have h0 : Tendsto (fun n => logSprodTermE A T 0 n x) atTop (𝓝 0) := by
      simp only [logSprodTermE_zero]; exact tendsto_const_nhds
    exact tendsto_nhds_unique (hx 0) h0
  set lam : ℕ → EReal := fun j => if Γ j = ⊥ then ⊥ else Γ (j + 1) - Γ j with hlam
  -- the pointwise convergence on the good set
  have hconv : ∀ x, (∀ k, Tendsto (fun n => logSprodTermE A T k n x) atTop (𝓝 (Γ k))) →
      ∀ j, Tendsto (fun n => logSingularTermE A T j n x) atTop (𝓝 (lam j)) := by
    intro x hx j
    induction j with
    | zero =>
      have h0 : Γ 0 ≠ ⊥ := by rw [hΓ0]; exact EReal.zero_ne_bot
      simpa [hlam, h0] using
        tendsto_logSingularTermE_of_ne_bot A T (hx 0) (hx 1) h0 (hΓtop 0).ne
    | succ i ih =>
      by_cases hb : Γ (i + 1) = ⊥
      · -- collapsed volume: the term is squeezed below the `⊥`-convergent previous term
        have hi : lam i = ⊥ := by
          by_cases hbi : Γ i = ⊥
          · simp [hlam, hbi]
          · simp [hlam, hbi, hb, EReal.bot_sub]
        simp only [hlam, hb, ite_true]
        rw [hi] at ih
        exact tendsto_nhds_bot_mono ih
          (Eventually.of_forall fun n => logSingularTermE_succ_le A T i n x)
      · simpa [hlam, hb] using
          tendsto_logSingularTermE_of_ne_bot A T (hx (i + 1)) (hx (i + 2)) hb (hΓtop _).ne
  obtain ⟨x₀, hx₀⟩ := hall.exists
  have hanti : Antitone lam := by
    refine antitone_nat_of_succ_le fun j => ?_
    exact le_of_tendsto_of_tendsto' (hconv x₀ hx₀ (j + 1)) (hconv x₀ hx₀ j)
      fun n => logSingularTermE_succ_le A T j n x₀
  refine ⟨lam, hanti, fun j => ?_, hall.mono fun x hx => hconv x hx⟩
  have h0 : lam 0 = Γ 1 := by
    simp [hlam, hΓ0]
  exact lt_of_le_of_lt (hanti (Nat.zero_le j)) (h0 ▸ hΓtop 1)

/-! ### Real-valued windows from the `EReal` limit -/

/-- Scalar form of the upper window: `(1/n) log σ < r` gives `σ ≤ e^{n r}`. -/
theorem le_exp_of_inv_mul_log_lt {σ r : ℝ} {n : ℕ} (hn : 1 ≤ n) (hσ0 : 0 ≤ σ)
    (h : (((n : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (ENNReal.ofReal σ) < r) :
    σ ≤ Real.exp (n * r) := by
  rcases hσ0.eq_or_lt with h0 | hσ
  · rw [← h0]; exact (Real.exp_pos _).le
  · have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    rw [ENNReal.log_ofReal_of_pos hσ, ← EReal.coe_mul, EReal.coe_lt_coe_iff,
      inv_mul_lt_iff₀ hnpos] at h
    calc σ = Real.exp (Real.log σ) := (Real.exp_log hσ).symm
      _ ≤ Real.exp (n * r) := Real.exp_le_exp.mpr h.le

/-- Scalar form of the lower window: `r < (1/n) log σ` gives `e^{n r} < σ`. -/
theorem exp_lt_of_lt_inv_mul_log {σ r : ℝ} {n : ℕ} (hn : 1 ≤ n) (hσ0 : 0 ≤ σ)
    (h : (r : EReal) < (((n : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (ENNReal.ofReal σ)) :
    Real.exp (n * r) < σ := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  rcases hσ0.eq_or_lt with h0 | hσ
  · exfalso
    rw [← h0, ENNReal.ofReal_zero, ENNReal.log_zero,
      EReal.mul_bot_of_pos (EReal.coe_pos.mpr (inv_pos.mpr hnpos))] at h
    exact not_lt_bot h
  · rw [ENNReal.log_ofReal_of_pos hσ, ← EReal.coe_mul, EReal.coe_lt_coe_iff,
      lt_inv_mul_iff₀ hnpos] at h
    calc Real.exp (n * r) < Real.exp (Real.log σ) := Real.exp_lt_exp.mpr h
      _ = σ := Real.exp_log hσ

omit [MeasurableSpace X] in
/-- **Upper window.** If `(1/n) log σⱼ(A⁽ⁿ⁾ x) → λ` and `λ < r` (`r` real), then eventually
`σⱼ(A⁽ⁿ⁾ x) ≤ e^{n r}`. Valid also for `λ = −∞`. -/
theorem eventually_singularValue_le_exp {A : X → Matrix (Fin d) (Fin d) ℝ} {x : X} {j : ℕ}
    {lam : EReal} (h : Tendsto (fun n => logSingularTermE A T j n x) atTop (𝓝 lam)) {r : ℝ}
    (hr : lam < r) :
    ∀ᶠ n : ℕ in atTop,
      (Matrix.toEuclideanLin (cocycle A T n x)).singularValues j ≤ Real.exp (n * r) := by
  have h1 := h.eventually (eventually_lt_nhds hr)
  filter_upwards [h1, eventually_ge_atTop 1] with n hn hn1
  exact le_exp_of_inv_mul_log_lt (r := r) hn1
    ((Matrix.toEuclideanLin (cocycle A T n x)).singularValues_nonneg j) hn

omit [MeasurableSpace X] in
/-- **Lower window.** If `(1/n) log σⱼ(A⁽ⁿ⁾ x) → λ` and `r < λ` (`r` real), then eventually
`e^{n r} < σⱼ(A⁽ⁿ⁾ x)`. -/
theorem eventually_exp_lt_singularValue {A : X → Matrix (Fin d) (Fin d) ℝ} {x : X} {j : ℕ}
    {lam : EReal} (h : Tendsto (fun n => logSingularTermE A T j n x) atTop (𝓝 lam)) {r : ℝ}
    (hr : (r : EReal) < lam) :
    ∀ᶠ n : ℕ in atTop,
      Real.exp (n * r) < (Matrix.toEuclideanLin (cocycle A T n x)).singularValues j := by
  have h1 := h.eventually (eventually_gt_nhds hr)
  filter_upwards [h1, eventually_ge_atTop 1] with n hn hn1
  exact exp_lt_of_lt_inv_mul_log (r := r) hn1
    ((Matrix.toEuclideanLin (cocycle A T n x)).singularValues_nonneg j) hn

end ErgodicTheory
