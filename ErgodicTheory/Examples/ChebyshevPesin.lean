/-
Copyright (c) 2026 Marcel Morgenstern. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcel Morgenstern
-/
module

public import ErgodicTheory.Smooth.Pesin.PesinFormula
public import ErgodicTheory.Examples.Elementary
public import Mathlib.Analysis.SpecialFunctions.Integrals.Log
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Pesin's entropy formula for the Chebyshev map

The Chebyshev map `T(x) = 2x² - 1` on `EuclideanSpace ℝ (Fin 1)`, with the arcsine law
`μ = dx / (π √(1 - x²))` on `[-1, 1]`, is an instance of the abstract Pesin entropy formula
`ErgodicTheory.pesin_entropy_formula_of_ae_eq` (and hence of the Margulis–Ruelle inequality): we
verify all of its hypotheses and conclude

`h_μ(T) = λ = log 2`,

positive entropy computed from the abstract theorem.

`T` is a polynomial map; it has a single critical point `x = 0`, which is `μ`-null, and the
Lyapunov exponent is that of the cocycle `A(x) = 4x` (corrected to `1` at the critical point),
which agrees `μ`-a.e. with the derivative `DT(x) = 4x`. The measure `μ` has compact support
`[-1, 1]`, is absolutely continuous with density `ρ(x) = 1/(π √(1-x²))`, and `T` is injective on
`{x < 0}` and on `{x ≥ 0}`.

Everything is reduced to the doubling map `θ ↦ 2θ` on the unit circle through the factor map
`θ ↦ cos (2πθ)`, which intertwines the two maps (`cos 4πθ = 2 cos² 2πθ - 1`) and pushes Haar
measure to the arcsine law (`map_cos_volume`, a change of variables on the two monotone branches).
Ergodicity is inherited from the doubling map, and the Lyapunov exponent is
`∫ log |4 cos 2πθ| dθ = log 4 - log 2 = log 2` by the classical integral
`∫₀^π log sin = -π log 2`.

## Main results

* `ErgodicTheory.Examples.Chebyshev.map_cos_volume`: the pushforward of Lebesgue measure on
  `(0, 1]` under `r ↦ cos (2πr)` is the arcsine law.
* `ErgodicTheory.Examples.Chebyshev.ergodic_cheb`: the Chebyshev map is ergodic for `μ`.
* `ErgodicTheory.Examples.Chebyshev.sumPosExp_cheb`: the positive-exponent sum is `log 2`.
* `ErgodicTheory.Examples.Chebyshev.pesin_formula_cheb`: `h_μ(T) = ∑ λᵢ⁺`, obtained from
  `pesin_entropy_formula_of_ae_eq`.
* `ErgodicTheory.Examples.Chebyshev.ksEntropy_cheb`: `h_μ(T) = log 2`.

The Chebyshev maps of every degree `n ≥ 2` are treated in `ErgodicTheory.Examples.ChebyshevDegree`
(`chebN 2 = cheb`), and products of two of them on `ℝ²` in
`ErgodicTheory.Examples.ChebyshevProduct`; both reuse the arcsine-law results of this file.

## References

* S. M. Ulam, J. von Neumann, *On combination of stochastic and deterministic processes*, Bull.
  Amer. Math. Soc. **53** (1947) 1120.
* P. Walters, *An Introduction to Ergodic Theory*, GTM **79**, Springer 1982.
-/

@[expose] public section

open MeasureTheory Filter Topology Set Real
open scoped ENNReal Matrix.Norms.L2Operator

namespace ErgodicTheory.Examples.Chebyshev

/-! ## The arcsine law as the image of Lebesgue measure under `r ↦ cos (2πr)` -/

/-- The arcsine density `1/(π √(1-x²))` on `(-1, 1)`, extended by `0`. -/
noncomputable def arcsineDensity (x : ℝ) : ℝ≥0∞ :=
  (Ioo (-1 : ℝ) 1).indicator (fun x => ENNReal.ofReal (1 / (π * √(1 - x ^ 2)))) x

lemma measurable_arcsineDensity : Measurable arcsineDensity :=
  (ENNReal.measurable_ofReal.comp (by fun_prop)).indicator measurableSet_Ioo

/-- The parametrisation `r ↦ cos (2πr)`. -/
noncomputable def cosParam (r : ℝ) : ℝ := cos (2 * π * r)

lemma continuous_cosParam : Continuous cosParam := by unfold cosParam; fun_prop

lemma hasDerivAt_cosParam (r : ℝ) :
    HasDerivAt cosParam (-(2 * π) * sin (2 * π * r)) r := by
  have h := (Real.hasDerivAt_cos (2 * π * r)).comp r ((hasDerivAt_id r).const_mul (2 * π))
  change HasDerivAt (fun r => cos (2 * π * r)) _ r
  exact h.congr_deriv (by simp only [mul_one]; ring)

lemma cosParam_mem_Ioo_of_sin_ne_zero {r : ℝ} (hs : sin (2 * π * r) ≠ 0) :
    cosParam r ∈ Ioo (-1 : ℝ) 1 := by
  have h1 := abs_sin_eq_sqrt_one_sub_cos_sq (2 * π * r)
  have hlt : cos (2 * π * r) ^ 2 < 1 := by
    have : 0 < 1 - cos (2 * π * r) ^ 2 := by
      by_contra hc
      push Not at hc
      rw [Real.sqrt_eq_zero'.2 hc] at h1
      exact (abs_pos.2 hs).ne' h1
    linarith
  rw [cosParam, mem_Ioo]
  exact abs_lt.1 (sq_lt_one_iff_abs_lt_one _ |>.1 hlt)

/-- Off the zeros of `sin (2πr)`, the density at `cos (2πr)` is `1 / (π |sin (2πr)|)`. -/
lemma arcsineDensity_cosParam {r : ℝ} (hs : sin (2 * π * r) ≠ 0) :
    arcsineDensity (cosParam r) = ENNReal.ofReal (1 / (π * |sin (2 * π * r)|)) := by
  rw [arcsineDensity, indicator_of_mem (cosParam_mem_Ioo_of_sin_ne_zero hs), cosParam,
    ← abs_sin_eq_sqrt_one_sub_cos_sq]

/-- On each monotone branch the Jacobian factor times the density is `2`. -/
lemma abs_deriv_mul_density {r : ℝ} (hs : sin (2 * π * r) ≠ 0) :
    ENNReal.ofReal |-(2 * π) * sin (2 * π * r)| * arcsineDensity (cosParam r) = 2 := by
  have hs' : 0 < |sin (2 * π * r)| := abs_pos.2 hs
  rw [arcsineDensity_cosParam hs, ← ENNReal.ofReal_mul (abs_nonneg _), abs_mul, abs_neg,
    abs_of_pos (by positivity : 0 < 2 * π)]
  rw [show 2 * π * |sin (2 * π * r)| * (1 / (π * |sin (2 * π * r)|)) = 2 by
    field_simp]
  simp

lemma cosParam_one_sub (r : ℝ) : cosParam (1 - r) = cosParam r := by
  rw [cosParam, cosParam, show 2 * π * (1 - r) = -(2 * π * r) + 2 * π by ring, cos_add_two_pi,
    cos_neg]

lemma sin_ne_zero_of_mem_Ioo {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) (1 / 2)) : sin (2 * π * r) ≠ 0 := by
  refine (sin_pos_of_pos_of_lt_pi (by have := hr.1; positivity) ?_).ne'
  have := hr.2; nlinarith [pi_pos]

lemma sin_ne_zero_of_mem_Ioo' {r : ℝ} (hr : r ∈ Ioo (1 / 2 : ℝ) 1) : sin (2 * π * r) ≠ 0 := by
  have h1 : 1 - r ∈ Ioo (0 : ℝ) (1 / 2) := ⟨by linarith [hr.2], by linarith [hr.1]⟩
  have := sin_ne_zero_of_mem_Ioo h1
  rwa [show 2 * π * (1 - r) = -(2 * π * r) + 2 * π by ring, sin_add_two_pi, sin_neg,
    neg_ne_zero] at this

lemma mem_Icc_of_mem_Ioo {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) (1 / 2)) : 2 * π * r ∈ Icc 0 π := by
  constructor
  · have := hr.1; positivity
  · have := hr.2; nlinarith [pi_pos]

lemma injOn_cosParam : InjOn cosParam (Ioo (0 : ℝ) (1 / 2)) := by
  intro a ha b hb hab
  have := injOn_cos (mem_Icc_of_mem_Ioo ha) (mem_Icc_of_mem_Ioo hb) hab
  have hpi := pi_pos
  field_simp at this
  linarith

lemma injOn_cosParam' : InjOn cosParam (Ioo (1 / 2 : ℝ) 1) := by
  intro a ha b hb hab
  have ha' : 1 - a ∈ Ioo (0 : ℝ) (1 / 2) := ⟨by linarith [ha.2], by linarith [ha.1]⟩
  have hb' : 1 - b ∈ Ioo (0 : ℝ) (1 / 2) := ⟨by linarith [hb.2], by linarith [hb.1]⟩
  have := injOn_cosParam ha' hb' (by rw [cosParam_one_sub, cosParam_one_sub]; exact hab)
  linarith

lemma cosParam_mem_Ioo {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) (1 / 2)) : cosParam r ∈ Ioo (-1 : ℝ) 1 := by
  have hx := mem_Icc_of_mem_Ioo hr
  have h0 : 2 * π * r ≠ 0 := by have := hr.1; positivity
  have hπ : 2 * π * r ≠ π := by
    intro h; have := hr.2; have hpi := pi_pos
    have : r = 1 / 2 := by field_simp at h; linarith
    linarith
  have h1 : cos (2 * π * r) < cos 0 :=
    strictAntiOn_cos ⟨le_rfl, pi_pos.le⟩ hx (lt_of_le_of_ne hx.1 (Ne.symm h0))
  have h2 : cos π < cos (2 * π * r) :=
    strictAntiOn_cos hx ⟨pi_pos.le, le_rfl⟩ (lt_of_le_of_ne hx.2 hπ)
  rw [cos_zero] at h1; rw [cos_pi] at h2
  exact ⟨h2, h1⟩

/-- Each point of `(-1, 1)` is `cos (2πr)` for some `r ∈ (0, 1/2)`. -/
lemma exists_cosParam_eq {y : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 1) :
    ∃ r ∈ Ioo (0 : ℝ) (1 / 2), cosParam r = y := by
  obtain ⟨x, hx, hxy⟩ := bijOn_cos.surjOn ⟨hy.1.le, hy.2.le⟩
  have hpi := pi_pos
  have hx0 : x ≠ 0 := by rintro rfl; rw [cos_zero] at hxy; linarith [hy.2]
  have hxπ : x ≠ π := by rintro rfl; rw [cos_pi] at hxy; linarith [hy.1]
  refine ⟨x / (2 * π), ⟨by have := lt_of_le_of_ne hx.1 (Ne.symm hx0); positivity, ?_⟩, ?_⟩
  · rw [div_lt_iff₀ (by positivity)]
    have := lt_of_le_of_ne hx.2 hxπ; linarith
  · rw [cosParam, mul_div_cancel₀ _ (by positivity)]; exact hxy

lemma image_cosParam_inter (B : Set ℝ) :
    cosParam '' (Ioo (0 : ℝ) (1 / 2) ∩ cosParam ⁻¹' B) = Ioo (-1 : ℝ) 1 ∩ B := by
  ext y
  constructor
  · rintro ⟨r, ⟨hr, hrB⟩, rfl⟩; exact ⟨cosParam_mem_Ioo hr, hrB⟩
  · rintro ⟨hy, hyB⟩
    obtain ⟨r, hr, rfl⟩ := exists_cosParam_eq hy
    exact ⟨r, ⟨hr, hyB⟩, rfl⟩

lemma image_cosParam_inter' (B : Set ℝ) :
    cosParam '' (Ioo (1 / 2 : ℝ) 1 ∩ cosParam ⁻¹' B) = Ioo (-1 : ℝ) 1 ∩ B := by
  rw [← image_cosParam_inter B]
  ext y
  constructor
  · rintro ⟨r, ⟨hr, hrB⟩, rfl⟩
    refine ⟨1 - r, ⟨⟨by linarith [hr.2], by linarith [hr.1]⟩, ?_⟩, cosParam_one_sub r⟩
    simpa [mem_preimage, cosParam_one_sub] using hrB
  · rintro ⟨r, ⟨hr, hrB⟩, rfl⟩
    refine ⟨1 - r, ⟨⟨by linarith [hr.2], by linarith [hr.1]⟩, ?_⟩, cosParam_one_sub r⟩
    simpa [mem_preimage, cosParam_one_sub] using hrB

/-- Change of variables on one monotone branch: `∫_{(-1,1) ∩ B} ρ = 2 · vol (I ∩ cos⁻¹ B)`. -/
lemma setLIntegral_arcsineDensity_eq {I : Set ℝ} (hI : MeasurableSet I)
    (hinj : InjOn cosParam I) (hsin : ∀ r ∈ I, sin (2 * π * r) ≠ 0)
    (himage : ∀ B : Set ℝ, cosParam '' (I ∩ cosParam ⁻¹' B) = Ioo (-1 : ℝ) 1 ∩ B)
    {B : Set ℝ} (hB : MeasurableSet B) :
    ∫⁻ x in Ioo (-1 : ℝ) 1 ∩ B, arcsineDensity x = 2 * volume (I ∩ cosParam ⁻¹' B) := by
  have hs : MeasurableSet (I ∩ cosParam ⁻¹' B) := hI.inter (continuous_cosParam.measurable hB)
  rw [← himage B, lintegral_image_eq_lintegral_abs_deriv_mul hs
    (fun r _ => (hasDerivAt_cosParam r).hasDerivWithinAt) (hinj.mono inter_subset_left)]
  rw [setLIntegral_congr_fun hs (fun r hr => abs_deriv_mul_density (hsin r hr.1)),
    setLIntegral_const, mul_comm]

/-- **The arcsine law is the image of Lebesgue measure on `(0, 1]` under `r ↦ cos (2πr)`.** -/
theorem map_cos_volume :
    Measure.map cosParam (volume.restrict (Ioc (0 : ℝ) 1)) = volume.withDensity arcsineDensity := by
  ext B hB
  rw [Measure.map_apply continuous_cosParam.measurable hB, Measure.restrict_apply
    (continuous_cosParam.measurable hB), withDensity_apply _ hB]
  set s1 := Ioo (0 : ℝ) (1 / 2) ∩ cosParam ⁻¹' B
  set s2 := Ioo (1 / 2 : ℝ) 1 ∩ cosParam ⁻¹' B
  have h1 := setLIntegral_arcsineDensity_eq measurableSet_Ioo injOn_cosParam
    (fun r hr => sin_ne_zero_of_mem_Ioo hr) image_cosParam_inter hB
  have h2 := setLIntegral_arcsineDensity_eq measurableSet_Ioo injOn_cosParam'
    (fun r hr => sin_ne_zero_of_mem_Ioo' hr) image_cosParam_inter' hB
  -- The two branches carry equal mass, each half of the density integral.
  have heq : volume s1 = volume s2 := by
    rw [h1] at h2
    exact (ENNReal.mul_right_inj two_ne_zero ENNReal.ofNat_ne_top).1 h2
  have hdens : ∫⁻ x in B, arcsineDensity x = ∫⁻ x in Ioo (-1 : ℝ) 1 ∩ B, arcsineDensity x := by
    have hfun : arcsineDensity = (Ioo (-1 : ℝ) 1).indicator
        (fun x => ENNReal.ofReal (1 / (π * √(1 - x ^ 2)))) := rfl
    rw [hfun, lintegral_indicator measurableSet_Ioo, lintegral_indicator measurableSet_Ioo,
      Measure.restrict_restrict measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
      ← inter_assoc, inter_self]
  -- `Ioc 0 1 ∩ cos⁻¹ B` is the disjoint union of the branches up to the null set `{1/2, 1}`.
  have hdisj : Disjoint s1 s2 :=
    Set.disjoint_left.2 fun r h1 h2 => by linarith [h1.1.2, h2.1.1]
  have hs2 : MeasurableSet s2 := measurableSet_Ioo.inter (continuous_cosParam.measurable hB)
  have hsub1 : s1 ∪ s2 ⊆ cosParam ⁻¹' B ∩ Ioc 0 1 := by
    rintro r (⟨hr, hrB⟩ | ⟨hr, hrB⟩)
    · exact ⟨hrB, hr.1, by linarith [hr.2]⟩
    · exact ⟨hrB, by linarith [hr.1], hr.2.le⟩
  have hsub2 : cosParam ⁻¹' B ∩ Ioc 0 1 ⊆ s1 ∪ s2 ∪ {1 / 2, 1} := by
    rintro r ⟨hrB, hr0, hr1⟩
    rcases lt_trichotomy r (1 / 2) with h | h | h
    · exact Or.inl (Or.inl ⟨⟨hr0, h⟩, hrB⟩)
    · exact Or.inr (Or.inl h)
    · rcases hr1.lt_or_eq with h' | h'
      · exact Or.inl (Or.inr ⟨⟨h, h'⟩, hrB⟩)
      · exact Or.inr (Or.inr h')
  have hfin : volume ({1 / 2, 1} : Set ℝ) = 0 := (Set.toFinite _).measure_zero _
  have hval : volume (cosParam ⁻¹' B ∩ Ioc 0 1) = volume s1 + volume s2 := by
    refine le_antisymm ?_ ?_
    · calc volume (cosParam ⁻¹' B ∩ Ioc 0 1) ≤ volume (s1 ∪ s2 ∪ {1 / 2, 1}) := measure_mono hsub2
        _ ≤ volume (s1 ∪ s2) + volume ({1 / 2, 1} : Set ℝ) := measure_union_le _ _
        _ = volume s1 + volume s2 := by rw [hfin, add_zero, measure_union hdisj hs2]
    · rw [← measure_union hdisj hs2]; exact measure_mono hsub1
  rw [hval, hdens, h1, heq, two_mul]

/-! ## The log-cosine integral -/

lemma intervalIntegrable_log_abs_cos (a b : ℝ) :
    IntervalIntegrable (fun u => Real.log |cos u|) volume a b := by
  have h := (intervalIntegrable_log_sin (a := a + π / 2) (b := b + π / 2)).comp_add_right (π / 2)
  simp only [add_sub_cancel_right] at h
  refine h.congr fun u _ => ?_
  simp only [Function.comp_apply, sin_add_pi_div_two, Real.log_abs]

lemma integral_log_abs_cos_zero_pi : ∫ u in (0 : ℝ)..π, Real.log |cos u| = -Real.log 2 * π := by
  have hper : Function.Periodic (fun u => Real.log |cos u|) π := by
    intro u; simp only [cos_add_pi, abs_neg]
  have h1 := hper.intervalIntegral_add_eq 0 (-(π / 2))
  rw [zero_add, show -(π / 2) + π = π / 2 by ring] at h1
  rw [h1]
  have h2 := intervalIntegral.integral_comp_add_right (fun u => Real.log |cos u|) (-(π / 2))
    (a := 0) (b := π)
  rw [zero_add, show π + -(π / 2) = π / 2 by ring] at h2
  rw [← h2, ← integral_log_sin_zero_pi]
  refine intervalIntegral.integral_congr fun u _ => ?_
  simp only [← sub_eq_add_neg, cos_sub_pi_div_two, Real.log_abs]

/-- `∫₀¹ log |cos (2πr)| dr = -log 2`. -/
lemma integral_log_abs_cosParam : ∫ r in (0 : ℝ)..1, Real.log |cosParam r| = -Real.log 2 := by
  have hpi := pi_pos
  have h := intervalIntegral.integral_comp_mul_left (fun u => Real.log |cos u|)
    (by positivity : (2 * π) ≠ 0) (a := 0) (b := 1)
  simp only [mul_zero, mul_one] at h
  have hper : Function.Periodic (fun u => Real.log |cos u|) π := by
    intro u; simp only [cos_add_pi, abs_neg]
  have hsplit : ∫ u in (0 : ℝ)..2 * π, Real.log |cos u|
      = (∫ u in (0 : ℝ)..π, Real.log |cos u|) + ∫ u in π..2 * π, Real.log |cos u| :=
    (intervalIntegral.integral_add_adjacent_intervals (intervalIntegrable_log_abs_cos 0 π)
      (intervalIntegrable_log_abs_cos π (2 * π))).symm
  have hsecond : ∫ u in π..2 * π, Real.log |cos u| = ∫ u in (0 : ℝ)..π, Real.log |cos u| := by
    have := hper.intervalIntegral_add_eq π 0
    rwa [zero_add, show π + π = 2 * π by ring] at this
  simp only [cosParam]
  rw [h, hsplit, hsecond, integral_log_abs_cos_zero_pi, smul_eq_mul]
  field_simp
  ring

lemma intervalIntegrable_log_abs_cosParam :
    IntervalIntegrable (fun r => Real.log |cosParam r|) volume 0 1 := by
  have hpi := pi_pos
  have h := (intervalIntegrable_log_abs_cos 0 (2 * π)).comp_mul_left (c := 2 * π)
    (by simp) (by simp)
  rw [zero_div, div_self (by positivity)] at h
  exact h

/-! ## The factor map from the circle and the arcsine measure on `EuclideanSpace ℝ (Fin 1)` -/

/-- `θ ↦ cos (2πθ)` on the unit circle. -/
noncomputable def circleCos (θ : UnitAddCircle) : ℝ := ((AddCircle.toCircle θ : Circle) : ℂ).re

lemma circleCos_coe (r : ℝ) : circleCos (r : UnitAddCircle) = cosParam r := by
  rw [circleCos, AddCircle.toCircle_apply_mk, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
    cosParam, div_one]

lemma continuous_circleCos : Continuous circleCos := by unfold circleCos; fun_prop

lemma circleCos_doublingMap (θ : UnitAddCircle) :
    circleCos (doublingMap θ) = 2 * circleCos θ ^ 2 - 1 := by
  induction θ using QuotientAddGroup.induction_on with
  | H r =>
    rw [doublingMap, ← AddCircle.coe_nsmul, circleCos_coe, circleCos_coe, cosParam, cosParam,
      nsmul_eq_mul, Nat.cast_ofNat, show 2 * π * (2 * r) = 2 * (2 * π * r) by ring, cos_two_mul]

/-- The point `t` of `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def emb (t : ℝ) : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ => t)

@[simp] lemma emb_apply (t : ℝ) (i : Fin 1) : emb t i = t := rfl

lemma emb_coord (v : EuclideanSpace ℝ (Fin 1)) : emb (v 0) = v := by
  ext i; fin_cases i; rfl

lemma measurable_coord : Measurable fun v : EuclideanSpace ℝ (Fin 1) => v 0 :=
  (measurable_pi_apply 0).comp (WithLp.measurable_ofLp 2 _)

lemma norm_emb (t : ℝ) : ‖emb t‖ = |t| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
  rfl

/-- `emb` as a measurable equivalence `ℝ ≃ᵐ EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def embEquiv : ℝ ≃ᵐ EuclideanSpace ℝ (Fin 1) :=
  (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.trans (MeasurableEquiv.toLp 2 (Fin 1 → ℝ))

lemma coe_embEquiv : (embEquiv : ℝ → EuclideanSpace ℝ (Fin 1)) = emb := by
  funext t; ext i; fin_cases i; rfl

lemma measurePreserving_emb : MeasurePreserving emb volume volume := by
  rw [← coe_embEquiv]
  exact (PiLp.volume_preserving_toLp (Fin 1)).comp
    ((volume_preserving_funUnique (Fin 1) ℝ).symm _)

lemma measurableEmbedding_emb : MeasurableEmbedding emb := by
  rw [← coe_embEquiv]; exact embEquiv.measurableEmbedding

lemma continuous_emb : Continuous emb := by
  rw [← coe_embEquiv]
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ => continuous_id)

/-- The arcsine measure on `EuclideanSpace ℝ (Fin 1)`: the image of Lebesgue measure on
`(0, 1]` under `r ↦ cos (2πr)`. -/
noncomputable def arcsineMeasure : Measure (EuclideanSpace ℝ (Fin 1)) :=
  Measure.map (fun r => emb (cosParam r)) (volume.restrict (Ioc (0 : ℝ) 1))

lemma measurable_embCos : Measurable fun r => emb (cosParam r) :=
  (continuous_emb.comp continuous_cosParam).measurable

instance : IsProbabilityMeasure arcsineMeasure :=
  ⟨by rw [arcsineMeasure, Measure.map_apply measurable_embCos MeasurableSet.univ, preimage_univ,
    Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one]⟩

/-- The arcsine measure is the image of Haar measure on the circle under `θ ↦ cos (2πθ)`. -/
lemma arcsineMeasure_eq_map_circle :
    arcsineMeasure = Measure.map (fun θ => emb (circleCos θ)) (volume : Measure UnitAddCircle) := by
  have hmk := UnitAddCircle.measurePreserving_mk 0
  rw [zero_add] at hmk
  have hψ : Measurable fun θ : UnitAddCircle => emb (circleCos θ) :=
    (continuous_emb.comp continuous_circleCos).measurable
  rw [← hmk.map_eq, Measure.map_map hψ hmk.measurable, arcsineMeasure]
  congr 1
  funext r
  simp [circleCos_coe]

/-- **The arcsine measure has density `1/(π √(1 - x²))`.** -/
theorem arcsineMeasure_eq_withDensity :
    arcsineMeasure =
      volume.withDensity (fun v : EuclideanSpace ℝ (Fin 1) => arcsineDensity (v 0)) := by
  have hmap : arcsineMeasure = Measure.map emb (volume.withDensity arcsineDensity) := by
    rw [← map_cos_volume, Measure.map_map continuous_emb.measurable
      continuous_cosParam.measurable]
    rfl
  rw [hmap]
  ext B hB
  rw [Measure.map_apply continuous_emb.measurable hB, withDensity_apply _
    (continuous_emb.measurable hB), withDensity_apply _ hB]
  exact measurePreserving_emb.setLIntegral_comp_preimage_emb measurableEmbedding_emb
    (fun v : EuclideanSpace ℝ (Fin 1) => arcsineDensity (v 0)) B

lemma measurable_arcsineDensity_coord :
    Measurable fun v : EuclideanSpace ℝ (Fin 1) => arcsineDensity (v 0) :=
  measurable_arcsineDensity.comp (by fun_prop)

lemma arcsineMeasure_ac : arcsineMeasure ≪ volume := by
  rw [arcsineMeasure_eq_withDensity]; exact withDensity_absolutelyContinuous _ _

lemma integrable_arcsineMeasure_iff {F : EuclideanSpace ℝ (Fin 1) → ℝ} (hF : Measurable F) :
    Integrable F arcsineMeasure ↔ IntegrableOn (fun r => F (emb (cosParam r))) (Ioc (0 : ℝ) 1) := by
  rw [arcsineMeasure, integrable_map_measure hF.aestronglyMeasurable
    measurable_embCos.aemeasurable]
  rfl

lemma integral_arcsineMeasure {F : EuclideanSpace ℝ (Fin 1) → ℝ} (hF : Measurable F) :
    ∫ v, F v ∂arcsineMeasure = ∫ r in Ioc (0 : ℝ) 1, F (emb (cosParam r)) := by
  rw [arcsineMeasure, integral_map measurable_embCos.aemeasurable hF.aestronglyMeasurable]

/-! ## The Chebyshev map -/

/-- The Chebyshev map `x ↦ 2x² - 1` on `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def cheb (v : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  emb (2 * v 0 ^ 2 - 1)

lemma cheb_emb_circleCos (θ : UnitAddCircle) :
    cheb (emb (circleCos θ)) = emb (circleCos (doublingMap θ)) := by
  rw [cheb, emb_apply, circleCos_doublingMap]

lemma continuous_cheb : Continuous cheb := by
  unfold cheb; exact continuous_emb.comp (by fun_prop)

lemma measurePreserving_embCircleCos :
    MeasurePreserving (fun θ : UnitAddCircle => emb (circleCos θ)) volume arcsineMeasure :=
  ⟨(continuous_emb.comp continuous_circleCos).measurable, arcsineMeasure_eq_map_circle.symm⟩

/-- **The Chebyshev map is ergodic for the arcsine measure**: it is a factor of the doubling map. -/
theorem ergodic_cheb : Ergodic cheb arcsineMeasure :=
  measurePreserving_embCircleCos.ergodic_of_ergodic_semiconj ergodic_doublingMap
    continuous_cheb.measurable fun θ => (cheb_emb_circleCos θ).symm

/-! ## The derivative cocycle -/

lemma emb_eq_smul (t : ℝ) : emb t = t • emb 1 := by
  ext i; simp

lemma cheb_eq : cheb = fun w => (2 * (EuclideanSpace.proj (0 : Fin 1) w) ^ 2 - 1) • emb 1 := by
  funext w; rw [cheb, emb_eq_smul]; rfl

lemma contDiff_cheb : ContDiff ℝ 1 cheb := by
  rw [cheb_eq]
  exact ((contDiff_const.mul ((EuclideanSpace.proj (0 : Fin 1) :
    EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contDiff.pow 2)).sub contDiff_const).smul contDiff_const

lemma hasFDerivAt_cheb (v : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt cheb (((4 * v 0) • (EuclideanSpace.proj (0 : Fin 1) :
      EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)).smulRight (emb 1)) v := by
  rw [cheb_eq]
  have hp : HasDerivAt (fun t : ℝ => 2 * t ^ 2 - 1) (4 * v 0)
      ((EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) v) := by
    have := ((hasDerivAt_pow 2 (v 0)).const_mul 2).sub_const 1
    convert this using 1
    all_goals first | rfl | (push_cast; ring)
  exact (hp.comp_hasFDerivAt v
    (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).hasFDerivAt).smul_const
    (emb 1)

/-- The derivative matrix of the Chebyshev map at `v` is `(4 v₀)`. -/
lemma derivativeCocycle_cheb (v : EuclideanSpace ℝ (Fin 1)) :
    derivativeCocycle cheb v = !![4 * v 0] := by
  rw [derivativeCocycle, (hasFDerivAt_cheb v).fderiv,
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 1)).symm_apply_eq]
  refine ContinuousLinearMap.ext fun w => ?_
  ext i
  fin_cases i
  have h := congrFun (Matrix.ofLp_toEuclideanCLM (!![4 * v 0] : Matrix (Fin 1) (Fin 1) ℝ) w) 0
  change _ = ((Matrix.toEuclideanCLM (𝕜 := ℝ) !![4 * v 0]) w).ofLp 0
  rw [h]
  simp [Matrix.mulVec, dotProduct]

/-- The gain of the corrected cocycle: `4t`, replaced by `1` at the critical point `t = 0`. -/
noncomputable def chebGain (t : ℝ) : ℝ := if t = 0 then 1 else 4 * t

lemma chebGain_ne_zero (t : ℝ) : chebGain t ≠ 0 := by
  unfold chebGain; split_ifs with h
  · exact one_ne_zero
  · exact mul_ne_zero four_ne_zero h

lemma measurable_chebGain : Measurable chebGain :=
  Measurable.ite (measurableSet_singleton 0) measurable_const (measurable_const.mul measurable_id)

/-- The corrected derivative cocycle `x ↦ (chebGain x)`; it agrees with `DT` off `x = 0`. -/
noncomputable def chebCocycle (v : EuclideanSpace ℝ (Fin 1)) : Matrix (Fin 1) (Fin 1) ℝ :=
  !![chebGain (v 0)]

lemma det_chebCocycle (v : EuclideanSpace ℝ (Fin 1)) : (chebCocycle v).det = chebGain (v 0) := by
  rw [chebCocycle, Matrix.det_fin_one_of]

lemma chebCocycle_det_ne_zero (v : EuclideanSpace ℝ (Fin 1)) : (chebCocycle v).det ≠ 0 := by
  rw [det_chebCocycle]; exact chebGain_ne_zero _

lemma measurable_chebCocycle : Measurable chebCocycle := by
  refine measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j => ?_
  fin_cases i; fin_cases j
  exact measurable_chebGain.comp measurable_coord

lemma inv_chebCocycle (v : EuclideanSpace ℝ (Fin 1)) :
    (chebCocycle v)⁻¹ = !![(chebGain (v 0))⁻¹] := by
  refine Matrix.inv_eq_left_inv ?_
  ext i j; fin_cases i; fin_cases j
  simp [chebCocycle, chebGain_ne_zero]

lemma norm_fin_one (a : ℝ) : ‖(!![a] : Matrix (Fin 1) (Fin 1) ℝ)‖ = |a| := by
  have h : Matrix.toEuclideanCLM (𝕜 := ℝ) (!![a] : Matrix (Fin 1) (Fin 1) ℝ)
      = a • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
    refine ContinuousLinearMap.ext fun w => ?_
    ext i; fin_cases i
    have h := congrFun (Matrix.ofLp_toEuclideanCLM (!![a] : Matrix (Fin 1) (Fin 1) ℝ) w) 0
    change ((Matrix.toEuclideanCLM (𝕜 := ℝ) !![a]) w).ofLp 0 = _
    rw [h]
    simp [Matrix.mulVec, dotProduct]
  have : Nontrivial (EuclideanSpace ℝ (Fin 1)) :=
    ⟨⟨emb 0, emb 1, fun h => by simpa using congrArg (fun v => v 0) h⟩⟩
  rw [← Matrix.l2_opNorm_toEuclideanCLM, h, norm_smul, ContinuousLinearMap.norm_id, mul_one,
    Real.norm_eq_abs]

lemma volume_coord_eq_zero :
    volume {v : EuclideanSpace ℝ (Fin 1) | v 0 = 0} = 0 := by
  refine measure_mono_null (fun v hv => ?_) (measure_singleton (0 : EuclideanSpace ℝ (Fin 1)))
  rw [mem_singleton_iff, ← emb_coord v, show v 0 = 0 from hv]
  ext i; simp

/-- The corrected cocycle agrees with the derivative matrix `μ`-almost everywhere. -/
lemma ae_chebCocycle_eq : ∀ᵐ v ∂arcsineMeasure, chebCocycle v = derivativeCocycle cheb v := by
  have hnull : ∀ᵐ v ∂arcsineMeasure, v 0 ≠ 0 :=
    arcsineMeasure_ac (by simpa [ae_iff] using volume_coord_eq_zero) |> fun h =>
      measure_eq_zero_iff_ae_notMem.1 h |>.mono fun v hv => hv
  filter_upwards [hnull] with v hv
  rw [chebCocycle, derivativeCocycle_cheb, chebGain, ite_eq_right hv]

/-! ## Integrability and the Lyapunov exponent -/

lemma volume_cosParam_eq_zero : volume {r : ℝ | cosParam r = 0} = 0 := by
  have hsub : {r : ℝ | cosParam r = 0} ⊆ range fun k : ℤ => ((2 * k + 1 : ℝ)) / 4 := by
    intro r hr
    obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.1 hr
    refine ⟨k, ?_⟩
    have hpi := pi_pos
    field_simp at hk ⊢
    nlinarith [hk]
  exact measure_mono_null hsub ((Set.countable_range _).measure_zero volume)

lemma intervalIntegrable_log_abs_sin_two_pi :
    IntervalIntegrable (fun r => Real.log |sin (2 * π * r)|) volume 0 1 := by
  have hpi := pi_pos
  have h := (intervalIntegrable_log_sin (a := 0) (b := 2 * π)).comp_mul_left (c := 2 * π)
    (by simp) (by simp)
  rw [zero_div, div_self (by positivity)] at h
  refine h.congr fun r _ => ?_
  simp only [Function.comp_apply, Real.log_abs]

lemma integrableOn_log_abs_cosParam :
    IntegrableOn (fun r => Real.log |cosParam r|) (Ioc (0 : ℝ) 1) :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
    intervalIntegrable_log_abs_cosParam

lemma abs_log_abs_chebGain_le (t : ℝ) :
    |Real.log (|chebGain t|)| ≤ Real.log 4 + |Real.log (|t|)| := by
  have h4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  unfold chebGain
  split_ifs with h
  · simp only [abs_one, Real.log_one, abs_zero]; positivity
  · rw [abs_mul, Real.log_mul (by norm_num) (abs_ne_zero.2 h), abs_of_pos (by norm_num : (0:ℝ) < 4)]
    exact (abs_add_le _ _).trans (by rw [abs_of_pos h4])

lemma measurable_log_abs_chebGain :
    Measurable fun v : EuclideanSpace ℝ (Fin 1) => Real.log |chebGain (v 0)| :=
  Real.measurable_log.comp (continuous_abs.measurable.comp
    (measurable_chebGain.comp measurable_coord))

lemma integrable_log_abs_chebGain :
    Integrable (fun v : EuclideanSpace ℝ (Fin 1) => Real.log |chebGain (v 0)|) arcsineMeasure := by
  rw [integrable_arcsineMeasure_iff measurable_log_abs_chebGain]
  refine Integrable.mono' ((integrableOn_const (C := Real.log 4) (by simp)).add
    integrableOn_log_abs_cosParam.abs)
    (measurable_log_abs_chebGain.comp measurable_embCos).aestronglyMeasurable.restrict ?_
  filter_upwards with r
  rw [Real.norm_eq_abs]
  simpa using abs_log_abs_chebGain_le (cosParam r)

/-- `∫ log |DT| dμ = log 2`. -/
lemma integral_log_abs_chebGain :
    ∫ v, Real.log |chebGain (v 0)| ∂arcsineMeasure = Real.log 2 := by
  rw [integral_arcsineMeasure measurable_log_abs_chebGain]
  have hae : (fun r => Real.log |chebGain ((emb (cosParam r)) 0)|)
      =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] fun r => Real.log 4 + Real.log |cosParam r| := by
    refine ae_restrict_of_ae ?_
    have : ∀ᵐ r ∂(volume : Measure ℝ), cosParam r ≠ 0 :=
      measure_eq_zero_iff_ae_notMem.1 volume_cosParam_eq_zero |>.mono fun r hr => hr
    filter_upwards [this] with r hr
    rw [emb_apply, chebGain, ite_eq_right hr, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
      Real.log_mul (by norm_num) (abs_ne_zero.2 hr)]
  rw [integral_congr_ae hae, integral_add (integrableOn_const (C := Real.log 4) (by simp))
    integrableOn_log_abs_cosParam, setIntegral_const, Real.volume_real_Ioc, sub_zero,
    max_eq_left zero_le_one, one_smul, ← intervalIntegral.integral_of_le zero_le_one,
    integral_log_abs_cosParam, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  push_cast; ring

lemma posLog_le_abs_log (x : ℝ) : Real.posLog x ≤ |Real.log x| := by
  rw [Real.posLog_apply]; exact max_le (abs_nonneg _) (le_abs_self _)

lemma integrableLogNorm_chebCocycle : IntegrableLogNorm chebCocycle arcsineMeasure := by
  have hm : Measurable fun v => Real.posLog ‖chebCocycle v‖ :=
    Real.continuous_posLog.measurable.comp (continuous_norm.measurable.comp measurable_chebCocycle)
  refine Integrable.mono' integrable_log_abs_chebGain.abs hm.aestronglyMeasurable ?_
  filter_upwards with v
  rw [chebCocycle, norm_fin_one, Real.norm_of_nonneg (Real.posLog_nonneg)]
  exact posLog_le_abs_log _

lemma integrableLogNorm_inv_chebCocycle :
    IntegrableLogNorm (fun v => (chebCocycle v)⁻¹) arcsineMeasure := by
  have hm : Measurable fun v => Real.posLog ‖(chebCocycle v)⁻¹‖ :=
    Real.continuous_posLog.measurable.comp (continuous_norm.measurable.comp
      (measurable_inv_matrix.comp measurable_chebCocycle))
  refine Integrable.mono' integrable_log_abs_chebGain.abs hm.aestronglyMeasurable ?_
  filter_upwards with v
  rw [inv_chebCocycle, norm_fin_one, Real.norm_of_nonneg (Real.posLog_nonneg), abs_inv,
    ← abs_neg (Real.log |chebGain (v 0)|), ← Real.log_inv]
  exact posLog_le_abs_log _

/-- The single Lyapunov exponent of the Chebyshev map is `log 2`. -/
lemma sumAllExp_cheb :
    sumAllExp ergodic_cheb chebCocycle_det_ne_zero measurable_chebCocycle
      integrableLogNorm_chebCocycle integrableLogNorm_inv_chebCocycle = Real.log 2 := by
  rw [sumAllExp_eq_integral_log_abs_det]
  simp only [det_chebCocycle]
  exact integral_log_abs_chebGain

lemma exponents_cheb_nonneg (i : Fin 1) :
    0 ≤ exponents ergodic_cheb chebCocycle_det_ne_zero measurable_chebCocycle
      integrableLogNorm_chebCocycle integrableLogNorm_inv_chebCocycle i := by
  have h := sumAllExp_cheb
  rw [sumAllExp, Fin.sum_univ_one] at h
  rw [Subsingleton.elim i 0, h]
  exact Real.log_nonneg one_le_two

/-- **The positive-exponent sum of the Chebyshev map is `log 2`.** -/
theorem sumPosExp_cheb :
    sumPosExp ergodic_cheb chebCocycle_det_ne_zero measurable_chebCocycle
      integrableLogNorm_chebCocycle integrableLogNorm_inv_chebCocycle = Real.log 2 := by
  rw [sumPosExp_eq_sumAllExp_of_nonneg _ _ _ _ _ exponents_cheb_nonneg, sumAllExp_cheb]

/-! ## The remaining hypotheses -/

/-- The arcsine measure is supported in the closed unit ball. -/
lemma arcsineMeasure_compl_closedBall :
    arcsineMeasure (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1)ᶜ = 0 := by
  rw [arcsineMeasure, Measure.map_apply measurable_embCos
    Metric.isClosed_closedBall.isOpen_compl.measurableSet]
  refine measure_mono_null (fun r hr => ?_) measure_empty
  exfalso
  apply hr
  rw [mem_closedBall_zero_iff, norm_emb, cosParam]
  exact abs_cos_le_one _

/-- The two injectivity domains `{x < 0}` and `{x ≥ 0}` of the Chebyshev map. -/
def chebCell : Fin 2 → Set (EuclideanSpace ℝ (Fin 1)) :=
  ![{v | v 0 < 0}, {v | 0 ≤ v 0}]

/-- The partition of `EuclideanSpace ℝ (Fin 1)` into the two injectivity domains. -/
noncomputable def chebPartition : Entropy.MeasurePartition arcsineMeasure (Fin 2) where
  cells := chebCell
  measurable i := by
    fin_cases i
    · exact measurableSet_lt measurable_coord measurable_const
    · exact measurableSet_le measurable_const measurable_coord
  aedisjoint i j hij := by
    refine Disjoint.aedisjoint (Set.disjoint_left.2 fun v hi hj => ?_)
    fin_cases i <;> fin_cases j <;> simp_all [chebCell] <;> linarith
  cover := by
    refine Set.eq_univ_of_forall fun v => ?_
    rcases lt_or_ge (v 0) 0 with h | h
    · exact Set.mem_iUnion.2 ⟨0, h⟩
    · exact Set.mem_iUnion.2 ⟨1, h⟩

lemma isInjectivityPartition_cheb : IsInjectivityPartition arcsineMeasure cheb chebPartition where
  inj i := by
    intro v hv w hw hvw
    have h := congrArg (fun u => u 0) hvw
    simp only [cheb, emb_apply] at h
    have hsq : v 0 ^ 2 = w 0 ^ 2 := by linarith
    rw [← emb_coord v, ← emb_coord w]
    congr 1
    fin_cases i
    · have hv' : v 0 < 0 := hv
      have hw' : w 0 < 0 := hw
      nlinarith [sq_nonneg (v 0 - w 0), sq_nonneg (v 0 + w 0)]
    · have hv' : 0 ≤ v 0 := hv
      have hw' : 0 ≤ w 0 := hw
      nlinarith [sq_nonneg (v 0 - w 0), sq_nonneg (v 0 + w 0)]

/-- The logarithm of the arcsine density, `x ↦ log ρ(x₀)`, is integrable for the arcsine
measure. -/
lemma integrable_log_arcsineDensity :
    Integrable (fun v : EuclideanSpace ℝ (Fin 1) => Real.log (arcsineDensity (v 0)).toReal)
      arcsineMeasure := by
  have hmeas : Measurable fun v : EuclideanSpace ℝ (Fin 1) =>
      Real.log (arcsineDensity (v 0)).toReal :=
    Real.measurable_log.comp measurable_arcsineDensity_coord.ennreal_toReal
  rw [integrable_arcsineMeasure_iff hmeas]
  have hsin := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
    intervalIntegrable_log_abs_sin_two_pi
  refine Integrable.mono' ((integrableOn_const (C := |Real.log π|) (by simp)).add hsin.abs)
    (hmeas.comp measurable_embCos).aestronglyMeasurable.restrict ?_
  filter_upwards with r
  simp only [emb_apply, Real.norm_eq_abs]
  by_cases hs : sin (2 * π * r) = 0
  · have : arcsineDensity (cosParam r) = 0 := by
      rw [arcsineDensity, indicator_of_notMem]
      intro hmem
      have h1 := abs_sin_eq_sqrt_one_sub_cos_sq (2 * π * r)
      rw [hs, abs_zero] at h1
      have h2 := hmem
      rw [cosParam, mem_Ioo] at h2
      have : 0 < 1 - cos (2 * π * r) ^ 2 := by nlinarith
      rw [eq_comm, Real.sqrt_eq_zero this.le] at h1
      linarith
    rw [this, ENNReal.toReal_zero, Real.log_zero, abs_zero]
    exact add_nonneg (abs_nonneg _) (abs_nonneg _)
  · rw [arcsineDensity_cosParam hs, ENNReal.toReal_ofReal (by positivity), one_div,
      Real.log_inv, abs_neg, Real.log_mul pi_pos.ne' (abs_ne_zero.2 hs)]
    exact (abs_add_le _ _)

/-- The logarithm of the arcsine density is integrable. -/
lemma integrable_log_rnDeriv :
    Integrable (fun v => Real.log ((arcsineMeasure.rnDeriv volume) v).toReal) arcsineMeasure := by
  have hrn : arcsineMeasure.rnDeriv volume =ᵐ[arcsineMeasure]
      fun v : EuclideanSpace ℝ (Fin 1) => arcsineDensity (v 0) := by
    have h := Measure.rnDeriv_withDensity (volume : Measure (EuclideanSpace ℝ (Fin 1)))
      measurable_arcsineDensity_coord
    rw [← arcsineMeasure_eq_withDensity] at h
    exact arcsineMeasure_ac.ae_le h
  exact integrable_log_arcsineDensity.congr (hrn.mono fun v hv => by simp only [hv])

/-! ## Pesin's formula for the Chebyshev map -/

/-- **Pesin's entropy formula for the Chebyshev map**, as an instance of the abstract theorem
`ErgodicTheory.pesin_entropy_formula_of_ae_eq`: every hypothesis of that theorem is verified for
`T(x) = 2x² - 1` and the arcsine law. -/
theorem pesin_formula_cheb :
    Entropy.ksEntropy ergodic_cheb.toMeasurePreserving
      = ((sumPosExp ergodic_cheb chebCocycle_det_ne_zero measurable_chebCocycle
          integrableLogNorm_chebCocycle integrableLogNorm_inv_chebCocycle : ℝ) : EReal) :=
  pesin_entropy_formula_of_ae_eq ergodic_cheb chebCocycle_det_ne_zero measurable_chebCocycle
    integrableLogNorm_chebCocycle integrableLogNorm_inv_chebCocycle contDiff_cheb
    (isCompact_closedBall 0 1) arcsineMeasure_compl_closedBall ae_chebCocycle_eq
    ⟨arcsineMeasure_ac⟩ isInjectivityPartition_cheb exponents_cheb_nonneg integrable_log_rnDeriv

/-- **The Kolmogorov–Sinai entropy of the Chebyshev map is `log 2`**, computed from Pesin's
formula. -/
theorem ksEntropy_cheb :
    Entropy.ksEntropy ergodic_cheb.toMeasurePreserving = ((Real.log 2 : ℝ) : EReal) := by
  rw [pesin_formula_cheb, sumPosExp_cheb]

/-- The positive part of the logarithm of the arcsine density is integrable. -/
lemma integrable_posLog_rnDeriv :
    Integrable (fun x => Real.posLog ((arcsineMeasure.rnDeriv volume) x).toReal)
      arcsineMeasure := by
  simpa [Real.posLog, max_comm] using integrable_log_rnDeriv.pos_part

/-! The Chebyshev map also satisfies the hypotheses of the two-sided bound
`sumAllExp_le_ksEntropy_le_sumPosExp` and of the one-dimensional Pesin formula
`pesin_entropy_formula_one_dim`, which has no spectral hypothesis. -/

example :
    ((sumAllExp ergodic_cheb chebCocycle_det_ne_zero measurable_chebCocycle
        integrableLogNorm_chebCocycle integrableLogNorm_inv_chebCocycle : ℝ) : EReal)
        ≤ Entropy.ksEntropy ergodic_cheb.toMeasurePreserving ∧
      Entropy.ksEntropy ergodic_cheb.toMeasurePreserving
        ≤ ((sumPosExp ergodic_cheb chebCocycle_det_ne_zero measurable_chebCocycle
          integrableLogNorm_chebCocycle integrableLogNorm_inv_chebCocycle : ℝ) : EReal) :=
  sumAllExp_le_ksEntropy_le_sumPosExp ergodic_cheb chebCocycle_det_ne_zero measurable_chebCocycle
    integrableLogNorm_chebCocycle integrableLogNorm_inv_chebCocycle contDiff_cheb
    (isCompact_closedBall 0 1) arcsineMeasure_compl_closedBall ae_chebCocycle_eq
    ⟨arcsineMeasure_ac⟩ isInjectivityPartition_cheb integrable_posLog_rnDeriv

example :
    Entropy.ksEntropy ergodic_cheb.toMeasurePreserving
      = ((sumPosExp ergodic_cheb chebCocycle_det_ne_zero measurable_chebCocycle
          integrableLogNorm_chebCocycle integrableLogNorm_inv_chebCocycle : ℝ) : EReal) :=
  pesin_entropy_formula_one_dim ergodic_cheb chebCocycle_det_ne_zero measurable_chebCocycle
    integrableLogNorm_chebCocycle integrableLogNorm_inv_chebCocycle contDiff_cheb
    (isCompact_closedBall 0 1) arcsineMeasure_compl_closedBall ae_chebCocycle_eq
    ⟨arcsineMeasure_ac⟩ isInjectivityPartition_cheb integrable_posLog_rnDeriv

end ErgodicTheory.Examples.Chebyshev
