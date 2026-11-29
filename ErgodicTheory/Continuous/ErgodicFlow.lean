/-
Copyright (c) 2026 Marcel Morgenstern. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcel Morgenstern
-/
module

public import ErgodicTheory.Continuous.Flow
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.Dynamics.Ergodic.Function

/-!
# Ergodic flows and the Pugh–Shub theorem

A measure-preserving flow `φ` is **ergodic** (`MeasurePreservingFlow.IsErgodic`) if every
measurable set invariant under all time-`t` maps is null or conull. This module proves that, for a
jointly measurable ergodic flow on a countably generated probability space, all but
countably many time-`t` maps are ergodic (Pugh–Shub); in particular some `φ t₀`, `t₀ > 0`, is
ergodic.

## The argument

* A non-ergodic time `t > 0` has a non-trivial strictly `φ t`-invariant measurable set `s`. Along
  every orbit, `u ↦ 𝟙_s (φ_u x)` is `t`-periodic, and its Fourier coefficients over `[0, t]`
  (`orbitCoeff`, measurable in `x` by joint measurability and Fubini) satisfy the exact
  eigen-relation `c_k (φ_r x) = exp (2π i k r / t) c_k x` at every point (`orbitCoeff_flow`).
* The zeroth coefficient is the occupation time, flow-invariant and hence a.e. equal to its mean
  `t μ(s)` (`integral_orbitTime`). Parseval along the orbit segment (`tsum_sq_orbitCoeff`) shows
  that if all other coefficients vanished a.e., then `μ(s)² = μ(s)`, impossible. A non-vanishing
  coefficient, normalised by its (a.e. constant) modulus, is an eigenfunction for the eigenvalue
  `2π k / t ≠ 0` (`exists_isEigenvalue_of_not_ergodic`).
* Eigenfunctions of distinct eigenvalues are orthogonal (`integral_mul_conj_eq_zero`), hence at
  `L¹`-distance `≥ 1`; since `L¹(μ)` is separable for countably generated `X`, there are only
  countably many eigenvalues (`countable_setOf_isEigenvalue`). Each non-ergodic time lies in
  `2π ℤ / ω` for one of them (`countable_setOf_not_ergodic`).

Countable generation is essential: the translation flow on the Bohr compactification of `ℝ` (with
Haar measure) is ergodic and jointly continuous, yet none of its time-`t` maps is ergodic.

## Main results

* `ErgodicTheory.MeasurePreservingFlow.IsErgodic`: ergodicity of a flow;
  `isErgodic_of_ergodic`: an ergodic time-`t` map makes the flow ergodic.
* `ErgodicTheory.MeasurePreservingFlow.isErgodic_iff_ae_invariant`: for a jointly measurable
  flow, testing strictly invariant sets is equivalent to testing sets invariant mod `μ`.
* `ErgodicTheory.MeasurePreservingFlow.IsErgodic.ae_eq_const`: flow-invariant measurable functions
  are a.e. constant.
* `ErgodicTheory.MeasurePreservingFlow.countable_setOf_isEigenvalue`: countably many eigenvalues.
* `ErgodicTheory.MeasurePreservingFlow.exists_isEigenvalue_of_not_ergodic`.
* `ErgodicTheory.MeasurePreservingFlow.countable_setOf_not_ergodic`: Pugh–Shub.
* `ErgodicTheory.MeasurePreservingFlow.IsErgodic.exists_ergodic_time`.

## References

* C. Pugh, M. Shub, *Ergodic elements of ergodic actions*, Compositio Math. **23** (1971),
  115–122.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped Real ComplexConjugate

namespace ErgodicTheory

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

namespace MeasurePreservingFlow

/-- A measure-preserving flow is **ergodic** if every measurable set that is invariant under
every time-`t` map is null or conull. The test sets are strictly invariant; for jointly measurable
flows this is equivalent to testing sets invariant mod `μ` (`isErgodic_iff_ae_invariant`). -/
def IsErgodic (φ : MeasurePreservingFlow μ) : Prop :=
  ∀ ⦃s : Set X⦄, MeasurableSet s → (∀ t : ℝ, φ t ⁻¹' s = s) → μ s = 0 ∨ μ sᶜ = 0

/-- If some time-`t` map of the flow is ergodic, the flow is ergodic. -/
theorem isErgodic_of_ergodic (φ : MeasurePreservingFlow μ) {t : ℝ} (h : Ergodic (φ t) μ) :
    φ.IsErgodic := fun _ hs hinv =>
  h.toPreErgodic.measure_self_or_compl_eq_zero hs.nullMeasurableSet (by rw [hinv t])

/-- **Flow-invariant functions of an ergodic flow are a.e. constant.** -/
theorem IsErgodic.ae_eq_const {φ : MeasurePreservingFlow μ} (h : φ.IsErgodic)
    {Y : Type*} [MeasurableSpace Y] [MeasurableSpace.CountablySeparated Y] [Nonempty Y]
    {f : X → Y} (hf : Measurable f) (hinv : ∀ t x, f (φ t x) = f x) :
    ∃ c, f =ᵐ[μ] fun _ => c := by
  refine exists_eventuallyEq_const_of_forall_separating MeasurableSet fun U hU => ?_
  have hpre : ∀ t, φ t ⁻¹' (f ⁻¹' U) = f ⁻¹' U := fun t => by
    ext x; simp only [mem_preimage, hinv]
  rcases h (hf hU) hpre with h0 | h1
  · right; exact measure_eq_zero_iff_ae_notMem.mp h0
  · left
    rw [ae_iff]
    exact h1

/-- **Ergodicity tested on a.e.-invariant sets.** For a jointly measurable ergodic flow on an
s-finite space, a measurable set `s` with `φ t ⁻¹' s =ᵐ[μ] s` for every `t` is null or conull. The
set `s' = {x | φ u x ∈ s for Lebesgue-a.e. u}` is measurable, strictly invariant and a.e. equal to
`s` (Fubini), so `IsErgodic` applies to `s'`. -/
theorem IsErgodic.measure_eq_zero_or_compl_of_ae_invariant [SFinite μ]
    {φ : MeasurePreservingFlow μ} (h : φ.IsErgodic)
    (hφ : Measurable fun p : ℝ × X => φ p.1 p.2) {s : Set X} (hs : MeasurableSet s)
    (hinv : ∀ t : ℝ, φ t ⁻¹' s =ᵐ[μ] s) : μ s = 0 ∨ μ sᶜ = 0 := by
  -- the strictly invariant set of points whose orbit lies in `s` at almost every time
  set s' : Set X := {x | ∀ᵐ u : ℝ, φ u x ∈ s} with hs'
  have hS : MeasurableSet {q : ℝ × X | φ q.1 q.2 ∉ s} := (hφ hs).compl
  have hs'm : MeasurableSet s' := by
    have hm := measurable_measure_prodMk_right (μ := (volume : Measure ℝ)) hS
    have : s' = (fun x => volume ((fun u => (u, x)) ⁻¹' {q : ℝ × X | φ q.1 q.2 ∉ s})) ⁻¹' {0} := by
      ext x; simp only [hs', mem_ofPred_eq, mem_preimage, mem_singleton_iff, ae_iff]; rfl
    rw [this]; exact hm (measurableSet_singleton 0)
  have hs'inv : ∀ t : ℝ, φ t ⁻¹' s' = s' := by
    intro t; ext x
    simp only [hs', mem_preimage, mem_ofPred_eq, ← apply_add]
    constructor
    · intro h'
      have := (measurePreserving_add_left (volume : Measure ℝ) (-t)).quasiMeasurePreserving.ae h'
      simpa using this
    · intro h'
      have := (measurePreserving_add_left (volume : Measure ℝ) t).quasiMeasurePreserving.ae h'
      simpa [add_comm] using this
  have hae : s =ᵐ[μ] s' := by
    have hP : MeasurableSet {q : ℝ × X | (φ q.1 q.2 ∈ s ↔ q.2 ∈ s)} := by
      have h1 : MeasurableSet {q : ℝ × X | φ q.1 q.2 ∈ s} := hφ hs
      have h2 : MeasurableSet {q : ℝ × X | q.2 ∈ s} := measurable_snd hs
      have : {q : ℝ × X | (φ q.1 q.2 ∈ s ↔ q.2 ∈ s)} =
          ({q | φ q.1 q.2 ∈ s} ∩ {q | q.2 ∈ s}) ∪ ({q | φ q.1 q.2 ∈ s}ᶜ ∩ {q | q.2 ∈ s}ᶜ) := by
        ext q; simp only [mem_ofPred_eq, mem_union, mem_inter_iff, mem_compl_iff]; tauto
      rw [this]; exact (h1.inter h2).union (h1.compl.inter h2.compl)
    have hall : ∀ᵐ u : ℝ, ∀ᵐ x ∂μ, (φ u x ∈ s ↔ x ∈ s) :=
      Eventually.of_forall fun u => (hinv u).mono fun x hx => hx
    have hswap := (Measure.ae_ae_comm hP).1 hall
    filter_upwards [hswap] with x hx
    constructor
    · intro hxs
      exact hx.mono fun u hu => hu.2 hxs
    · intro hxs'
      obtain ⟨u, hu1, hu2⟩ := (hx.and hxs').exists
      exact hu1.1 hu2
  rcases h hs'm hs'inv with h0 | h1
  · left; rwa [measure_congr hae]
  · right; rwa [measure_congr hae.compl]

/-- For a jointly measurable flow on an s-finite space, `IsErgodic` (tested on strictly invariant
sets) is equivalent to the usual definition tested on sets invariant mod `μ` under every
time-`t` map. -/
theorem isErgodic_iff_ae_invariant [SFinite μ] (φ : MeasurePreservingFlow μ)
    (hφ : Measurable fun p : ℝ × X => φ p.1 p.2) :
    φ.IsErgodic ↔ ∀ ⦃s : Set X⦄, MeasurableSet s → (∀ t : ℝ, φ t ⁻¹' s =ᵐ[μ] s) →
      μ s = 0 ∨ μ sᶜ = 0 :=
  ⟨fun h _ hs hinv => h.measure_eq_zero_or_compl_of_ae_invariant hφ hs hinv,
    fun h _ hs hinv => h hs fun t => by rw [hinv t]⟩

/-- `λ` is an **eigenvalue** of the flow: there is a measurable `e : X → ℂ` of modulus `1`
almost everywhere with `e (φ r x) = exp (i λ r) e x` for every `r` and every `x`. -/
def IsEigenvalue (φ : MeasurePreservingFlow μ) (ω : ℝ) : Prop :=
  ∃ e : X → ℂ, Measurable e ∧ (∀ᵐ x ∂μ, ‖e x‖ = 1) ∧
    ∀ r x, e (φ r x) = Complex.exp (↑(ω * r) * Complex.I) * e x

/-- Integrals are invariant under each time-`r` map. -/
theorem integral_comp (φ : MeasurePreservingFlow μ) (r : ℝ) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {f : X → E} (hf : Measurable f) :
    ∫ x, f (φ r x) ∂μ = ∫ x, f x ∂μ := by
  have := integral_map (μ := μ) (φ.measurable r).aemeasurable hf.aestronglyMeasurable
  rw [(φ.measurePreserving r).map_eq] at this
  exact this.symm

/-- **Eigenfunctions for distinct eigenvalues are orthogonal.** -/
theorem integral_mul_conj_eq_zero (φ : MeasurePreservingFlow μ) {ω ω' : ℝ} (hne : ω ≠ ω')
    {e e' : X → ℂ} (he : Measurable e) (he' : Measurable e')
    (h : ∀ r x, e (φ r x) = Complex.exp (↑(ω * r) * Complex.I) * e x)
    (h' : ∀ r x, e' (φ r x) = Complex.exp (↑(ω' * r) * Complex.I) * e' x) :
    ∫ x, e x * conj (e' x) ∂μ = 0 := by
  have hm : Measurable fun x => e x * conj (e' x) :=
    he.mul (Complex.continuous_conj.measurable.comp he')
  set r : ℝ := π / (ω - ω') with hr
  have hsub : ω - ω' ≠ 0 := sub_ne_zero.mpr hne
  have hfac : ∀ x, e (φ r x) * conj (e' (φ r x)) = -(e x * conj (e' x)) := by
    intro x
    have hexp : Complex.exp (↑(ω * r) * Complex.I) * conj (Complex.exp (↑(ω' * r) * Complex.I))
        = -1 := by
      rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add,
        ← Complex.exp_pi_mul_I]
      congr 1
      have : (ω - ω') * r = π := by rw [hr]; field_simp
      have h2 : ((ω * r : ℝ) : ℂ) * Complex.I + ((ω' * r : ℝ) : ℂ) * -Complex.I
          = (((ω - ω') * r : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [h2, this]
    rw [h, h', map_mul]
    linear_combination (e x * conj (e' x)) * hexp
  have key := integral_comp φ r hm
  simp only [hfac, integral_neg] at key
  linear_combination -key / 2

/-- For unit complex numbers, `1 - re (a b̄) ≤ ‖a - b‖`. -/
private theorem one_sub_re_le_norm_sub {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    1 - (a * conj b).re ≤ ‖a - b‖ := by
  have hsq : ‖a - b‖ ^ 2 = 2 - 2 * (a * conj b).re := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq, ha, hb]; ring
  have hle : ‖a - b‖ ≤ 2 := (norm_sub_le a b).trans (by rw [ha, hb]; norm_num)
  nlinarith [norm_nonneg (a - b)]

/-- A family in a separable pseudometric space whose members are pairwise at distance `≥ 1` is
countable. -/
theorem countable_of_one_le_dist {Y ι : Type*} [PseudoMetricSpace Y]
    [TopologicalSpace.SeparableSpace Y] (f : ι → Y) (h : ∀ i j, i ≠ j → 1 ≤ dist (f i) (f j)) :
    Countable ι := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense Y
  have hch : ∀ i, ∃ y ∈ D, dist (f i) y < 1 / 2 := fun i =>
    hDd.exists_dist_lt (f i) (by norm_num)
  choose g hgD hgd using hch
  have : Countable D := hDc.to_subtype
  refine Function.Injective.countable (f := fun i => (⟨g i, hgD i⟩ : D)) fun i j hij => ?_
  by_contra hne
  have hgij : g i = g j := congrArg Subtype.val hij
  have := h i j hne
  have h1 := dist_triangle (f i) (g i) (f j)
  have h2 := hgd i
  have h3 := hgd j
  rw [hgij, dist_comm (g j)] at h1
  rw [hgij] at h2
  linarith

/-- **On a countably generated probability space, a flow has only countably many
eigenvalues.** The eigenfunctions of distinct eigenvalues are orthogonal unit vectors, hence at
`L¹`-distance at least `1`, and `L¹(μ)` is separable. -/
theorem countable_setOf_isEigenvalue [IsProbabilityMeasure μ]
    [MeasurableSpace.CountablyGenerated X] (φ : MeasurePreservingFlow μ) :
    {ω : ℝ | φ.IsEigenvalue ω}.Countable := by
  choose e he hnorm heq using fun ω : {ω : ℝ // φ.IsEigenvalue ω} => ω.2
  have hint : ∀ ω, Integrable (e ω) μ := fun ω =>
    Integrable.of_bound (he ω).aestronglyMeasurable 1
      ((hnorm ω).mono fun x hx => hx.le)
  have hsep : ∀ ω ω' : {ω : ℝ // φ.IsEigenvalue ω}, ω ≠ ω' →
      1 ≤ dist ((hint ω).toL1 (e ω)) ((hint ω').toL1 (e ω')) := by
    intro ω ω' hne
    rw [L1.dist_eq_integral_dist]
    have hcongr : (fun x => dist ((hint ω).toL1 (e ω) x) ((hint ω').toL1 (e ω') x))
        =ᵐ[μ] fun x => ‖e ω x - e ω' x‖ := by
      filter_upwards [(hint ω).coeFn_toL1, (hint ω').coeFn_toL1] with x h1 h2
      rw [h1, h2, dist_eq_norm]
    rw [integral_congr_ae hcongr]
    have horth := integral_mul_conj_eq_zero φ (fun h => hne (Subtype.ext h)) (he ω) (he ω')
      (heq ω) (heq ω')
    have hm : Measurable fun x => e ω x * conj (e ω' x) :=
      (he ω).mul (Complex.continuous_conj.measurable.comp (he ω'))
    have hint2 : Integrable (fun x => e ω x * conj (e ω' x)) μ :=
      Integrable.of_bound hm.aestronglyMeasurable 1 (by
        filter_upwards [hnorm ω, hnorm ω'] with x h1 h2
        rw [norm_mul, Complex.norm_conj, h1, h2, one_mul])
    have hint3 : Integrable (fun x => (e ω x * conj (e ω' x)).re) μ := hint2.re
    have hre : ∫ x, (e ω x * conj (e ω' x)).re ∂μ = 0 := by
      have := integral_re hint2
      rw [horth] at this
      simpa using this
    have hlow : ∫ x, (1 - (e ω x * conj (e ω' x)).re) ∂μ = 1 := by
      rw [integral_sub (integrable_const _) hint3, hre]
      simp
    rw [← hlow]
    refine integral_mono_ae ((integrable_const _).sub hint3) ((hint ω).sub (hint ω')).norm ?_
    filter_upwards [hnorm ω, hnorm ω'] with x h1 h2
    exact one_sub_re_le_norm_sub h1 h2
  have : Fact ((1 : ENNReal) ≠ ⊤) := ⟨ENNReal.one_ne_top⟩
  have := countable_of_one_le_dist (fun ω => (hint ω).toL1 (e ω)) hsep
  exact Set.countable_coe_iff.mp this

/-! ### Fourier coefficients along a periodic orbit segment -/

section Fourier

variable (φ : MeasurePreservingFlow μ) (s : Set X)

/-- The indicator of `s` along the orbit of `x`, as a complex function of time. -/
noncomputable def orbitIndicator (x : X) (u : ℝ) : ℂ := s.indicator (fun _ => (1 : ℂ)) (φ u x)

/-- The unnormalised `k`-th Fourier coefficient over `[0, t]` of the orbit indicator. -/
noncomputable def orbitCoeff (t : ℝ) (k : ℤ) (x : X) : ℂ :=
  ∫ u in (0 : ℝ)..t,
    Complex.exp (2 * π * Complex.I * ((-k : ℤ) : ℂ) * u / t) * φ.orbitIndicator s x u

/-- The real orbit occupation time `∫₀ᵗ 𝟙_s (φ_u x) du`. -/
noncomputable def orbitTime (t : ℝ) (x : X) : ℝ :=
  ∫ u in (0 : ℝ)..t, s.indicator (fun _ => (1 : ℝ)) (φ u x)

variable {φ s}

theorem orbitIndicator_add (x : X) (u r : ℝ) :
    φ.orbitIndicator s x (u + r) = φ.orbitIndicator s (φ r x) u := by
  simp only [orbitIndicator, φ.apply_add]

theorem orbitIndicator_periodic {t : ℝ} (hs : φ t ⁻¹' s = s) (x : X) :
    Function.Periodic (φ.orbitIndicator s x) t := by
  intro u
  have h : φ (u + t) x = φ t (φ u x) := by rw [add_comm, φ.apply_add]
  have hmem : ∀ y, φ t y ∈ s ↔ y ∈ s := fun y => by
    rw [← Set.mem_preimage, hs]
  rw [orbitIndicator, orbitIndicator, h]
  rcases em (φ u x ∈ s) with hy | hy
  · rw [Set.indicator_of_mem ((hmem _).mpr hy), Set.indicator_of_mem hy]
  · rw [Set.indicator_of_notMem (fun h' => hy ((hmem _).mp h')), Set.indicator_of_notMem hy]

theorem measurable_orbitIndicator (hφ : Measurable fun p : ℝ × X => φ p.1 p.2)
    (hsm : MeasurableSet s) :
    Measurable fun q : X × ℝ => φ.orbitIndicator s q.1 q.2 :=
  (measurable_const.indicator hsm).comp (hφ.comp measurable_swap)

private theorem exp_coeff_periodic {t : ℝ} (ht : t ≠ 0) (k : ℤ) :
    Function.Periodic
      (fun u : ℝ => Complex.exp (2 * π * Complex.I * ((-k : ℤ) : ℂ) * u / t)) t := by
  intro u
  simp only
  have : 2 * π * Complex.I * ((-k : ℤ) : ℂ) * ((u + t : ℝ) : ℂ) / t
      = 2 * π * Complex.I * ((-k : ℤ) : ℂ) * u / t + ((-k : ℤ) : ℂ) * (2 * π * Complex.I) := by
    have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
    push_cast; field_simp; ring
  rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- **The orbit coefficients are flow eigenfunctions**: for every `x` and every `r`,
`c_k (φ_r x) = exp (2π i k r / t) c_k x`. -/
theorem orbitCoeff_flow {t : ℝ} (ht : 0 < t) (hs : φ t ⁻¹' s = s) (k : ℤ) (x : X) (r : ℝ) :
    φ.orbitCoeff s t k (φ r x)
      = Complex.exp (2 * π * Complex.I * (k : ℂ) * r / t) * φ.orbitCoeff s t k x := by
  set g : ℝ → ℂ := fun u => Complex.exp (2 * π * Complex.I * ((-k : ℤ) : ℂ) * u / t) with hg
  have hG : Function.Periodic (fun u => g u * φ.orbitIndicator s x u) t :=
    (exp_coeff_periodic ht.ne' k).mul (orbitIndicator_periodic hs x)
  have hshift : ∀ w : ℝ, g (w - r) = Complex.exp (2 * π * Complex.I * (k : ℂ) * r / t) * g w := by
    intro w
    simp only [hg, ← Complex.exp_add]
    congr 1
    push_cast; ring
  unfold orbitCoeff
  simp only [← orbitIndicator_add]
  have h1 := intervalIntegral.integral_comp_add_right
    (fun w => g (w - r) * φ.orbitIndicator s x w) (a := 0) (b := t) r
  simp only [add_sub_cancel_right] at h1
  change ∫ u in (0 : ℝ)..t, g u * φ.orbitIndicator s x (u + r)
    = Complex.exp (2 * π * Complex.I * (k : ℂ) * r / t) *
      ∫ u in (0 : ℝ)..t, g u * φ.orbitIndicator s x u
  rw [h1]
  simp only [hshift, mul_assoc]
  rw [intervalIntegral.integral_const_mul, zero_add, add_comm t r,
    hG.intervalIntegral_add_eq r 0, zero_add]

theorem measurable_orbitCoeff (hφ : Measurable fun p : ℝ × X => φ p.1 p.2)
    (hsm : MeasurableSet s) {t : ℝ} (ht : 0 < t) (k : ℤ) :
    Measurable (φ.orbitCoeff s t k) := by
  have hf : Measurable fun q : X × ℝ =>
      Complex.exp (2 * π * Complex.I * ((-k : ℤ) : ℂ) * q.2 / t) * φ.orbitIndicator s q.1 q.2 :=
    Measurable.mul (by fun_prop) (measurable_orbitIndicator hφ hsm)
  have heq : φ.orbitCoeff s t k = fun x => ∫ u, Complex.exp (2 * π * Complex.I * ((-k : ℤ) : ℂ)
      * u / t) * φ.orbitIndicator s x u ∂((volume : Measure ℝ).restrict (Set.Ioc 0 t)) :=
    funext fun x => intervalIntegral.integral_of_le ht.le
  rw [heq]
  exact (StronglyMeasurable.integral_prod_right' (f := fun q : X × ℝ =>
    Complex.exp (2 * π * Complex.I * ((-k : ℤ) : ℂ) * q.2 / t) * φ.orbitIndicator s q.1 q.2)
    hf.stronglyMeasurable).measurable

theorem orbitIndicator_eq_ofReal (x : X) (u : ℝ) :
    φ.orbitIndicator s x u = ((s.indicator (fun _ => (1 : ℝ)) (φ u x) : ℝ) : ℂ) := by
  rcases em (φ u x ∈ s) with h | h
  · rw [orbitIndicator, Set.indicator_of_mem h, Set.indicator_of_mem h, Complex.ofReal_one]
  · rw [orbitIndicator, Set.indicator_of_notMem h, Set.indicator_of_notMem h, Complex.ofReal_zero]

theorem orbitCoeff_zero (t : ℝ) (x : X) :
    φ.orbitCoeff s t 0 x = (φ.orbitTime s t x : ℂ) := by
  simp only [orbitCoeff, orbitTime, neg_zero, Int.cast_zero, mul_zero, zero_mul, zero_div,
    Complex.exp_zero, one_mul, orbitIndicator_eq_ofReal, intervalIntegral.integral_ofReal]

theorem fourierCoeffOn_orbitIndicator {t : ℝ} (ht : 0 < t) (k : ℤ) (x : X) :
    fourierCoeffOn ht (φ.orbitIndicator s x) k = (t : ℂ)⁻¹ * φ.orbitCoeff s t k x := by
  rw [fourierCoeffOn_eq_integral _ _ ht, orbitCoeff]
  simp only [sub_zero, fourier_coe_apply, smul_eq_mul, one_div]
  rw [Complex.real_smul, Complex.ofReal_inv]

/-- **Parseval along the orbit segment**: `∑ₖ |t⁻¹ c_k x|² = t⁻¹ ∫₀ᵗ 𝟙_s (φ_u x) du`. -/
theorem tsum_sq_orbitCoeff (hφ : Measurable fun p : ℝ × X => φ p.1 p.2) (hsm : MeasurableSet s)
    {t : ℝ} (ht : 0 < t) (x : X) :
    ∑' k : ℤ, ‖(t : ℂ)⁻¹ * φ.orbitCoeff s t k x‖ ^ 2 = t⁻¹ * φ.orbitTime s t x := by
  have hm : Measurable (φ.orbitIndicator s x) :=
    (measurable_orbitIndicator hφ hsm).comp (measurable_const.prodMk measurable_id)
  have hL2 : MemLp (φ.orbitIndicator s x) 2 ((volume : Measure ℝ).restrict (Set.Ioc 0 t)) := by
    refine MemLp.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall fun u => ?_)
    rw [orbitIndicator_eq_ofReal, Complex.norm_real]
    rcases em (φ u x ∈ s) with h | h
    · simp [Set.indicator_of_mem h]
    · simp [Set.indicator_of_notMem h]
  have hP := tsum_sq_fourierCoeffOn ht hL2
  simp only [fourierCoeffOn_orbitIndicator ht, sub_zero, smul_eq_mul] at hP
  rw [hP, orbitTime]
  congr 1
  refine intervalIntegral.integral_congr fun u _ => ?_
  rw [orbitIndicator_eq_ofReal, Complex.norm_real]
  rcases em (φ u x ∈ s) with h | h
  · simp [Set.indicator_of_mem h]
  · simp [Set.indicator_of_notMem h]

/-- **Mean occupation time**: `∫ (∫₀ᵗ 𝟙_s (φ_u x) du) dμ = t μ(s)` (Fubini). -/
theorem integral_orbitTime [IsFiniteMeasure μ] (hφ : Measurable fun p : ℝ × X => φ p.1 p.2)
    (hsm : MeasurableSet s) {t : ℝ} (ht : 0 < t) :
    ∫ x, φ.orbitTime s t x ∂μ = t * μ.real s := by
  set f : X → ℝ → ℝ := fun x u => s.indicator (fun _ => (1 : ℝ)) (φ u x) with hfdef
  have hf : Measurable (Function.uncurry f) :=
    (measurable_const.indicator hsm).comp (hφ.comp measurable_swap)
  have hbd : ∀ q : X × ℝ, ‖Function.uncurry f q‖ ≤ 1 := by
    intro q
    simp only [Function.uncurry, hfdef]
    rcases em (φ q.2 q.1 ∈ s) with h | h
    · simp [Set.indicator_of_mem h]
    · simp [Set.indicator_of_notMem h]
  have hint : Integrable (Function.uncurry f)
      (μ.prod ((volume : Measure ℝ).restrict (Set.Ioc 0 t))) :=
    Integrable.of_bound hf.aestronglyMeasurable 1 (Eventually.of_forall hbd)
  have h1 : ∀ x, φ.orbitTime s t x = ∫ u, f x u ∂((volume : Measure ℝ).restrict (Set.Ioc 0 t)) :=
    fun x => intervalIntegral.integral_of_le ht.le
  simp_rw [h1]
  rw [integral_integral_swap hint]
  have h2 : ∀ u, ∫ x, f x u ∂μ = μ.real s := by
    intro u
    have := integral_comp φ u (f := s.indicator fun _ => (1 : ℝ)) (measurable_const.indicator hsm)
    simp only [hfdef]
    rw [this]
    exact integral_indicator_one hsm
  simp_rw [h2]
  rw [setIntegral_const, Real.volume_real_Ioc_of_le ht.le, sub_zero, smul_eq_mul]

end Fourier

/-- **A non-ergodic positive time produces a nonzero eigenvalue.** Let `φ` be an ergodic, jointly
measurable flow on a probability space and `t > 0` a time whose map `φ t` is not ergodic. Then
some `2π k / t`, `k ≠ 0`, is an eigenvalue of the flow.

A non-trivial `φ t`-invariant set `s` makes the orbit indicator `u ↦ 𝟙_s (φ_u x)` `t`-periodic;
its Fourier coefficients over `[0, t]` are flow eigenfunctions (`orbitCoeff_flow`). The zeroth one
is the occupation time, flow-invariant, hence a.e. equal to its mean `t μ(s)`. If all the others
vanished a.e., Parseval (`tsum_sq_orbitCoeff`) would force `μ(s)² = μ(s)`, contradicting
`0 < μ(s) < 1`. A non-vanishing coefficient has a.e. constant modulus (flow-invariant), and its
normalisation is the eigenfunction. -/
theorem exists_isEigenvalue_of_not_ergodic [IsProbabilityMeasure μ] (φ : MeasurePreservingFlow μ)
    (hφ : Measurable fun p : ℝ × X => φ p.1 p.2) (herg : φ.IsErgodic) {t : ℝ} (ht : 0 < t)
    (hne : ¬ Ergodic (φ t) μ) :
    ∃ k : ℤ, k ≠ 0 ∧ φ.IsEigenvalue (2 * π * k / t) := by
  -- a non-trivial strictly `φ t`-invariant measurable set
  obtain ⟨s, hsm, hs, hns⟩ : ∃ s : Set X, MeasurableSet s ∧ φ t ⁻¹' s = s ∧
      ¬ EventuallyEmptyOrUniv s (ae μ) := by
    by_contra hcon
    push Not at hcon
    exact hne (Ergodic.of_preimage_eq (φ.measurePreserving t) fun s hsm hs => hcon s hsm hs)
  rw [eventuallyEmptyOrUniv_iff, not_or] at hns
  obtain ⟨hns1, hns2⟩ := hns
  have hμs0 : μ.real s ≠ 0 := by
    intro h0
    apply hns2
    rw [measureReal_eq_zero_iff] at h0
    exact measure_eq_zero_iff_ae_notMem.mp h0
  have hμs1 : μ.real s ≠ 1 := by
    intro h1
    apply hns1
    have hc : μ sᶜ = 0 := by
      rw [prob_compl_eq_zero_iff hsm]
      rw [← ENNReal.toReal_eq_one_iff]
      exact h1
    rw [ae_iff]
    exact hc
  -- the orbit coefficients
  have hexp : ∀ (k : ℤ) (r : ℝ), Complex.exp (2 * π * Complex.I * (k : ℂ) * r / t)
      = Complex.exp (↑(2 * π * k / t * r) * Complex.I) := by
    intro k r; congr 1; push_cast; ring
  have hcm : ∀ k, Measurable (φ.orbitCoeff s t k) := measurable_orbitCoeff hφ hsm ht
  -- the occupation time is flow-invariant, hence a.e. equal to its mean `t μ(s)`
  have hBinv : ∀ r x, φ.orbitTime s t (φ r x) = φ.orbitTime s t x := by
    intro r x
    have := orbitCoeff_flow ht hs 0 x r
    simp only [orbitCoeff_zero, Int.cast_zero, mul_zero, zero_mul, zero_div, Complex.exp_zero,
      one_mul] at this
    exact_mod_cast this
  have hBm : Measurable (φ.orbitTime s t) := by
    have : φ.orbitTime s t = fun x => (φ.orbitCoeff s t 0 x).re := by
      funext x; rw [orbitCoeff_zero, Complex.ofReal_re]
    rw [this]
    exact Complex.measurable_re.comp (hcm 0)
  obtain ⟨b, hb⟩ := herg.ae_eq_const hBm hBinv
  have hbval : b = t * μ.real s := by
    have := integral_orbitTime hφ hsm ht
    rw [integral_congr_ae hb] at this
    simpa using this
  -- some nonzero-index coefficient is not a.e. zero
  have hexists : ∃ k : ℤ, k ≠ 0 ∧ ¬ (φ.orbitCoeff s t k =ᵐ[μ] 0) := by
    by_contra hcon
    push Not at hcon
    have hall : ∀ᵐ x ∂μ, ∀ k : ℤ, k ≠ 0 → φ.orbitCoeff s t k x = 0 := by
      refine ae_all_iff.mpr fun k => ?_
      by_cases hk : k = 0
      · exact Eventually.of_forall fun x h => absurd hk h
      · exact (hcon k hk).mono fun x hx _ => hx
    obtain ⟨x, hx, hbx⟩ := (hall.and hb).exists
    have hP := tsum_sq_orbitCoeff hφ hsm ht x
    rw [tsum_eq_single 0 (fun k hk => by rw [hx k hk, mul_zero, norm_zero]; norm_num)] at hP
    simp only at hbx
    rw [orbitCoeff_zero, hbx, hbval] at hP
    have hm0 : 0 ≤ μ.real s := measureReal_nonneg
    have hnorm : ‖(t : ℂ)⁻¹ * ((t * μ.real s : ℝ) : ℂ)‖ = μ.real s := by
      rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs,
        ← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul, abs_of_nonneg hm0]
    rw [hnorm, ← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul] at hP
    have : μ.real s * (μ.real s - 1) = 0 := by linear_combination hP
    rcases mul_eq_zero.mp this with h | h
    · exact hμs0 h
    · exact hμs1 (by linarith)
  obtain ⟨k, hk, hnz⟩ := hexists
  -- its modulus is flow-invariant, hence a.e. a constant `ρ ≠ 0`
  have hninv : ∀ r x, ‖φ.orbitCoeff s t k (φ r x)‖ = ‖φ.orbitCoeff s t k x‖ := by
    intro r x
    rw [orbitCoeff_flow ht hs k x r, norm_mul, hexp, Complex.norm_exp_ofReal_mul_I, one_mul]
  obtain ⟨ρ, hρ⟩ := herg.ae_eq_const (hcm k).norm hninv
  have hρ0 : ρ ≠ 0 := by
    intro h0
    apply hnz
    filter_upwards [hρ] with x hx
    simp only [h0, norm_eq_zero] at hx
    exact hx
  refine ⟨k, hk, fun x => (ρ : ℂ)⁻¹ * φ.orbitCoeff s t k x, measurable_const.mul (hcm k), ?_, ?_⟩
  · filter_upwards [hρ] with x hx
    rw [norm_mul, norm_inv, Complex.norm_real, hx, Real.norm_eq_abs, ← hx, abs_norm,
      inv_mul_cancel₀ (by rw [hx]; exact hρ0)]
  · intro r x
    simp only
    rw [orbitCoeff_flow ht hs k x r, hexp]
    ring

/-- **Pugh–Shub: an ergodic flow has ergodic time-`t` maps for all but countably many `t`.**
For a jointly measurable ergodic flow on a countably generated probability space, the set of
positive times `t` whose map `φ t` is not ergodic is countable.

Each such `t` lies in `2π ℤ / ω` for some nonzero eigenvalue `ω` of the flow
(`exists_isEigenvalue_of_not_ergodic`), and there are only countably many eigenvalues
(`countable_setOf_isEigenvalue`). -/
theorem countable_setOf_not_ergodic [IsProbabilityMeasure μ]
    [MeasurableSpace.CountablyGenerated X] (φ : MeasurePreservingFlow μ)
    (hφ : Measurable fun p : ℝ × X => φ p.1 p.2) (herg : φ.IsErgodic) :
    {t : ℝ | 0 < t ∧ ¬ Ergodic (φ t) μ}.Countable := by
  refine ((φ.countable_setOf_isEigenvalue).biUnion fun ω _ =>
    Set.countable_range fun k : ℤ => 2 * π * k / ω).mono ?_
  rintro t ⟨ht, hne⟩
  obtain ⟨k, hk, hev⟩ := exists_isEigenvalue_of_not_ergodic φ hφ herg ht hne
  simp only [Set.mem_iUnion, Set.mem_range]
  refine ⟨2 * π * k / t, hev, k, ?_⟩
  have hk' : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
  field_simp

/-- **An ergodic flow has an ergodic positive time.** For a jointly measurable ergodic flow on a
countably generated probability space there is `t₀ > 0` with `φ t₀` ergodic (indeed all but
countably many `t > 0` qualify, `countable_setOf_not_ergodic`). -/
theorem IsErgodic.exists_ergodic_time [IsProbabilityMeasure μ]
    [MeasurableSpace.CountablyGenerated X] {φ : MeasurePreservingFlow μ}
    (hφ : Measurable fun p : ℝ × X => φ p.1 p.2) (herg : φ.IsErgodic) :
    ∃ t : ℝ, 0 < t ∧ Ergodic (φ t) μ := by
  by_contra hcon
  push Not at hcon
  have hsub : Set.Ioo (0 : ℝ) 1 ⊆ {t : ℝ | 0 < t ∧ ¬ Ergodic (φ t) μ} :=
    fun t ht => ⟨ht.1, hcon t ht.1⟩
  have := (countable_setOf_not_ergodic φ hφ herg).mono hsub
  rw [Cardinal.Real.Ioo_countable_iff] at this
  norm_num at this

end MeasurePreservingFlow

end ErgodicTheory
