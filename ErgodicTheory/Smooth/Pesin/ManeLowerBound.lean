/-
Copyright (c) 2026 Marcel Morgenstern. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcel Morgenstern
-/
import ErgodicTheory.Smooth.Pesin.SRBData
import ErgodicTheory.Smooth.RokhlinExpanding
import ErgodicTheory.Smooth.Expanding
import ErgodicTheory.Entropy.Conditional.Mono
import ErgodicTheory.Krieger.SMB.Sharp
import ErgodicTheory.Lyapunov.Extensions.DetIdentity

/-!
# Pesin's entropy formula, part 2: the reverse inequality `∑ λ⁺ ≤ h_μ(T)` (absolutely continuous
case)

The general reverse inequality to Margulis–Ruelle (Ledrappier–Young: absolute continuity of the
conditional measures on unstable manifolds) is not formalized. In the **absolutely continuous
case** `μ ≪ volume` with nonnegative Lyapunov spectrum it follows instead from **Rokhlin's
inequality**, which is proved here.

## The route

1. `strictFuture_le_comap` — the strict-future σ-algebra sits below `comap T` (no generator needed).
2. `integral_log_abs_det_le_ksEntropy` — **Rokhlin's inequality** `∫ log|det DT| dμ ≤ h_μ(T)`
   for `μ ≪ volume` and a finite partition into injectivity domains (no generator, no ergodicity,
   no expansion); the derivative only needs to be nonsingular `μ`-almost everywhere.
3. `sumAllExp_le_ksEntropy_of_ae_eq` — `∑ λᵢ = ∫ log|det DT| dμ ≤ h` for any spectrum;
   `sumPosExp_le_ksEntropy_of_SRB` / `sumPosExp_le_ksEntropy_of_ae_eq` — chaining them:
   `∑ λ⁺ =` (nonnegative spectrum) `∑ λ = ∫ log|det DT| dμ ≤ h`, using
   `sumPosExp_eq_sumAllExp_of_nonneg` and the trace–determinant identity
   `sumAllExp = ∫ log|det A|`. The second form allows any invertible cocycle `A` that agrees with
   the derivative matrix `μ`-almost everywhere, so that `T` may have critical points on a null set.

The nonnegativity of the spectrum (`hspec`) is an extra hypothesis: for a measure with negative
exponents `∫ log|det DT| = ∑ λ⁺ + ∑ λ⁻ < ∑ λ⁺`, and Rokhlin's inequality is then weaker than the
reverse inequality.

## Main results

* `ErgodicTheory.strictFuture_le_comap` — strict-future σ-algebra `≤ comap T`.
* `ErgodicTheory.integral_log_abs_det_le_ksEntropy` — **Rokhlin's inequality**.
* `ErgodicTheory.integrable_log_rnDeriv_of_integrable_posLog` — for `μ` concentrated on a set of
  finite volume, `log⁺ ρ ∈ L¹(μ)` implies `log ρ ∈ L¹(μ)`;
  `ErgodicTheory.integral_log_abs_det_le_ksEntropy_of_posLog` is Rokhlin's inequality with this
  one-sided hypothesis.
* `ErgodicTheory.sumAllExp_le_ksEntropy_of_ae_eq` — the lower bound `∑ λᵢ ≤ h_μ(T)`, with no sign
  condition on the spectrum.
* `ErgodicTheory.sumPosExp_le_ksEntropy_of_SRB` — the reverse inequality for the derivative
  cocycle.
* `ErgodicTheory.sumPosExp_le_ksEntropy_of_ae_eq` — the reverse inequality for a cocycle agreeing
  with the derivative almost everywhere.

## References

* V. A. Rokhlin, *Lectures on the entropy theory of measure-preserving transformations*, Russian
  Math. Surveys **22** (1967), no. 5, 1–52, §9.
* W. Parry, *Entropy and Generators in Ergodic Theory*, Benjamin, 1969.
* Y. Coudène, *Ergodic Theory and Dynamical Systems*, Universitext, Springer, 2016, Ch. 12,
  Cor. 12.1 (the inequality needs no generator; a one-sided generator is needed for equality),
  and the Remark `|T'_μ| = |det DT|` a.e. for `μ ≪ Leb`.
* R. Mañé, *A proof of Pesin's formula*, Ergodic Theory Dynam. Systems **1** (1981) 95–102.
* F. Ledrappier, L.-S. Young, *The metric entropy of diffeomorphisms I*, Ann. of Math. **122**
  (1985) 509–539.
-/

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace ErgodicTheory

open ErgodicTheory.Entropy

variable {d : ℕ}

/-! ## (1) The strict-future σ-algebra lies below `comap T` (generator-free) -/

section StrictFuture

variable {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    {T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {m : ℕ}

omit [IsProbabilityMeasure μ] in
/-- **The strict-future σ-algebra lies below `comap T`.** The strict-future σ-algebra
`⨆ₖ σ((ksJoin ξ k).pullback)` is below `comap T mα`.

This is the `≤` half of `strictFuture_eq_comap_of_generating`, which holds without a generating
partition. The proof follows that lemma's per-term step, then closes with `iSup_le` and
`comap_mono (generatedSigmaAlgebra_le _)`. -/
theorem strictFuture_le_comap (hT : MeasurePreserving T μ μ)
    (ξ : Entropy.MeasurePartition μ (Fin m)) :
    (⨆ k, Entropy.generatedSigmaAlgebra μ ((Entropy.ksJoin hT ξ k).pullback hT))
      ≤ MeasurableSpace.comap T inferInstance := by
  refine iSup_le (fun k => ?_)
  rw [Krieger.generatedSigmaAlgebra_pullback_eq_pulledBack hT (Entropy.ksJoin hT ξ k),
    Entropy.comap_generatedSigmaAlgebra_pulledBack hT (Entropy.ksJoin hT ξ k)]
  exact MeasurableSpace.comap_mono (Entropy.generatedSigmaAlgebra_le _)

end StrictFuture

/-! ## (2) Rokhlin's inequality `∫ log|det DT| dμ ≤ h_μ(T)` (generator-free) -/

section Rokhlin

variable {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    {T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {m : ℕ}

/-- **Rokhlin's inequality** (Rokhlin §9; Parry 1969; Coudène Cor. 12.1).
`∫ log|det DT| dμ ≤ h_μ(T)`.

For an absolutely continuous (`μ ≪ volume`), differentiable, injectivity-partitioned self-map of
`EuclideanSpace ℝ (Fin d)` whose derivative is nonsingular `μ`-almost everywhere, with integrable
log data, the integrated volume distortion is bounded by the Kolmogorov–Sinai entropy.

No one-sided generating partition, ergodicity or expansion is assumed; these are needed only for
Rokhlin's *equality*. The hypothesis `μ ≪ volume` enters through the identity `|T'_μ| = |det DT|`
a.e. (Coudène's Remark), identifying the Radon–Nikodym distortion with the Jacobian determinant.

Proof: `condEntropy_comap_eq_integral_log_abs_det` identifies the integral with the conditional
entropy `H(ξ | comap T mα)`; `condEntropy_mono_of_le` and `strictFuture_le_comap` bound it by
`H(ξ | 𝒮∞)`; `ksEntropyPartition_eq_condEntropy_iSup` identifies that with `h(T, ξ)`; and
`le_ksEntropy` passes to the system entropy `h_μ(T)`.

Example: `T = id` with any absolutely continuous probability `μ` gives
`∫ log|det D(id)| dμ = 0 ≤ h_μ(id)`; a positive-entropy instance is the Chebyshev map
(`ErgodicTheory.Examples.Chebyshev`). -/
theorem integral_log_abs_det_le_ksEntropy (hT : MeasurePreserving T μ μ) (hac : μ ≪ volume)
    (hdiff : Differentiable ℝ T) {ξ : Entropy.MeasurePartition μ (Fin m)} [Nonempty (Fin m)]
    (hξ : IsInjectivityPartition μ T ξ) (hdet : ∀ᵐ x ∂μ, (fderiv ℝ T x).det ≠ 0)
    (hlogρ : Integrable (fun x => Real.log ((μ.rnDeriv volume) x).toReal) μ)
    (hlogdet : Integrable (fun x => Real.log |(fderiv ℝ T x).det|) μ) :
    ((∫ x, Real.log |(fderiv ℝ T x).det| ∂μ : ℝ) : EReal) ≤ Entropy.ksEntropy hT := by
  classical
  have hTmeas : Measurable T := hdiff.continuous.measurable
  have h1 : Entropy.condEntropy μ (MeasurableSpace.comap T inferInstance) ξ.cells
      = ∫ x, Real.log |(fderiv ℝ T x).det| ∂μ :=
    condEntropy_comap_eq_integral_log_abs_det hT hac hdiff hξ hdet hlogρ hlogdet
  have h2 : Entropy.condEntropy μ (MeasurableSpace.comap T inferInstance) ξ.cells
      ≤ Entropy.condEntropy μ (⨆ k, Entropy.generatedSigmaAlgebra μ
          ((Entropy.ksJoin hT ξ k).pullback hT)) ξ.cells :=
    Entropy.condEntropy_mono_of_le (strictFuture_le_comap hT ξ) hTmeas.comap_le ξ
  have h3 : Entropy.condEntropy μ (⨆ k, Entropy.generatedSigmaAlgebra μ
        ((Entropy.ksJoin hT ξ k).pullback hT)) ξ.cells = Entropy.ksEntropyPartition hT ξ :=
    (Krieger.ksEntropyPartition_eq_condEntropy_iSup hT ξ).symm
  have hR : ∫ x, Real.log |(fderiv ℝ T x).det| ∂μ ≤ Entropy.ksEntropyPartition hT ξ := by
    rw [← h1, ← h3]; exact h2
  calc ((∫ x, Real.log |(fderiv ℝ T x).det| ∂μ : ℝ) : EReal)
      ≤ ((Entropy.ksEntropyPartition hT ξ : ℝ) : EReal) := by exact_mod_cast hR
    _ ≤ Entropy.ksEntropy hT := Entropy.le_ksEntropy hT ξ

/-- **One-sided integrability of the log density suffices.** If `μ ≪ volume` is concentrated on a
measurable set `K` of finite volume, then `log ρ ∈ L¹(μ)` (`ρ = μ.rnDeriv volume`) follows from
`log⁺ ρ ∈ L¹(μ)`.

The negative part is automatically integrable: `∫ log⁺ ρ⁻¹ dμ = ∫ ρ log⁺ ρ⁻¹ d(volume)`, and
`ρ log⁺ ρ⁻¹ ≤ ρ ρ⁻¹ ≤ 1` on `K` while `ρ = 0` almost everywhere off `K`, so the integral is at
most `volume K`. -/
theorem integrable_log_rnDeriv_of_integrable_posLog (hac : μ ≪ volume)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hKm : MeasurableSet K) (hKv : volume K ≠ ∞)
    (hμK : μ Kᶜ = 0)
    (hlogρ : Integrable (fun x => Real.posLog ((μ.rnDeriv volume) x).toReal) μ) :
    Integrable (fun x => Real.log ((μ.rnDeriv volume) x).toReal) μ := by
  set ρ := μ.rnDeriv volume with hρ
  have hρm : Measurable ρ := Measure.measurable_rnDeriv μ volume
  set g : EuclideanSpace ℝ (Fin d) → ℝ := fun x => Real.posLog ((ρ x).toReal)⁻¹ with hg
  have hgm : Measurable g :=
    Real.continuous_posLog.measurable.comp (hρm.ennreal_toReal.inv)
  have hg0 : ∀ x, 0 ≤ g x := fun x => Real.posLog_nonneg
  -- `ρ = 0` volume-a.e. off `K`.
  have hoff : ∀ᵐ x ∂volume, x ∈ Kᶜ → ρ x = 0 := by
    have h0 : ∫⁻ x in Kᶜ, ρ x ∂volume = 0 := by
      rw [← withDensity_apply _ hKm.compl, withDensity_rnDeriv_volume_eq hac, hμK]
    rw [lintegral_eq_zero_iff hρm, Filter.EventuallyEq, ae_restrict_iff' hKm.compl] at h0
    exact h0
  -- the pointwise bound `ρ · log⁺ ρ⁻¹ ≤ 1_K`.
  have hbound : ∀ᵐ x ∂volume, ρ x * ENNReal.ofReal (g x) ≤ K.indicator 1 x := by
    filter_upwards [hoff] with x hx
    by_cases hxK : x ∈ K
    · rw [Set.indicator_of_mem hxK, Pi.one_apply]
      rcases eq_or_ne (ρ x) ∞ with htop | htop
      · simp [hg, htop]
      rw [← ENNReal.ofReal_toReal htop, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
      refine ENNReal.ofReal_le_one.2 ?_
      set r := (ρ x).toReal
      have hr : 0 ≤ r := ENNReal.toReal_nonneg
      rcases hr.eq_or_lt with hr0 | hr0
      · rw [← hr0, zero_mul]; exact zero_le_one
      calc r * g x ≤ r * r⁻¹ := by
            refine mul_le_mul_of_nonneg_left ?_ hr
            exact (Real.posLog_le_abs _).trans (abs_of_pos (inv_pos.2 hr0)).le
        _ = 1 := mul_inv_cancel₀ hr0.ne'
    · rw [hx hxK, zero_mul]; exact zero_le
  have hgint : Integrable g μ := by
    refine ⟨hgm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hg0)]
    conv_lhs => rw [← withDensity_rnDeriv_volume_eq hac]
    rw [← hρ, lintegral_withDensity_eq_lintegral_mul _ hρm
      (g := fun x => ENNReal.ofReal (g x)) (ENNReal.measurable_ofReal.comp hgm)]
    simp only [Pi.mul_apply]
    refine lt_of_le_of_lt (lintegral_mono_ae hbound) ?_
    rw [lintegral_indicator hKm, Pi.one_def, setLIntegral_const, one_mul]
    exact hKv.lt_top
  refine (hlogρ.sub hgint).congr (Eventually.of_forall fun x => ?_)
  exact Real.posLog_sub_posLog_inv

/-- **Rokhlin's inequality with a one-sided density condition.**
`∫ log|det DT| dμ ≤ h_μ(T)`.

This is `integral_log_abs_det_le_ksEntropy` with the integrability of `log ρ`
(`ρ = μ.rnDeriv volume`) replaced by the integrability of `log⁺ ρ`, for a measure concentrated on
a measurable set of finite volume (`integrable_log_rnDeriv_of_integrable_posLog`). -/
theorem integral_log_abs_det_le_ksEntropy_of_posLog (hT : MeasurePreserving T μ μ)
    (hac : μ ≪ volume) (hdiff : Differentiable ℝ T) {ξ : Entropy.MeasurePartition μ (Fin m)}
    [Nonempty (Fin m)] (hξ : IsInjectivityPartition μ T ξ)
    (hdet : ∀ᵐ x ∂μ, (fderiv ℝ T x).det ≠ 0)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hKm : MeasurableSet K) (hKv : volume K ≠ ∞)
    (hμK : μ Kᶜ = 0)
    (hlogρ : Integrable (fun x => Real.posLog ((μ.rnDeriv volume) x).toReal) μ)
    (hlogdet : Integrable (fun x => Real.log |(fderiv ℝ T x).det|) μ) :
    ((∫ x, Real.log |(fderiv ℝ T x).det| ∂μ : ℝ) : EReal) ≤ Entropy.ksEntropy hT :=
  integral_log_abs_det_le_ksEntropy hT hac hdiff hξ hdet
    (integrable_log_rnDeriv_of_integrable_posLog hac hKm hKv hμK hlogρ) hlogdet

end Rokhlin

/-! ## (3) The reverse inequality `∑ λ⁺ ≤ h_μ(T)` (absolutely continuous case) -/

section Reverse

variable [NeZero d]
variable {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    {T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {m : ℕ}

/-- **The reverse inequality, absolutely continuous case.**
`(sumPosExp : EReal) ≤ h_μ(T)`.

For an ergodic, differentiable, injectivity-partitioned self-map preserving an absolutely
continuous measure (`hSRB : μ ≪ volume`) with **nonnegative Lyapunov spectrum** (`hspec`) and
integrable log data, the positive-exponent sum is bounded by the Kolmogorov–Sinai entropy.

The proof is the chain `∑ λ⁺ =`(hspec)` ∑ λ = ∫ log|det Df| dμ ≤ h_μ(T)`:

* `=`(hspec): `sumPosExp_eq_sumAllExp_of_nonneg` — the nonnegative spectrum kills the negative part.
* `=`: the trace–determinant identity `sumAllExp_eq_integral_log_abs_det`, aligned to `fderiv` by
  `det_fderiv_eq_det_derivativeCocycle`.
* `≤`: **Rokhlin's inequality** `integral_log_abs_det_le_ksEntropy`.

On `hspec`: with no negative exponents, `∫ log|det DT| = ∑ λ⁺` and the chain closes. For a
measure with negative exponents, `∫ log|det DT| = ∑ λ⁺ + ∑ λ⁻ < ∑ λ⁺`, so Rokhlin's
inequality gives only `∑ λ⁺ + ∑ λ⁻ ≤ h`; the reverse inequality then requires the Ledrappier–Young
theory, which is not formalized here. `hspec` does not follow from `μ ≪ volume`
(volume-preserving hyperbolic maps have `∫ log|det| = 0` with negative exponents). -/
theorem sumPosExp_le_ksEntropy_of_SRB (hT : Ergodic T μ)
    (hdet : ∀ x, (derivativeCocycle T x).det ≠ 0)
    (hint : IntegrableLogNorm (derivativeCocycle T) μ)
    (hint' : IntegrableLogNorm (fun x => (derivativeCocycle T x)⁻¹) μ)
    (hdiff : Differentiable ℝ T) (hSRB : SRBProperty T μ)
    {ξ : Entropy.MeasurePartition μ (Fin m)} [Nonempty (Fin m)]
    (hξ : IsInjectivityPartition μ T ξ)
    (hspec : ∀ i, 0 ≤ exponents hT hdet (measurable_derivativeCocycle T) hint hint' i)
    (hlogρ : Integrable (fun x => Real.log ((μ.rnDeriv volume) x).toReal) μ)
    (hlogdet : Integrable (fun x => Real.log |(fderiv ℝ T x).det|) μ) :
    ((sumPosExp hT hdet (measurable_derivativeCocycle T) hint hint' : ℝ) : EReal)
      ≤ Entropy.ksEntropy hT.toMeasurePreserving := by
  have hdet' : ∀ x, (fderiv ℝ T x).det ≠ 0 := fun x => by
    rw [det_fderiv_eq_det_derivativeCocycle]; exact hdet x
  have hspE : sumPosExp hT hdet (measurable_derivativeCocycle T) hint hint'
      = ∫ x, Real.log |(fderiv ℝ T x).det| ∂μ := by
    rw [sumPosExp_eq_sumAllExp_of_nonneg hT hdet (measurable_derivativeCocycle T) hint hint' hspec,
      sumAllExp_eq_integral_log_abs_det hT hdet (measurable_derivativeCocycle T) hint hint']
    exact integral_congr_ae
      (Filter.Eventually.of_forall (fun x => by
        simp only [det_fderiv_eq_det_derivativeCocycle (T := T) x]))
  rw [hspE]
  exact integral_log_abs_det_le_ksEntropy hT.toMeasurePreserving hSRB.absolutelyContinuous
    hdiff hξ (Eventually.of_forall hdet') hlogρ hlogdet

/-- **The lower bound `∑ λᵢ ≤ h_μ(T)`** (no sign condition on the spectrum).

For an ergodic differentiable self-map `T` of `EuclideanSpace ℝ (Fin d)` preserving `μ ≪ volume`
(`hSRB`) with integrable `log` density (`hlogρ`), a finite measurable partition `ξ` into
injectivity domains (`hξ`), and a measurable invertible cocycle `A` with log-integrable `‖A‖` and
`‖A⁻¹‖` agreeing with the derivative matrix `μ`-almost everywhere (`hAT`), the sum of *all*
Lyapunov exponents of `A` is at most the Kolmogorov–Sinai entropy.

Proof: `∑ λᵢ = ∫ log |det A| dμ = ∫ log |det DT| dμ` (`sumAllExp_eq_integral_log_abs_det`), and
Rokhlin's inequality `integral_log_abs_det_le_ksEntropy`. -/
theorem sumAllExp_le_ksEntropy_of_ae_eq (hT : Ergodic T μ)
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} (hA : ∀ x, (A x).det ≠ 0)
    (hAm : Measurable A) (hint : IntegrableLogNorm A μ)
    (hint' : IntegrableLogNorm (fun x => (A x)⁻¹) μ)
    (hAT : ∀ᵐ x ∂μ, A x = derivativeCocycle T x)
    (hdiff : Differentiable ℝ T) (hSRB : SRBProperty T μ)
    {ξ : Entropy.MeasurePartition μ (Fin m)} [Nonempty (Fin m)]
    (hξ : IsInjectivityPartition μ T ξ)
    (hlogρ : Integrable (fun x => Real.log ((μ.rnDeriv volume) x).toReal) μ) :
    ((sumAllExp hT hA hAm hint hint' : ℝ) : EReal)
      ≤ Entropy.ksEntropy hT.toMeasurePreserving := by
  have hdetae : ∀ᵐ x ∂μ, |(A x).det| = |(fderiv ℝ T x).det| := by
    filter_upwards [hAT] with x hx
    rw [hx, det_fderiv_eq_det_derivativeCocycle]
  have hlogdet : Integrable (fun x => Real.log |(fderiv ℝ T x).det|) μ :=
    (integrable_log_abs_det hT.toMeasurePreserving hA hAm hint hint').congr
      (hdetae.mono fun x hx => by simp only [hx])
  have hdet' : ∀ᵐ x ∂μ, (fderiv ℝ T x).det ≠ 0 := by
    filter_upwards [hAT] with x hx
    rw [det_fderiv_eq_det_derivativeCocycle, ← hx]; exact hA x
  have hsE : sumAllExp hT hA hAm hint hint' = ∫ x, Real.log |(fderiv ℝ T x).det| ∂μ := by
    rw [sumAllExp_eq_integral_log_abs_det hT hA hAm hint hint']
    exact integral_congr_ae (hdetae.mono fun x hx => by simp only [hx])
  rw [hsE]
  exact integral_log_abs_det_le_ksEntropy hT.toMeasurePreserving hSRB.absolutelyContinuous
    hdiff hξ hdet' hlogρ hlogdet

/-- **The reverse inequality for a cocycle agreeing a.e. with the derivative.**
`(sumPosExp A : EReal) ≤ h_μ(T)`.

This is `sumPosExp_le_ksEntropy_of_SRB` with the derivative cocycle replaced by any measurable
invertible cocycle `A` with log-integrable norms of `A` and `A⁻¹` that agrees with the derivative
matrix `μ`-almost everywhere. Thus `T` may have critical points on a `μ`-null set. The integrability
of `log |det DT|` is not assumed: it follows from that of `log |det A|`. Under `hspec`,
`∑ λᵢ⁺ = ∑ λᵢ`, so this is `sumAllExp_le_ksEntropy_of_ae_eq`. -/
theorem sumPosExp_le_ksEntropy_of_ae_eq (hT : Ergodic T μ)
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} (hA : ∀ x, (A x).det ≠ 0)
    (hAm : Measurable A) (hint : IntegrableLogNorm A μ)
    (hint' : IntegrableLogNorm (fun x => (A x)⁻¹) μ)
    (hAT : ∀ᵐ x ∂μ, A x = derivativeCocycle T x)
    (hdiff : Differentiable ℝ T) (hSRB : SRBProperty T μ)
    {ξ : Entropy.MeasurePartition μ (Fin m)} [Nonempty (Fin m)]
    (hξ : IsInjectivityPartition μ T ξ)
    (hspec : ∀ i, 0 ≤ exponents hT hA hAm hint hint' i)
    (hlogρ : Integrable (fun x => Real.log ((μ.rnDeriv volume) x).toReal) μ) :
    ((sumPosExp hT hA hAm hint hint' : ℝ) : EReal)
      ≤ Entropy.ksEntropy hT.toMeasurePreserving := by
  rw [sumPosExp_eq_sumAllExp_of_nonneg hT hA hAm hint hint' hspec]
  exact sumAllExp_le_ksEntropy_of_ae_eq hT hA hAm hint hint' hAT hdiff hSRB hξ hlogρ

end Reverse

end ErgodicTheory
