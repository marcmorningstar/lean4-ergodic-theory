/-
Copyright (c) 2026 Marcel Morgenstern. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcel Morgenstern
-/
module

public import ErgodicTheory.Cocycle.Basic
public import ErgodicTheory.Lyapunov.MeasurableSubspace
public import ErgodicTheory.Lyapunov.Filtration.FromSpectralIdent
public import ErgodicTheory.Lyapunov.LimitSlowSpaceSpectralBound
public import ErgodicTheory.Lyapunov.FastIndexSpectralEnvelope
public import ErgodicTheory.Lyapunov.Forward.GradedOverlapTopGap
public import ErgodicTheory.Lyapunov.LimitEigenbasis
public import ErgodicTheory.Lyapunov.SpectralIdentification
public import ErgodicTheory.Lyapunov.SpectrumStratumBounds
public import ErgodicTheory.Lyapunov.Ruelle.ReverseEntryBound

/-!
# The Oseledets filtration theorem from the top-gap envelope

This module proves `ErgodicTheory.oseledets_filtration_of_topgap`: the statement of the
Oseledets multiplicative ergodic theorem `ErgodicTheory.oseledets_filtration` (see
`ErgodicTheory/MultiplicativeErgodic.lean`) with one additional hypothesis, the top-gap
fast-band-mass envelope `ErgodicTheory.TopGapMassEnvelope`, quantified over the deterministic
singular-exponent data `lam0`.

The proof composes the deterministic singular-value exponents, the limit eigenbasis with its
eigenpair and slow-orthogonality data, the spectral-identification band projectors, the forward
graded-overlap bound (which uses the envelope), Ruelle's reverse cofactor bound for
orthogonal matrices, and the spectrum-identification residuals.

`ErgodicTheory.oseledets_filtration` follows by proving the envelope hypothesis with
`ErgodicTheory.topGapMassEnvelope_ae` and treating dimension zero separately.

## Main results

* `ErgodicTheory.oseledets_filtration_of_topgap`: the Oseledets filtration theorem for an ergodic,
  log-integrable, invertible matrix cocycle, assuming the top-gap fast-band-mass envelope.

## References

* D. Ruelle, *Ergodic theory of differentiable dynamical systems*,
  Publ. Math. IHÉS **50** (1979), 27–58.
-/

@[expose] public section

open MeasureTheory Filter Topology Matrix
open scoped Matrix Matrix.Norms.L2Operator RealInnerProductSpace BigOperators

noncomputable section

namespace ErgodicTheory

variable {X : Type*} [MeasurableSpace X] {d : ℕ} [NeZero d]

/-- **The Oseledets filtration theorem, assuming the top-gap envelope.**

The statement of `oseledets_filtration` with one additional hypothesis `htopgap`: the top-gap
fast-band-mass envelope `TopGapMassEnvelope`, quantified over the deterministic
singular-exponent data `lam0`. -/
theorem oseledets_filtration_of_topgap
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X → X}
    (hT : Ergodic T μ)
    (A : X → Matrix (Fin d) (Fin d) ℝ)
    (hA : ∀ x, (A x).det ≠ 0)
    (hAmeas : Measurable A)
    (hint : IntegrableLogNorm A μ)
    (hint' : IntegrableLogNorm (fun x => (A x)⁻¹) μ)
    (htopgap : ∀ lam0 : ℕ → ℝ,
      (∀ i : ℕ, i < d → ∀ᵐ x ∂μ, Filter.Tendsto
        (fun n : ℕ => (n : ℝ)⁻¹ *
          Real.log ((Matrix.toEuclideanLin (cocycle A T n x)).singularValues i))
        Filter.atTop (𝓝 (lam0 i))) →
      ∀ᵐ x ∂μ, TopGapMassEnvelope A T lam0 x) :
    ∃ (k : ℕ) (lam : Fin k → ℝ)
      (V : Fin (k + 1) → X → Submodule ℝ (EuclideanSpace ℝ (Fin d))),
      StrictAnti lam ∧
      (∀ i, MeasurableSubspace fun x => V i x) ∧
      ∀ᵐ x ∂μ,
        V 0 x = ⊤ ∧ V (Fin.last k) x = ⊥ ∧
        (∀ i : Fin k, V i.succ x < V i.castSucc x) ∧
        (∀ i : Fin (k + 1),
          Submodule.map (Matrix.toEuclideanCLM (𝕜 := ℝ) (A x)).toLinearMap (V i x) = V i (T x)) ∧
        (∀ i : Fin k, ∀ v ∈ (V i.castSucc x : Set (EuclideanSpace ℝ (Fin d))),
            v ∉ V i.succ x →
            Tendsto
              (fun n : ℕ => (n : ℝ)⁻¹ *
                Real.log ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (cocycle A T n x) v‖)
              atTop (𝓝 (lam i))) := by
  classical
    have hTmeas : Measurable T := hT.toMeasurePreserving.measurable
    -- the deterministic singular-value exponents.
    obtain ⟨lam0, _hmono, hlam0⟩ :=
      exists_lam_tendsto_singularValue hT hA hAmeas hint hint'
    -- the limit eigenbasis and its eigenpair / slow-orthogonality data.
    set b' : X → OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) :=
      fun x => limitEigenbasis A T x with hb'def
    have hb' : ∀ᵐ x ∂μ, ∀ e : Fin d,
        Matrix.toEuclideanLin (lambdaHat A T x) (b' x e)
          = Real.exp (lamSing A T x (e : ℕ)) • b' x e :=
      limitEigenbasis_eigenpair_exp hT hA hAmeas hint hint'
    have hslowperp : ∀ᵐ x ∂μ, ∀ t : ℝ, ∀ v ∈ vslow A T (Real.exp t) x, ∀ e : Fin d,
        t < lam0 (e : ℕ) → inner ℝ (b' x e) v = 0 :=
      inner_limitEigenbasis_eq_zero_of_slow hT hA hAmeas hint hint' lam0 hlam0
    -- the spectral-identification band-projector datum.
    have hident : ∀ᵐ x ∂μ, ∀ c : ℝ, 0 < c →
        (∀ i : Fin d, Real.exp (lamSing A T x (i : ℕ)) ≠ c) →
        Filter.Tendsto (fun n : ℕ => bandProjector A T (Set.indicator (Set.Ioi c) 1) n x)
          Filter.atTop (𝓝 (cfc (Set.indicator (Set.Ioi c) (1 : ℝ → ℝ)) (lambdaHat A T x))) :=
      ae_tendsto_bandProjector_cfc_indicator hT hA hAmeas hint hint'
    -- the forward graded overlap bound, consuming the top-gap envelope.
    have hfwdN :=
      forward_graded_overlap_of_topGapEnvelope lam0 hlam0 b' hb' hident
        (htopgap lam0 hlam0)
    -- the band-limit bridge.
    have hbridge := vslow_bridge_bound_of_forward_graded (A := A) lam0 hlam0 b' hslowperp hfwdN
    -- the per-vector spectral upper bound on the limit slow space.
    have hupper := limsup_le_of_mem_vslow hT hA hAmeas hint hint'
      lam0 hlam0 hbridge
    -- the spectrum-identification residuals.
    have hslowrev : ∀ᵐ x ∂μ, ∀ t : ℝ, lambdaSublevel A T x t ≤ vslow A T (Real.exp t) x :=
      ae_lambdaSublevel_le_vslow hT hA hAmeas hint hint'
    have hslowflag : ∀ᵐ x ∂μ, ∀ t : ℝ, vslow A T (Real.exp t) x = lambdaSublevel A T x t :=
      vslow_eq_lambdaSublevel_of_upper hT hA hAmeas hint hint' hupper hslowrev
    have hub_spec : ∀ lam0' : ℕ → ℝ,
        (∀ i : ℕ, i < d → ∀ᵐ x ∂μ, Tendsto
          (fun n : ℕ => (n : ℝ)⁻¹ *
            Real.log ((Matrix.toEuclideanLin (cocycle A T n x)).singularValues i))
          atTop (𝓝 (lam0' i))) →
        ∀ᵐ x ∂μ, lyapunovSpectrum A T x ⊆ distinctExp lam0' d :=
      fun lam0' hlam0' =>
        lyapunovSpectrum_subset_distinctExp_of_slowflag hT hA hAmeas hint hint' hslowflag lam0'
          hlam0'
    have hlb_spec : ∀ lam0' : ℕ → ℝ,
        (∀ i : ℕ, i < d → ∀ᵐ x ∂μ, Tendsto
          (fun n : ℕ => (n : ℝ)⁻¹ *
            Real.log ((Matrix.toEuclideanLin (cocycle A T n x)).singularValues i))
          atTop (𝓝 (lam0' i))) →
        ∀ᵐ x ∂μ, distinctExp lam0' d ⊆ lyapunovSpectrum A T x :=
      fun lam0' hlam0' =>
        distinctExp_subset_lyapunovSpectrum_of_slowflag hT hA hAmeas hint hint' hslowflag lam0'
          hlam0'
    -- assemble the conclusion.
    exact oseledets_filtration_of_upper' hT hA hAmeas hint hint' hupper hslowrev
      hub_spec hlb_spec hident

end ErgodicTheory
