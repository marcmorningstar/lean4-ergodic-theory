/-
Copyright (c) 2026 Marcel Morgenstern. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcel Morgenstern
-/
module

public import ErgodicTheory.Lyapunov.Filtration.FromTopGapEnvelope
public import ErgodicTheory.Lyapunov.TopGapEnvelope
public import ErgodicTheory.TwoSided.SpectralRank

/-!
# The forward Oseledets filtration with dimension formula

This file states the one-sided Oseledets filtration theorem in the form used for the two-sided
theorem: the deterministic spectral data `lam0` and the everywhere-measurable filtration `V` appear
explicitly in the existential, the Lyapunov exponents are the descending enumeration
`expEnum lam0 d`, and the dimension of each interior filtration level is given by the forward
dimension formula

`finrank (V i.castSucc x) = #{j < d | lam0 j ≤ expEnum lam0 d i}`.

The proof uses the witness `V := vprime A T lam0`: it proves the top-gap fast-band-mass envelope,
builds the spectral, slow-flag and growth interfaces as `oseledets_filtration_of_topgap`
and `oseledets_filtration_of_upper'` do, and reads the structural block off
`vassembled_structure_ae` transported through `vprime_eq_vassembled_of_slowflag`. The dimension
clause is `ae_finrank_vslow`, using that on the interior `vprime A T lam0`
reduces definitionally to `vslow` at the deterministic cutoff `expEnum lam0 d i`.

## Main results

* `oseledets_filtration_dims` — the forward Oseledets filtration with its spectral data and the
  forward dimension formula.
-/

@[expose] public section

open MeasureTheory Filter Topology Matrix
open scoped Matrix Matrix.Norms.L2Operator RealInnerProductSpace BigOperators

noncomputable section

namespace ErgodicTheory

variable {X : Type*} [MeasurableSpace X] {d : ℕ} [NeZero d]

/-- **Forward Oseledets filtration with dimensions.**

The one-sided Oseledets theorem with explicit spectral data: there is a
deterministic antitone-on-`[0, d)` singular-exponent sequence `lam0` such that, for every
`i < d`, the normalized log of the `i`-th singular value of `A⁽ⁿ⁾` converges to `lam0 i`
a.e.; and there is an everywhere-measurable filtration `V` of `EuclideanSpace ℝ (Fin d)`
indexed by `Fin (numExp lam0 d + 1)`, whose Lyapunov exponents are the descending
enumeration `expEnum lam0 d`, which is, a.e., a strictly decreasing `A`-equivariant flag
`⊤ = V 0 ⊋ ⋯ ⊋ V (last) = ⊥` along which `(1/n) log‖A⁽ⁿ⁾ v‖ → expEnum lam0 d i` for
`v ∈ V i.castSucc ∖ V i.succ`, and whose interior level dimensions satisfy the forward
dimension formula `finrank (V i.castSucc x) = #{j < d | lam0 j ≤ expEnum lam0 d i}`. -/
theorem oseledets_filtration_dims
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X → X}
    (hT : Ergodic T μ)
    (A : X → Matrix (Fin d) (Fin d) ℝ)
    (hA : ∀ x, (A x).det ≠ 0)
    (hAmeas : Measurable A)
    (hint : IntegrableLogNorm A μ)
    (hint' : IntegrableLogNorm (fun x => (A x)⁻¹) μ) :
    ∃ (lam0 : ℕ → ℝ),
      (∀ a b : ℕ, a ≤ b → b < d → lam0 b ≤ lam0 a) ∧
      (∀ i : ℕ, i < d → ∀ᵐ x ∂μ, Filter.Tendsto
        (fun n : ℕ => (n : ℝ)⁻¹ *
          Real.log ((Matrix.toEuclideanLin (cocycle A T n x)).singularValues i))
        Filter.atTop (𝓝 (lam0 i))) ∧
      ∃ (V : Fin (numExp lam0 d + 1) → X → Submodule ℝ (EuclideanSpace ℝ (Fin d))),
        (∀ i, MeasurableSubspace fun x => V i x) ∧
        ∀ᵐ x ∂μ,
          V 0 x = ⊤ ∧ V (Fin.last (numExp lam0 d)) x = ⊥ ∧
          (∀ i : Fin (numExp lam0 d), V i.succ x < V i.castSucc x) ∧
          (∀ i : Fin (numExp lam0 d + 1),
            Submodule.map (Matrix.toEuclideanCLM (𝕜 := ℝ) (A x)).toLinearMap (V i x)
              = V i (T x)) ∧
          (∀ i : Fin (numExp lam0 d),
            ∀ v ∈ (V i.castSucc x : Set (EuclideanSpace ℝ (Fin d))),
              v ∉ V i.succ x →
              Tendsto
                (fun n : ℕ => (n : ℝ)⁻¹ *
                  Real.log ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (cocycle A T n x) v‖)
                atTop (𝓝 (expEnum lam0 d i))) ∧
          (∀ i : Fin (numExp lam0 d),
            Module.finrank ℝ (V i.castSucc x)
              = ((Finset.range d).filter (fun j => lam0 j ≤ expEnum lam0 d i)).card) := by
  classical
  have hTmeas : Measurable T := hT.toMeasurePreserving.measurable
  -- The deterministic singular-value exponents.
  obtain ⟨lam0, hmono, hlam0⟩ :=
    exists_lam_tendsto_singularValue hT hA hAmeas hint hint'
  -- The top-gap fast-band-mass envelope.
  have htopgap : ∀ᵐ x ∂μ, TopGapMassEnvelope A T lam0 x :=
    topGapMassEnvelope_ae hT hA hAmeas hint hint' lam0 hlam0
  -- The limit eigenbasis and its eigenpair / slow-orthogonality data.
  set b' : X → OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) :=
    fun x => limitEigenbasis A T x with hb'def
  have hb' : ∀ᵐ x ∂μ, ∀ e : Fin d,
      Matrix.toEuclideanLin (lambdaHat A T x) (b' x e)
        = Real.exp (lamSing A T x (e : ℕ)) • b' x e :=
    limitEigenbasis_eigenpair_exp hT hA hAmeas hint hint'
  have hslowperp : ∀ᵐ x ∂μ, ∀ t : ℝ, ∀ v ∈ vslow A T (Real.exp t) x, ∀ e : Fin d,
      t < lam0 (e : ℕ) → inner ℝ (b' x e) v = 0 :=
    inner_limitEigenbasis_eq_zero_of_slow hT hA hAmeas hint hint' lam0 hlam0
  -- The spectral-identification band-projector datum.
  have hident : ∀ᵐ x ∂μ, ∀ c : ℝ, 0 < c →
      (∀ i : Fin d, Real.exp (lamSing A T x (i : ℕ)) ≠ c) →
      Filter.Tendsto (fun n : ℕ => bandProjector A T (Set.indicator (Set.Ioi c) 1) n x)
        Filter.atTop (𝓝 (cfc (Set.indicator (Set.Ioi c) (1 : ℝ → ℝ)) (lambdaHat A T x))) :=
    ae_tendsto_bandProjector_cfc_indicator hT hA hAmeas hint hint'
  -- The forward graded overlap bound, consuming the top-gap envelope.
  have hfwdN :=
    forward_graded_overlap_of_topGapEnvelope lam0 hlam0 b' hb' hident
      htopgap
  -- The band-limit bridge.
  have hbridge := vslow_bridge_bound_of_forward_graded (A := A) lam0 hlam0 b' hslowperp hfwdN
  -- The per-vector spectral upper bound on the limit slow space.
  have hupper := limsup_le_of_mem_vslow hT hA hAmeas hint hint'
    lam0 hlam0 hbridge
  -- The reverse slow-flag inclusion and the slow flag identification.
  have hslowrev : ∀ᵐ x ∂μ, ∀ t : ℝ, lambdaSublevel A T x t ≤ vslow A T (Real.exp t) x :=
    ae_lambdaSublevel_le_vslow hT hA hAmeas hint hint'
  have hslowflag : ∀ᵐ x ∂μ, ∀ t : ℝ, vslow A T (Real.exp t) x = lambdaSublevel A T x t :=
    vslow_eq_lambdaSublevel_of_upper hT hA hAmeas hint hint' hupper hslowrev
  -- The spectrum-identification residuals and the `hspec` interface.
  have hub_spec : ∀ᵐ x ∂μ, lyapunovSpectrum A T x ⊆ distinctExp lam0 d :=
    lyapunovSpectrum_subset_distinctExp_of_slowflag hT hA hAmeas hint hint' hslowflag lam0 hlam0
  have hlb_spec : ∀ᵐ x ∂μ, distinctExp lam0 d ⊆ lyapunovSpectrum A T x :=
    distinctExp_subset_lyapunovSpectrum_of_slowflag hT hA hAmeas hint hint' hslowflag lam0 hlam0
  have hspec :=
    specList_eq_expEnum_of_subsets_ae A lam0 hub_spec hlb_spec
  -- The per-vector exact-growth interface.
  have hbdd :=
    isBoundedUnder_inv_mul_log_norm_cocycle_apply_of_mem_stratum hT A hA hAmeas hint hint'
  have hub := limsup_log_norm_cocycle_apply_le_specList_of_mem_stratum hT hA hAmeas hint hint'
  have hlb :=
    specList_le_liminf_inv_mul_log_norm_cocycle_apply_of_slowflag hT hA hAmeas hint hint' hident
      hslowflag
  have hgrowth := tendsto_inv_mul_log_norm_cocycle_apply_of_upper_lower A hub hlb hbdd
  -- The structural a.e. block on `vassembled` and its transport through `hae`.
  have hstruct := vassembled_structure_ae hT A hA hAmeas hint hint' lam0 hspec hgrowth
  have hae := vprime_eq_vassembled_of_slowflag A lam0 hspec hslowflag
  have haeT := hT.toMeasurePreserving.quasiMeasurePreserving.ae hae
  -- The a.e. forward dimension formula (`ae_finrank_vslow`).
  have hdims := ae_finrank_vslow hT hA hAmeas hint hint' lam0 hlam0
  -- Assemble the result with the witness `V := vprime A T lam0`.
  refine ⟨lam0, hmono, hlam0, vprime A T lam0,
    measurableSubspace_vprime A T hAmeas hTmeas lam0, ?_⟩
  filter_upwards [hstruct, hae, haeT, hdims] with x hsx haex haeTx hdimx
  obtain ⟨h0, hlast, hstrict, hmap, hgrow⟩ := hsx
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [haex 0]; exact h0
  · rw [haex (Fin.last (numExp lam0 d))]; exact hlast
  · intro i; rw [haex i.succ, haex i.castSucc]; exact hstrict i
  · intro i; rw [haex i, haeTx i]; exact hmap i
  · intro i v hv hvnot
    rw [haex i.castSucc] at hv
    rw [haex i.succ] at hvnot
    exact hgrow i v hv hvnot
  · -- The dimension clause: on the interior, `vprime i.castSucc` is `vslow` at `expEnum lam0 d i`.
    intro i
    have hVeq : vprime A T lam0 i.castSucc x
        = vslow A T (Real.exp (expEnum lam0 d i)) x := by
      have hlt : (i.castSucc : ℕ) < numExp lam0 d := by
        simp only [Fin.val_castSucc]; exact i.isLt
      have hcut : slowCutoff lam0 d i.castSucc = expEnum lam0 d i := by
        rw [slowCutoff, dite_eq_left hlt]
        exact congrArg (expEnum lam0 d) (Fin.ext (by simp))
      unfold vprime
      rw [ite_eq_left hlt, hcut]
    rw [hVeq, hdimx (expEnum lam0 d i)]

end ErgodicTheory
