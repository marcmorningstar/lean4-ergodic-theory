/-
Copyright (c) 2026 Marcel Morgenstern. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcel Morgenstern
-/
module

public import ErgodicTheory.Continuous.Flow
public import ErgodicTheory.Lyapunov.Forward.MeasurableProjector
public import ErgodicTheory.Lyapunov.Singular.SubspaceDist
public import ErgodicTheory.Cocycle.Norm
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Strict (everywhere, every-time) equivariance of a flow-equivariant subspace family

Let `φ` be a measure-preserving flow and `A` a continuous-time linear cocycle over it, both
jointly measurable in `(t, x)`. Given a measurable subspace family `W` that is equivariant at
each fixed time almost everywhere (`∀ t, ∀ᵐ x, A t x · W x = W (φ t x)`), this module constructs a
measurable family `A.regularize W` that

* is equivariant at every point and every time:
  `A t x · regularize W x = regularize W (φ t x)` for all `x`, `t` (`map_regularize`);
* agrees with `W` almost everywhere (`ae_regularize_eq`);
* is measurable (`measurableSubspace_regularize`).

## The construction

For `x ∈ X` and `u ∈ ℝ` let `ψ x u = A(u, x)⁻¹ W(φ_u x)` (`pullbackSubspace`). The cocycle
identity gives `ψ x (u + r) = A(r, x)⁻¹ ψ (φ_r x) u` at every point, so the **essential
pull-back** `essPullback W x = {v | v ∈ ψ x u for Lebesgue-a.e. u}` is equivariant at every point
and time by translation invariance of Lebesgue measure. Its measurability is obtained on the
**coherence set** `coherentSet W = {x | ψ x s = ψ x u for a.e. (s, u)}`, which is strictly
flow-invariant and measurable: there `essPullback W x` is the a.e.-constant value of `u ↦ ψ x u`,
so its projector is the time average `∫₀¹ orthProjMatrix (ψ x u) du`, a measurable function of
`x` by Fubini. Off the coherence set the regularisation is `⊥`.

The joint measurability of `(x, u) ↦ orthProjMatrix (ψ x u)` rests on the explicit
**image-projector formula** `orthProjMatrix_map`: for invertible `M` and `P = orthProjMatrix K`,
the projector onto `M K` is `M P (P Mᵀ M P + (1 - P))⁻¹ P Mᵀ`, a rational expression in the
entries of `M` and `P`.

## Main results

* `ErgodicTheory.orthProjMatrix_map`, `ErgodicTheory.measurable_imageProjMatrix`: the
  image-projector formula and its measurability.
* `ErgodicTheory.FlowCocycle.map_regularize`: equivariance at every point and every time.
* `ErgodicTheory.FlowCocycle.measurableSubspace_regularize`: measurability.
* `ErgodicTheory.FlowCocycle.ae_regularize_eq`: a.e. agreement with the original family.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped Matrix

namespace ErgodicTheory

variable {d : ℕ}

/-- The **image-projector formula**: for an invertible `M` and the orthogonal projection matrix
`P` of a subspace `K`, `M P (P Mᵀ M P + (1 - P))⁻¹ P Mᵀ` is the orthogonal projection matrix of
the image `M K` (`orthProjMatrix_map`). It is an explicit rational expression in the entries of
`M` and `P`, hence jointly measurable (`measurable_imageProjMatrix`). -/
noncomputable def imageProjMatrix (M P : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  M * P * (P * Mᵀ * M * P + (1 - P))⁻¹ * P * Mᵀ

/-- The image-projector formula is jointly measurable in `(M, P)`. -/
theorem measurable_imageProjMatrix :
    Measurable (fun q : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ =>
      imageProjMatrix q.1 q.2) := by
  have htr : Measurable (fun M : Matrix (Fin d) (Fin d) ℝ => Mᵀ) :=
    measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j => measurable_matrix_entry j i
  have hsub : Measurable (fun P : Matrix (Fin d) (Fin d) ℝ => 1 - P) :=
    measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j => by
      simp only [Matrix.sub_apply]
      exact measurable_const.sub (measurable_matrix_entry i j)
  have h1 : Measurable (fun q : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ => q.1) :=
    measurable_fst
  have h2 : Measurable (fun q : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ => q.2) :=
    measurable_snd
  have hG : Measurable (fun q : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ =>
      q.2 * q.1ᵀ * q.1 * q.2 + (1 - q.2)) := by
    have hadd : Measurable (fun q : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ =>
        (q.2 * q.1ᵀ * q.1 * q.2, 1 - q.2)) :=
      ((((h2.mul (htr.comp h1)).mul h1).mul h2)).prodMk (hsub.comp h2)
    exact measurable_add.comp hadd
  unfold imageProjMatrix
  exact ((((h1.mul h2).mul (measurable_inv_matrix.comp hG)).mul h2).mul (htr.comp h1))

/-- `v ⬝ᵥ (Nᵀ N) v = (N v) ⬝ᵥ (N v)`. -/
private theorem dotProduct_transpose_mul_self (N : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) :
    v ⬝ᵥ ((Nᵀ * N) *ᵥ v) = (N *ᵥ v) ⬝ᵥ (N *ᵥ v) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

/-- The Gram-type matrix `P Mᵀ M P + (1 - P)` of an invertible `M` and an orthogonal projection
`P` is invertible. -/
theorem det_imageGram_ne_zero (M P : Matrix (Fin d) (Fin d) ℝ) (hM : M.det ≠ 0)
    (hPt : Pᵀ = P) (hPP : P * P = P) : (P * Mᵀ * M * P + (1 - P)).det ≠ 0 := by
  intro h0
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  have hQt : (1 - P)ᵀ = 1 - P := by rw [Matrix.transpose_sub, Matrix.transpose_one, hPt]
  have hQQ : (1 - P) * (1 - P) = 1 - P := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hPP]; simp
  have hG : P * Mᵀ * M * P + (1 - P) = (M * P)ᵀ * (M * P) + (1 - P)ᵀ * (1 - P) := by
    rw [Matrix.transpose_mul, hPt, hQt, hQQ, Matrix.mul_assoc P, Matrix.mul_assoc]
    simp only [Matrix.mul_assoc]
  have hsum : ((M * P) *ᵥ v) ⬝ᵥ ((M * P) *ᵥ v) + ((1 - P) *ᵥ v) ⬝ᵥ ((1 - P) *ᵥ v) = 0 := by
    rw [← dotProduct_transpose_mul_self, ← dotProduct_transpose_mul_self, ← dotProduct_add,
      ← Matrix.add_mulVec, ← hG, hv, dotProduct_zero]
  have hn1 : 0 ≤ ((M * P) *ᵥ v) ⬝ᵥ ((M * P) *ᵥ v) :=
    Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hn2 : 0 ≤ ((1 - P) *ᵥ v) ⬝ᵥ ((1 - P) *ᵥ v) :=
    Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hz1 : (M * P) *ᵥ v = 0 := dotProduct_self_eq_zero.mp (by linarith)
  have hz2 : (1 - P) *ᵥ v = 0 := dotProduct_self_eq_zero.mp (by linarith)
  have hPv : P *ᵥ v = 0 := by
    have : M⁻¹ *ᵥ ((M * P) *ᵥ v) = P *ᵥ v := by
      rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (Ne.isUnit hM),
        one_mul]
    rw [← this, hz1, Matrix.mulVec_zero]
  apply hv0
  have : v = P *ᵥ v + (1 - P) *ᵥ v := by
    rw [← Matrix.add_mulVec, add_sub_cancel, Matrix.one_mulVec]
  rw [this, hPv, hz2, add_zero]

/-- `toEuclideanCLM` turns matrix products into composition. -/
theorem toEuclideanCLM_mul_apply (A B : Matrix (Fin d) (Fin d) ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (A * B) v
      = Matrix.toEuclideanCLM (𝕜 := ℝ) A (Matrix.toEuclideanCLM (𝕜 := ℝ) B v) := by
  rw [map_mul]; rfl

/-- **The orthogonal projector of an image subspace.** For an invertible `M` and a subspace `K`,
the orthogonal projection matrix of `M K` is the explicit expression
`imageProjMatrix M (orthProjMatrix K) = M P (P Mᵀ M P + (1 - P))⁻¹ P Mᵀ`, `P = orthProjMatrix K`. -/
theorem orthProjMatrix_map (M : Matrix (Fin d) (Fin d) ℝ) (hM : M.det ≠ 0)
    (K : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    orthProjMatrix (K.map (Matrix.toEuclideanCLM (𝕜 := ℝ) M).toLinearMap)
      = imageProjMatrix M (orthProjMatrix K) := by
  set P := orthProjMatrix K with hPdef
  have hPsa : IsSelfAdjoint P := isSelfAdjoint_orthProjMatrix K
  have hPt : Pᵀ = P := by
    have h := hPsa.star_eq
    rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have hPP : P * P = P := isIdempotentElem_orthProjMatrix K
  have hPop : Matrix.toEuclideanCLM (𝕜 := ℝ) P = K.starProjection :=
    StarAlgEquiv.apply_symm_apply _ _
  set G := P * Mᵀ * M * P + (1 - P) with hGdef
  have hG : G.det ≠ 0 := det_imageGram_ne_zero M P hM hPt hPP
  have hGt : Gᵀ = G := by
    rw [hGdef, Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_one, hPt]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hPt, Matrix.mul_assoc]
  have hGP : G * P = P * Mᵀ * M * P := by
    rw [hGdef, Matrix.add_mul, Matrix.sub_mul, Matrix.one_mul, hPP, sub_self, add_zero,
      Matrix.mul_assoc (P * Mᵀ * M), hPP]
  have hGinvG : G⁻¹ * G = 1 := Matrix.nonsing_inv_mul G (Ne.isUnit hG)
  have hRdef : imageProjMatrix M P = M * P * G⁻¹ * P * Mᵀ := rfl
  -- the key identity `R (M P) = M P`
  have hRMP : imageProjMatrix M P * (M * P) = M * P := by
    calc imageProjMatrix M P * (M * P) = M * P * G⁻¹ * (P * Mᵀ * M * P) := by
          rw [hRdef]; simp only [Matrix.mul_assoc]
      _ = M * P * (G⁻¹ * G) * P := by rw [← hGP]; simp only [Matrix.mul_assoc]
      _ = M * P := by rw [hGinvG, Matrix.mul_one, Matrix.mul_assoc, hPP]
  have hRsa : IsSelfAdjoint (imageProjMatrix M P) := by
    rw [IsSelfAdjoint, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      hRdef]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hPt,
      Matrix.transpose_nonsing_inv, hGt, Matrix.mul_assoc]
  have hRR : imageProjMatrix M P * imageProjMatrix M P = imageProjMatrix M P := by
    calc imageProjMatrix M P * imageProjMatrix M P
        = imageProjMatrix M P * (M * P) * G⁻¹ * P * Mᵀ := by
          nth_rewrite 2 [hRdef]
          simp only [Matrix.mul_assoc]
      _ = imageProjMatrix M P := by rw [hRMP, hRdef]
  have hrange : LinearMap.range (Matrix.toEuclideanCLM (𝕜 := ℝ) (imageProjMatrix M P)).toLinearMap
      = K.map (Matrix.toEuclideanCLM (𝕜 := ℝ) M).toLinearMap := by
    apply le_antisymm
    · rintro y ⟨v, rfl⟩
      refine ⟨Matrix.toEuclideanCLM (𝕜 := ℝ) P
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (G⁻¹ * P * Mᵀ) v), ?_, ?_⟩
      · rw [hPop]; exact K.starProjection_apply_mem _
      · simp only [ContinuousLinearMap.coe_coe]
        rw [← toEuclideanCLM_mul_apply, ← toEuclideanCLM_mul_apply, hRdef]
        simp only [Matrix.mul_assoc]
    · rintro y ⟨w, hw, rfl⟩
      refine ⟨Matrix.toEuclideanCLM (𝕜 := ℝ) M w, ?_⟩
      have hPw : Matrix.toEuclideanCLM (𝕜 := ℝ) P w = w := by
        rw [hPop]; exact Submodule.starProjection_eq_self_iff.mpr hw
      simp only [ContinuousLinearMap.coe_coe]
      rw [← toEuclideanCLM_mul_apply]
      have h1 : Matrix.toEuclideanCLM (𝕜 := ℝ) (imageProjMatrix M P * M) w
          = Matrix.toEuclideanCLM (𝕜 := ℝ) (imageProjMatrix M P * M)
            (Matrix.toEuclideanCLM (𝕜 := ℝ) P w) := by rw [hPw]
      rw [h1, ← toEuclideanCLM_mul_apply, Matrix.mul_assoc, hRMP, toEuclideanCLM_mul_apply, hPw]
  rw [← hrange]
  exact orthProjMatrix_range_toEuclideanCLM _ hRsa hRR

/-- Two subspaces with the same orthogonal projection matrix coincide. -/
theorem orthProjMatrix_injective :
    Function.Injective (orthProjMatrix : Submodule ℝ (EuclideanSpace ℝ (Fin d)) → _) := by
  intro K L h
  have h' : K.starProjection = L.starProjection := by
    have := congrArg (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d)) h
    simpa only [orthProjMatrix, StarAlgEquiv.apply_symm_apply] using this
  rw [← K.range_starProjection, ← L.range_starProjection, h']

/-- The orthogonal projection matrix of `⊥` is `0`. -/
@[simp] theorem orthProjMatrix_bot :
    orthProjMatrix (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin d))) = 0 := by
  rw [orthProjMatrix, Submodule.starProjection_bot, map_zero]

/-- For an invertible `M`, the preimage of a subspace is its image under `M⁻¹`. -/
theorem comap_toEuclideanCLM_eq_map_inv (M : Matrix (Fin d) (Fin d) ℝ) (hM : M.det ≠ 0)
    (K : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    K.comap (Matrix.toEuclideanCLM (𝕜 := ℝ) M).toLinearMap
      = K.map (Matrix.toEuclideanCLM (𝕜 := ℝ) M⁻¹).toLinearMap := by
  ext v
  simp only [Submodule.mem_comap, Submodule.mem_map, ContinuousLinearMap.coe_coe]
  constructor
  · intro hv
    refine ⟨_, hv, ?_⟩
    rw [← toEuclideanCLM_mul_apply, Matrix.nonsing_inv_mul _ (Ne.isUnit hM), map_one]; rfl
  · rintro ⟨w, hw, rfl⟩
    rw [← toEuclideanCLM_mul_apply, Matrix.mul_nonsing_inv _ (Ne.isUnit hM), map_one]
    exact hw

/-! ## The strict regularisation of an a.e.-equivariant subspace family -/

section Regularize

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {φ : MeasurePreservingFlow μ}

namespace FlowCocycle

variable (A : FlowCocycle φ d) (W : X → Submodule ℝ (EuclideanSpace ℝ (Fin d)))

/-- The subspace `A(u, x)⁻¹ W(φ_u x)` of vectors at `x` that the cocycle carries into `W` at
time `u`. -/
noncomputable def pullbackSubspace (x : X) (u : ℝ) : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
  (W (φ u x)).comap (Matrix.toEuclideanCLM (𝕜 := ℝ) (A u x)).toLinearMap

/-- The **essential pull-back** of `W` at `x`: the vectors carried into `W` by the cocycle at
Lebesgue-almost every time. It is a subspace at *every* point `x`. -/
noncomputable def essPullback (x : X) : Submodule ℝ (EuclideanSpace ℝ (Fin d)) where
  carrier := {v | ∀ᵐ u : ℝ, v ∈ A.pullbackSubspace W x u}
  add_mem' {v w} hv hw := by
    change ∀ᵐ u : ℝ, v + w ∈ A.pullbackSubspace W x u
    filter_upwards [hv, hw] with u hvu hwu
    exact Submodule.add_mem _ hvu hwu
  zero_mem' := by
    change ∀ᵐ u : ℝ, (0 : EuclideanSpace ℝ (Fin d)) ∈ A.pullbackSubspace W x u
    exact Eventually.of_forall fun _ => Submodule.zero_mem _
  smul_mem' c v hv := by
    change ∀ᵐ u : ℝ, c • v ∈ A.pullbackSubspace W x u
    filter_upwards [hv] with u hvu
    exact Submodule.smul_mem _ c hvu

theorem mem_essPullback {x : X} {v : EuclideanSpace ℝ (Fin d)} :
    v ∈ A.essPullback W x ↔ ∀ᵐ u : ℝ, v ∈ A.pullbackSubspace W x u := Iff.rfl

/-- The **coherence set** of `W`: the points `x` at which the pull-backs `A(u,x)⁻¹ W(φ_u x)`
agree for Lebesgue-almost every pair of times. -/
def coherentSet : Set X :=
  {x | ∀ᵐ p : ℝ × ℝ, A.pullbackSubspace W x p.1 = A.pullbackSubspace W x p.2}

open scoped Classical in
/-- The **strict regularisation** of `W`: the essential pull-back on the coherence set, `⊥`
elsewhere. It is equivariant under the flow at every point and every time
(`map_regularize`). -/
noncomputable def regularize (x : X) : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
  if x ∈ A.coherentSet W then A.essPullback W x else ⊥

/-- Shifting the time of a pull-back by `r` is pulling back from the flowed point `φ_r x`. -/
theorem pullbackSubspace_add (x : X) (u r : ℝ) :
    A.pullbackSubspace W x (u + r)
      = (A.pullbackSubspace W (φ r x) u).comap
          (Matrix.toEuclideanCLM (𝕜 := ℝ) (A r x)).toLinearMap := by
  simp only [pullbackSubspace, A.cocycle_apply r u x, φ.apply_add, map_mul]
  rfl

private theorem comap_injective_of_det (M : Matrix (Fin d) (Fin d) ℝ) (hM : M.det ≠ 0) :
    Function.Injective fun K : Submodule ℝ (EuclideanSpace ℝ (Fin d)) =>
      K.comap (Matrix.toEuclideanCLM (𝕜 := ℝ) M).toLinearMap := by
  intro K L h
  simp only at h
  rw [comap_toEuclideanCLM_eq_map_inv M hM, comap_toEuclideanCLM_eq_map_inv M hM] at h
  have hK := congrArg (Submodule.map (Matrix.toEuclideanCLM (𝕜 := ℝ) M).toLinearMap) h
  simp only [← Submodule.map_comp] at hK
  have hid : (Matrix.toEuclideanCLM (𝕜 := ℝ) M).toLinearMap ∘ₗ
      (Matrix.toEuclideanCLM (𝕜 := ℝ) M⁻¹).toLinearMap = LinearMap.id := by
    ext v : 1
    simp only [LinearMap.coe_comp, ContinuousLinearMap.coe_coe, Function.comp_apply,
      LinearMap.id_coe, id_eq]
    rw [← toEuclideanCLM_mul_apply, Matrix.mul_nonsing_inv _ (Ne.isUnit hM), map_one]; rfl
  rwa [hid, Submodule.map_id, Submodule.map_id] at hK

/-- Lebesgue-a.e. statements on `ℝ` are invariant under translation. -/
theorem ae_add_right_iff {P : ℝ → Prop} (r : ℝ) :
    (∀ᵐ u : ℝ, P (u + r)) ↔ ∀ᵐ u : ℝ, P u := by
  constructor
  · intro h
    have := (measurePreserving_add_left (volume : Measure ℝ) (-r)).quasiMeasurePreserving.ae h
    simpa using this
  · intro h
    have := (measurePreserving_add_left (volume : Measure ℝ) r).quasiMeasurePreserving.ae h
    simpa [add_comm] using this

/-- Lebesgue-a.e. statements on `ℝ × ℝ` are invariant under diagonal translation. -/
theorem ae_add_right_iff_prod {P : ℝ × ℝ → Prop} (r : ℝ) :
    (∀ᵐ p : ℝ × ℝ, P (p.1 + r, p.2 + r)) ↔ ∀ᵐ p : ℝ × ℝ, P p := by
  have hmp : ∀ c : ℝ × ℝ, MeasurePreserving (c + ·) (volume : Measure (ℝ × ℝ)) volume := by
    intro c; rw [Measure.volume_eq_prod]; exact measurePreserving_add_left _ c
  constructor
  · intro h
    have := (hmp (-r, -r)).quasiMeasurePreserving.ae h
    simpa using this
  · intro h
    have := (hmp (r, r)).quasiMeasurePreserving.ae h
    refine this.mono fun p hp => ?_
    have he : (r, r) + p = (p.1 + r, p.2 + r) := by
      ext <;> simp [add_comm]
    simpa only [he] using hp

/-- The coherence set is strictly flow-invariant: `φ_r x` is coherent iff `x` is. -/
theorem flow_mem_coherentSet_iff (x : X) (r : ℝ) :
    φ r x ∈ A.coherentSet W ↔ x ∈ A.coherentSet W := by
  simp only [coherentSet, Set.mem_ofPred_eq]
  rw [← ae_add_right_iff_prod (P := fun p : ℝ × ℝ =>
    A.pullbackSubspace W x p.1 = A.pullbackSubspace W x p.2) r]
  refine Filter.eventually_congr (Eventually.of_forall fun p => ?_)
  simp only [pullbackSubspace_add]
  exact (comap_injective_of_det (A r x) (A.det_ne_zero r x)).eq_iff.symm

/-- The essential pull-back is the preimage of the essential pull-back at the flowed point. -/
theorem essPullback_eq_comap (x : X) (r : ℝ) :
    A.essPullback W x = (A.essPullback W (φ r x)).comap
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (A r x)).toLinearMap := by
  ext v
  simp only [Submodule.mem_comap, mem_essPullback]
  rw [← ae_add_right_iff (P := fun u => v ∈ A.pullbackSubspace W x u) r]
  simp only [pullbackSubspace_add, Submodule.mem_comap]

/-- **Everywhere equivariance of the essential pull-back.** -/
theorem map_essPullback (x : X) (r : ℝ) :
    (A.essPullback W x).map (Matrix.toEuclideanCLM (𝕜 := ℝ) (A r x)).toLinearMap
      = A.essPullback W (φ r x) := by
  have hsurj : Function.Surjective (Matrix.toEuclideanCLM (𝕜 := ℝ) (A r x)).toLinearMap := by
    intro w
    refine ⟨Matrix.toEuclideanCLM (𝕜 := ℝ) (A r x)⁻¹ w, ?_⟩
    simp only [ContinuousLinearMap.coe_coe]
    rw [← toEuclideanCLM_mul_apply, Matrix.mul_nonsing_inv _ (Ne.isUnit (A.det_ne_zero r x)),
      map_one]; rfl
  rw [A.essPullback_eq_comap W x r, Submodule.map_comap_eq_of_surjective hsurj]

/-- **Everywhere equivariance of the strict regularisation**: at every point and every time,
`A(r, x) · regularize x = regularize (φ_r x)`. -/
theorem map_regularize (x : X) (r : ℝ) :
    (A.regularize W x).map (Matrix.toEuclideanCLM (𝕜 := ℝ) (A r x)).toLinearMap
      = A.regularize W (φ r x) := by
  by_cases hx : x ∈ A.coherentSet W
  · have hφx : φ r x ∈ A.coherentSet W := (A.flow_mem_coherentSet_iff W x r).mpr hx
    simp only [regularize, hx, hφx, ite_true]
    exact A.map_essPullback W x r
  · have hφx : φ r x ∉ A.coherentSet W := fun h => hx ((A.flow_mem_coherentSet_iff W x r).mp h)
    simp only [regularize, hx, hφx, ite_false, Submodule.map_bot]

/-- The projector of a pull-back, by the image-projector formula. -/
theorem orthProjMatrix_pullbackSubspace (x : X) (u : ℝ) :
    orthProjMatrix (A.pullbackSubspace W x u)
      = imageProjMatrix (A u x)⁻¹ (orthProjMatrix (W (φ u x))) := by
  have hdet : ((A u x)⁻¹).det ≠ 0 :=
    (Matrix.isUnit_nonsing_inv_det (A := A u x) (Ne.isUnit (A.det_ne_zero u x))).ne_zero
  rw [pullbackSubspace, comap_toEuclideanCLM_eq_map_inv _ (A.det_ne_zero u x),
    orthProjMatrix_map _ hdet]

variable {A W}

/-- **Joint measurability of the pull-back projectors** in `(x, u)`, for a jointly measurable
flow and cocycle and a measurable subspace family. -/
theorem measurable_orthProjMatrix_pullbackSubspace
    (hφ : Measurable fun p : ℝ × X => φ p.1 p.2) (hA : Measurable fun p : ℝ × X => A p.1 p.2)
    (hW : MeasurableSubspace W) :
    Measurable fun q : X × ℝ => orthProjMatrix (A.pullbackSubspace W q.1 q.2) := by
  have heq : (fun q : X × ℝ => orthProjMatrix (A.pullbackSubspace W q.1 q.2))
      = (fun q : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ => imageProjMatrix q.1 q.2)
        ∘ (fun q : X × ℝ => ((A q.2 q.1)⁻¹, orthProjMatrix (W (φ q.2 q.1)))) :=
    funext fun q => orthProjMatrix_pullbackSubspace A W q.1 q.2
  have h1 : Measurable fun q : X × ℝ => (A q.2 q.1)⁻¹ :=
    measurable_inv_matrix.comp (hA.comp measurable_swap)
  have h2 : Measurable fun q : X × ℝ => orthProjMatrix (W (φ q.2 q.1)) :=
    hW.comp (hφ.comp measurable_swap)
  rw [heq]
  exact measurable_imageProjMatrix.comp (h1.prodMk h2)

/-- The coherence set is measurable. -/
theorem measurableSet_coherentSet
    (hφ : Measurable fun p : ℝ × X => φ p.1 p.2) (hA : Measurable fun p : ℝ × X => A p.1 p.2)
    (hW : MeasurableSubspace W) :
    MeasurableSet (A.coherentSet W) := by
  set ρ : X × ℝ → Matrix (Fin d) (Fin d) ℝ :=
    fun q => orthProjMatrix (A.pullbackSubspace W q.1 q.2) with hρ
  have hρm : Measurable ρ := measurable_orthProjMatrix_pullbackSubspace hφ hA hW
  set S : Set (X × (ℝ × ℝ)) := {q | ρ (q.1, q.2.1) ≠ ρ (q.1, q.2.2)} with hS
  have hSm : MeasurableSet S := by
    have hf : Measurable fun q : X × (ℝ × ℝ) => ρ (q.1, q.2.1) :=
      hρm.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
    have hg : Measurable fun q : X × (ℝ × ℝ) => ρ (q.1, q.2.2) :=
      hρm.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
    have heq : MeasurableSet {q : X × (ℝ × ℝ) | ρ (q.1, q.2.1) = ρ (q.1, q.2.2)} := by
      have : {q : X × (ℝ × ℝ) | ρ (q.1, q.2.1) = ρ (q.1, q.2.2)}
          = ⋂ i, ⋂ j, {q | ρ (q.1, q.2.1) i j = ρ (q.1, q.2.2) i j} := by
        ext q
        simp only [Set.mem_ofPred_eq, Set.mem_iInter]
        exact ⟨fun h i j => by rw [h], fun h => Matrix.ext h⟩
      rw [this]
      exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
        measurableSet_eq_fun ((measurable_matrix_entry i j).comp hf)
          ((measurable_matrix_entry i j).comp hg)
    exact heq.compl
  have hmeas := measurable_measure_prodMk_left (ν := (volume : Measure (ℝ × ℝ))) hSm
  have : A.coherentSet W = {x | (volume : Measure (ℝ × ℝ)) (Prod.mk x ⁻¹' S) = 0} := by
    ext x
    simp only [coherentSet, Set.mem_ofPred_eq, ae_iff, hS, Set.preimage_ofPred_eq, hρ]
    refine Iff.of_eq (congrArg (fun s => (volume : Measure (ℝ × ℝ)) s = 0) ?_)
    ext p
    simp only [Set.mem_ofPred_eq, ne_eq]
    exact (not_congr orthProjMatrix_injective.eq_iff).symm
  rw [this]
  exact hmeas (measurableSet_singleton 0)

/-- On the coherence set the essential pull-back is one of the pull-backs, and the pull-backs
agree with it at almost every time. -/
theorem exists_essPullback_eq {x : X} (hx : x ∈ A.coherentSet W) :
    ∀ᵐ u : ℝ, A.pullbackSubspace W x u = A.essPullback W x := by
  have h : ∀ᵐ p ∂(volume : Measure ℝ).prod volume,
      A.pullbackSubspace W x p.1 = A.pullbackSubspace W x p.2 := by
    rw [← Measure.volume_eq_prod]; exact hx
  obtain ⟨s₀, hs₀⟩ := (Measure.ae_ae_of_ae_prod h).exists
  have hess : A.essPullback W x = A.pullbackSubspace W x s₀ := by
    ext v
    rw [mem_essPullback]
    constructor
    · intro hv
      obtain ⟨u, hu, hvu⟩ := (hs₀.and hv).exists
      rw [hu]; exact hvu
    · intro hv
      filter_upwards [hs₀] with u hu
      rw [← hu]; exact hv
  filter_upwards [hs₀] with u hu
  rw [hess, hu]

/-- The projector of the strict regularisation, as an explicit (measurable) expression: on the
coherence set it is the time-average over `[0, 1]` of the pull-back projectors, elsewhere `0`. -/
theorem orthProjMatrix_regularize (x : X) :
    orthProjMatrix (A.regularize W x)
      = (A.coherentSet W).indicator (fun y => Matrix.of fun i j =>
          ∫ u in Set.Icc (0 : ℝ) 1, orthProjMatrix (A.pullbackSubspace W y u) i j) x := by
  by_cases hx : x ∈ A.coherentSet W
  · rw [Set.indicator_of_mem hx, regularize, ite_eq_left hx]
    ext i j
    rw [Matrix.of_apply]
    have hae := exists_essPullback_eq hx
    rw [integral_congr_ae (g := fun _ => orthProjMatrix (A.essPullback W x) i j)
      (ae_restrict_of_ae (hae.mono fun u hu => by simp only [hu]))]
    simp
  · rw [Set.indicator_of_notMem hx, regularize, ite_eq_right hx, orthProjMatrix_bot]

/-- **Measurability of the strict regularisation.** -/
theorem measurableSubspace_regularize
    (hφ : Measurable fun p : ℝ × X => φ p.1 p.2) (hA : Measurable fun p : ℝ × X => A p.1 p.2)
    (hW : MeasurableSubspace W) :
    MeasurableSubspace (A.regularize W) := by
  unfold MeasurableSubspace
  simp only [orthProjMatrix_regularize]
  refine Measurable.indicator ?_ (measurableSet_coherentSet hφ hA hW)
  refine measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j => ?_
  simp only [Matrix.of_apply]
  have hm := measurable_orthProjMatrix_pullbackSubspace hφ hA hW
  have hij : Measurable fun q : X × ℝ => orthProjMatrix (A.pullbackSubspace W q.1 q.2) i j :=
    (measurable_matrix_entry i j).comp hm
  exact (StronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℝ).restrict (Set.Icc 0 1))
    hij.stronglyMeasurable).measurable

/-- **The strict regularisation agrees almost everywhere with the original family**, provided
the original family is equivariant at each fixed time almost everywhere. -/
theorem ae_regularize_eq [SFinite μ]
    (hφ : Measurable fun p : ℝ × X => φ p.1 p.2) (hA : Measurable fun p : ℝ × X => A p.1 p.2)
    (hW : MeasurableSubspace W)
    (heq : ∀ t : ℝ, ∀ᵐ x ∂μ,
      (W x).map (Matrix.toEuclideanCLM (𝕜 := ℝ) (A t x)).toLinearMap = W (φ t x)) :
    ∀ᵐ x ∂μ, A.regularize W x = W x := by
  -- at each fixed time the pull-back is `W` almost everywhere
  have hfix : ∀ u : ℝ, ∀ᵐ x ∂μ,
      orthProjMatrix (A.pullbackSubspace W x u) = orthProjMatrix (W x) := by
    intro u
    filter_upwards [heq u] with x hx
    congr 1
    rw [pullbackSubspace, ← hx]
    refine Submodule.comap_map_eq_of_injective ?_ _
    intro v w hvw
    have := congrArg (Matrix.toEuclideanCLM (𝕜 := ℝ) (A u x)⁻¹) hvw
    simp only [ContinuousLinearMap.coe_coe] at this
    rwa [← toEuclideanCLM_mul_apply, ← toEuclideanCLM_mul_apply,
      Matrix.nonsing_inv_mul _ (Ne.isUnit (A.det_ne_zero u x)), map_one] at this
  have hset : MeasurableSet {q : X × ℝ |
      orthProjMatrix (A.pullbackSubspace W q.1 q.2) = orthProjMatrix (W q.1)} := by
    have hm := measurable_orthProjMatrix_pullbackSubspace hφ hA hW
    have hw : Measurable fun q : X × ℝ => orthProjMatrix (W q.1) := hW.comp measurable_fst
    have : {q : X × ℝ | orthProjMatrix (A.pullbackSubspace W q.1 q.2) = orthProjMatrix (W q.1)}
        = ⋂ i, ⋂ j, {q | orthProjMatrix (A.pullbackSubspace W q.1 q.2) i j
            = orthProjMatrix (W q.1) i j} := by
      ext q
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      exact ⟨fun h i j => by rw [h], fun h => Matrix.ext h⟩
    rw [this]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      measurableSet_eq_fun ((measurable_matrix_entry i j).comp hm)
        ((measurable_matrix_entry i j).comp hw)
  have hxu : ∀ᵐ x ∂μ, ∀ᵐ u : ℝ,
      orthProjMatrix (A.pullbackSubspace W x u) = orthProjMatrix (W x) :=
    (Measure.ae_ae_comm hset).mpr (Eventually.of_forall hfix)
  filter_upwards [hxu] with x hx
  have hx' : ∀ᵐ u : ℝ, A.pullbackSubspace W x u = W x :=
    hx.mono fun u hu => orthProjMatrix_injective hu
  have hcoh : x ∈ A.coherentSet W := by
    have h1 := (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure ℝ))
      (ν := (volume : Measure ℝ))).ae hx'
    have h2 := (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ))
      (ν := (volume : Measure ℝ))).ae hx'
    change ∀ᵐ p : ℝ × ℝ, _
    rw [Measure.volume_eq_prod]
    filter_upwards [h1, h2] with p hp1 hp2
    rw [hp1, hp2]
  rw [regularize, ite_eq_left hcoh]
  obtain ⟨u, hu1, hu2⟩ := ((exists_essPullback_eq hcoh).and hx').exists
  rw [← hu1, hu2]

end FlowCocycle

end Regularize

end ErgodicTheory
