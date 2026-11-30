/-
Copyright (c) 2026 Marcel Morgenstern. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcel Morgenstern
-/
module

public import ErgodicTheory.MultiplicativeErgodic
public import Mathlib.Analysis.InnerProductSpace.EuclideanDist

/-!
# The Oseledets theorem on a finite-dimensional normed space

The multiplicative ergodic theorem `ErgodicTheory.oseledets_filtration` is stated for matrix
cocycles acting on `EuclideanSpace ℝ (Fin d)`. This file transports it to cocycles of continuous
linear maps on an arbitrary finite-dimensional real normed space `E`, with any norm. Hypotheses
and conclusion are invariant under a change of norm, since any two norms on `E` are equivalent.

## Main definitions

* `ErgodicTheory.clmCocycle` — the iterated cocycle `A⁽ⁿ⁾(x) = A(Tⁿ⁻¹x) ∘ ⋯ ∘ A(x)` of a family of
  continuous linear maps.
* `ErgodicTheory.toEuclideanMatrix` — the matrix of a continuous linear endomorphism of `E` in
  the coordinates `toEuclidean : E ≃L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E))`.

## Main results

* `ErgodicTheory.oseledets_filtration_normedSpace` — the Oseledets filtration theorem for an
  invertible cocycle of continuous linear maps on `E` with `log⁺‖A‖, log⁺‖A⁻¹‖ ∈ L¹(μ)`.
-/

@[expose] public section

open MeasureTheory Filter Topology Module
open scoped Matrix.Norms.L2Operator

namespace ErgodicTheory

variable {X : Type*} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The iterated cocycle of a family `A : X → E →L[ℝ] E` of continuous linear maps over `T`, newest
factor on the left: `clmCocycle A T 0 x = 1`,
`clmCocycle A T (n + 1) x = clmCocycle A T n (T x) * A x`. -/
def clmCocycle (A : X → E →L[ℝ] E) (T : X → X) : ℕ → X → E →L[ℝ] E
  | 0, _ => 1
  | n + 1, x => clmCocycle A T n (T x) * A x

@[simp]
theorem clmCocycle_zero (A : X → E →L[ℝ] E) (T : X → X) (x : X) : clmCocycle A T 0 x = 1 := rfl

theorem clmCocycle_succ (A : X → E →L[ℝ] E) (T : X → X) (n : ℕ) (x : X) :
    clmCocycle A T (n + 1) x = clmCocycle A T n (T x) * A x := rfl

/-- `log⁺` of a matrix family dominated in norm by a multiple of a family of continuous linear
maps with integrable `log⁺‖·‖` is integrable. -/
theorem integrableLogNorm_of_norm_le_mul [MeasurableSpace X] {μ : Measure X} {d : ℕ}
    {M : X → Matrix (Fin d) (Fin d) ℝ}
    (hM : Measurable M) {B : X → E →L[ℝ] E} {C : ℝ} (hC : ∀ x, ‖M x‖ ≤ C * ‖B x‖)
    (hint : Integrable (fun x => Real.posLog ‖B x‖) μ) [IsFiniteMeasure μ] :
    IntegrableLogNorm M μ := by
  have hmeas : Measurable fun x => Real.posLog ‖M x‖ := by
    have h : (fun x => Real.posLog ‖M x‖) = fun x => max 0 (Real.log ‖M x‖) :=
      funext fun x => Real.posLog_apply
    rw [h]
    exact measurable_const.max (Real.measurable_log.comp (measurable_l2_opNorm.comp hM))
  refine Integrable.mono' (g := fun x => Real.posLog C + Real.posLog ‖B x‖)
    ((integrable_const _).add hint) hmeas.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg Real.posLog_nonneg]
  exact (Real.posLog_le_posLog (by linarith [norm_nonneg (M x)]) (hC x)).trans Real.posLog_mul

variable [FiniteDimensional ℝ E]

/-- The matrix of a continuous linear endomorphism of `E` in the coordinates `toEuclidean`, as a
monoid homomorphism. -/
noncomputable def toEuclideanMatrix :
    (E →L[ℝ] E) →* Matrix (Fin (finrank ℝ E)) (Fin (finrank ℝ E)) ℝ where
  toFun L := (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin (finrank ℝ E))).symm
    ((toEuclidean : E ≃L[ℝ] _).toContinuousLinearMap ∘L L ∘L
      (toEuclidean : E ≃L[ℝ] _).symm.toContinuousLinearMap)
  map_one' := by
    rw [← map_one (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin (finrank ℝ E))).symm]
    congr 1
    ext v
    simp
  map_mul' L L' := by
    rw [← map_mul]
    congr 1
    ext v
    simp

/-- The matrix `toEuclideanMatrix L` acts as `L` in the coordinates `toEuclidean`. -/
theorem toEuclideanCLM_toEuclideanMatrix (L : E →L[ℝ] E) (v : E) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (toEuclideanMatrix L) (toEuclidean v) = toEuclidean (L v) := by
  simp [toEuclideanMatrix]

/-- The operator norm of `toEuclideanMatrix L` is bounded by a multiple of `‖L‖`. -/
theorem norm_toEuclideanMatrix_le (L : E →L[ℝ] E) :
    ‖toEuclideanMatrix L‖ ≤
      ‖(toEuclidean : E ≃L[ℝ] _).toContinuousLinearMap‖ *
        ‖(toEuclidean : E ≃L[ℝ] _).symm.toContinuousLinearMap‖ * ‖L‖ := by
  rw [Matrix.cstar_norm_def]
  simp only [toEuclideanMatrix, MonoidHom.coe_mk, OneHom.coe_mk, StarAlgEquiv.apply_symm_apply]
  set e : E ≃L[ℝ] _ := toEuclidean
  calc _ ≤ ‖e.toContinuousLinearMap‖ * ‖L ∘L e.symm.toContinuousLinearMap‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖e.toContinuousLinearMap‖ * (‖L‖ * ‖e.symm.toContinuousLinearMap‖) := by
      gcongr
      exact ContinuousLinearMap.opNorm_comp_le _ _
    _ = _ := by ring

/-- The matrix cocycle of `toEuclideanMatrix ∘ A` is the matrix of the cocycle of `A`. -/
theorem cocycle_toEuclideanMatrix (A : X → E →L[ℝ] E) (T : X → X) (n : ℕ) (x : X) :
    cocycle (fun y => toEuclideanMatrix (A y)) T n x = toEuclideanMatrix (clmCocycle A T n x) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih => rw [cocycle_succ, clmCocycle_succ, map_mul, ih]

/-- The inverse of the matrix of an invertible map is the matrix of its inverse. -/
theorem inv_toEuclideanMatrix {L : E →L[ℝ] E} (hL : IsUnit L) :
    (toEuclideanMatrix L)⁻¹ = toEuclideanMatrix (Ring.inverse L) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [← map_mul, Ring.mul_inverse_cancel _ hL, map_one]

/-- The logarithms of `‖toEuclidean v‖` and `‖v‖` differ by a bounded amount. -/
theorem abs_log_norm_toEuclidean_sub_le (v : E) :
    |Real.log ‖(toEuclidean : E ≃L[ℝ] _) v‖ - Real.log ‖v‖| ≤
      |Real.log ‖(toEuclidean : E ≃L[ℝ] _).toContinuousLinearMap‖| +
        |Real.log ‖(toEuclidean : E ≃L[ℝ] _).symm.toContinuousLinearMap‖| := by
  set e : E ≃L[ℝ] _ := toEuclidean
  rcases eq_or_ne v 0 with rfl | hv
  · simp only [map_zero, norm_zero, Real.log_zero, sub_self, abs_zero]
    positivity
  have hv0 : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hev0 : 0 < ‖e v‖ := norm_pos_iff.2 (e.map_ne_zero_iff.2 hv)
  have h1 : ‖e v‖ ≤ ‖e.toContinuousLinearMap‖ * ‖v‖ := e.toContinuousLinearMap.le_opNorm v
  have h2 : ‖v‖ ≤ ‖e.symm.toContinuousLinearMap‖ * ‖e v‖ := by
    simpa using e.symm.toContinuousLinearMap.le_opNorm (e v)
  have he0 : 0 < ‖e.toContinuousLinearMap‖ := by
    by_contra h
    have : ‖e.toContinuousLinearMap‖ = 0 := le_antisymm (not_lt.1 h) (norm_nonneg _)
    rw [this, zero_mul] at h1
    exact absurd h1 (not_le.2 hev0)
  have hes0 : 0 < ‖e.symm.toContinuousLinearMap‖ := by
    by_contra h
    have : ‖e.symm.toContinuousLinearMap‖ = 0 := le_antisymm (not_lt.1 h) (norm_nonneg _)
    rw [this, zero_mul] at h2
    exact absurd h2 (not_le.2 hv0)
  have l1 : Real.log ‖e v‖ ≤ Real.log ‖e.toContinuousLinearMap‖ + Real.log ‖v‖ := by
    rw [← Real.log_mul he0.ne' hv0.ne']
    exact Real.log_le_log hev0 h1
  have l2 : Real.log ‖v‖ ≤ Real.log ‖e.symm.toContinuousLinearMap‖ + Real.log ‖e v‖ := by
    rw [← Real.log_mul hes0.ne' hev0.ne']
    exact Real.log_le_log hv0 h2
  have a1 := abs_nonneg (Real.log ‖e.toContinuousLinearMap‖)
  have a2 := abs_nonneg (Real.log ‖e.symm.toContinuousLinearMap‖)
  have a3 := le_abs_self (Real.log ‖e.toContinuousLinearMap‖)
  have a4 := le_abs_self (Real.log ‖e.symm.toContinuousLinearMap‖)
  rw [abs_le]
  constructor <;> linarith

/-- The entries of `toEuclideanMatrix L`. -/
theorem toEuclideanMatrix_apply (L : E →L[ℝ] E) (i j : Fin (finrank ℝ E)) :
    toEuclideanMatrix L i j =
      WithLp.ofLp ((toEuclidean : E ≃L[ℝ] _)
        (L ((toEuclidean : E ≃L[ℝ] _).symm (EuclideanSpace.single j (1 : ℝ))))) i := by
  have hcol : WithLp.ofLp (Matrix.toEuclideanCLM (𝕜 := ℝ) (toEuclideanMatrix L)
      (EuclideanSpace.single j (1 : ℝ))) = (toEuclideanMatrix L).col j := by
    rw [Matrix.ofLp_toEuclideanCLM]
    simp only [PiLp.ofLp_single, Matrix.mulVec_single_one]
  have h := toEuclideanCLM_toEuclideanMatrix L
    ((toEuclidean : E ≃L[ℝ] _).symm (EuclideanSpace.single j (1 : ℝ)))
  rw [ContinuousLinearEquiv.apply_symm_apply] at h
  rw [← h, hcol, Matrix.col_apply]

section Measurable

variable [MeasurableSpace X] [MeasurableSpace E] [BorelSpace E]

/-- If `x ↦ A x v` is measurable for every `v`, the matrix family `x ↦ toEuclideanMatrix (A x)` is
measurable. -/
theorem measurable_toEuclideanMatrix {A : X → E →L[ℝ] E}
    (hA : ∀ v : E, Measurable fun x => A x v) :
    Measurable fun x => toEuclideanMatrix (A x) := by
  refine measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j => ?_
  simp only [toEuclideanMatrix_apply]
  have hc : Continuous fun w : E => WithLp.ofLp ((toEuclidean : E ≃L[ℝ] _) w) i :=
    (PiLp.continuous_apply (β := fun _ : Fin (finrank ℝ E) => ℝ) 2 i).comp
      (toEuclidean : E ≃L[ℝ] _).continuous
  exact hc.measurable.comp (hA _)

end Measurable

/-- Membership of a fixed vector in a measurable family of subspaces is a measurable condition. -/
theorem MeasurableSubspace.measurableSet_mem [MeasurableSpace X] {d : ℕ}
    {W : X → Submodule ℝ (EuclideanSpace ℝ (Fin d))} (hW : MeasurableSubspace W)
    (u : EuclideanSpace ℝ (Fin d)) : MeasurableSet {x | u ∈ W x} := by
  have hset : {x | u ∈ W x} =
      ⋂ i, {x | ∑ j, orthProjMatrix (W x) i j * WithLp.ofLp u j = WithLp.ofLp u i} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    rw [← Submodule.starProjection_eq_self_iff]
    have hP : Matrix.toEuclideanCLM (𝕜 := ℝ) (orthProjMatrix (W x)) = (W x).starProjection :=
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d)).apply_symm_apply _
    rw [← hP]
    constructor
    · intro h i
      have := congrArg (fun w : EuclideanSpace ℝ (Fin d) => WithLp.ofLp w i) h
      simpa only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct] using this
    · intro h
      refine WithLp.ofLp_injective 2 (funext fun i => ?_)
      simpa only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct] using h i
  rw [hset]
  refine MeasurableSet.iInter fun i => ?_
  have hm : Measurable fun x => ∑ j, orthProjMatrix (W x) i j * WithLp.ofLp u j :=
    Finset.measurable_sum _ fun j _ =>
      ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hW)).mul_const _
  exact hm (measurableSet_singleton _)

section Main

variable [MeasurableSpace X] [MeasurableSpace E] [BorelSpace E] {μ : Measure X}

variable [IsProbabilityMeasure μ] {T : X → X}

/-- **Oseledets multiplicative ergodic theorem on a finite-dimensional normed space.**

Let `μ` be a probability measure, `T : X → X` ergodic, and `A : X → E →L[ℝ] E` a family of
invertible continuous linear maps of a finite-dimensional real normed space `E` such that
`x ↦ A x v` is measurable for every `v` and `log⁺‖A‖, log⁺‖A⁻¹‖ ∈ L¹(μ)`. Then there are Lyapunov
exponents `lam 0 > ⋯ > lam (k - 1)` and a family of subspaces `V i x` of `E`, measurable in the
sense that their images under `toEuclidean` form a `MeasurableSubspace` (in particular
`{x | v ∈ V i x}` is measurable for every `v`), forming `μ`-a.e. a strictly decreasing
`A`-equivariant flag `⊤ = V 0 ⊋ ⋯ ⊋ V k = ⊥` along which `(1/n) log ‖A⁽ⁿ⁾(x) v‖ → lam i` for
every `v ∈ V i x ∖ V (i + 1) x`. -/
theorem oseledets_filtration_normedSpace (hT : Ergodic T μ) (A : X → E →L[ℝ] E)
    (hA : ∀ x, IsUnit (A x)) (hAmeas : ∀ v : E, Measurable fun x => A x v)
    (hint : Integrable (fun x => Real.posLog ‖A x‖) μ)
    (hint' : Integrable (fun x => Real.posLog ‖Ring.inverse (A x)‖) μ) :
    ∃ (k : ℕ) (lam : Fin k → ℝ) (V : Fin (k + 1) → X → Submodule ℝ E),
      StrictAnti lam ∧
      (∀ i, MeasurableSubspace fun x =>
        (V i x).map (toEuclidean : E ≃L[ℝ] _).toLinearEquiv.toLinearMap) ∧
      (∀ i (v : E), MeasurableSet {x | v ∈ V i x}) ∧
      ∀ᵐ x ∂μ,
        V 0 x = ⊤ ∧ V (Fin.last k) x = ⊥ ∧
        (∀ i : Fin k, V i.succ x < V i.castSucc x) ∧
        (∀ i : Fin (k + 1), Submodule.map (A x).toLinearMap (V i x) = V i (T x)) ∧
        ∀ i : Fin k, ∀ v ∈ V i.castSucc x, v ∉ V i.succ x →
          Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * Real.log ‖clmCocycle A T n x v‖) atTop
            (𝓝 (lam i)) := by
  set e : E ≃L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E)) := toEuclidean with he
  set M : X → Matrix (Fin (finrank ℝ E)) (Fin (finrank ℝ E)) ℝ :=
    fun x => toEuclideanMatrix (A x) with hM
  have hMmeas : Measurable M := measurable_toEuclideanMatrix hAmeas
  have hMdet : ∀ x, (M x).det ≠ 0 := fun x =>
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp ((hA x).map toEuclideanMatrix))
  have hMint : IntegrableLogNorm M μ :=
    integrableLogNorm_of_norm_le_mul hMmeas (fun x => norm_toEuclideanMatrix_le (A x)) hint
  have hMint' : IntegrableLogNorm (fun x => (M x)⁻¹) μ := by
    refine integrableLogNorm_of_norm_le_mul (measurable_inv_matrix.comp hMmeas)
      (C := ‖e.toContinuousLinearMap‖ * ‖e.symm.toContinuousLinearMap‖) (fun x => ?_) hint'
    rw [hM, inv_toEuclideanMatrix (hA x)]
    exact norm_toEuclideanMatrix_le _
  obtain ⟨k, lam, V', hlam, hV'meas, hV'⟩ := oseledets_filtration hT M hMdet hMmeas hMint hMint'
  let φ : Submodule ℝ (EuclideanSpace ℝ (Fin (finrank ℝ E))) ≃o Submodule ℝ E :=
    Submodule.orderIsoMapComap e.symm.toLinearEquiv
  have hφ : ∀ (W : Submodule ℝ (EuclideanSpace ℝ (Fin (finrank ℝ E)))) (v : E),
      v ∈ φ W ↔ e v ∈ W := fun W v => by
    change v ∈ W.map (e.symm.toLinearEquiv : EuclideanSpace ℝ (Fin (finrank ℝ E)) →ₗ[ℝ] E) ↔
      e v ∈ W
    rw [Submodule.mem_map_equiv]
    rfl
  have hmap : ∀ W : Submodule ℝ (EuclideanSpace ℝ (Fin (finrank ℝ E))),
      (φ W).map e.toLinearEquiv.toLinearMap = W := fun W => by
    ext w
    simp only [Submodule.mem_map, hφ]
    exact ⟨fun ⟨v, hv, hvw⟩ => hvw ▸ hv, fun hw => ⟨e.symm w, by simpa using hw, by simp⟩⟩
  refine ⟨k, lam, fun i x => φ (V' i x), hlam, fun i => ?_, fun i v => ?_, ?_⟩
  · simp only [hmap]
    exact hV'meas i
  · simp only [hφ]
    exact (hV'meas i).measurableSet_mem (e v)
  filter_upwards [hV'] with x ⟨htop, hbot, hstrict, hequiv, hgrow⟩
  refine ⟨by rw [htop, OrderIso.map_top], by rw [hbot, OrderIso.map_bot],
    fun i => φ.strictMono (hstrict i),
    fun i => ?_, fun i v hv hv' => ?_⟩
  · ext w
    simp only [hφ, Submodule.mem_map, ← hequiv i]
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨e v, hv, toEuclideanCLM_toEuclideanMatrix (A x) v⟩
    · rintro ⟨u, hu, huw⟩
      refine ⟨e.symm u, by simpa using hu, e.injective ?_⟩
      rw [← huw]
      have h := (toEuclideanCLM_toEuclideanMatrix (A x) (e.symm u)).symm
      rwa [← he, ContinuousLinearEquiv.apply_symm_apply] at h
  · have h := hgrow i (e v) ((hφ _ v).1 hv) (fun h => hv' ((hφ _ v).2 h))
    have hcoc : ∀ n : ℕ, Matrix.toEuclideanCLM (𝕜 := ℝ) (cocycle M T n x) (e v)
        = e (clmCocycle A T n x v) := fun n => by
      rw [hM, cocycle_toEuclideanMatrix]
      exact toEuclideanCLM_toEuclideanMatrix _ v
    simp only [hcoc] at h
    set C := |Real.log ‖e.toContinuousLinearMap‖| + |Real.log ‖e.symm.toContinuousLinearMap‖|
    have hdiff : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ *
        (Real.log ‖e (clmCocycle A T n x v)‖ - Real.log ‖clmCocycle A T n x v‖)) atTop (𝓝 0) := by
      refine squeeze_zero_norm (a := fun n : ℕ => (n : ℝ)⁻¹ * C) (fun n => ?_) ?_
      · rw [norm_mul, Real.norm_of_nonneg (inv_nonneg.2 n.cast_nonneg), Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (abs_log_norm_toEuclidean_sub_le _)
          (inv_nonneg.2 n.cast_nonneg)
      · simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const C
    have := h.sub hdiff
    simp only [sub_zero, ← mul_sub, sub_sub_cancel] at this
    exact this

end Main

end ErgodicTheory
