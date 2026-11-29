/-
Copyright (c) 2026 Marcel Morgenstern. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcel Morgenstern
-/
module

public import ErgodicTheory.Entropy.Ruelle.GridPartition
public import ErgodicTheory.Entropy.Ruelle.TransitionCount
public import ErgodicTheory.Entropy.Ruelle.SharpCovering
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# The local counting estimate of Ruelle's inequality

Let `S` be a `C¹` self-map of `EuclideanSpace ℝ (Fin d)` and `K` a compact set. This file proves
the geometric estimate in Ruelle's inequality: for every sufficiently fine dyadic grid partition
`gridPartition μ k` and every grid cube `Q` meeting `K`, the number of grid cells that `S` maps a
positive-measure part of `Q ∩ K` into is bounded by

`(1 + (12 d)ᵈ) · ∏ᵢ max(1, σᵢ(D_{x₀}S))`

at *every* point `x₀ ∈ Q ∩ K`, where `σᵢ` are the singular values of the derivative.

The proof is the classical one (Mañé, Lemma IV.12.5; Katok–Hasselblatt, S.2.13):

* **uniform Taylor estimate** (`exists_uniform_taylor`): on a compact set, `S` is uniformly
  approximated by its derivative, `‖S y - S x - DₓS (y - x)‖ ≤ η ‖y - x‖` for `‖y - x‖ ≤ δ`;
* so `S (Q ∩ K)` lies in a translate of the `ρ`-thickening of the ellipsoid `DS (B(0, ρ))`,
  `ρ = d · 2⁻ᵏ` the cube diameter;
* every grid cube meeting that set lies in the `2ρ`-thickening, whose volume is at most
  `(6ρ)ᵈ ∏ᵢ max(1, σᵢ) · vol(B(0,1))` by the anisotropic volume bound
  `volume_cthickening_image_closedBall_le_volProd` (SVD ellipsoid domination);
* the grid cubes are disjoint and each contains a ball of radius `2⁻ᵏ/2`, so the number of such
  cubes is at most `(12 d)ᵈ ∏ᵢ max(1, σᵢ)`; the cell outside the grid box contributes one more.

## Main results

* `ErgodicTheory.exists_uniform_taylor`: uniform first-order Taylor estimate on a compact set.
* `ErgodicTheory.volume_cthickening_image_closedBall_le_sixPow`: the anisotropic volume bound.
* `ErgodicTheory.card_gridCells_meeting_le`: the cube-counting estimate.
* `ErgodicTheory.transitionCount_gridPartition_le`: the local counting estimate.
-/

@[expose] public section

open MeasureTheory Filter Topology Metric
open scoped ENNReal

namespace ErgodicTheory

variable {d : ℕ}

/-- The positive-part singular-value product `∏ᵢ max(1, σᵢ(L))` of a linear self-map of
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def linVolProd (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∏ i ∈ Finset.range d, max 1 (L.singularValues i)

lemma one_le_linVolProd (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) :
    1 ≤ linVolProd L :=
  Finset.one_le_prod₀ fun _ _ => le_max_left _ _

/-! ## Uniform Taylor estimate -/

/-- **Uniform first-order Taylor estimate on a compact set.** For a `C¹` map `S` and a compact
set `K`, for every `η > 0` there is `δ > 0` with
`‖S y - S x - DₓS (y - x)‖ ≤ η ‖y - x‖` whenever `x ∈ K` and `dist y x ≤ δ`. -/
theorem exists_uniform_taylor {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] {S : E → F} (hS : ContDiff ℝ 1 S)
    {K : Set E} (hK : IsCompact K) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ x ∈ K, ∀ y, dist y x ≤ δ →
      ‖S y - S x - fderiv ℝ S x (y - x)‖ ≤ η * ‖y - x‖ := by
  have hK1 : IsCompact (cthickening 1 K) := hK.cthickening
  have hcont : Continuous (fderiv ℝ S) := hS.continuous_fderiv one_ne_zero
  obtain ⟨δ0, hδ0, hunif⟩ := Metric.uniformContinuousOn_iff.1
    (hK1.uniformContinuousOn_of_continuous hcont.continuousOn) η hη
  refine ⟨min 1 (δ0 / 2), lt_min one_pos (half_pos hδ0), fun x hx y hy => ?_⟩
  have hxK1 : x ∈ cthickening 1 K := self_subset_cthickening K hx
  have hdiff : Differentiable ℝ S := hS.differentiable one_ne_zero
  refine (convex_closedBall x (min 1 (δ0 / 2))).norm_image_sub_le_of_norm_fderiv_le'
    (fun z _ => hdiff z) (fun z hz => ?_) (mem_closedBall_self (by positivity)) hy
  rw [mem_closedBall] at hz
  have hzK1 : z ∈ cthickening 1 K :=
    mem_cthickening_of_dist_le z x 1 K hx (hz.trans (min_le_left _ _))
  have hlt : dist z x < δ0 := hz.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδ0))
  have := hunif z hzK1 x hxK1 hlt
  rw [dist_eq_norm] at this
  exact this.le

/-! ## The anisotropic volume bound and the cube count -/

/-- **Anisotropic volume bound.** For a linear map `L`, `ρ > 0` and `0 < δ ≤ 2ρ`,
`vol(cthickening δ (L (B(0, ρ)))) ≤ (6ρ)ᵈ ∏ᵢ max(1, σᵢ(L)) · vol(B(0,1))`. -/
theorem volume_cthickening_image_closedBall_le_sixPow [NeZero d]
    (L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) {ρ δ : ℝ} (hρ : 0 < ρ)
    (hδ : 0 < δ) (hδρ : δ ≤ 2 * ρ) :
    volume (cthickening δ (L '' closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ))
      ≤ ENNReal.ofReal ((6 * ρ) ^ d *
          linVolProd (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))) *
          volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  classical
  obtain ⟨b, c, σ, hσnn, hLb, _hsq, hsv⟩ :=
    svd_exists (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
      (finrank_euclideanSpace_fin)
  refine (volume_cthickening_image_closedBall_le_volProd L hρ hδ b c σ hσnn hLb).trans ?_
  gcongr
  have hconv : linVolProd (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
      = ∏ i : Fin d, max 1 (σ i) := by
    rw [linVolProd, ← Fin.prod_univ_eq_prod_range (fun i => max 1 (LinearMap.singularValues
      (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) i)) d]
    exact Finset.prod_congr rfl fun i _ => by rw [hsv i]
  rw [hconv, show (6 * ρ) ^ d = ∏ _i : Fin d, (6 * ρ) by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin], ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun i _ => by have := hσnn i; positivity) fun i _ => ?_
  have h1 := le_max_left 1 (σ i)
  have h2 := le_max_right 1 (σ i)
  nlinarith

/-- **Counting disjoint cubes by volume.** If the cubes `gridCell k (some v)`, `v ∈ s`, all lie in
`U`, then `#s · (2⁻ᵏ/2)ᵈ · vol(B(0,1)) ≤ vol(U)`. -/
lemma card_mul_volume_le_of_gridCells_subset [NeZero d] (k : ℕ)
    (s : Finset (Fin d → Fin (2 * 4 ^ k)))
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : ∀ v ∈ s, gridCell k (some v) ⊆ U) :
    (s.card : ℝ≥0∞) * (ENNReal.ofReal ((((2 : ℝ) ^ k)⁻¹ / 2) ^ d) *
      volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1)) ≤ volume U := by
  classical
  have hball : ∀ v : Fin d → Fin (2 * 4 ^ k), ENNReal.ofReal ((((2 : ℝ) ^ k)⁻¹ / 2) ^ d) *
      volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1) ≤ volume (gridCell k (some v)) := by
    intro v
    obtain ⟨c, hc⟩ := exists_ball_subset_gridCell k v
    have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
      Module.nontrivial_of_finrank_pos (R := ℝ)
        (by rw [finrank_euclideanSpace_fin]; exact Nat.pos_of_ne_zero (NeZero.ne d))
    refine le_trans (le_of_eq ?_) (measure_mono hc)
    rw [eq_comm, Measure.addHaar_ball volume c (by positivity), finrank_euclideanSpace_fin]
  calc (s.card : ℝ≥0∞) * (ENNReal.ofReal ((((2 : ℝ) ^ k)⁻¹ / 2) ^ d) *
        volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1))
      = ∑ _v ∈ s, ENNReal.ofReal ((((2 : ℝ) ^ k)⁻¹ / 2) ^ d) *
          volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ v ∈ s, volume (gridCell k (some v)) := Finset.sum_le_sum fun v _ => hball v
    _ = volume (⋃ v ∈ s, gridCell k (some v)) := by
        refine (measure_biUnion_finset (fun v _ w _ hvw => ?_)
          (fun v _ => measurableSet_gridCell k _)).symm
        refine Set.disjoint_left.2 fun x hx hx' => hvw ?_
        exact Option.some_injective _ (hx.symm.trans hx')
    _ ≤ volume U := measure_mono (Set.iUnion₂_subset hU)

open Classical in
/-- **The cube-counting estimate.** Let `ρ = d · 2⁻ᵏ` and let `A` be a set every point of which
is within `ρ` of `p + L z` for some `‖z‖ ≤ ρ`. Then at most `(12 d)ᵈ ∏ᵢ max(1, σᵢ(L))` grid cubes
of scale `2⁻ᵏ` meet `A`. -/
theorem card_gridCells_meeting_le [NeZero d] (k : ℕ)
    (L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) (p : EuclideanSpace ℝ (Fin d))
    (A : Set (EuclideanSpace ℝ (Fin d)))
    (hA : ∀ y ∈ A, ∃ z, ‖z‖ ≤ d * ((2 : ℝ) ^ k)⁻¹ ∧ ‖y - p - L z‖ ≤ d * ((2 : ℝ) ^ k)⁻¹) :
    ((Finset.univ.filter fun v : Fin d → Fin (2 * 4 ^ k) =>
        (gridCell k (some v) ∩ A).Nonempty).card : ℝ)
      ≤ (12 * d) ^ d *
          linVolProd (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) := by
  classical
  set r : ℝ := ((2 : ℝ) ^ k)⁻¹ with hr
  set ρ : ℝ := d * r with hρ
  have hr0 : 0 < r := by positivity
  have hd0 : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have hρ0 : 0 < ρ := by positivity
  set s := Finset.univ.filter fun v : Fin d → Fin (2 * 4 ^ k) => (gridCell k (some v) ∩ A).Nonempty
  set C := cthickening (2 * ρ) (L '' closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ)
  set U := (fun w => w + -p) ⁻¹' C
  -- Every counted cube lies in `U`.
  have hU : ∀ v ∈ s, gridCell k (some v) ⊆ U := by
    intro v hv w hw
    obtain ⟨y, hyc, hyA⟩ := (Finset.mem_filter.1 hv).2
    obtain ⟨z, hz, hyz⟩ := hA y hyA
    have hwy : dist w y ≤ ρ := dist_le_of_mem_gridCell hw hyc
    change w + -p ∈ C
    refine mem_cthickening_of_dist_le (w + -p) (L z) (2 * ρ) _
      ⟨z, mem_closedBall_zero_iff.2 hz, rfl⟩ ?_
    rw [dist_eq_norm]
    calc ‖w + -p - L z‖ = ‖(w - y) + (y - p - L z)‖ := by congr 1; abel
      _ ≤ ‖w - y‖ + ‖y - p - L z‖ := norm_add_le _ _
      _ ≤ ρ + ρ := by rw [← dist_eq_norm]; exact add_le_add hwy hyz
      _ = 2 * ρ := by ring
  have hcount := card_mul_volume_le_of_gridCells_subset k s hU
  have hvolU : volume U = volume C := measure_preimage_add_right _ _ _
  have hvolC := volume_cthickening_image_closedBall_le_sixPow L hρ0 (by positivity) le_rfl
  rw [hvolU] at hcount
  have hB0 : volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1) ≠ 0 :=
    (measure_ball_pos volume 0 one_pos).ne'
  have hBtop : volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1) ≠ ⊤ := measure_ball_lt_top.ne
  have hle := hcount.trans hvolC
  rw [← mul_assoc] at hle
  have hle' := (ENNReal.mul_le_mul_iff_left hB0 hBtop).1 hle
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hle'
  have hreal := (ENNReal.ofReal_le_ofReal_iff (by
    have := one_le_linVolProd (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    positivity)).1 hle'
  -- Divide by `(r/2)ᵈ`: `(6ρ)ᵈ / (r/2)ᵈ = (12 d)ᵈ`.
  have hpow : (6 * ρ) ^ d = (12 * d) ^ d * (r / 2) ^ d := by
    rw [← mul_pow]; congr 1; rw [hρ]; ring
  rw [hpow, mul_assoc, mul_comm ((r / 2) ^ d), ← mul_assoc] at hreal
  exact le_of_mul_le_mul_right hreal (by positivity)

/-! ## The local counting estimate -/

/-- The cardinality of a filter over `Option ι` is at most one more than that of its restriction to
`some`. -/
lemma card_filter_option_le {ι : Type*} [Fintype ι] (p : Option ι → Prop) [DecidablePred p] :
    (Finset.univ.filter p).card ≤ 1 + (Finset.univ.filter fun v => p (some v)).card := by
  classical
  calc (Finset.univ.filter p).card
      ≤ (insert none ((Finset.univ.filter fun v => p (some v)).map Function.Embedding.some)).card :=
        Finset.card_le_card fun c hc => by
          cases c with
          | none => exact Finset.mem_insert_self _ _
          | some v =>
            refine Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ ?_)
            simpa using hc
    _ ≤ 1 + (Finset.univ.filter fun v => p (some v)).card := by
        rw [add_comm]; exact (Finset.card_insert_le _ _).trans (by rw [Finset.card_map])

/-- **The local counting estimate.** Let `S` be `C¹`, `K` compact with `μ Kᶜ = 0`. For all
sufficiently fine grids, every grid cell `c` and every `x₀ ∈ c ∩ K`, the one-step transition count
of the cell is at most `(1 + (12 d)ᵈ) · ∏ᵢ max(1, σᵢ(D_{x₀}S))`. -/
theorem transitionCount_gridPartition_le [NeZero d] {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {S : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hS : ContDiff ℝ 1 S)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) (hμK : μ Kᶜ = 0) :
    ∀ᶠ k : ℕ in atTop, ∀ c, ∀ x₀ ∈ gridCell k c ∩ K,
      (Entropy.transitionCount (T := S) (gridPartition μ k) c : ℝ)
        ≤ (1 + (12 * d) ^ d) *
          linVolProd (fderiv ℝ S x₀ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) := by
  classical
  obtain ⟨δ, hδ, htaylor⟩ := exists_uniform_taylor hS hK one_pos
  have hsmall : ∀ᶠ k : ℕ in atTop, (d : ℝ) * ((2 : ℝ) ^ k)⁻¹ ≤ δ := by
    have hlim : Tendsto (fun k : ℕ => (d : ℝ) * ((2 : ℝ) ^ k)⁻¹) atTop (𝓝 ((d : ℝ) * 0)) :=
      (tendsto_inv_atTop_zero.comp
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))).const_mul _
    rw [mul_zero] at hlim
    exact hlim.eventually (eventually_le_nhds hδ)
  filter_upwards [hsmall, eventually_inGridBox_of_isBounded hK.isBounded] with k hk hbox
    c x₀ hx₀
  -- The cell containing a point of `K` is a cube.
  obtain ⟨v, rfl⟩ : ∃ v, c = some v := by
    cases c with
    | none => exact absurd (gridCode_none_iff.1 hx₀.1) (not_not.2 (hbox x₀ hx₀.2))
    | some v => exact ⟨v, rfl⟩
  set L := fderiv ℝ S x₀
  set ρ : ℝ := d * ((2 : ℝ) ^ k)⁻¹
  have hV := one_le_linVolProd (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
  -- Positive-measure transitions into a cube hit `S (Q ∩ K)`.
  have hsub : (Finset.univ.filter fun v' : Fin d → Fin (2 * 4 ^ k) =>
        μ (gridCell k (some v) ∩ S ⁻¹' gridCell k (some v')) ≠ 0)
      ⊆ Finset.univ.filter fun v' : Fin d → Fin (2 * 4 ^ k) =>
        (gridCell k (some v') ∩ S '' (gridCell k (some v) ∩ K)).Nonempty := by
    intro v' hv'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv' ⊢
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    refine hv' (measure_mono_null (fun x hx => ?_) hμK)
    intro hxK
    have : S x ∈ gridCell k (some v') ∩ S '' (gridCell k (some v) ∩ K) :=
      ⟨hx.2, x, ⟨hx.1, hxK⟩, rfl⟩
    rw [hempty] at this
    exact this
  have hcount := card_gridCells_meeting_le k L (S x₀) (S '' (gridCell k (some v) ∩ K)) (by
    rintro _ ⟨x, ⟨hxc, hxK⟩, rfl⟩
    have hdist : dist x x₀ ≤ ρ := dist_le_of_mem_gridCell hxc hx₀.1
    refine ⟨x - x₀, by rw [← dist_eq_norm]; exact hdist, ?_⟩
    calc ‖S x - S x₀ - L (x - x₀)‖ ≤ 1 * ‖x - x₀‖ := htaylor x₀ hx₀.2 x (hdist.trans hk)
      _ ≤ ρ := by rw [one_mul, ← dist_eq_norm]; exact hdist)
  have hcard := card_filter_option_le
    (fun c' => μ (gridCell k (some v) ∩ S ⁻¹' gridCell k c') ≠ 0)
  calc (Entropy.transitionCount (T := S) (gridPartition μ k) (some v) : ℝ)
      ≤ 1 + ((Finset.univ.filter fun v' : Fin d → Fin (2 * 4 ^ k) =>
          μ (gridCell k (some v) ∩ S ⁻¹' gridCell k (some v')) ≠ 0).card : ℝ) := by
        rw [Entropy.transitionCount]
        exact_mod_cast hcard
    _ ≤ 1 + (12 * d) ^ d *
          linVolProd (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) := by
        gcongr
        exact (Nat.cast_le.2 (Finset.card_le_card hsub)).trans hcount
    _ ≤ (1 + (12 * d) ^ d) *
          linVolProd (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) := by
        nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ 12 * d) d]

end ErgodicTheory
