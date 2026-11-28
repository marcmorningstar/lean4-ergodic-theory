/-
Copyright (c) 2026 Marcel Morgenstern. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcel Morgenstern
-/
import ErgodicTheory.Lyapunov.Extensions.SingularGraded
import Mathlib.Analysis.Matrix.MeasurableSpace

/-!
# The slow spaces of a singular cocycle: limits, growth and identification

For a possibly-singular cocycle with per-index exponents `λⱼ ∈ [−∞, ∞)`, this file studies, at a
cut `c > 0` with `log c` different from every exponent, the limit `P(c)` of the band projectors
(`ErgodicTheory.singularLimitProjector`) and its slow space `ker P(c)`:

* `ErgodicTheory.le_liminf_growthTermE_of_limit_fast` — a vector with `P(c) v ≠ 0` grows at least
  at the smallest exponent above `log c`;
* `ErgodicTheory.mem_range_one_sub_singularLimitProjector_iff` — the slow space is exactly the
  sublevel `{v | λ̄(v) ≤ log c}` of the growth function `ErgodicTheory.lambdaBarE`;
* `ErgodicTheory.trace_singularLimitProjector` — the rank of `P(c)` is the number of exponents above
  `log c`.

No invertibility of the generator is used.

## Main definitions

* `ErgodicTheory.singularLimitProjector` — the limit of the band projectors at a cut (`0` where
  they diverge), a measurable family of orthogonal projectors.
-/

open MeasureTheory Filter Topology Matrix
open scoped Matrix.Norms.L2Operator RealInnerProductSpace

noncomputable section

namespace ErgodicTheory

variable {X : Type*} [MeasurableSpace X] {T : X → X} {d : ℕ}

/-! ### The limit band projector -/

open Classical in
/-- The limit of the band projectors `Pₙ(c)` of the cocycle at `x`, or `0` where they do not
converge. -/
def singularLimitProjector (A : X → Matrix (Fin d) (Fin d) ℝ) (T : X → X) (c : ℝ) (x : X) :
    Matrix (Fin d) (Fin d) ℝ :=
  if ∃ P, Tendsto (fun n => bandProjector A T (Set.indicator (Set.Ioi c) 1) n x) atTop (𝓝 P)
  then limUnder atTop (fun n => bandProjector A T (Set.indicator (Set.Ioi c) 1) n x) else 0

omit [MeasurableSpace X] in
theorem tendsto_singularLimitProjector {A : X → Matrix (Fin d) (Fin d) ℝ} {c : ℝ} {x : X}
    (h : ∃ P, Tendsto (fun n => bandProjector A T (Set.indicator (Set.Ioi c) 1) n x) atTop
      (𝓝 P)) :
    Tendsto (fun n => bandProjector A T (Set.indicator (Set.Ioi c) 1) n x) atTop
      (𝓝 (singularLimitProjector A T c x)) := by
  simp only [singularLimitProjector, h, ↓reduceIte]
  exact tendsto_nhds_limUnder h

omit [MeasurableSpace X] in
/-- The limit band projector is symmetric. -/
theorem transpose_singularLimitProjector [NeZero d] (A : X → Matrix (Fin d) (Fin d) ℝ)
    (T : X → X) (c : ℝ) (x : X) :
    (singularLimitProjector A T c x)ᵀ = singularLimitProjector A T c x := by
  by_cases h : ∃ P, Tendsto (fun n => bandProjector A T (Set.indicator (Set.Ioi c) 1) n x)
      atTop (𝓝 P)
  · have ht := tendsto_singularLimitProjector h
    have htt := (continuous_id.matrix_transpose.tendsto _).comp ht
    simp only [Function.comp_def, id, transpose_bandProjector] at htt
    exact tendsto_nhds_unique htt ht
  · simp only [singularLimitProjector, h, ↓reduceIte, Matrix.transpose_zero]

omit [MeasurableSpace X] in
/-- The limit band projector is idempotent. -/
theorem singularLimitProjector_mul_self [NeZero d] (A : X → Matrix (Fin d) (Fin d) ℝ)
    (T : X → X) (c : ℝ) (x : X) :
    singularLimitProjector A T c x * singularLimitProjector A T c x
      = singularLimitProjector A T c x := by
  by_cases h : ∃ P, Tendsto (fun n => bandProjector A T (Set.indicator (Set.Ioi c) 1) n x)
      atTop (𝓝 P)
  · have ht := tendsto_singularLimitProjector h
    have htt := ht.mul ht
    simp only [bandProjector_indicator_mul_self] at htt
    exact tendsto_nhds_unique htt ht
  · simp only [singularLimitProjector, h, ↓reduceIte, Matrix.zero_mul]

omit [MeasurableSpace X] in
theorem isSelfAdjoint_singularLimitProjector [NeZero d] (A : X → Matrix (Fin d) (Fin d) ℝ)
    (T : X → X) (c : ℝ) (x : X) : IsSelfAdjoint (singularLimitProjector A T c x) := by
  rw [IsSelfAdjoint, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
    transpose_singularLimitProjector]

/-- The band projectors are measurable in the base point. -/
theorem measurable_bandProjector [NeZero d] {A : X → Matrix (Fin d) (Fin d) ℝ}
    (hA : Measurable A) (hT : Measurable T) (c : ℝ) (n : ℕ) :
    Measurable (fun x => bandProjector A T (Set.indicator (Set.Ioi c) 1) n x) := by
  have h : (fun x => bandProjector A T (Set.indicator (Set.Ioi c) 1) n x)
      = fun x => 1 - cfc (Set.indicator (Set.Iic c) (1 : ℝ → ℝ)) (qpow A T n x) := by
    funext x
    rw [← one_sub_bandProjector_eq_cfc_Iic, sub_sub_cancel]
  rw [h]
  have hm := measurable_spectralProjector c (fun x => qpow A T n x)
    (measurable_qpow hA hT n) fun x => qpow_isSelfAdjoint A T n x
  exact Matrix.measurable_iff.2 fun i j => measurable_const.sub (hm.eval_matrix (i := i) (j := j))

/-- The limit band projector is measurable in the base point. -/
theorem measurable_singularLimitProjector [NeZero d] {A : X → Matrix (Fin d) (Fin d) ℝ}
    (hA : Measurable A) (hT : Measurable T) (c : ℝ) :
    Measurable (singularLimitProjector A T c) := by
  classical
  have hm := fun n => (measurable_bandProjector hA hT c n).stronglyMeasurable
  refine Measurable.ite (StronglyMeasurable.measurableSet_exists_tendsto hm)
    (StronglyMeasurable.limUnder hm).measurable measurable_const

/-- The slow space of an idempotent: `v` lies in the range of `1 − P` iff `P v = 0`. -/
theorem mem_range_one_sub_iff {P : Matrix (Fin d) (Fin d) ℝ} (hP : P * P = P)
    (v : EuclideanSpace ℝ (Fin d)) :
    v ∈ LinearMap.range (Matrix.toEuclideanCLM (𝕜 := ℝ) (1 - P)).toLinearMap
      ↔ Matrix.toEuclideanLin P v = 0 := by
  have happ : ∀ M : Matrix (Fin d) (Fin d) ℝ, ∀ w : EuclideanSpace ℝ (Fin d),
      (Matrix.toEuclideanCLM (𝕜 := ℝ) M).toLinearMap w = Matrix.toEuclideanLin M w :=
    fun M w => rfl
  have hmul : ∀ w, Matrix.toEuclideanLin P (Matrix.toEuclideanLin P w)
      = Matrix.toEuclideanLin P w := by
    intro w
    rw [show Matrix.toEuclideanLin P (Matrix.toEuclideanLin P w)
        = Matrix.toEuclideanLin (P * P) w by
      simp only [Matrix.toLpLin_apply, Matrix.mulVec_mulVec], hP]
  constructor
  · rintro ⟨w, rfl⟩
    rw [happ, map_sub, Matrix.toLpLin_one, LinearMap.sub_apply, LinearMap.id_apply, map_sub,
      hmul, sub_self]
  · intro h
    refine ⟨v, ?_⟩
    rw [happ, map_sub, Matrix.toLpLin_one, LinearMap.sub_apply, LinearMap.id_apply, h, sub_zero]

/-! ### Lower bound on the growth -/

omit [MeasurableSpace X] in
/-- **Lower growth bound.** If `β·σⱼ(A⁽ⁿ⁾x) ≤ ‖A⁽ⁿ⁾x v‖` eventually, with `β > 0`, and
`(1/n) log σⱼ(A⁽ⁿ⁾x) → λⱼ`, then `λⱼ ≤ liminf (1/n) log‖A⁽ⁿ⁾x v‖`. -/
theorem le_liminf_growthTermE {A : X → Matrix (Fin d) (Fin d) ℝ} {x : X}
    {v : EuclideanSpace ℝ (Fin d)} {j : ℕ} {lamj : EReal}
    (hxj : Tendsto (fun n => logSingularTermE A T j n x) atTop (𝓝 lamj)) {β : ℝ} (hβ : 0 < β)
    (h : ∀ᶠ n in atTop, β * (Matrix.toEuclideanLin (cocycle A T n x)).singularValues j
      ≤ ‖Matrix.toEuclideanLin (cocycle A T n x) v‖) :
    lamj ≤ liminf (growthTermE A T x v) atTop := by
  refine EReal.ge_of_forall_gt_iff_ge.1 fun z hz => ?_
  obtain ⟨r, hzr, hr⟩ := EReal.lt_iff_exists_real_btwn.1 hz
  have hzr' : z < r := EReal.coe_lt_coe_iff.1 hzr
  have hsmall : ∀ᶠ n : ℕ in atTop, z - r < (n : ℝ)⁻¹ * Real.log β := by
    have h0 : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * Real.log β) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const
        (Real.log β)
    exact h0.eventually (eventually_gt_nhds (by linarith))
  refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [h, hsmall, eventually_exp_lt_singularValue hxj hr, eventually_ge_atTop 1]
    with n hn hs hσ hn1
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hpos : 0 < ‖Matrix.toEuclideanLin (cocycle A T n x) v‖ :=
    lt_of_lt_of_le (mul_pos hβ ((Real.exp_pos _).trans hσ)) hn
  change (z : EReal) ≤ (((n : ℝ)⁻¹ : ℝ) : EReal)
    * ENNReal.log (ENNReal.ofReal ‖Matrix.toEuclideanLin (cocycle A T n x) v‖)
  rw [ENNReal.log_ofReal_of_pos hpos, ← EReal.coe_mul, EReal.coe_le_coe_iff]
  have hlog : Real.log β + n * r ≤ Real.log ‖Matrix.toEuclideanLin (cocycle A T n x) v‖ := by
    calc Real.log β + n * r = Real.log (β * Real.exp (n * r)) := by
          rw [Real.log_mul hβ.ne' (Real.exp_pos _).ne', Real.log_exp]
      _ ≤ _ := Real.log_le_log (mul_pos hβ (Real.exp_pos _)) (hn.trans' (by gcongr))
  calc z ≤ (n : ℝ)⁻¹ * Real.log β + r := by linarith
    _ = (n : ℝ)⁻¹ * (Real.log β + n * r) := by field_simp
    _ ≤ _ := by gcongr

/-! ### Pointwise analysis at a regular point -/

/-- A point is **regular** for the exponents `λ` if every normalized log singular value converges
to `λⱼ` and the one-step norms grow subexponentially. -/
structure IsSingularRegular (A : X → Matrix (Fin d) (Fin d) ℝ) (T : X → X) (lam : ℕ → EReal)
    (x : X) : Prop where
  tendsto : ∀ j, Tendsto (fun n => logSingularTermE A T j n x) atTop (𝓝 (lam j))
  temp : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * Real.posLog ‖A (T^[n] x)‖) atTop (𝓝 0)

omit [MeasurableSpace X] in
/-- On the fast band `{j < k}`, `σₖ₋₁(A⁽ⁿ⁾x)·‖Pₙ(c) v‖ ≤ ‖A⁽ⁿ⁾x v‖`. -/
theorem singularValue_mul_norm_bandProjector_apply_le [NeZero d]
    (A : X → Matrix (Fin d) (Fin d) ℝ) (n : ℕ) (x : X) (c : ℝ) {k : ℕ} (hk : 1 ≤ k)
    (hband : hiBand A T n x c = (Finset.univ : Finset (Fin (Fintype.card (Fin d)))).filter
      (fun j : Fin (Fintype.card (Fin d)) => (j : ℕ) < k))
    (v : EuclideanSpace ℝ (Fin d)) :
    (Matrix.toEuclideanLin (cocycle A T n x)).singularValues (k - 1)
        * ‖Matrix.toEuclideanLin (bandProjector A T (Set.indicator (Set.Ioi c) 1) n x) v‖
      ≤ ‖Matrix.toEuclideanLin (cocycle A T n x) v‖ := by
  set σ := (Matrix.toEuclideanLin (cocycle A T n x)).singularValues
  have hσ0 : 0 ≤ σ (k - 1) := (Matrix.toEuclideanLin (cocycle A T n x)).singularValues_nonneg _
  have hsq : (σ (k - 1) * ‖Matrix.toEuclideanLin
      (bandProjector A T (Set.indicator (Set.Ioi c) 1) n x) v‖) ^ 2
      ≤ ‖Matrix.toEuclideanLin (cocycle A T n x) v‖ ^ 2 := by
    rw [mul_pow, toEuclideanLin_bandProjector_eq_fastProj, (chainSVD A T x).normSq_fastProj,
      norm_sq_cocycle_apply_eq_sum_singularValues, Finset.mul_sum]
    simp only [chainSVD_e]
    refine (Finset.sum_le_sum fun j hj => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by positivity)
    rw [hband, Finset.mem_filter] at hj
    rw [real_inner_comm]
    gcongr
    exact (Matrix.toEuclideanLin (cocycle A T n x)).singularValues_antitone (by omega)
  exact (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).1 hsq

variable {A : X → Matrix (Fin d) (Fin d) ℝ} {lam : ℕ → EReal} {x : X}

omit [MeasurableSpace X] in
/-- At a regular point the band projectors converge, at every cut off the exponents, to the limit
band projector. -/
theorem IsSingularRegular.tendsto_bandProjector [NeZero d] (hx : IsSingularRegular A T lam x)
    (hanti : Antitone lam) {c : ℝ} (hc : 0 < c) (hgap : ∀ j < d, lam j ≠ (Real.log c : EReal)) :
    Tendsto (fun n => bandProjector A T (Set.indicator (Set.Ioi c) 1) n x) atTop
      (𝓝 (singularLimitProjector A T c x)) :=
  tendsto_singularLimitProjector
    (tendsto_bandProjector_of_exponents A x hanti hx.tendsto hx.temp hc hgap)

omit [MeasurableSpace X] in
/-- **Growth of a vector seen by the limit fast band.** At a regular point, if `P(c) v ≠ 0`, some
exponent `λⱼ > log c` satisfies `λⱼ ≤ liminf (1/n) log‖A⁽ⁿ⁾x v‖`. -/
theorem IsSingularRegular.exists_le_liminf [NeZero d] (hx : IsSingularRegular A T lam x)
    (hanti : Antitone lam) {c : ℝ} (hc : 0 < c) (hgap : ∀ j < d, lam j ≠ (Real.log c : EReal))
    {v : EuclideanSpace ℝ (Fin d)}
    (hv : Matrix.toEuclideanLin (singularLimitProjector A T c x) v ≠ 0) :
    ∃ j < d, (Real.log c : EReal) < lam j ∧ lam j ≤ liminf (growthTermE A T x v) atTop := by
  obtain ⟨k, ρ, θ, hkd, hiff, hρ, hθ, hρθ, hfast, hslow, -⟩ :=
    exists_windows_of_exponents A x hanti hx.tendsto hx.temp hc hgap
  have hρc : ρ ≤ c := le_of_lt (lt_of_le_of_lt (le_mul_of_one_le_right hρ hθ) hρθ)
  have hband : ∀ᶠ n in atTop, hiBand A T n x c
      = (Finset.univ : Finset (Fin (Fintype.card (Fin d)))).filter
          (fun j : Fin (Fintype.card (Fin d)) => (j : ℕ) < k) := by
    filter_upwards [hfast, hslow, eventually_ge_atTop 1] with m hf hsl hm
    exact hiBand_eq_of_windows A hc hm x hf
      fun j hj => (hsl j hj).trans (pow_le_pow_left₀ hρ hρc m)
  have hlim := tendsto_toEuclideanLin_apply (hx.tendsto_bandProjector hanti hc hgap) v
  have hk : 1 ≤ k := by
    by_contra hk0
    have hk0 : k = 0 := by omega
    have hzero : ∀ᶠ n in atTop,
        Matrix.toEuclideanLin (bandProjector A T (Set.indicator (Set.Ioi c) 1) n x) v = 0 := by
      filter_upwards [hband] with n hn
      rw [toEuclideanLin_bandProjector_eq_fastProj, hn, hk0]
      simp [RuelleCofactor.SVDData.fastProj]
    exact hv (tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hzero.mono fun n h => h.symm)))
  set β := ‖Matrix.toEuclideanLin (singularLimitProjector A T c x) v‖ / 2 with hβ
  have hβpos : 0 < β := by rw [hβ]; exact half_pos (norm_pos_iff.2 hv)
  have hnorm : ∀ᶠ n in atTop, β
      < ‖Matrix.toEuclideanLin (bandProjector A T (Set.indicator (Set.Ioi c) 1) n x) v‖ :=
    (continuous_norm.tendsto _ |>.comp hlim).eventually
      (eventually_gt_nhds (by rw [hβ]; exact half_lt_self (norm_pos_iff.2 hv)))
  refine ⟨k - 1, by omega, (hiff (k - 1) (by omega)).1 (by omega), ?_⟩
  refine le_liminf_growthTermE (hx.tendsto (k - 1)) hβpos ?_
  filter_upwards [hband, hnorm] with n hb hn
  refine le_trans ?_ (singularValue_mul_norm_bandProjector_apply_le A n x c hk hb v)
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left hn.le
    ((Matrix.toEuclideanLin (cocycle A T n x)).singularValues_nonneg _)

omit [MeasurableSpace X] in
/-- **Identification of the slow space.** At a regular point and a cut `c` off the exponents, the
slow space of the limit band projector is the sublevel `{v | λ̄(v) ≤ log c}`. -/
theorem IsSingularRegular.mem_range_one_sub_iff [NeZero d] (hx : IsSingularRegular A T lam x)
    (hanti : Antitone lam) (htop : ∀ j, lam j < ⊤) {c : ℝ} (hc : 0 < c)
    (hgap : ∀ j < d, lam j ≠ (Real.log c : EReal)) (v : EuclideanSpace ℝ (Fin d)) :
    v ∈ LinearMap.range
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (1 - singularLimitProjector A T c x)).toLinearMap
      ↔ lambdaBarE A T x v ≤ Real.log c := by
  rw [ErgodicTheory.mem_range_one_sub_iff (singularLimitProjector_mul_self A T c x)]
  constructor
  · intro hv
    exact lambdaBarE_le_of_limit_slow hanti htop hx.tendsto hx.temp hc hgap
      (hx.tendsto_bandProjector hanti hc hgap) hv fun j _ h => h
  · intro hle
    by_contra hv
    obtain ⟨j, -, hj, hjl⟩ := hx.exists_le_liminf hanti hc hgap hv
    have := (hj.trans_le hjl).trans_le ((liminf_le_limsup (by isBoundedDefault)
      (by isBoundedDefault)).trans hle)
    exact lt_irrefl _ this

omit [MeasurableSpace X] in
/-- At a regular point, the rank (trace) of the limit band projector at a cut off the exponents is
the number of exponents above the cut. -/
theorem IsSingularRegular.trace_singularLimitProjector [NeZero d]
    (hx : IsSingularRegular A T lam x) (hanti : Antitone lam) {c : ℝ} (hc : 0 < c)
    (hgap : ∀ j < d, lam j ≠ (Real.log c : EReal)) :
    (singularLimitProjector A T c x).trace
      = (((Finset.range d).filter fun j => (Real.log c : EReal) < lam j).card : ℝ) := by
  obtain ⟨k, ρ, θ, hkd, hiff, hρ, hθ, hρθ, hfast, hslow, -⟩ :=
    exists_windows_of_exponents A x hanti hx.tendsto hx.temp hc hgap
  have hρc : ρ ≤ c := le_of_lt (lt_of_le_of_lt (le_mul_of_one_le_right hρ hθ) hρθ)
  have hcard : ((Finset.range d).filter fun j => (Real.log c : EReal) < lam j)
      = Finset.range k := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hj, h⟩; exact (hiff j hj).2 h
    · intro hj; exact ⟨by omega, (hiff j (by omega)).1 hj⟩
  rw [hcard, Finset.card_range]
  have htr := ((continuous_id.matrix_trace).tendsto _).comp
    (hx.tendsto_bandProjector hanti hc hgap)
  refine tendsto_nhds_unique htr (tendsto_const_nhds.congr' ?_)
  filter_upwards [hfast, hslow, eventually_ge_atTop 1] with m hf hsl hm
  rw [Function.comp_apply, id, trace_bandProjector_eq_card_hiBand,
    hiBand_eq_of_windows A hc hm x hf fun j hj => (hsl j hj).trans (pow_le_pow_left₀ hρ hρc m),
    Fin.card_filter_val_lt, Fintype.card_fin, min_eq_right hkd]

omit [MeasurableSpace X] in
/-- Band projectors at two cuts are nested: for `c' ≤ c`, `Pₙ(c)·Pₙ(c') = Pₙ(c)`. -/
theorem bandProjector_mul_bandProjector_of_le (A : X → Matrix (Fin d) (Fin d) ℝ) (T : X → X)
    {c c' : ℝ} (hcc : c' ≤ c) (n : ℕ) (x : X) :
    bandProjector A T (Set.indicator (Set.Ioi c) 1) n x
        * bandProjector A T (Set.indicator (Set.Ioi c') 1) n x
      = bandProjector A T (Set.indicator (Set.Ioi c) 1) n x
      ∧ bandProjector A T (Set.indicator (Set.Ioi c') 1) n x
        * bandProjector A T (Set.indicator (Set.Ioi c) 1) n x
      = bandProjector A T (Set.indicator (Set.Ioi c) 1) n x := by
  have hfin := (qpow A T n x).finite_real_spectrum
  have h1 : ContinuousOn (Set.indicator (Set.Ioi c) (1 : ℝ → ℝ)) (spectrum ℝ (qpow A T n x)) :=
    hfin.continuousOn _
  have h2 : ContinuousOn (Set.indicator (Set.Ioi c') (1 : ℝ → ℝ)) (spectrum ℝ (qpow A T n x)) :=
    hfin.continuousOn _
  have hf : (fun s : ℝ => Set.indicator (Set.Ioi c) (1 : ℝ → ℝ) s
      * Set.indicator (Set.Ioi c') (1 : ℝ → ℝ) s) = Set.indicator (Set.Ioi c) (1 : ℝ → ℝ) := by
    funext s
    by_cases hs : s ∈ Set.Ioi c
    · rw [Set.indicator_of_mem hs, Set.indicator_of_mem (lt_of_le_of_lt hcc hs)]; simp
    · rw [Set.indicator_of_notMem hs]; simp
  have hg : (fun s : ℝ => Set.indicator (Set.Ioi c') (1 : ℝ → ℝ) s
      * Set.indicator (Set.Ioi c) (1 : ℝ → ℝ) s) = Set.indicator (Set.Ioi c) (1 : ℝ → ℝ) := by
    funext s; rw [mul_comm]; exact congrFun hf s
  simp only [bandProjector]
  exact ⟨by rw [← cfc_mul _ _ _ h1 h2, hf], by rw [← cfc_mul _ _ _ h2 h1, hg]⟩

omit [MeasurableSpace X] in
/-- At a regular point the limit band projectors at two cuts off the exponents are nested. -/
theorem IsSingularRegular.singularLimitProjector_mul [NeZero d]
    (hx : IsSingularRegular A T lam x) (hanti : Antitone lam) {c c' : ℝ} (hc' : 0 < c')
    (hcc : c' ≤ c) (hgap : ∀ j < d, lam j ≠ (Real.log c : EReal))
    (hgap' : ∀ j < d, lam j ≠ (Real.log c' : EReal)) :
    singularLimitProjector A T c x * singularLimitProjector A T c' x
        = singularLimitProjector A T c x
      ∧ singularLimitProjector A T c' x * singularLimitProjector A T c x
        = singularLimitProjector A T c x := by
  have h := hx.tendsto_bandProjector hanti (hc'.trans_le hcc) hgap
  have h' := hx.tendsto_bandProjector hanti hc' hgap'
  refine ⟨tendsto_nhds_unique (h.mul h') ?_, tendsto_nhds_unique (h'.mul h) ?_⟩
  · exact h.congr fun n => (bandProjector_mul_bandProjector_of_le A T hcc n x).1.symm
  · exact h.congr fun n => (bandProjector_mul_bandProjector_of_le A T hcc n x).2.symm

/-! ### Equivariance of the growth function and the smallest singular value -/

omit [MeasurableSpace X] in
/-- **The growth function does not increase along the cocycle**:
`λ̄_{Tx}(A(x) v) ≤ λ̄_x(v)`. -/
theorem lambdaBarE_apply_le (A : X → Matrix (Fin d) (Fin d) ℝ) (T : X → X) (x : X)
    (v : EuclideanSpace ℝ (Fin d)) :
    lambdaBarE A T (T x) (Matrix.toEuclideanCLM (𝕜 := ℝ) (A x) v) ≤ lambdaBarE A T x v := by
  set w := Matrix.toEuclideanCLM (𝕜 := ℝ) (A x) v
  have hshift : ∀ n : ℕ, Matrix.toEuclideanCLM (𝕜 := ℝ) (cocycle A T (n + 1) x) v
      = Matrix.toEuclideanCLM (𝕜 := ℝ) (cocycle A T n (T x)) w := by
    intro n
    rw [cocycle_succ, map_mul, mul_apply_eq_comp]
  refine EReal.le_of_forall_lt_iff_le.1 fun z hz => ?_
  have hz' : limsup (fun n => growthTermE A T x v (n + 1)) atTop < z := by
    rwa [limsup_nat_add (growthTermE A T x v) 1]
  obtain ⟨r, hr, hrz⟩ := EReal.lt_iff_exists_real_btwn.1 hz'
  have hrz' : r < z := EReal.coe_lt_coe_iff.1 hrz
  have hev : ∀ᶠ n : ℕ in atTop, growthTermE A T x v (n + 1) < r :=
    eventually_lt_of_limsup_lt hr (by isBoundedDefault)
  have hsmall : ∀ᶠ n : ℕ in atTop, (n : ℝ)⁻¹ * r < z - r := by
    have h0 : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * r) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const r
    exact h0.eventually (eventually_lt_nhds (by linarith))
  refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [hev, hsmall, eventually_ge_atTop 1] with n hn hs hn1
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  simp only [growthTermE] at hn ⊢
  rw [hshift] at hn
  rcases (norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℝ) (cocycle A T n (T x)) w)).eq_or_lt
    with h0 | hpos
  · rw [← h0, ENNReal.ofReal_zero, ENNReal.log_zero,
      EReal.mul_bot_of_pos (EReal.coe_pos.2 (inv_pos.2 hnpos))]
    exact bot_le
  · rw [ENNReal.log_ofReal_of_pos hpos, ← EReal.coe_mul] at hn ⊢
    rw [EReal.coe_le_coe_iff]
    have hn' := EReal.coe_lt_coe_iff.1 hn
    push_cast at hn'
    have hn1' : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [inv_mul_lt_iff₀ hn1'] at hn'
    rw [inv_mul_le_iff₀ hnpos]
    have : (n : ℝ) * ((n : ℝ)⁻¹ * r) = r := by field_simp
    nlinarith

omit [MeasurableSpace X] in
/-- The smallest singular value bounds the image from below:
`σ_{d−1}(A⁽ⁿ⁾x)·‖v‖ ≤ ‖A⁽ⁿ⁾x v‖`. -/
theorem singularValue_last_mul_norm_le [NeZero d] (A : X → Matrix (Fin d) (Fin d) ℝ) (n : ℕ)
    (x : X) (v : EuclideanSpace ℝ (Fin d)) :
    (Matrix.toEuclideanLin (cocycle A T n x)).singularValues (d - 1) * ‖v‖
      ≤ ‖Matrix.toEuclideanLin (cocycle A T n x) v‖ := by
  have hσ0 := (Matrix.toEuclideanLin (cocycle A T n x)).singularValues_nonneg (d - 1)
  have hpars : ‖v‖ ^ 2 = ∑ j : Fin (Fintype.card (Fin d)),
      ⟪v, sortedGramEigenbasis A T n x j⟫ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← (sortedGramEigenbasis A T n x).sum_inner_mul_inner v v]
    exact Finset.sum_congr rfl fun j _ => by rw [real_inner_comm v, sq]
  have hsq : ((Matrix.toEuclideanLin (cocycle A T n x)).singularValues (d - 1) * ‖v‖) ^ 2
      ≤ ‖Matrix.toEuclideanLin (cocycle A T n x) v‖ ^ 2 := by
    rw [mul_pow, hpars, norm_sq_cocycle_apply_eq_sum_singularValues, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have hj : (j : ℕ) ≤ d - 1 := by
      have := lt_of_lt_of_eq j.isLt (Fintype.card_fin d); omega
    gcongr
    exact (Matrix.toEuclideanLin (cocycle A T n x)).singularValues_antitone hj
  exact (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).1 hsq

end ErgodicTheory
