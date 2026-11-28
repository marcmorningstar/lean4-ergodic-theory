/-
Copyright (c) 2026 Marcel Morgenstern. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcel Morgenstern
-/
import ErgodicTheory.Lyapunov.ForwardGradedOverlapTopGap
import ErgodicTheory.Lyapunov.Extensions.SingularIndexExponent
import ErgodicTheory.Lyapunov.Extensions.SingularSlowSpace
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

/-!
# Convergence of the band projectors of a possibly-singular cocycle

For a matrix cocycle `A⁽ⁿ⁾(x)` over `T`, let `Pₙ(c)` be the orthogonal projector onto the span of
the right-singular directions of `A⁽ⁿ⁾(x)` whose singular value exceeds `cⁿ` (the spectral
projector `𝟙_{(c,∞)}((A⁽ⁿ⁾ᵀA⁽ⁿ⁾)^{1/2n})`, `ErgodicTheory.bandProjector`). Following Raghunathan,
this file proves that `Pₙ(c)` converges whenever `log c` lies strictly between two consecutive
singular exponents — **without** any invertibility of `A` and without any integrability of
`log‖A⁻¹‖`.

The argument has three ingredients.

* **One-step leakage** (`norm_bandProjector_succ_mul_one_sub_le`). A vector in the slow space at
  time `t` is mapped by `A⁽ᵗ⁾` to a vector of norm `≤ s‖u‖` (`s` the slow singular cap), hence by
  `A⁽ᵗ⁺¹⁾ = A(Tᵗx)·A⁽ᵗ⁾` to a vector of norm `≤ ‖A(Tᵗx)‖·s‖u‖`; its component along the fast
  space at time `t+1` is therefore at most `‖A(Tᵗx)‖·s/c^{t+1}` times `‖u‖`. Only the forward
  step enters.
* **Equal ranks** (`norm_sub_le_sqrt_mul_norm_mul_one_sub`). For orthogonal projectors `P, Q` of
  the same trace, `tr((Q−P)ᵀ(Q−P)) = 2·tr((Q(1−P))ᵀ(Q(1−P)))`, so
  `‖Q − P‖ ≤ √(2d)·‖Q(1 − P)‖`: the leakage in one direction controls the whole increment.
* **Root test.** With `σₖ(A⁽ᵗ⁾x) ≤ ρᵗ`, `‖A(Tᵗx)‖ ≤ θᵗ` and `ρθ < c`, the increments are
  bounded by a geometric sequence.

Almost surely the inputs hold: the singular-value windows come from the per-index exponents
(`ErgodicTheory.exists_tendsto_logSingularTermE`), and the subexponential growth of the one-step
norms from Birkhoff's theorem applied to `log⁺‖A‖ ∈ L¹` alone.

## Main results

* `ErgodicTheory.summable_norm_bandProjector_succ_sub_of_windows` — deterministic: summable
  increments under the singular-value and step-norm windows.
* `ErgodicTheory.ae_tendsto_bandProjector_of_exponents` — almost surely, for every cut `c > 0`
  with `log c` different from every exponent `λⱼ` (`j < d`), the band projectors converge.
* `ErgodicTheory.ae_tendsto_orthProjMatrix_vSlowSingularStep` — the corresponding finite-step
  slow spaces converge (to the complement of the fast limit).
* `ErgodicTheory.measurableSubspace_of_tendsto_orthProjMatrix` — a subspace family whose
  projector is everywhere a pointwise limit of measurable matrix families is measurable.

## References

* M. S. Raghunathan, *A proof of Oseledec's multiplicative ergodic theorem*,
  Israel J. Math. **32** (1979), 356–362.
* D. Ruelle, *Ergodic theory of differentiable dynamical systems*,
  Publ. Math. IHÉS **50** (1979), 27–58.
-/

open MeasureTheory Filter Topology Matrix
open scoped Matrix.Norms.L2Operator RealInnerProductSpace

noncomputable section

namespace ErgodicTheory

variable {X : Type*} [MeasurableSpace X] {T : X → X} {d : ℕ} {μ : Measure X}

/-! ### Orthogonal projectors of equal trace -/

omit [MeasurableSpace X] in
/-- **Trace identity for projectors of equal trace.** For symmetric idempotents `P, Q` with
`tr P = tr Q`, the squared Frobenius norm of `Q − P` is twice that of `Q(1 − P)`. -/
theorem trace_sub_proj_eq_two_mul (P Q : Matrix (Fin d) (Fin d) ℝ) (hP : Pᵀ = P)
    (hPP : P * P = P) (hQ : Qᵀ = Q) (hQQ : Q * Q = Q) (htr : P.trace = Q.trace) :
    ((Q - P)ᵀ * (Q - P)).trace = 2 * ((Q * (1 - P))ᵀ * (Q * (1 - P))).trace := by
  have h1 : (Q - P)ᵀ * (Q - P) = Q - Q * P - P * Q + P := by
    rw [Matrix.transpose_sub, hP, hQ, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hQQ, hPP]
    abel
  have h2 : (Q * (1 - P))ᵀ * (Q * (1 - P)) = Q - Q * P - P * Q + P * Q * P := by
    rw [Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_one, hP, hQ,
      Matrix.mul_assoc, ← Matrix.mul_assoc Q Q, hQQ]
    noncomm_ring
  have hPQP : (P * Q * P).trace = (Q * P).trace := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hPP, Matrix.trace_mul_comm]
  have hPQ : (P * Q).trace = (Q * P).trace := Matrix.trace_mul_comm P Q
  rw [h1, h2]
  simp only [Matrix.trace_add, Matrix.trace_sub]
  rw [hPQP, hPQ, htr]
  ring

omit [MeasurableSpace X] in
/-- `‖M‖² ≤ tr(MᵀM)` for the L2 operator norm. -/
theorem l2_opNorm_sq_le_trace (M : Matrix (Fin d) (Fin d) ℝ) : ‖M‖ ^ 2 ≤ (Mᵀ * M).trace :=
  (ExteriorNorm.l2_opNorm_sq_le_sum_singularValues M).trans
    (ExteriorNorm.sum_sq_singularValues_eq_trace M).le

omit [MeasurableSpace X] in
/-- `tr(MᵀM) ≤ d·‖M‖²` for the L2 operator norm. -/
theorem trace_le_card_mul_l2_opNorm_sq (M : Matrix (Fin d) (Fin d) ℝ) :
    (Mᵀ * M).trace ≤ d * ‖M‖ ^ 2 := by
  rw [← ExteriorNorm.sum_sq_singularValues_eq_trace]
  calc ∑ i : Fin d, (Matrix.toEuclideanLin M).singularValues i ^ 2
      ≤ ∑ _i : Fin d, ‖M‖ ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        exact pow_le_pow_left₀ ((Matrix.toEuclideanLin M).singularValues_nonneg _)
          (sigma_le_opNorm M i) 2
    _ = d * ‖M‖ ^ 2 := by simp

omit [MeasurableSpace X] in
/-- **Equal-rank increment bound.** For orthogonal projectors `P, Q` (symmetric idempotents) of the
same trace, `‖Q − P‖ ≤ √(2d)·‖Q(1 − P)‖`. -/
theorem norm_sub_le_sqrt_mul_norm_mul_one_sub (P Q : Matrix (Fin d) (Fin d) ℝ) (hP : Pᵀ = P)
    (hPP : P * P = P) (hQ : Qᵀ = Q) (hQQ : Q * Q = Q) (htr : P.trace = Q.trace) :
    ‖Q - P‖ ≤ Real.sqrt (2 * d) * ‖Q * (1 - P)‖ := by
  have hsq : ‖Q - P‖ ^ 2 ≤ (Real.sqrt (2 * d) * ‖Q * (1 - P)‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    calc ‖Q - P‖ ^ 2 ≤ ((Q - P)ᵀ * (Q - P)).trace := l2_opNorm_sq_le_trace _
      _ = 2 * ((Q * (1 - P))ᵀ * (Q * (1 - P))).trace :=
          trace_sub_proj_eq_two_mul P Q hP hPP hQ hQQ htr
      _ ≤ 2 * (d * ‖Q * (1 - P)‖ ^ 2) := by
          gcongr; exact trace_le_card_mul_l2_opNorm_sq _
      _ = 2 * d * ‖Q * (1 - P)‖ ^ 2 := by ring
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq

/-! ### Band projectors as orthogonal projectors of computable rank -/

omit [MeasurableSpace X] in
/-- The band projector is symmetric. -/
theorem transpose_bandProjector [NeZero d] (A : X → Matrix (Fin d) (Fin d) ℝ) (T : X → X)
    (χ : ℝ → ℝ) (n : ℕ) (x : X) : (bandProjector A T χ n x)ᵀ = bandProjector A T χ n x := by
  have h := (bandProjector_isSelfAdjoint A T χ n x).star_eq
  rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h

omit [MeasurableSpace X] in
/-- The trace (rank) of the band projector at cut `c` is the size of the fast band. -/
theorem trace_bandProjector_eq_card_hiBand [NeZero d] (A : X → Matrix (Fin d) (Fin d) ℝ)
    (T : X → X) (c : ℝ) (n : ℕ) (x : X) :
    (bandProjector A T (Set.indicator (Set.Ioi c) 1) n x).trace
      = ((hiBand A T n x c).card : ℝ) := by
  classical
  rw [bandProjector, trace_cfc_indicator_eq_count _ (qpow_isSelfAdjoint A T n x).isHermitian,
    card_eigenvalues_gt_eq_card_eigenvalues₀_gt, Fintype.card_subtype, hiBand]

omit [MeasurableSpace X] in
/-- **Band localization.** If at time `n ≥ 1` the singular values of index `< k` exceed `cⁿ` and
those of index `≥ k` are at most `cⁿ`, the fast band at cut `c` is exactly `{j < k}`. -/
theorem hiBand_eq_of_windows [NeZero d] (A : X → Matrix (Fin d) (Fin d) ℝ) {c : ℝ} (hc : 0 < c)
    {n : ℕ} (hn : 1 ≤ n) (x : X) {k : ℕ}
    (hfast : ∀ j : Fin (Fintype.card (Fin d)), (j : ℕ) < k →
      c ^ n < (Matrix.toEuclideanLin (cocycle A T n x)).singularValues j)
    (hslow : ∀ j : Fin (Fintype.card (Fin d)), k ≤ (j : ℕ) →
      (Matrix.toEuclideanLin (cocycle A T n x)).singularValues j ≤ c ^ n) :
    hiBand A T n x c
      = (Finset.univ : Finset (Fin (Fintype.card (Fin d)))).filter
          (fun j : Fin (Fintype.card (Fin d)) => (j : ℕ) < k) := by
  ext j
  simp only [hiBand, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [qpow_eigenvalue_eq_rpow,
    lt_rpow_inv_iff_pow_lt
      ((Matrix.toEuclideanLin (cocycle A T n x)).singularValues_nonneg _) hc hn]
  constructor
  · intro h
    by_contra hk
    exact absurd (hslow j (not_lt.mp hk)) (not_le.mpr h)
  · exact hfast j

/-! ### One-step leakage, inverse-free -/

omit [MeasurableSpace X] in
/-- **One-step leakage.** If every slow singular value of `A⁽ᵗ⁾x` (index outside the fast band at
cut `c`) is at most `s`, then the part of the time-`t` slow space seen by the time-`(t+1)` fast
band is controlled by the forward step alone:
`‖P_{t+1}(c)·(1 − P_t(c))‖ ≤ ‖A(Tᵗx)‖·s / c^{t+1}`. -/
theorem norm_bandProjector_succ_mul_one_sub_le [NeZero d] (A : X → Matrix (Fin d) (Fin d) ℝ)
    {c : ℝ} (hc : 0 < c) (t : ℕ) (x : X) {s : ℝ} (hs : 0 ≤ s)
    (hslow : ∀ j ∈ (hiBand A T t x c)ᶜ,
      (Matrix.toEuclideanLin (cocycle A T t x)).singularValues j ≤ s) :
    ‖bandProjector A T (Set.indicator (Set.Ioi c) 1) (t + 1) x
        * (1 - bandProjector A T (Set.indicator (Set.Ioi c) 1) t x)‖
      ≤ ‖A (T^[t] x)‖ * s / c ^ (t + 1) := by
  set S := chainSVD A T x with hS
  set P₀ := bandProjector A T (Set.indicator (Set.Ioi c) 1) t x with hP₀
  set P₁ := bandProjector A T (Set.indicator (Set.Ioi c) 1) (t + 1) x with hP₁
  have hct : 0 < c ^ (t + 1) := pow_pos hc _
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  change ‖Matrix.toEuclideanLin (P₁ * (1 - P₀)) v‖ ≤ _
  -- the slow part of `v` at time `t`
  set u := S.slowProj t (hiBand A T t x c) v with hu
  have hslowv : Matrix.toEuclideanLin (1 - P₀) v = u := by
    rw [map_sub, Matrix.toLpLin_one, LinearMap.sub_apply, LinearMap.id_apply, hP₀,
      toEuclideanLin_bandProjector_eq_fastProj, ← hS, hu]
    exact (eq_sub_of_add_eq' (S.fastProj_add_slowProj t _ v)).symm
  have hmul : Matrix.toEuclideanLin (P₁ * (1 - P₀)) v
      = S.fastProj (t + 1) (hiBand A T (t + 1) x c) u := by
    rw [show Matrix.toEuclideanLin (P₁ * (1 - P₀)) v
        = Matrix.toEuclideanLin P₁ (Matrix.toEuclideanLin (1 - P₀) v) by
      simp only [Matrix.toLpLin_apply, Matrix.mulVec_mulVec], hslowv, hP₁,
      toEuclideanLin_bandProjector_eq_fastProj]
  have hu_le : ‖u‖ ≤ ‖v‖ := S.norm_fastProj_le t _ v
  have hsand := S.oneStep_sandwich t (hiBand A T t x c)ᶜ (hiBand A T (t + 1) x c) s
    (c ^ (t + 1)) ‖A (T^[t] x)‖ hs hct.le (norm_nonneg _)
    (by intro j hj; simpa [hS, chainSVD_σ] using hslow j hj)
    (by intro j hj; simpa [hS, chainSVD_σ] using fast_sigma_floor A hc x j hj)
    u (S.slowProj_mem_span t _ v)
    (by simpa [hS, chainSVD_apply] using chain_oneStep_opNorm A t x u)
  rw [hmul, div_mul_eq_mul_div, le_div_iff₀ hct, mul_comm]
  calc c ^ (t + 1) * ‖S.fastProj (t + 1) (hiBand A T (t + 1) x c) u‖
      ≤ ‖A (T^[t] x)‖ * s * ‖u‖ := hsand
    _ ≤ ‖A (T^[t] x)‖ * s * ‖v‖ := by gcongr

/-! ### Geometric decay of the increments under the windows -/

omit [MeasurableSpace X] in
/-- **Geometric increment bound.** Suppose that eventually the singular values of `A⁽ⁿ⁾x` of index
`< k` exceed `cⁿ`, those of index `≥ k` are at most `ρⁿ`, and `‖A(Tⁿx)‖ ≤ θⁿ`, where `θ ≥ 1` and
`ρθ < c`. Then eventually `‖Pₙ₊₁(c) − Pₙ(c)‖ ≤ (√(2d)/c)·(ρθ/c)ⁿ`. No invertibility. -/
theorem eventually_norm_bandProjector_succ_sub_le [NeZero d]
    (A : X → Matrix (Fin d) (Fin d) ℝ) (x : X) {c ρ θ : ℝ} (hc : 0 < c) (hρ : 0 ≤ ρ)
    (hθ : 1 ≤ θ) (hρθ : ρ * θ < c) {k : ℕ}
    (hfast : ∀ᶠ n in atTop, ∀ j : Fin (Fintype.card (Fin d)), (j : ℕ) < k →
      c ^ n < (Matrix.toEuclideanLin (cocycle A T n x)).singularValues j)
    (hslow : ∀ᶠ n in atTop, ∀ j : Fin (Fintype.card (Fin d)), k ≤ (j : ℕ) →
      (Matrix.toEuclideanLin (cocycle A T n x)).singularValues j ≤ ρ ^ n)
    (htemp : ∀ᶠ n in atTop, ‖A (T^[n] x)‖ ≤ θ ^ n) :
    ∀ᶠ n in atTop,
      ‖bandProjector A T (Set.indicator (Set.Ioi c) 1) (n + 1) x
          - bandProjector A T (Set.indicator (Set.Ioi c) 1) n x‖
        ≤ Real.sqrt (2 * d) / c * (ρ * θ / c) ^ n := by
  have hρc : ρ ≤ c := le_of_lt (lt_of_le_of_lt (le_mul_of_one_le_right hρ hθ) hρθ)
  -- band localization at `n` and `n + 1`
  have hband : ∀ᶠ n in atTop, hiBand A T n x c
      = (Finset.univ : Finset (Fin (Fintype.card (Fin d)))).filter
          (fun j : Fin (Fintype.card (Fin d)) => (j : ℕ) < k) := by
    filter_upwards [hfast, hslow, eventually_ge_atTop 1] with n hf hs hn
    exact hiBand_eq_of_windows A hc hn x hf
      fun j hj => (hs j hj).trans (pow_le_pow_left₀ hρ hρc n)
  filter_upwards [hband, (tendsto_add_atTop_nat 1).eventually hband, hslow, htemp]
    with n hb hb1 hs ht
  set P₀ := bandProjector A T (Set.indicator (Set.Ioi c) 1) n x
  set P₁ := bandProjector A T (Set.indicator (Set.Ioi c) 1) (n + 1) x
  have htr : P₀.trace = P₁.trace := by
    simp only [P₀, P₁, trace_bandProjector_eq_card_hiBand, hb, hb1]
  have hinc := norm_sub_le_sqrt_mul_norm_mul_one_sub P₀ P₁ (transpose_bandProjector A T _ n x)
    (bandProjector_indicator_mul_self A T n x) (transpose_bandProjector A T _ (n + 1) x)
    (bandProjector_indicator_mul_self A T (n + 1) x) htr
  have hleak := norm_bandProjector_succ_mul_one_sub_le A hc n x (pow_nonneg hρ n)
    (by
      intro j hj
      rw [hb, Finset.mem_compl, Finset.mem_filter] at hj
      exact hs j (not_lt.mp fun h => hj ⟨Finset.mem_univ _, h⟩))
  calc ‖P₁ - P₀‖ ≤ Real.sqrt (2 * d) * ‖P₁ * (1 - P₀)‖ := hinc
    _ ≤ Real.sqrt (2 * d) * (‖A (T^[n] x)‖ * ρ ^ n / c ^ (n + 1)) := by gcongr
    _ ≤ Real.sqrt (2 * d) * (θ ^ n * ρ ^ n / c ^ (n + 1)) := by gcongr
    _ = Real.sqrt (2 * d) / c * (ρ * θ / c) ^ n := by
        rw [div_pow, mul_pow, pow_succ]
        field_simp

omit [MeasurableSpace X] in
/-- **Summable increments under the windows.** Under the hypotheses of
`eventually_norm_bandProjector_succ_sub_le`, the band-projector increments are summable. -/
theorem summable_norm_bandProjector_succ_sub_of_windows [NeZero d]
    (A : X → Matrix (Fin d) (Fin d) ℝ) (x : X) {c ρ θ : ℝ} (hc : 0 < c) (hρ : 0 ≤ ρ)
    (hθ : 1 ≤ θ) (hρθ : ρ * θ < c) {k : ℕ}
    (hfast : ∀ᶠ n in atTop, ∀ j : Fin (Fintype.card (Fin d)), (j : ℕ) < k →
      c ^ n < (Matrix.toEuclideanLin (cocycle A T n x)).singularValues j)
    (hslow : ∀ᶠ n in atTop, ∀ j : Fin (Fintype.card (Fin d)), k ≤ (j : ℕ) →
      (Matrix.toEuclideanLin (cocycle A T n x)).singularValues j ≤ ρ ^ n)
    (htemp : ∀ᶠ n in atTop, ‖A (T^[n] x)‖ ≤ θ ^ n) :
    Summable (fun n => ‖bandProjector A T (Set.indicator (Set.Ioi c) 1) (n + 1) x
        - bandProjector A T (Set.indicator (Set.Ioi c) 1) n x‖) := by
  have hq0 : 0 ≤ ρ * θ / c := by positivity
  have hq1 : ρ * θ / c < 1 := (div_lt_one hc).mpr hρθ
  refine Summable.of_norm_bounded_eventually_nat
    ((summable_geometric_of_lt_one hq0 hq1).mul_left (Real.sqrt (2 * d) / c)) ?_
  filter_upwards [eventually_norm_bandProjector_succ_sub_le A x hc hρ hθ hρθ hfast hslow htemp]
    with n hn
  rwa [norm_norm]

/-! ### The windows from the exponents -/

omit [MeasurableSpace X] in
/-- A subexponential step norm: `(1/n) log⁺‖A(Tⁿx)‖ → 0` gives `‖A(Tⁿx)‖ ≤ e^{nη}` eventually,
for every `η > 0`. -/
theorem eventually_norm_le_exp_of_tendsto_posLog {A : X → Matrix (Fin d) (Fin d) ℝ} {x : X}
    (htemp : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * Real.posLog ‖A (T^[n] x)‖) atTop (𝓝 0))
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ‖A (T^[n] x)‖ ≤ Real.exp η ^ n := by
  filter_upwards [htemp.eventually (eventually_lt_nhds hη), eventually_ge_atTop 1] with n hn hn1
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  rw [inv_mul_lt_iff₀ hnpos] at hn
  rw [← Real.exp_nat_mul]
  rcases (norm_nonneg (A (T^[n] x))).eq_or_lt with h0 | hpos
  · rw [← h0]; exact (Real.exp_pos _).le
  · calc ‖A (T^[n] x)‖ = Real.exp (Real.log ‖A (T^[n] x)‖) := (Real.exp_log hpos).symm
      _ ≤ Real.exp (n * η) :=
          Real.exp_le_exp.mpr (((le_max_right _ _).trans_eq Real.posLog_apply.symm).trans hn.le)

omit [MeasurableSpace X] in
/-- **Windows from the exponents.** Let the normalized logs of all singular values of `A⁽ⁿ⁾x`
converge to an antitone family `λⱼ`, let `(1/n) log⁺‖A(Tⁿx)‖ → 0`, and let `c > 0` with
`log c ≠ λⱼ` for all `j < d`. Then there are `k ≤ d` with `log c < λⱼ` exactly for `j < k`
(`j < d`), and `ρ ≥ 0`, `θ ≥ 1` with `ρθ < c`, such that eventually the singular values of index
`< k` exceed `cⁿ`, those of index `≥ k` are at most `ρⁿ`, and `‖A(Tⁿx)‖ ≤ θⁿ`. -/
theorem exists_windows_of_exponents [NeZero d] (A : X → Matrix (Fin d) (Fin d) ℝ) (x : X)
    {lam : ℕ → EReal} (hanti : Antitone lam)
    (hx : ∀ j, Tendsto (fun n => logSingularTermE A T j n x) atTop (𝓝 (lam j)))
    (htemp : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * Real.posLog ‖A (T^[n] x)‖) atTop (𝓝 0))
    {c : ℝ} (hc : 0 < c) (hgap : ∀ j < d, lam j ≠ (Real.log c : EReal)) :
    ∃ (k : ℕ) (ρ θ : ℝ), k ≤ d ∧ (∀ j < d, (j < k ↔ (Real.log c : EReal) < lam j)) ∧
      0 ≤ ρ ∧ 1 ≤ θ ∧ ρ * θ < c ∧
      (∀ᶠ n in atTop, ∀ j : Fin (Fintype.card (Fin d)), (j : ℕ) < k →
        c ^ n < (Matrix.toEuclideanLin (cocycle A T n x)).singularValues j) ∧
      (∀ᶠ n in atTop, ∀ j : Fin (Fintype.card (Fin d)), k ≤ (j : ℕ) →
        (Matrix.toEuclideanLin (cocycle A T n x)).singularValues j ≤ ρ ^ n) ∧
      (∀ᶠ n in atTop, ‖A (T^[n] x)‖ ≤ θ ^ n) := by
  classical
  have hex : ∃ k, k = d ∨ lam k < (Real.log c : EReal) := ⟨d, Or.inl rfl⟩
  set k := Nat.find hex with hkdef
  have hkd : k ≤ d := Nat.find_min' hex (Or.inl rfl)
  have hbelow : ∀ j < k, j < d ∧ (Real.log c : EReal) < lam j := by
    intro j hj
    have hnp := Nat.find_min hex hj
    push Not at hnp
    exact ⟨lt_of_lt_of_le hj hkd, lt_of_le_of_ne hnp.2 (hgap j (by omega)).symm⟩
  have hkspec := Nat.find_spec hex
  have habove : ∀ j, k ≤ j → j < d → lam j < (Real.log c : EReal) := by
    intro j hkj hjd
    rcases hkspec with h | h
    · omega
    · exact lt_of_le_of_lt (hanti hkj) h
  have hiff : ∀ j < d, (j < k ↔ (Real.log c : EReal) < lam j) := by
    intro j hjd
    refine ⟨fun h => (hbelow j h).2, fun h => ?_⟩
    by_contra hkj
    exact absurd (habove j (not_lt.mp hkj) hjd) (not_lt.mpr h.le)
  -- the slow exponent cap
  obtain ⟨r, hrc, hr⟩ : ∃ r : ℝ, r < Real.log c ∧ (k < d → lam k < r) := by
    by_cases hk : k < d
    · obtain ⟨r, h1, h2⟩ := EReal.lt_iff_exists_real_btwn.mp (habove k le_rfl hk)
      exact ⟨r, EReal.coe_lt_coe_iff.mp h2, fun _ => h1⟩
    · exact ⟨Real.log c - 1, by linarith, fun h => absurd h hk⟩
  set η := (Real.log c - r) / 2 with hη
  have hηpos : 0 < η := by rw [hη]; linarith
  refine ⟨k, Real.exp r, Real.exp η, hkd, hiff, (Real.exp_pos _).le,
    Real.one_le_exp hηpos.le, ?_, ?_, ?_, eventually_norm_le_exp_of_tendsto_posLog htemp hηpos⟩
  · rw [← Real.exp_add, ← Real.exp_log hc]
    exact Real.exp_lt_exp.mpr (by rw [hη]; linarith)
  · refine Filter.eventually_all.2 fun j => ?_
    by_cases hj : (j : ℕ) < k
    · filter_upwards [eventually_exp_lt_singularValue (hx j) (hbelow j hj).2] with n hn
      intro _
      rwa [Real.exp_nat_mul, Real.exp_log hc] at hn
    · exact Eventually.of_forall fun n h => absurd h hj
  · refine Filter.eventually_all.2 fun j => ?_
    have hjd : (j : ℕ) < d := lt_of_lt_of_eq j.isLt (Fintype.card_fin d)
    by_cases hj : k ≤ (j : ℕ)
    · have hlt : lam j < r := lt_of_le_of_lt (hanti hj) (hr (lt_of_le_of_lt hj hjd))
      filter_upwards [eventually_singularValue_le_exp (hx j) hlt] with n hn
      intro _
      rwa [Real.exp_nat_mul] at hn
    · exact Eventually.of_forall fun n h => absurd h hj

omit [MeasurableSpace X] in
/-- **Band-projector convergence at a gap, pointwise.** Under the hypotheses of
`exists_windows_of_exponents`, the band projectors `Pₙ(c)` converge. -/
theorem tendsto_bandProjector_of_exponents [NeZero d] (A : X → Matrix (Fin d) (Fin d) ℝ) (x : X)
    {lam : ℕ → EReal} (hanti : Antitone lam)
    (hx : ∀ j, Tendsto (fun n => logSingularTermE A T j n x) atTop (𝓝 (lam j)))
    (htemp : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * Real.posLog ‖A (T^[n] x)‖) atTop (𝓝 0))
    {c : ℝ} (hc : 0 < c) (hgap : ∀ j < d, lam j ≠ (Real.log c : EReal)) :
    ∃ P, Tendsto (fun n => bandProjector A T (Set.indicator (Set.Ioi c) 1) n x) atTop (𝓝 P) := by
  obtain ⟨k, ρ, θ, -, -, hρ, hθ, hρθ, hfast, hslow, htemp'⟩ :=
    exists_windows_of_exponents A x hanti hx htemp hc hgap
  exact exists_tendsto_cfc_of_summable (fun n => qpow A T n x) _
    (summable_norm_bandProjector_succ_sub_of_windows A x hc hρ hθ hρθ hfast hslow htemp')

/-- **Band-projector convergence, almost surely (Raghunathan).** Let `T` preserve the probability
measure `μ` and let `A` be a measurable, possibly singular generator with `log⁺‖A‖ ∈ L¹`. If
`(1/n) log σⱼ(A⁽ⁿ⁾x) → λⱼ` a.e. for an antitone family `λ` (as provided by
`exists_tendsto_logSingularTermE`), then for `μ`-a.e. `x`, for **every** `c > 0` with `log c`
different from all `λⱼ` (`j < d`), the band projectors `Pₙ(c)` converge. -/
theorem ae_tendsto_bandProjector_of_exponents [NeZero d] (hT : MeasurePreserving T μ μ)
    {A : X → Matrix (Fin d) (Fin d) ℝ} (hint : IntegrableLogNorm A μ)
    {lam : ℕ → EReal} (hanti : Antitone lam)
    (hlam : ∀ᵐ x ∂μ, ∀ j, Tendsto (fun n => logSingularTermE A T j n x) atTop (𝓝 (lam j))) :
    ∀ᵐ x ∂μ, ∀ c : ℝ, 0 < c → (∀ j < d, lam j ≠ (Real.log c : EReal)) →
      ∃ P, Tendsto (fun n => bandProjector A T (Set.indicator (Set.Ioi c) 1) n x) atTop
        (𝓝 P) := by
  filter_upwards [hlam, ae_tendsto_orbit_div_atTop_zero hT hint] with x hx htemp c hc hgap
  exact tendsto_bandProjector_of_exponents A x hanti hx htemp hc hgap

/-- **Slow-space convergence, almost surely.** In the setting of
`ae_tendsto_bandProjector_of_exponents`, the orthogonal projectors onto the finite-step slow spaces
`vSlowSingularStep A T c n x` converge, to the complement of the fast limit. -/
theorem ae_tendsto_orthProjMatrix_vSlowSingularStep [NeZero d] (hT : MeasurePreserving T μ μ)
    {A : X → Matrix (Fin d) (Fin d) ℝ} (hint : IntegrableLogNorm A μ)
    {lam : ℕ → EReal} (hanti : Antitone lam)
    (hlam : ∀ᵐ x ∂μ, ∀ j, Tendsto (fun n => logSingularTermE A T j n x) atTop (𝓝 (lam j))) :
    ∀ᵐ x ∂μ, ∀ c : ℝ, 0 < c → (∀ j < d, lam j ≠ (Real.log c : EReal)) →
      ∃ P, Tendsto (fun n => bandProjector A T (Set.indicator (Set.Ioi c) 1) n x) atTop (𝓝 P) ∧
        Tendsto (fun n => orthProjMatrix (vSlowSingularStep A T c n x)) atTop (𝓝 (1 - P)) := by
  filter_upwards [ae_tendsto_bandProjector_of_exponents hT hint hanti hlam] with x hx c hc hgap
  obtain ⟨P, hP⟩ := hx c hc hgap
  exact ⟨P, hP, tendsto_orthProjMatrix_vSlowSingularStep_of_tendsto_bandProjector A T c x hP⟩

/-! ### Measurability of pointwise limits of projectors -/

/-- **Pointwise-limit measurability of a subspace family.** If there is a sequence
`P : ℕ → X → Matrix (Fin d) (Fin d) ℝ` of measurable matrix families with, for every `x`,
`P n x → orthProjMatrix (V x)`, then `MeasurableSubspace V` (entrywise
`measurable_of_tendsto_metrizable`). -/
theorem measurableSubspace_of_tendsto_orthProjMatrix
    (V : X → Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (P : ℕ → X → Matrix (Fin d) (Fin d) ℝ) (hP : ∀ n, Measurable (P n))
    (hconv : ∀ x, Tendsto (fun n => P n x) atTop (𝓝 (orthProjMatrix (V x)))) :
    MeasurableSubspace V := by
  unfold MeasurableSubspace
  refine measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j => ?_
  have hentry : ∀ n : ℕ, Measurable fun x => P n x i j :=
    fun n => (measurable_pi_apply j).comp ((measurable_pi_apply i).comp (hP n))
  refine measurable_of_tendsto_metrizable hentry ?_
  refine tendsto_pi_nhds.2 fun x => ?_
  exact tendsto_pi_nhds.1 (tendsto_pi_nhds.1 (hconv x) i) j

end ErgodicTheory
