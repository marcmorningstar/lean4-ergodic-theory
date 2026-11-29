/-
Copyright (c) 2026 Marcel Morgenstern. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcel Morgenstern
-/
module

public import ErgodicTheory.Lyapunov.Ruelle.ReverseEntryBound
public import ErgodicTheory.Lyapunov.Ruelle.SpectralUpperBound
public import ErgodicTheory.Lyapunov.Forward
public import ErgodicTheory.Lyapunov.Forward.SpectralFiltration
public import ErgodicTheory.Lyapunov.OseledetsLimit.Limit
public import ErgodicTheory.Lyapunov.StratumLogGrowthBounds
public import ErgodicTheory.Cocycle.Basic

/-!
# The per-vector spectral upper bound on the limit slow space

For an ergodic cocycle `A⁽ⁿ⁾ = cocycle A T n` of invertible matrices over `(X, μ, T)`, a
vector in the limit slow space `vslow A T (exp t) x` has normalized log-growth bounded above
by the threshold `t`:

  `∀ᵐ x, ∀ t, ∀ v ∈ vslow A T (exp t) x, v ≠ 0 →`
  `      limsup (1/n) log ‖A⁽ⁿ⁾ v‖ ≤ t`.

The reverse-side overlap transfer of `ErgodicTheory.RuelleCofactor` combines with the
almost-everywhere singular-value asymptotics to yield this bound.

## Main results

* `ErgodicTheory.specTerm_envelope_slow`: at a slow singular index (one whose exponent satisfies
  `lamj ≤ lami`), the spectral term obeys `specTerm ≤ exp(n(2 lami + ε))` eventually, by pure
  SVD and Cauchy–Schwarz; no overlap-decay input is needed.
* `ErgodicTheory.reverse_graded_overlap_bound`: for orthonormal bases `b, b'`, forward graded decay
  of the change-of-basis entries together with Ruelle's cofactor bound yields the
  transposed-graded reverse decay.
* `ErgodicTheory.limsup_le_of_mem_vslow`: the per-vector spectral upper bound itself.

## Implementation notes

The bound `limsup_le_of_mem_vslow` follows from the envelope criterion
`limsup_inv_mul_log_norm_cocycle_apply_le`. Its two side conditions are:
positivity `0 < ‖A⁽ⁿ⁾ v‖` for every `n` from `cocycle_apply_ne_zero` (`det (A x) ≠ 0` makes
`A⁽ⁿ⁾` invertible, hence injective on `v ≠ 0`), and the `IsCoboundedUnder (· ≤ ·)` condition
from a bounded-below lower bound (`isCoboundedUnder_le_of_boundedUnder_ge`).

The criterion takes the per-index envelope `specTerm ≤ exp(n(2t + ε))` for every spectral
index `j`. Slow indices (`lam j ≤ t`) follow from `specTerm_envelope_slow`. Fast indices
(`t < lam j`) rest on Ruelle's chain of singular-value estimates and enter through the
hypothesis `hbridge`, the fast-index `specTerm` envelope, which
`ErgodicTheory.vslow_bridge_bound_of_forward_graded` derives from the forward graded overlap
bound, slow orthogonality of the limit eigenbasis, and (through
`reverse_graded_overlap_bound`) Ruelle's reverse-side cofactor bound for orthogonal matrices
(`ErgodicTheory.RuelleCofactor.entry_reverse_bound_of_orthogonal`).

## References

* David Ruelle, *Ergodic theory of differentiable dynamical systems*,
  Publ. Math. IHÉS **50** (1979), 27–58
-/

@[expose] public section

open MeasureTheory Filter Topology Matrix
open scoped RealInnerProductSpace BigOperators

noncomputable section

namespace ErgodicTheory

variable {X : Type*} [MeasurableSpace X] {μ : MeasureTheory.Measure X}
variable {d : ℕ} {T : X → X}

/-- `IsCoboundedUnder (·≤·)` of a sequence follows from it being bounded below. -/
theorem isCoboundedUnder_le_of_boundedUnder_ge {f : ℕ → ℝ}
    (h : IsBoundedUnder (· ≥ ·) atTop f) : IsCoboundedUnder (· ≤ ·) atTop f :=
  h.isCoboundedUnder_le

/-! ## Positivity of the cocycle applied to a nonzero vector -/

omit [MeasurableSpace X] in
/-- **Positivity of `‖A⁽ⁿ⁾ v‖`.**  Since `det (A x) ≠ 0`, every
cocycle matrix `A⁽ⁿ⁾` is invertible, hence `toEuclideanLin (A⁽ⁿ⁾)` is injective, so it sends the
nonzero `v` to a nonzero (positive-norm) vector for *every* `n`. -/
theorem eventually_pos_norm_cocycle_apply
    {A : X → Matrix (Fin d) (Fin d) ℝ} (hA : ∀ x, (A x).det ≠ 0) (x : X)
    {v : EuclideanSpace ℝ (Fin d)} (hv : v ≠ 0) :
    ∀ᶠ n : ℕ in atTop, 0 < ‖Matrix.toEuclideanLin (cocycle A T n x) v‖ := by
  filter_upwards with n
  exact norm_pos_iff.mpr (cocycle_apply_ne_zero (T := T) hA n x hv)

/-! ## The slow-index `specTerm` envelope -/

omit [MeasurableSpace X] in
/-- The squared overlap with the orthonormal Gram eigenbasis is bounded by `‖v‖²`
(Cauchy–Schwarz, the basis vectors being unit). -/
theorem inner_sq_sortedGramEigenbasis_le
    (A : X → Matrix (Fin d) (Fin d) ℝ) (n : ℕ) (x : X) (v : EuclideanSpace ℝ (Fin d))
    (j : Fin (Fintype.card (Fin d))) :
    (inner ℝ v (sortedGramEigenbasis A T n x j) : ℝ) ^ 2 ≤ ‖v‖ ^ 2 := by
  have hcs : |(inner ℝ v (sortedGramEigenbasis A T n x j) : ℝ)|
      ≤ ‖v‖ * ‖sortedGramEigenbasis A T n x j‖ :=
    abs_real_inner_le_norm v _
  have hunit : ‖sortedGramEigenbasis A T n x j‖ = 1 :=
    (sortedGramEigenbasis A T n x).orthonormal.1 j
  rw [hunit, mul_one] at hcs
  nlinarith [abs_nonneg (inner ℝ v (sortedGramEigenbasis A T n x j) : ℝ), hcs, norm_nonneg v,
    sq_abs (inner ℝ v (sortedGramEigenbasis A T n x j) : ℝ)]

/-- A nonnegative constant `C` is eventually dominated by `exp(n·δ)` for any `δ > 0`. -/
theorem eventually_const_le_exp (C : ℝ) (hC : 0 ≤ C) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, C ≤ Real.exp ((n : ℝ) * δ) := by
  rcases eq_or_lt_of_le hC with hC0 | hCpos
  · filter_upwards with n; rw [← hC0]; exact Real.exp_nonneg _
  · have hgrow : Tendsto (fun n : ℕ => Real.exp ((n : ℝ) * δ)) atTop atTop :=
      Real.tendsto_exp_atTop.comp
        (Filter.Tendsto.atTop_mul_const hδ tendsto_natCast_atTop_atTop)
    exact hgrow.eventually_ge_atTop C

omit [MeasurableSpace X] in
/-- **The slow-index `specTerm` envelope.**  If the `j`-th singular exponent converges to
`lamj ≤ lami` (a *slow* index), then `specTermⱼ(n) ≤ exp(n(2 lami + ε))` eventually, for
every `ε > 0`.  Pure SVD + Cauchy–Schwarz: `specTerm = σⱼ²·⟪v,uⱼ⟫² ≤ σⱼ²·‖v‖²`, with
`σⱼ² ≤ exp(n(2lamj+ε/2)) ≤ exp(n(2lami+ε/2))` and `‖v‖² ≤ exp(n·ε/2)` eventually.  No
overlap-decay input is needed at a slow index. -/
theorem specTerm_envelope_slow
    {A : X → Matrix (Fin d) (Fin d) ℝ} (hA : ∀ x, (A x).det ≠ 0) {x : X}
    {v : EuclideanSpace ℝ (Fin d)} {lami lamj : ℝ} (j : Fin (Fintype.card (Fin d)))
    (hjd : (j : ℕ) < d)
    (hσ : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ *
        Real.log ((Matrix.toEuclideanLin (cocycle A T n x)).singularValues j)) atTop (𝓝 lamj))
    (hslow : lamj ≤ lami) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      specTerm T A n x v j ≤ Real.exp ((n : ℝ) * (2 * lami + ε)) := by
  intro ε hε
  have hσpos : ∀ n : ℕ, 1 ≤ n →
      0 < (Matrix.toEuclideanLin (cocycle A T n x)).singularValues j :=
    fun n _ => singularValues_cocycle_pos hA n x hjd
  have hσenv := eventually_sq_singularValue_le_exp (T := T) j hσpos hσ (ε/2) (by linarith)
  have hCdom :=
    eventually_const_le_exp (‖v‖ ^ 2) (sq_nonneg _) (show (0:ℝ) < ε/2 by linarith)
  filter_upwards [hσenv, hCdom] with n hσn hCn
  rw [specTerm]
  have hov : (inner ℝ v (sortedGramEigenbasis A T n x j) : ℝ) ^ 2 ≤ ‖v‖ ^ 2 :=
    inner_sq_sortedGramEigenbasis_le A n x v j
  calc (Matrix.toEuclideanLin (cocycle A T n x)).singularValues j ^ 2
          * (inner ℝ v (sortedGramEigenbasis A T n x j) : ℝ) ^ 2
      ≤ Real.exp ((n : ℝ) * (2 * lamj + ε/2)) * ‖v‖ ^ 2 := by
        apply mul_le_mul hσn hov (by positivity) (Real.exp_nonneg _)
    _ ≤ Real.exp ((n : ℝ) * (2 * lamj + ε/2)) * Real.exp ((n : ℝ) * (ε/2)) :=
        mul_le_mul_of_nonneg_left hCn (Real.exp_nonneg _)
    _ = Real.exp ((n : ℝ) * (2 * lamj + ε/2) + (n : ℝ) * (ε/2)) := by rw [← Real.exp_add]
    _ ≤ Real.exp ((n : ℝ) * (2 * lami + ε)) := by
        apply Real.exp_le_exp.mpr
        have hnn : (0 : ℝ) ≤ (n : ℝ) := by positivity
        nlinarith [hslow, hnn]

/-! ## The reverse-side graded overlap transfer

An orthonormal change-of-basis matrix `S i j = ⟪b' j, b i⟫` is orthogonal (`S Sᵀ = 1`, pure
Parseval).  If its *forward* (level-increasing) entries decay at the graded rate
`c·exp(-(g j - g i)₊)`, then Ruelle's cofactor bound
(`RuelleCofactor.entry_reverse_bound_of_orthogonal`) transfers this to the *reverse*
(level-decreasing) entries: `|S i j| ≤ (d-1)!·c^{d-1}·exp(-(g i - g j))`. -/

open scoped Matrix in
/-- **Reverse-side graded overlap transfer.**  For orthonormal bases `b, b'` of a
finite-dimensional real inner product space, the change-of-basis matrix `S i j = ⟪b' j, b i⟫` is
orthogonal; given the forward graded decay of its entries, Ruelle's cofactor bound
`RuelleCofactor.entry_reverse_bound_of_orthogonal` yields the transposed-graded reverse bound on
every entry. -/
theorem reverse_graded_overlap_bound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b b' : OrthonormalBasis (Fin d) ℝ E) (g : Fin d → ℝ) (c : ℝ) (hc : 1 ≤ c)
    (hfwd : ∀ a e : Fin d,
      |(inner ℝ (b' e) (b a) : ℝ)| ≤ c * Real.exp (-(max (g e - g a) 0))) :
    ∀ i j : Fin d, |(inner ℝ (b' j) (b i) : ℝ)|
      ≤ (d - 1).factorial * c ^ (d - 1) * Real.exp (-(g i - g j)) := by
  set S : Matrix (Fin d) (Fin d) ℝ :=
    Matrix.of (fun i j => (inner ℝ (b' j) (b i) : ℝ)) with hS
  have hortho : S * Sᵀ = 1 := by
    ext i k
    simp only [hS, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
    have key := (b').sum_inner_mul_inner (b i) (b k)
    have hrw : ∀ e, (inner ℝ (b' e) (b i) : ℝ) * (inner ℝ (b' e) (b k) : ℝ)
        = (inner ℝ (b i) (b' e) : ℝ) * (inner ℝ (b' e) (b k) : ℝ) := by
      intro e; rw [real_inner_comm (b' e) (b i)]
    simp_rw [hrw]
    rw [key, (orthonormal_iff_ite.mp b.orthonormal i k)]
  exact RuelleCofactor.entry_reverse_bound_of_orthogonal S hortho g c hc hfwd

/-! ## The per-vector spectral upper bound

The slow indices (`lam j ≤ t`) need no Ruelle input; they follow from
`specTerm_envelope_slow`. The fast indices (`t < lam j`) enter through the hypothesis
`hbridge`, the fast-index `specTerm` envelope, which `vslow_bridge_bound_of_forward_graded`
derives from Ruelle's chain of singular-value estimates.
-/

/-- **Per-vector spectral upper bound on the limit slow space.**

For `μ`-a.e. `x`, every threshold `t`, and every nonzero `v` in the limit slow space
`vslow A T (exp t) x`, the cocycle growth obeys `limsup (1/n) log ‖A⁽ⁿ⁾ v‖ ≤ t`, provided the
fast-index `specTerm` envelope `hbridge` holds.

The proof feeds the envelope criterion `limsup_inv_mul_log_norm_cocycle_apply_le` the
per-index `specTerm` envelopes: slow indices (`lam j ≤ t`) from `specTerm_envelope_slow`;
fast indices (`t < lam j`) from `hbridge` (established by
`vslow_bridge_bound_of_forward_graded`). Positivity and the cobounded side condition follow
from `cocycle_apply_ne_zero` and `isBoundedUnder_log_norm_cocycle_apply`. -/
theorem limsup_le_of_mem_vslow
    [MeasureTheory.IsProbabilityMeasure μ] [NeZero d]
    (hT : Ergodic T μ)
    {A : X → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ x, (A x).det ≠ 0) (hAmeas : Measurable A)
    (hint : IntegrableLogNorm A μ) (hint' : IntegrableLogNorm (fun x => (A x)⁻¹) μ)
    -- `lam`: the deterministic per-index singular exponents.
    (lam : ℕ → ℝ)
    (hlam : ∀ i : ℕ, i < d → ∀ᵐ x ∂μ, Tendsto
        (fun n : ℕ => (n : ℝ)⁻¹ *
          Real.log ((Matrix.toEuclideanLin (cocycle A T n x)).singularValues i))
        atTop (𝓝 (lam i)))
    -- `hbridge`: the fast-index `specTerm` envelope.
    (hbridge : ∀ᵐ x ∂μ, ∀ t : ℝ, ∀ v ∈ vslow A T (Real.exp t) x, v ≠ 0 →
        ∀ j : Fin (Fintype.card (Fin d)), t < lam (j : ℕ) → ∀ ε > 0,
          ∀ᶠ n : ℕ in atTop,
          specTerm T A n x v j ≤ Real.exp ((n : ℝ) * (2 * t + ε))) :
    ∀ᵐ x ∂μ, ∀ t : ℝ, ∀ v ∈ vslow A T (Real.exp t) x, v ≠ 0 →
      Filter.limsup (fun n : ℕ => (n : ℝ)⁻¹ *
        Real.log ‖Matrix.toEuclideanLin (cocycle A T n x) v‖) Filter.atTop ≤ t := by
  have hcard : Fintype.card (Fin d) = d := Fintype.card_fin d
  -- intersect the (finitely many) per-index a.e. singular-limit sets.
  have hallσ : ∀ᵐ x ∂μ, ∀ j : Fin (Fintype.card (Fin d)), Tendsto
      (fun n : ℕ => (n : ℝ)⁻¹ *
        Real.log ((Matrix.toEuclideanLin (cocycle A T n x)).singularValues j))
      atTop (𝓝 (lam (j : ℕ))) := by
    rw [MeasureTheory.ae_all_iff]
    intro j
    have hjd : (j : ℕ) < d := lt_of_lt_of_eq j.2 hcard
    exact hlam (j : ℕ) hjd
  have hcob := isBoundedUnder_log_norm_cocycle_apply hT A hA hAmeas hint hint'
  filter_upwards [hallσ, hcob, hbridge] with x hσx hcobx hbridgex
  intro t v hvmem hv
  -- positivity (every `n`) and the cobounded side-condition.
  have hpos : ∀ᶠ n : ℕ in atTop, 0 < ‖Matrix.toEuclideanLin (cocycle A T n x) v‖ :=
    eventually_pos_norm_cocycle_apply hA x hv
  have hbddge : IsBoundedUnder (· ≥ ·) atTop (fun n : ℕ => (n : ℝ)⁻¹ *
      Real.log ‖Matrix.toEuclideanLin (cocycle A T n x) v‖) := (hcobx v hv).2
  have hcobdd : IsCoboundedUnder (· ≤ ·) atTop (fun n : ℕ => (n : ℝ)⁻¹ *
      Real.log ‖Matrix.toEuclideanLin (cocycle A T n x) v‖) :=
    isCoboundedUnder_le_of_boundedUnder_ge hbddge
  -- the fast-index `specTerm` envelope.
  have hfast : ∀ j : Fin (Fintype.card (Fin d)), t < lam (j : ℕ) → ∀ ε > 0,
      ∀ᶠ n : ℕ in atTop,
      specTerm T A n x v j ≤ Real.exp ((n : ℝ) * (2 * t + ε)) :=
    hbridgex t v hvmem hv
  -- per-index envelope: slow (derived) vs fast (above).
  have henv : ∀ j : Fin (Fintype.card (Fin d)), ∀ ε > 0,
      ∀ᶠ n : ℕ in atTop, specTerm T A n x v j ≤ Real.exp ((n : ℝ) * (2 * t + ε)) := by
    intro j
    by_cases hsl : lam (j : ℕ) ≤ t
    · have hjd : (j : ℕ) < d := lt_of_lt_of_eq j.2 hcard
      exact specTerm_envelope_slow hA j hjd (hσx j) hsl
    · exact hfast j (not_le.mp hsl)
  exact limsup_inv_mul_log_norm_cocycle_apply_le T A x v t henv hpos hcobdd

end ErgodicTheory
