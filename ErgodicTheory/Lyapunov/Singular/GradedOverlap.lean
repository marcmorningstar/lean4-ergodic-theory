/-
Copyright (c) 2026 Marcel Morgenstern. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcel Morgenstern
-/
module

public import ErgodicTheory.Lyapunov.Singular.BandLimit
public import ErgodicTheory.Lyapunov.TopGapEnvelope
public import ErgodicTheory.Lyapunov.Ruelle.ReverseEntryBound
public import ErgodicTheory.Lyapunov.Singular.Borel.LambdaBarEReal

/-!
# Graded overlap estimates and the growth of the limit slow spaces of a singular cocycle

Let `A` be a possibly-singular cocycle with per-index exponents `λⱼ ∈ [−∞, ∞)`
(`ErgodicTheory.exists_tendsto_logSingularTermE`) and subexponential one-step norms. Write
`uⱼ(n)` for the right-singular basis of `A⁽ⁿ⁾x` (`ErgodicTheory.sortedGramEigenbasis`).

This file proves, without invertibility, Ruelle's graded estimates between the singular bases at
two times `n ≤ m`:

* forward: `|⟨uₑ(m), uₐ(n)⟩| ≲ e^{−n(λₑ − λₐ − δ)}` when `λₑ > λₐ`, from the multi-stratum band-mass
  envelope of `ErgodicTheory.TopGapMassEnvelope`;
* reverse: `|⟨uⱼ(m), uᵢ(n)⟩| ≲ e^{−n(λᵢ − λⱼ − δ)}` for all `i, j`, by Ruelle's cofactor argument
  for the orthogonal change of basis
  (`ErgodicTheory.RuelleCofactor.entry_reverse_bound_of_orthogonal`).

The exponents `−∞` are handled by a real surrogate `surrogateExp lam L` which replaces `−∞` by a
floor `L` below every finite exponent; the localization windows are only required above the floor
(`ErgodicTheory.Localized`). Letting `m → ∞`, the reverse estimate controls the components of a
vector of the limit slow space `ker P(c)` along the fast directions at time `n`, which yields
(`ErgodicTheory.lambdaBarE_le_of_limit_slow`) that its growth is at most every real number above
the exponents below `log c`.

## Main definitions

* `ErgodicTheory.surrogateExp` — the real surrogate of an `EReal` exponent family.

## Main results

* `ErgodicTheory.topGapMassEnvelope_surrogate` — the band-mass envelope for the surrogate exponents.
* `ErgodicTheory.eventually_abs_inner_le_reverse` — the reverse graded estimate.
* `ErgodicTheory.lambdaBarE_le_of_limit_slow` — the growth bound on the limit slow space.

## References

* D. Ruelle, *Ergodic theory of differentiable dynamical systems*,
  Publ. Math. IHÉS **50** (1979), 27–58 (Proposition 1.3 and Lemma 1.4).
* M. S. Raghunathan, *A proof of Oseledec's multiplicative ergodic theorem*,
  Israel J. Math. **32** (1979), 356–362.
-/

@[expose] public section

open MeasureTheory Filter Topology Matrix
open scoped Matrix.Norms.L2Operator RealInnerProductSpace

noncomputable section

namespace ErgodicTheory

variable {X : Type*} [MeasurableSpace X] {T : X → X} {d : ℕ}

/-! ### The real surrogate of the exponents -/

/-- The real surrogate of an exponent family: `−∞` is replaced by the floor `L`. -/
def surrogateExp (lam : ℕ → EReal) (L : ℝ) (j : ℕ) : ℝ :=
  if lam j = ⊥ then L else (lam j).toReal

theorem coe_surrogateExp_of_ne_bot {lam : ℕ → EReal} {L : ℝ} {j : ℕ} (hb : lam j ≠ ⊥)
    (ht : lam j ≠ ⊤) : (surrogateExp lam L j : EReal) = lam j := by
  simp only [surrogateExp, hb, ↓reduceIte]
  exact EReal.coe_toReal ht hb

theorem le_coe_surrogateExp {lam : ℕ → EReal} {L : ℝ} {j : ℕ} (ht : lam j ≠ ⊤) :
    lam j ≤ surrogateExp lam L j := by
  by_cases hb : lam j = ⊥
  · rw [hb]; exact bot_le
  · rw [coe_surrogateExp_of_ne_bot hb ht]

theorem floor_le_surrogateExp {lam : ℕ → EReal} {L : ℝ} {j : ℕ} (ht : lam j ≠ ⊤)
    (hL : lam j ≠ ⊥ → (L : EReal) < lam j) : L ≤ surrogateExp lam L j := by
  by_cases hb : lam j = ⊥
  · simp [surrogateExp, hb]
  · rw [← EReal.coe_le_coe_iff, coe_surrogateExp_of_ne_bot hb ht]
    exact (hL hb).le

theorem coe_surrogateExp_of_floor_lt {lam : ℕ → EReal} {L : ℝ} {j : ℕ} (ht : lam j ≠ ⊤)
    (h : L < surrogateExp lam L j) : (surrogateExp lam L j : EReal) = lam j := by
  by_cases hb : lam j = ⊥
  · simp [surrogateExp, hb] at h
  · exact coe_surrogateExp_of_ne_bot hb ht

/-! ### Localization and tempering windows for the surrogate -/

omit [MeasurableSpace X] in
/-- **Localization for the surrogate.** If `(1/n) log σⱼ(A⁽ⁿ⁾x) → λⱼ < ⊤` for all `j`, the
singular values are localized around the surrogate exponents, the lower window being required
only above the floor `L`. -/
theorem exists_localized_surrogate {A : X → Matrix (Fin d) (Fin d) ℝ} {x : X}
    {lam : ℕ → EReal} (htop : ∀ j, lam j < ⊤)
    (hx : ∀ j, Tendsto (fun n => logSingularTermE A T j n x) atTop (𝓝 (lam j)))
    (L : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, Localized A T x (surrogateExp lam L) L η N := by
  set s := surrogateExp lam L with hs
  have hev : ∀ j : ℕ, ∀ᶠ t : ℕ in atTop, 1 ≤ t ∧
      (Matrix.toEuclideanLin (cocycle A T t x)).singularValues j
        ≤ Real.exp (t * (s j + η / 2)) ∧
      (L < s j → Real.exp (t * (s j - η / 2))
        < (Matrix.toEuclideanLin (cocycle A T t x)).singularValues j) := by
    intro j
    have hup : lam j < ((s j + η / 2 : ℝ) : EReal) :=
      lt_of_le_of_lt (le_coe_surrogateExp (L := L) (htop j).ne)
        (EReal.coe_lt_coe_iff.2 (by linarith))
    by_cases hLs : L < s j
    · have hlo : ((s j - η / 2 : ℝ) : EReal) < lam j := by
        rw [← coe_surrogateExp_of_floor_lt (htop j).ne hLs]
        exact EReal.coe_lt_coe_iff.2 (by linarith)
      filter_upwards [eventually_ge_atTop 1, eventually_singularValue_le_exp (hx j) hup,
        eventually_exp_lt_singularValue (hx j) hlo] with t h1 h2 h3
      exact ⟨h1, h2, fun _ => h3⟩
    · filter_upwards [eventually_ge_atTop 1, eventually_singularValue_le_exp (hx j) hup]
        with t h1 h2
      exact ⟨h1, h2, fun h => absurd h hLs⟩
  have hall : ∀ᶠ t : ℕ in atTop, ∀ j : Fin d, 1 ≤ t ∧
      (Matrix.toEuclideanLin (cocycle A T t x)).singularValues j
        ≤ Real.exp (t * (s j + η / 2)) ∧
      (L < s j → Real.exp (t * (s j - η / 2))
        < (Matrix.toEuclideanLin (cocycle A T t x)).singularValues j) :=
    Filter.eventually_all.2 fun j => hev j
  obtain ⟨N, hN⟩ := eventually_atTop.1 hall
  refine ⟨N, fun t ht j hj => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hN t ht ⟨j, hj⟩
  have hσ := (Matrix.toEuclideanLin (cocycle A T t x)).singularValues_nonneg j
  refine ⟨fun hL => ?_, ?_⟩
  · have hlt : Real.exp (s j - η / 2) ^ t
        < (Matrix.toEuclideanLin (cocycle A T t x)).singularValues j := by
      rw [← Real.exp_nat_mul]; exact h3 hL
    calc Real.exp (s j - η) < Real.exp (s j - η / 2) := Real.exp_lt_exp.2 (by linarith)
      _ < _ := (lt_rpow_inv_iff_pow_lt hσ (Real.exp_pos _) h1).2 hlt
  · have hle : (Matrix.toEuclideanLin (cocycle A T t x)).singularValues j
        ≤ Real.exp (s j + η / 2) ^ t := by
      rw [← Real.exp_nat_mul]; exact h2
    calc _ ≤ Real.exp (s j + η / 2) := (rpow_inv_le_iff_le_pow hσ (Real.exp_pos _) h1).2 hle
      _ < Real.exp (s j + η) := Real.exp_lt_exp.2 (by linarith)

omit [MeasurableSpace X] in
/-- **Tempering from `log⁺`.** `(1/n) log⁺‖A(Tⁿx)‖ → 0` gives the tempering windows. -/
theorem exists_tempered_of_tendsto_posLog {A : X → Matrix (Fin d) (Fin d) ℝ} {x : X}
    (htemp : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * Real.posLog ‖A (T^[n] x)‖) atTop (𝓝 0))
    {η : ℝ} (hη : 0 < η) : ∃ N : ℕ, Tempered A T x η N := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_norm_le_exp_of_tendsto_posLog htemp hη)
  exact ⟨N, fun t ht => by rw [Real.exp_nat_mul]; exact hN t ht⟩

omit [MeasurableSpace X] in
/-- **The band-mass envelope for the surrogate exponents.** With a floor `L` below every finite
exponent, the multi-stratum band-mass envelope holds for the surrogate exponents. -/
theorem topGapMassEnvelope_surrogate [NeZero d] {A : X → Matrix (Fin d) (Fin d) ℝ} {x : X}
    {lam : ℕ → EReal} (htop : ∀ j, lam j < ⊤)
    (hx : ∀ j, Tendsto (fun n => logSingularTermE A T j n x) atTop (𝓝 (lam j)))
    (htemp : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * Real.posLog ‖A (T^[n] x)‖) atTop (𝓝 0))
    {L : ℝ} (hL : ∀ j < d, lam j ≠ ⊥ → (L : EReal) < lam j) :
    TopGapMassEnvelope A T (surrogateExp lam L) x := by
  obtain ⟨G, hG, hGgap⟩ := exists_distinctGap (d := d) (surrogateExp lam L)
  have hLs : ∀ j : Fin d, L ≤ surrogateExp lam L (j : ℕ) :=
    fun j => floor_le_surrogateExp (htop j).ne (hL j j.isLt)
  have hlocAll := fun η (hη : 0 < η) => exists_localized_surrogate (A := A) (x := x) htop hx L hη
  have htmpAll := fun η (hη : 0 < η) => exists_tempered_of_tendsto_posLog (A := A) htemp hη
  exact topGapMassEnvelope_of_perStratum x _ hG hGgap hLs hlocAll
    (fun a e hgap => perStratumEnvelope_of_lt x _ hG hGgap hLs hlocAll htmpAll a _ hgap ⟨e, rfl⟩)

/-! ### Forward and reverse graded overlaps between two times -/

omit [MeasurableSpace X] in
/-- A component along a fast singular direction is bounded by the band mass. -/
theorem abs_inner_le_norm_bandProjector_apply (A : X → Matrix (Fin d) (Fin d) ℝ)
    (m : ℕ) (x : X) (c : ℝ) {j : Fin (Fintype.card (Fin d))} (hj : j ∈ hiBand A T m x c)
    (w : EuclideanSpace ℝ (Fin d)) :
    |⟪sortedGramEigenbasis A T m x j, w⟫|
      ≤ ‖Matrix.toEuclideanLin (bandProjector A T (Set.indicator (Set.Ioi c) 1) m x) w‖ := by
  rw [toEuclideanLin_bandProjector_eq_fastProj]
  have h := (chainSVD A T x).normSq_fastProj m (hiBand A T m x c) w
  simp only [chainSVD_e] at h
  have hle : ⟪sortedGramEigenbasis A T m x j, w⟫ ^ 2
      ≤ ‖(chainSVD A T x).fastProj m (hiBand A T m x c) w‖ ^ 2 := by
    rw [h]
    exact Finset.single_le_sum (f := fun i => ⟪sortedGramEigenbasis A T m x i, w⟫ ^ 2)
      (fun i _ => sq_nonneg _) hj
  rw [← sq_abs] at hle
  exact (pow_le_pow_iff_left₀ (abs_nonneg _) (norm_nonneg _) two_ne_zero).1 hle

omit [MeasurableSpace X] in
/-- **Forward graded overlap.** For `δ > 0` there is `C ≥ 1` such that eventually in `n`, for all
`m ≥ n` and all indices with `sₐ < sₑ` (surrogate exponents),
`|⟨uₑ(m), uₐ(n)⟩| ≤ C·e^{−n(sₑ − sₐ − δ)}`. -/
theorem exists_forward_overlap [NeZero d] {A : X → Matrix (Fin d) (Fin d) ℝ} {x : X}
    {lam : ℕ → EReal} (htop : ∀ j, lam j < ⊤)
    (hx : ∀ j, Tendsto (fun n => logSingularTermE A T j n x) atTop (𝓝 (lam j)))
    (htemp : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * Real.posLog ‖A (T^[n] x)‖) atTop (𝓝 0))
    {L : ℝ} (hL : ∀ j < d, lam j ≠ ⊥ → (L : EReal) < lam j) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, n ≤ m →
      ∀ a e : Fin (Fintype.card (Fin d)),
        surrogateExp lam L a < surrogateExp lam L e →
        |⟪sortedGramEigenbasis A T m x e, sortedGramEigenbasis A T n x a⟫|
          ≤ C * Real.exp (-(n : ℝ) * (surrogateExp lam L e - surrogateExp lam L a - δ)) := by
  set s := surrogateExp lam L with hs
  obtain ⟨C, hC1, hCpair⟩ := topGapMassEnvelope_surrogate htop hx htemp hL δ hδ
  refine ⟨C, hC1, ?_⟩
  have hpair : ∀ p : Fin (Fintype.card (Fin d)) × Fin (Fintype.card (Fin d)),
      ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, n ≤ m → s p.1 < s p.2 →
        |⟪sortedGramEigenbasis A T m x p.2, sortedGramEigenbasis A T n x p.1⟫|
          ≤ C * Real.exp (-(n : ℝ) * (s p.2 - s p.1 - δ)) := by
    rintro ⟨a, e⟩
    by_cases hgap : s a < s e
    · set a' : Fin d := ⟨a, lt_of_lt_of_eq a.isLt (Fintype.card_fin d)⟩
      set e' : Fin d := ⟨e, lt_of_lt_of_eq e.isLt (Fintype.card_fin d)⟩
      obtain ⟨c₀, hlo, hhi, hgapc, -⟩ := exists_topgap_cut s (a := a') (e := e') hgap
      have hc₀ : 0 < c₀ := (Real.exp_pos _).trans hlo
      have hlogc : Real.log c₀ < s e := (Real.log_lt_iff_lt_exp hc₀).2 hhi
      have hmass := hCpair a' e' hgap c₀ hlo hhi hgapc
      obtain ⟨N, hloc⟩ := exists_localized_surrogate (A := A) (x := x) htop hx L
        (η := s e - Real.log c₀) (by linarith)
      have hLe : L < s e :=
        lt_of_le_of_lt
        (floor_le_surrogateExp (htop a).ne (hL a (lt_of_lt_of_eq a.isLt (Fintype.card_fin d)))) hgap
      filter_upwards [hmass, eventually_ge_atTop (max N 1)] with n hn hnN m hm _
      have hmN : N ≤ m := (le_max_left _ _).trans (hnN.trans hm)
      have hm1 : 1 ≤ m := (le_max_right _ _).trans (hnN.trans hm)
      have hmem : e ∈ hiBand A T m x c₀ := by
        rw [hiBand, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [qpow_eigenvalue_eq_rpow]
        have h := (hloc m hmN e (lt_of_lt_of_eq e.isLt (Fintype.card_fin d))).1 hLe
        rwa [sub_sub_cancel, Real.exp_log hc₀] at h
      exact (abs_inner_le_norm_bandProjector_apply A m x c₀ hmem _).trans (hn m hm)
    · exact Eventually.of_forall fun n m _ h => absurd h hgap
  filter_upwards [Filter.eventually_all.2 hpair] with n hn m hm a e hae
  exact hn (a, e) m hm hae

omit [MeasurableSpace X] in
/-- The change-of-basis matrix between two orthonormal bases is orthogonal. -/
theorem changeOfBasis_mul_transpose {D : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (b c : OrthonormalBasis (Fin D) ℝ E) :
    (Matrix.of fun a e => ⟪c e, b a⟫) * (Matrix.of fun a e => ⟪c e, b a⟫)ᵀ = 1 := by
  ext a a'
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, Matrix.one_apply]
  have h := c.sum_inner_mul_inner (b a) (b a')
  rw [← b.inner_eq_ite, ← h]
  exact Finset.sum_congr rfl fun e _ => by rw [real_inner_comm (b a) (c e)]

omit [MeasurableSpace X] in
/-- **Reverse graded overlap (Ruelle's cofactor argument).** For `δ > 0` there is `K > 0` such that
eventually in `n`, for all `m ≥ n` and all indices `i, j`,
`|⟨uⱼ(m), uᵢ(n)⟩| ≤ K·e^{−n(sᵢ − sⱼ − Dδ)}` (`D` the dimension). -/
theorem exists_reverse_overlap [NeZero d] {A : X → Matrix (Fin d) (Fin d) ℝ} {x : X}
    {lam : ℕ → EReal} (htop : ∀ j, lam j < ⊤)
    (hx : ∀ j, Tendsto (fun n => logSingularTermE A T j n x) atTop (𝓝 (lam j)))
    (htemp : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * Real.posLog ‖A (T^[n] x)‖) atTop (𝓝 0))
    {L : ℝ} (hL : ∀ j < d, lam j ≠ ⊥ → (L : EReal) < lam j) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, n ≤ m →
      ∀ i j : Fin (Fintype.card (Fin d)),
        |⟪sortedGramEigenbasis A T m x j, sortedGramEigenbasis A T n x i⟫|
          ≤ K * Real.exp (-(n : ℝ) * (surrogateExp lam L i - surrogateExp lam L j
              - Fintype.card (Fin d) * δ)) := by
  set s := surrogateExp lam L with hs
  set D := Fintype.card (Fin d) with hD
  obtain ⟨C, hC1, hfwd⟩ := exists_forward_overlap htop hx htemp hL hδ
  refine ⟨(D - 1).factorial * C ^ (D - 1), by positivity, ?_⟩
  filter_upwards [hfwd] with n hn m hm i j
  set S : Matrix (Fin D) (Fin D) ℝ :=
    Matrix.of fun a e => ⟪sortedGramEigenbasis A T m x e, sortedGramEigenbasis A T n x a⟫
  have hS : S * Sᵀ = 1 :=
    changeOfBasis_mul_transpose (sortedGramEigenbasis A T n x) (sortedGramEigenbasis A T m x)
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hc : 1 ≤ C * Real.exp (n * δ) :=
    one_le_mul_of_one_le_of_one_le hC1 (Real.one_le_exp (by positivity))
  have hunit : ∀ a e : Fin D, |S a e| ≤ 1 := by
    intro a e
    refine (abs_real_inner_le_norm (sortedGramEigenbasis A T m x e)
      (sortedGramEigenbasis A T n x a)).trans ?_
    rw [(sortedGramEigenbasis A T m x).orthonormal.1 e,
      (sortedGramEigenbasis A T n x).orthonormal.1 a, one_mul]
  have hrev := RuelleCofactor.entry_reverse_bound_of_orthogonal S hS (fun a => n * s a)
    (C * Real.exp (n * δ)) hc (fun a e => by
      by_cases hae : s a < s e
      · have hmax : max (n * s e - n * s a) 0 = n * s e - n * s a :=
          max_eq_left (by nlinarith)
        rw [hmax]
        calc |S a e| ≤ C * Real.exp (-(n : ℝ) * (s e - s a - δ)) := hn m hm a e hae
          _ = C * Real.exp (n * δ) * Real.exp (-(n * s e - n * s a)) := by
              rw [mul_assoc, ← Real.exp_add]; ring_nf
      · have hmax : max (n * s e - n * s a) 0 = 0 :=
          max_eq_right (by nlinarith [not_lt.1 hae])
        rw [hmax, neg_zero, Real.exp_zero, mul_one]
        exact (hunit a e).trans hc) i j
  refine hrev.trans ?_
  have hD1 : ((D - 1 : ℕ) : ℝ) ≤ D := by exact_mod_cast Nat.sub_le D 1
  calc ((D - 1).factorial : ℝ) * (C * Real.exp (n * δ)) ^ (D - 1)
        * Real.exp (-(n * s i - n * s j))
      = (D - 1).factorial * C ^ (D - 1)
          * Real.exp (((D - 1 : ℕ) : ℝ) * (n * δ) + -(n * s i - n * s j)) := by
        rw [mul_pow, ← Real.exp_nat_mul, Real.exp_add]; ring
    _ ≤ (D - 1).factorial * C ^ (D - 1)
          * Real.exp (-(n : ℝ) * (s i - s j - D * δ)) := by
        gcongr
        nlinarith [mul_nonneg hn0 hδ.le]

/-! ### The growth of the limit slow space -/

omit [MeasurableSpace X] in
/-- An eventual exponential bound `‖A⁽ⁿ⁾x v‖ ≤ B·e^{nρ}` bounds the growth: `λ̄(v) ≤ ρ`. -/
theorem lambdaBarE_le_of_eventually_norm_le {A : X → Matrix (Fin d) (Fin d) ℝ} {x : X}
    {v : EuclideanSpace ℝ (Fin d)} {B ρ : ℝ} (hB : 0 < B)
    (h : ∀ᶠ n : ℕ in atTop,
      ‖Matrix.toEuclideanLin (cocycle A T n x) v‖ ≤ B * Real.exp (n * ρ)) :
    lambdaBarE A T x v ≤ ρ := by
  refine EReal.le_of_forall_lt_iff_le.1 fun r hr => ?_
  have hr' : ρ < r := EReal.coe_lt_coe_iff.1 hr
  have hsmall : ∀ᶠ n : ℕ in atTop, (n : ℝ)⁻¹ * Real.log B < r - ρ := by
    have h0 : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * Real.log B) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const
        (Real.log B)
    exact h0.eventually (eventually_lt_nhds (by linarith))
  refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [h, hsmall, eventually_ge_atTop 1] with n hn hs hn1
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  change (((n : ℝ)⁻¹ : ℝ) : EReal)
    * ENNReal.log (ENNReal.ofReal ‖Matrix.toEuclideanLin (cocycle A T n x) v‖) ≤ r
  rcases (norm_nonneg (Matrix.toEuclideanLin (cocycle A T n x) v)).eq_or_lt with h0 | hpos
  · rw [← h0, ENNReal.ofReal_zero, ENNReal.log_zero,
      EReal.mul_bot_of_pos (EReal.coe_pos.2 (inv_pos.2 hnpos))]
    exact bot_le
  · rw [ENNReal.log_ofReal_of_pos hpos, ← EReal.coe_mul, EReal.coe_le_coe_iff]
    have hlog : Real.log ‖Matrix.toEuclideanLin (cocycle A T n x) v‖ ≤ Real.log B + n * ρ := by
      calc _ ≤ Real.log (B * Real.exp (n * ρ)) := Real.log_le_log hpos hn
        _ = Real.log B + n * ρ := by rw [Real.log_mul hB.ne' (Real.exp_pos _).ne', Real.log_exp]
    calc (n : ℝ)⁻¹ * Real.log ‖Matrix.toEuclideanLin (cocycle A T n x) v‖
        ≤ (n : ℝ)⁻¹ * (Real.log B + n * ρ) := by gcongr
      _ = (n : ℝ)⁻¹ * Real.log B + ρ := by field_simp
      _ ≤ r := by linarith

omit [MeasurableSpace X] in
/-- **Components of a limit slow vector.** Let `P` be the limit of the band projectors at a cut
`c` off the exponents and `v ∈ ker P`. If every surrogate exponent below `log c` is at most `τ`,
then eventually `|⟨uᵢ(n), v⟩| ≤ D‖v‖K·e^{−n(sᵢ − τ − Dδ)}` for all `i`. -/
theorem exists_abs_inner_le_of_limit_slow [NeZero d] {A : X → Matrix (Fin d) (Fin d) ℝ} {x : X}
    {lam : ℕ → EReal} (hanti : Antitone lam) (htop : ∀ j, lam j < ⊤)
    (hx : ∀ j, Tendsto (fun n => logSingularTermE A T j n x) atTop (𝓝 (lam j)))
    (htemp : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * Real.posLog ‖A (T^[n] x)‖) atTop (𝓝 0))
    {L : ℝ} (hL : ∀ j < d, lam j ≠ ⊥ → (L : EReal) < lam j) {δ : ℝ} (hδ : 0 < δ)
    {c : ℝ} (hc : 0 < c) (hgap : ∀ j < d, lam j ≠ (Real.log c : EReal))
    {P : Matrix (Fin d) (Fin d) ℝ}
    (hP : Tendsto (fun n => bandProjector A T (Set.indicator (Set.Ioi c) 1) n x) atTop (𝓝 P))
    {v : EuclideanSpace ℝ (Fin d)} (hv : Matrix.toEuclideanLin P v = 0)
    {τ : ℝ} (hτ : ∀ j < d, lam j < (Real.log c : EReal) → surrogateExp lam L j ≤ τ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, ∀ i : Fin (Fintype.card (Fin d)),
      |⟪sortedGramEigenbasis A T n x i, v⟫|
        ≤ Fintype.card (Fin d) * ‖v‖ * K * Real.exp (-(n : ℝ) * (surrogateExp lam L i - τ
            - Fintype.card (Fin d) * δ)) := by
  set s := surrogateExp lam L with hs
  set D := Fintype.card (Fin d) with hD
  obtain ⟨K, hK, hrev⟩ := exists_reverse_overlap htop hx htemp hL hδ
  obtain ⟨k, ρ, θ, -, hiff, hρ, hθ, hρθ, hfast, hslow, -⟩ :=
    exists_windows_of_exponents A x hanti hx htemp hc hgap
  have hρc : ρ ≤ c := le_of_lt (lt_of_le_of_lt (le_mul_of_one_le_right hρ hθ) hρθ)
  have hband : ∀ᶠ m in atTop, hiBand A T m x c
      = (Finset.univ : Finset (Fin D)).filter (fun j : Fin D => (j : ℕ) < k) := by
    filter_upwards [hfast, hslow, eventually_ge_atTop 1] with m hf hsl hm
    exact hiBand_eq_of_windows A hc hm x hf
      fun j hj => (hsl j hj).trans (pow_le_pow_left₀ hρ hρc m)
  -- slow indices have surrogate exponent at most `τ`
  have hslowτ : ∀ j : Fin D, ¬ (j : ℕ) < k → s j ≤ τ := by
    intro j hj
    have hjd : (j : ℕ) < d := lt_of_lt_of_eq j.isLt (Fintype.card_fin d)
    refine hτ j hjd ?_
    rcases lt_or_gt_of_ne (hgap j hjd) with h | h
    · exact h
    · exact absurd ((hiff j hjd).2 h) hj
  refine ⟨K, hK, ?_⟩
  filter_upwards [hrev] with n hn i
  set u := sortedGramEigenbasis A T n x i
  -- the slow parts `v − Pₘ v` converge to `v`
  have hlim : Tendsto (fun m => ⟪u, v - Matrix.toEuclideanLin
      (bandProjector A T (Set.indicator (Set.Ioi c) 1) m x) v⟫) atTop (𝓝 ⟪u, v⟫) := by
    have h := (tendsto_toEuclideanLin_apply hP v).const_sub v
    rw [hv, sub_zero] at h
    exact (continuous_const.inner continuous_id).tendsto v |>.comp h
  refine le_of_tendsto (continuous_abs.tendsto _ |>.comp hlim) ?_
  filter_upwards [hband, eventually_ge_atTop n] with m hm hnm
  simp only [Function.comp_apply]
  rw [toEuclideanLin_bandProjector_eq_fastProj,
    ← eq_sub_of_add_eq' ((chainSVD A T x).fastProj_add_slowProj m (hiBand A T m x c) v),
    RuelleCofactor.SVDData.slowProj, hm, inner_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ j ∈ ((Finset.univ : Finset (Fin D)).filter (fun j : Fin D => (j : ℕ) < k))ᶜ,
        |⟪u, ⟪(chainSVD A T x).e m j, v⟫ • (chainSVD A T x).e m j⟫|
      ≤ ∑ _j : Fin D, ‖v‖ * K * Real.exp (-(n : ℝ) * (s i - τ - D * δ)) := by
        refine (Finset.sum_le_sum fun j hj => ?_).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun _ _ _ => by positivity)
        have hjslow : ¬ (j : ℕ) < k := by simpa using hj
        simp only [chainSVD_e]
        rw [inner_smul_right, abs_mul, real_inner_comm (sortedGramEigenbasis A T m x j) u,
          mul_assoc]
        refine mul_le_mul ?_ ?_ (abs_nonneg _) (norm_nonneg _)
        · refine (abs_real_inner_le_norm _ _).trans ?_
          rw [(sortedGramEigenbasis A T m x).orthonormal.1 j, one_mul]
        · refine (hn m hnm i j).trans ?_
          have hsj := hslowτ j hjslow
          have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) hK.le
    _ = D * ‖v‖ * K * Real.exp (-(n : ℝ) * (s i - τ - D * δ)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

omit [MeasurableSpace X] in
/-- **Growth of the limit slow space.** Let `P` be the limit of the band projectors at a cut
`c > 0` with `log c` different from every exponent. Every `v ∈ ker P` has
`λ̄(v) = limsup (1/n) log‖A⁽ⁿ⁾x v‖ ≤ τ` for every real `τ` above all exponents `λⱼ < log c`. -/
theorem lambdaBarE_le_of_limit_slow [NeZero d] {A : X → Matrix (Fin d) (Fin d) ℝ} {x : X}
    {lam : ℕ → EReal} (hanti : Antitone lam) (htop : ∀ j, lam j < ⊤)
    (hx : ∀ j, Tendsto (fun n => logSingularTermE A T j n x) atTop (𝓝 (lam j)))
    (htemp : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * Real.posLog ‖A (T^[n] x)‖) atTop (𝓝 0))
    {c : ℝ} (hc : 0 < c) (hgap : ∀ j < d, lam j ≠ (Real.log c : EReal))
    {P : Matrix (Fin d) (Fin d) ℝ}
    (hP : Tendsto (fun n => bandProjector A T (Set.indicator (Set.Ioi c) 1) n x) atTop (𝓝 P))
    {v : EuclideanSpace ℝ (Fin d)} (hv : Matrix.toEuclideanLin P v = 0)
    {τ : ℝ} (hτ : ∀ j < d, lam j < (Real.log c : EReal) → lam j < τ) :
    lambdaBarE A T x v ≤ τ := by
  set D := Fintype.card (Fin d) with hD
  have hD1 : (1 : ℝ) ≤ D := by
    have : 1 ≤ D := by rw [hD, Fintype.card_fin]; exact Nat.one_le_iff_ne_zero.2 (NeZero.ne d)
    exact_mod_cast this
  refine EReal.le_of_forall_lt_iff_le.1 fun r hr => ?_
  have hr' : τ < r := EReal.coe_lt_coe_iff.1 hr
  set ε := (r - τ) / (2 * (D + 1)) with hε
  have hεpos : 0 < ε := by rw [hε]; apply div_pos <;> linarith
  -- the floor below every finite exponent and below `τ`
  set L : ℝ := min (τ - 1)
    (Finset.univ.inf' Finset.univ_nonempty (fun j : Fin d => (lam j).toReal) - 1) with hLdef
  have hL : ∀ j < d, lam j ≠ ⊥ → (L : EReal) < lam j := by
    intro j hj hb
    rw [← EReal.coe_toReal (htop j).ne hb, EReal.coe_lt_coe_iff]
    have := Finset.inf'_le (fun j : Fin d => (lam j).toReal) (Finset.mem_univ ⟨j, hj⟩)
    have : L ≤ _ - 1 := min_le_right _ _
    simp only at *
    linarith
  set s := surrogateExp lam L with hs
  have hτ' : ∀ j < d, lam j < (Real.log c : EReal) → s j ≤ τ := by
    intro j hj hlt
    by_cases hb : lam j = ⊥
    · simp only [hs, surrogateExp, hb, ↓reduceIte]
      exact (min_le_left _ _).trans (by linarith)
    · have h := hτ j hj hlt
      rw [← coe_surrogateExp_of_ne_bot (L := L) hb (htop j).ne, EReal.coe_lt_coe_iff] at h
      exact h.le
  obtain ⟨K, hK, hcomp⟩ := exists_abs_inner_le_of_limit_slow hanti htop hx htemp hL hεpos hc hgap
    hP hv hτ'
  have hσ : ∀ᶠ n : ℕ in atTop, ∀ i : Fin D,
      (Matrix.toEuclideanLin (cocycle A T n x)).singularValues i ≤ Real.exp (n * (s i + ε)) := by
    refine Filter.eventually_all.2 fun i => eventually_singularValue_le_exp (hx i) ?_
    exact lt_of_le_of_lt (le_coe_surrogateExp (htop i).ne)
      (EReal.coe_lt_coe_iff.2 (by linarith))
  set K' := max K 1 with hK'
  set Bv := D * K' * ‖v‖ with hBv
  set ρ := τ + (ε + D * ε) with hρ
  have hρr : ρ < r := by
    have : (ε + D * ε) = (r - τ) / 2 := by rw [hε]; field_simp; ring
    rw [hρ, this]; linarith
  have hgrowth : lambdaBarE A T x v ≤ ρ := by
    refine lambdaBarE_le_of_eventually_norm_le (B := Real.sqrt D * Bv + 1) (by positivity) ?_
    filter_upwards [hcomp, hσ] with n hn hσn
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hkey : ∀ i : Fin D,
        (Matrix.toEuclideanLin (cocycle A T n x)).singularValues i
          * |⟪v, sortedGramEigenbasis A T n x i⟫| ≤ Bv * Real.exp (n * ρ) := by
      intro i
      have hσ0 := (Matrix.toEuclideanLin (cocycle A T n x)).singularValues_nonneg (i : ℕ)
      have hci := hn i
      rw [real_inner_comm] at hci
      have hunit : |⟪v, sortedGramEigenbasis A T n x i⟫| ≤ ‖v‖ := by
        refine (abs_real_inner_le_norm _ _).trans ?_
        rw [(sortedGramEigenbasis A T n x).orthonormal.1 i, mul_one]
      have hvB : ‖v‖ ≤ Bv := by
        rw [hBv]
        have : (1 : ℝ) ≤ D * K' := one_le_mul_of_one_le_of_one_le hD1 (le_max_right _ _)
        nlinarith [norm_nonneg v]
      by_cases hsi : s i ≤ τ
      · calc _ ≤ Real.exp (n * (s i + ε)) * ‖v‖ := mul_le_mul (hσn i) hunit (abs_nonneg _)
              (Real.exp_pos _).le
          _ ≤ Real.exp (n * ρ) * Bv := by
              gcongr
              rw [hρ]; nlinarith [mul_nonneg (show (0 : ℝ) ≤ D by positivity) hεpos.le]
          _ = Bv * Real.exp (n * ρ) := mul_comm _ _
      · calc _ ≤ Real.exp (n * (s i + ε))
              * (D * ‖v‖ * K * Real.exp (-(n : ℝ) * (s i - τ - D * ε))) :=
              mul_le_mul (hσn i) hci (abs_nonneg _) (Real.exp_pos _).le
          _ = D * ‖v‖ * K * Real.exp (n * ρ) := by
              rw [mul_comm, mul_assoc, ← Real.exp_add, hρ]; ring_nf
          _ ≤ Bv * Real.exp (n * ρ) := by
              gcongr
              rw [hBv]
              have : K ≤ K' := le_max_left _ _
              nlinarith [norm_nonneg v, mul_nonneg (show (0 : ℝ) ≤ D by positivity)
                (norm_nonneg v)]
    have hsq : ‖Matrix.toEuclideanLin (cocycle A T n x) v‖ ^ 2
        ≤ (Real.sqrt D * Bv * Real.exp (n * ρ)) ^ 2 := by
      rw [norm_sq_cocycle_apply_eq_sum_singularValues, mul_pow, mul_pow,
        Real.sq_sqrt (by positivity)]
      calc ∑ i : Fin D, (Matrix.toEuclideanLin (cocycle A T n x)).singularValues i ^ 2
            * ⟪v, sortedGramEigenbasis A T n x i⟫ ^ 2
          ≤ ∑ _i : Fin D, (Bv * Real.exp (n * ρ)) ^ 2 := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [← sq_abs ⟪v, sortedGramEigenbasis A T n x i⟫, ← mul_pow]
            exact pow_le_pow_left₀ (mul_nonneg
              ((Matrix.toEuclideanLin (cocycle A T n x)).singularValues_nonneg _)
              (abs_nonneg _)) (hkey i) 2
        _ = D * Bv ^ 2 * Real.exp (n * ρ) ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hle := (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq
    refine hle.trans ?_
    nlinarith [Real.exp_pos (n * ρ)]
  exact hgrowth.trans (EReal.coe_le_coe_iff.2 hρr.le)

end ErgodicTheory
