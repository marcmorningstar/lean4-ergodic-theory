/-
Copyright (c) 2026 Marcel Morgenstern. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcel Morgenstern
-/
module

public import ErgodicTheory.Examples.CatMap.Suspension.QuotientCocycle
public import ErgodicTheory.Examples.CatMap.Suspension.TimeOneErgodic
public import ErgodicTheory.Examples.CatMap.NormForm
public import ErgodicTheory.Examples.CatMap.ExponentRate
public import ErgodicTheory.Continuous.Suspension.Rescale
public import ErgodicTheory.Continuous.MultiplicativeErgodicFlow
public import ErgodicTheory.Lyapunov.Extensions.ConstantCocycle

/-!
# The Oseledets filtration of the cat-map suspension flow

This module applies the continuous-flow multiplicative ergodic theorem
(`ErgodicTheory.oseledets_flow`, for ergodic jointly measurable flows on countably generated
spaces) to the suspension flow of the Arnold cat map and identifies the resulting Oseledets data
explicitly.

The cocycle is the derivative cocycle `catℝ = !![2,1;1,1]` of the cat map carried along the flow
lines (`catQuotientFlowCocycle` for the unit roof, and its transport `catRoofFlowCocycle` to the
constant roof `τ ≡ r` through the fibre-rescaling equivalence `suspensionRescale`). It acts on
the two base directions only; the flow direction (with exponent `0`) is not part of it.

The hypotheses of `oseledets_flow` are verified as follows. The suspension space is standard
Borel (`standardBorelSpace_suspensionSpace_const_roof`, transported through `suspensionRescale`
for the roof `r`), hence countably generated. The flow and the cocycle are jointly measurable in
`(t, q)` (`measurable_suspensionFlow_unitRoof_uncurry`, `measurable_quotientFlowCocycle_uncurry`
and their roof-`r` transports). The flow is ergodic because one of its time maps is: for the unit
roof the time-`1` map is not ergodic (the base section is invariant), but the time-`u` maps for
irrational `u > 0` are (`ergodic_catSuspension_unitRoof_time`): the rescaling conjugates them to
the time-`1` map of the roof-`u⁻¹` suspension, which is ergodic by
`ergodic_catSuspension_timeOne_const_irrational`. The integrability hypotheses hold with constant
dominating functions, since on `[0, 1]` the cocycle is a bounded power of `catℝ`.

The exponents are identified by a deterministic argument (`cat_flag_length`, `cat_flag_two`): at
integer times the cocycle is the matrix power `catℝ ^ n`, under which every nonzero vector grows
at rate `log λ` or `log μ = -log λ` (`λ = (3 + √5)/2`), according to whether its expanding
eigen-coordinate vanishes. Both rates occur, so the flag has exactly two exponents and its slow
level is the stable eigenline.

## Main results

* `ErgodicTheory.CatMapToral.catVec_growth_unstable`, `catVec_growth_stable`: vector growth
  rates `log λ` and `log μ` under `catℝ ^ n`.
* `ErgodicTheory.CatMapToral.cat_flag_two`: identification of any Oseledets flag of `catℝ`.
* `ErgodicTheory.CatMapToral.ergodic_catSuspension_unitRoof_time`: the irrational-time maps of
  the unit-roof cat suspension flow are ergodic.
* `ErgodicTheory.CatMapToral.measurable_catRoofFlow_uncurry`,
  `measurable_catQuotientFlowCocycle_uncurry`, `measurable_catRoofFlowCocycle_uncurry`: joint
  measurability in `(t, q)`.
* `ErgodicTheory.CatMapToral.catQuotientFlowCocycle_oseledets`: the Oseledets filtration of the
  unit-roof cat suspension flow, with exponents `± log((3 + √5)/2)` and slow level the stable
  eigenline.
* `ErgodicTheory.CatMapToral.catRoofFlowCocycle_oseledets`: the same under the constant roof
  `r > 0`, with exponents `± log((3 + √5)/2) / r`.

## References

* V. I. Oseledets, *A multiplicative ergodic theorem*, Trans. Moscow Math. Soc. **19** (1968).
* I. P. Cornfeld, S. V. Fomin, Ya. G. Sinai, *Ergodic Theory*, Springer 1982, Ch. 11
  (special/suspension flows).
-/

@[expose] public section
open MeasureTheory Matrix Filter Topology
open scoped Matrix.Norms.L2Operator

namespace ErgodicTheory.CatMapToral

/-! ## Eigen-coordinates of the cat matrix -/

/-- `a₋` as pairing with the contracting eigen-covector. -/
lemma aminus_eq_dot (v : Fin 2 → ℝ) :
    aminus v = (![1, mu - 2] : Fin 2 → ℝ) ⬝ᵥ v := by
  simp only [aminus, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, one_mul]

/-- `a₋` scales by `μᵏ` under the `k`-th power of the cat map. -/
lemma aminus_pow (k : ℕ) (v : Fin 2 → ℝ) :
    aminus (catℝ ^ k *ᵥ v) = mu ^ k * aminus v := by
  rw [aminus_eq_dot, aminus_eq_dot, dotProduct_pow_mulVec, catℝ_pow_mulVec_eigen_mu,
    smul_dotProduct, smul_eq_mul]

/-- The sup-norm of the coordinates is dominated by the Euclidean norm. -/
lemma nr_le_norm (v : Fin 2 → ℝ) : nr v ≤ ‖WithLp.toLp 2 v‖ := by
  have h : ∀ i, |v i| ≤ ‖WithLp.toLp 2 v‖ := fun i => by
    have := PiLp.norm_apply_le (WithLp.toLp 2 v) i
    rwa [Real.norm_eq_abs] at this
  exact max_le (h 0) (h 1)

/-- The Euclidean norm is dominated by the two eigen-coordinates. -/
lemma norm_le_eigenCoords (v : Fin 2 → ℝ) :
    ‖WithLp.toLp 2 v‖ ≤ 3 * (|aplus v| + |aminus v|) := by
  have hsum : ‖WithLp.toLp 2 v‖ ≤ |v 0| + |v 1| := by
    rw [EuclideanSpace.norm_eq, Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    nlinarith [abs_nonneg (v 0), abs_nonneg (v 1), sq_abs (v 0), sq_abs (v 1),
      mul_nonneg (abs_nonneg (v 0)) (abs_nonneg (v 1))]
  have hdiff : aplus v - aminus v = Real.sqrt 5 * v 1 := by
    simp only [aplus, aminus]; rw [← lam_sub_mu]; ring
  have h5 : 1 ≤ Real.sqrt 5 := by linarith [two_lt_sqrt5]
  have hv1 : |v 1| ≤ |aplus v| + |aminus v| := by
    have h1 : Real.sqrt 5 * |v 1| ≤ |aplus v| + |aminus v| := by
      rw [← abs_of_pos sqrt5_pos, ← abs_mul, ← hdiff]
      exact abs_sub _ _
    nlinarith [abs_nonneg (v 1)]
  have hlam2 : 0 ≤ lam - 2 ∧ lam - 2 ≤ 1 := by
    unfold lam; constructor <;> linarith [two_lt_sqrt5, sqrt5_lt_three]
  have hv0 : |v 0| ≤ |aplus v| + |v 1| := by
    have : v 0 = aplus v - (lam - 2) * v 1 := by simp only [aplus]; ring
    rw [this]
    calc |aplus v - (lam - 2) * v 1| ≤ |aplus v| + |(lam - 2) * v 1| := abs_sub _ _
      _ = |aplus v| + (lam - 2) * |v 1| := by rw [abs_mul, abs_of_nonneg hlam2.1]
      _ ≤ |aplus v| + |v 1| := by nlinarith [abs_nonneg (v 1)]
  have := abs_nonneg (aminus v)
  linarith

/-! ## Growth rates of vectors under the cat matrix -/

/-- **Exponential sandwich.** If `c₁ ρⁿ ≤ xₙ ≤ c₂ ρⁿ` with `c₁, ρ > 0`, then
`n⁻¹ log xₙ → log ρ`. -/
lemma tendsto_log_of_sandwich {x : ℕ → ℝ} {c₁ c₂ ρ : ℝ} (hc₁ : 0 < c₁) (hρ : 0 < ρ)
    (hlow : ∀ n, c₁ * ρ ^ n ≤ x n) (hup : ∀ n, x n ≤ c₂ * ρ ^ n) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * Real.log (x n)) atTop (𝓝 (Real.log ρ)) := by
  have hc₂ : 0 < c₂ := by
    have := (hlow 0).trans (hup 0); simp only [pow_zero, mul_one] at this; linarith
  have hlim : ∀ c : ℝ, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * Real.log c + Real.log ρ) atTop
      (𝓝 (Real.log ρ)) := fun c => by
    have := ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const
      (Real.log c)).add_const (Real.log ρ)
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hlim c₁) (hlim c₂) ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hpos : 0 < c₁ * ρ ^ n := by positivity
    have hlog := Real.log_le_log hpos (hlow n)
    rw [Real.log_mul hc₁.ne' (by positivity), Real.log_pow] at hlog
    have : (n : ℝ)⁻¹ * (Real.log c₁ + n * Real.log ρ) ≤ (n : ℝ)⁻¹ * Real.log (x n) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hn'.ne', one_mul] at this
    exact this
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hpos : 0 < c₁ * ρ ^ n := by positivity
    have hlog := Real.log_le_log (hpos.trans_le (hlow n)) (hup n)
    rw [Real.log_mul hc₂.ne' (by positivity), Real.log_pow] at hlog
    have : (n : ℝ)⁻¹ * Real.log (x n) ≤ (n : ℝ)⁻¹ * (Real.log c₂ + n * Real.log ρ) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hn'.ne', one_mul] at this
    exact this

/-- The action of `catℝ ^ n` on a Euclidean vector, in coordinates. -/
lemma norm_catPow_apply (n : ℕ) (v : Fin 2 → ℝ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (catℝ ^ n) (WithLp.toLp 2 v)‖
      = ‖WithLp.toLp 2 (catℝ ^ n *ᵥ v)‖ := by
  rw [Matrix.toEuclideanCLM_toLp]

/-- **Unstable growth.** A vector with a nonzero expanding coordinate `a₊ v ≠ 0` grows under the
cat matrix at the exact rate `log λ`. -/
theorem catVec_growth_unstable {v : Fin 2 → ℝ} (hv : aplus v ≠ 0) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ *
      Real.log ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (catℝ ^ n) (WithLp.toLp 2 v)‖) atTop
      (𝓝 (Real.log lam)) := by
  have hl1 : 0 < lam - 1 := by linarith [one_lt_lam]
  refine tendsto_log_of_sandwich (c₁ := |aplus v| / (lam - 1))
    (c₂ := 3 * (|aplus v| + |aminus v|)) (by positivity) lam_pos (fun n => ?_) (fun n => ?_)
  · rw [norm_catPow_apply]
    have h1 := abs_aplus_le (catℝ ^ n *ᵥ v)
    have h2 := nr_le_norm (catℝ ^ n *ᵥ v)
    rw [aplus_pow, abs_mul, abs_of_pos (pow_pos lam_pos n)] at h1
    rw [div_mul_eq_mul_div, div_le_iff₀ hl1]
    nlinarith
  · rw [norm_catPow_apply]
    refine (norm_le_eigenCoords _).trans ?_
    rw [aplus_pow, aminus_pow, abs_mul, abs_mul, abs_of_pos (pow_pos lam_pos n),
      abs_of_pos (pow_pos mu_pos n)]
    have hmu : mu ^ n ≤ lam ^ n := pow_le_pow_left₀ mu_pos.le mu_le_lam n
    nlinarith [abs_nonneg (aminus v), abs_nonneg (aplus v)]

/-- **Stable growth.** A nonzero vector of the contracting eigenline (`a₊ v = 0`) decays under the
cat matrix at the exact rate `log μ`. -/
theorem catVec_growth_stable {v : Fin 2 → ℝ} (hv0 : v ≠ 0) (hv : aplus v = 0) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ *
      Real.log ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (catℝ ^ n) (WithLp.toLp 2 v)‖) atTop
      (𝓝 (Real.log mu)) := by
  have hm : aminus v ≠ 0 := by
    intro hm
    apply hv0
    have h := norm_le_eigenCoords v
    rw [hv, hm, abs_zero, add_zero, mul_zero] at h
    have : WithLp.toLp 2 v = 0 := norm_le_zero_iff.mp h
    rwa [WithLp.toLp_eq_zero] at this
  refine tendsto_log_of_sandwich (c₁ := |aminus v| / lam) (c₂ := 3 * |aminus v|)
    (by have := lam_pos; positivity) mu_pos (fun n => ?_) (fun n => ?_)
  · rw [norm_catPow_apply]
    have h1 := abs_aminus_le (catℝ ^ n *ᵥ v)
    have h2 := nr_le_norm (catℝ ^ n *ᵥ v)
    rw [aminus_pow, abs_mul, abs_of_pos (pow_pos mu_pos n)] at h1
    rw [div_mul_eq_mul_div, div_le_iff₀ lam_pos]
    nlinarith [lam_pos]
  · rw [norm_catPow_apply]
    refine (norm_le_eigenCoords _).trans ?_
    rw [aplus_pow, aminus_pow, hv, mul_zero, abs_zero, zero_add, abs_mul,
      abs_of_pos (pow_pos mu_pos n)]
    linarith

/-- `log μ = -log λ`, since `λ μ = 1`. -/
lemma log_mu_eq : Real.log mu = -Real.log lam := by
  have h := Real.log_mul lam_pos.ne' mu_pos.ne'
  rw [lam_mul_mu, Real.log_one] at h
  linarith

/-- `log μ < log λ`. -/
lemma log_mu_lt_log_lam : Real.log mu < Real.log lam :=
  Real.log_lt_log mu_pos (mu_lt_one.trans one_lt_lam)

/-- Every nonzero vector grows at rate `log λ` or `log μ`, so any limit of its growth rate is one
of these two values. -/
lemma catVec_rate_cases {v : Fin 2 → ℝ} (hv0 : v ≠ 0) {L : ℝ}
    (h : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ *
      Real.log ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (catℝ ^ n) (WithLp.toLp 2 v)‖) atTop (𝓝 L)) :
    (aplus v ≠ 0 ∧ L = Real.log lam) ∨ (aplus v = 0 ∧ L = Real.log mu) := by
  by_cases hp : aplus v = 0
  · exact Or.inr ⟨hp, tendsto_nhds_unique h (catVec_growth_stable hv0 hp)⟩
  · exact Or.inl ⟨hp, tendsto_nhds_unique h (catVec_growth_unstable hp)⟩

/-! ## Identification of an abstract Oseledets flag for the cat matrix -/

/-- In a flag `⊤ = W 0 ⊇ ⋯ ⊇ W k = ⊥`, every nonzero vector lies in some stratum
`W i \ W (i+1)`. -/
lemma exists_stratum {E : Type*} [AddCommGroup E] [Module ℝ E] {k : ℕ}
    {W : Fin (k + 1) → Submodule ℝ E} (h0 : W 0 = ⊤) (hk : W (Fin.last k) = ⊥) {v : E}
    (hv : v ≠ 0) : ∃ i : Fin k, v ∈ W i.castSucc ∧ v ∉ W i.succ := by
  by_contra hcon
  push Not at hcon
  have hall : ∀ j (hj : j < k + 1), v ∈ W ⟨j, hj⟩ := by
    intro j
    induction j with
    | zero => intro hj; rw [Fin.mk_zero, h0]; exact Submodule.mem_top
    | succ j ih =>
      intro hj
      have hjk : j < k := by omega
      exact hcon ⟨j, hjk⟩ (ih (by omega))
  have := hall k (by omega)
  rw [show (⟨k, by omega⟩ : Fin (k + 1)) = Fin.last k from rfl, hk] at this
  exact hv ((Submodule.mem_bot ℝ).mp this)

/-- The expanding eigenvector `![1, λ - 2]` as a Euclidean vector. -/
noncomputable def catUnstableVec : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, lam - 2]

/-- The contracting eigenvector `![1, μ - 2]` as a Euclidean vector: it spans the stable
eigenline of `catℝ`. -/
noncomputable def catStableVec : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, mu - 2]

lemma aplus_unstable : aplus ![1, lam - 2] ≠ 0 := by
  simp only [aplus, Matrix.cons_val_zero, Matrix.cons_val_one]
  nlinarith [one_lt_lam, lam_sq]

lemma aplus_stable : aplus ![1, mu - 2] = 0 := by
  simp only [aplus, Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination lam_mul_mu - 2 * lam_add_mu

lemma ne_zero_of_first_one {c : ℝ} : (![1, c] : Fin 2 → ℝ) ≠ 0 := by
  intro h
  have := congrFun h 0
  simp at this

/-- A vector with vanishing expanding coordinate lies on the stable eigenline. -/
lemma mem_span_stable_of_aplus_eq_zero {v : Fin 2 → ℝ} (hv : aplus v = 0) :
    WithLp.toLp 2 v ∈ Submodule.span ℝ {catStableVec} := by
  rw [Submodule.mem_span_singleton]
  refine ⟨v 0, ?_⟩
  have hv1 : v 1 = (mu - 2) * v 0 := by
    simp only [aplus] at hv
    have hprod : (lam - 2) * (mu - 2) = -1 := by
      linear_combination lam_mul_mu - 2 * lam_add_mu
    linear_combination -(mu - 2) * hv + v 1 * hprod
  rw [catStableVec, ← WithLp.toLp_smul]
  congr 1
  funext i
  fin_cases i
  · simp
  · simp [hv1, mul_comm]

/-- The expanding coordinate vanishes on the stable eigenline. -/
lemma aplus_eq_zero_of_mem_span_stable {w : EuclideanSpace ℝ (Fin 2)}
    (hw : w ∈ Submodule.span ℝ {catStableVec}) : aplus (WithLp.ofLp w) = 0 := by
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
  have h := aplus_stable
  simp only [aplus, catStableVec, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one] at h ⊢
  linear_combination c * h

/-- **Rigidity of the Oseledets flag of the cat matrix.** Let `W` be a strictly decreasing flag
`⊤ = W 0 ⊋ ⋯ ⊋ W k = ⊥` with strictly decreasing exponents `ν`, such that on each stratum the
growth rate of `catℝ ^ n` is `a · ν i` (`a > 0`). Then `k = 2`. -/
theorem cat_flag_length {k : ℕ} {ν : Fin k → ℝ} (hν : StrictAnti ν)
    {W : Fin (k + 1) → Submodule ℝ (EuclideanSpace ℝ (Fin 2))} (h0 : W 0 = ⊤)
    (hk : W (Fin.last k) = ⊥) (hstrict : ∀ i : Fin k, W i.succ < W i.castSucc)
    {a : ℝ} (hgrow : ∀ i : Fin k, ∀ v ∈ W i.castSucc, v ∉ W i.succ →
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ *
        Real.log ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (catℝ ^ n) v‖) atTop (𝓝 (a * ν i))) :
    k = 2 := by
  -- every exponent is `log λ` or `log μ`
  have hval : ∀ i : Fin k, a * ν i = Real.log lam ∨ a * ν i = Real.log mu := by
    intro i
    obtain ⟨v, hv, hv'⟩ := IsConcreteLE.exists_of_lt (hstrict i)
    have hv0 : v ≠ 0 := fun h => hv' (h ▸ Submodule.zero_mem _)
    have hv0' : WithLp.ofLp v ≠ 0 := by
      intro h; apply hv0; rw [← WithLp.toLp_ofLp (p := 2) v, h]; rfl
    have hg := hgrow i v hv hv'
    rw [← WithLp.toLp_ofLp (p := 2) v] at hg
    rcases catVec_rate_cases hv0' hg with h | h
    · exact Or.inl h.2
    · exact Or.inr h.2
  -- the expanding and the contracting eigenvectors realise both values
  have hreal : ∀ w : Fin 2 → ℝ, w ≠ 0 → ∀ L, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ *
      Real.log ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (catℝ ^ n) (WithLp.toLp 2 w)‖) atTop (𝓝 L) →
      ∃ i : Fin k, a * ν i = L := by
    intro w hw L hL
    have hw' : WithLp.toLp 2 w ≠ 0 := by rwa [Ne, WithLp.toLp_eq_zero]
    obtain ⟨i, hi, hi'⟩ := exists_stratum h0 hk hw'
    exact ⟨i, tendsto_nhds_unique (hgrow i _ hi hi') hL⟩
  obtain ⟨i₁, hi₁⟩ := hreal _ ne_zero_of_first_one _ (catVec_growth_unstable aplus_unstable)
  obtain ⟨i₂, hi₂⟩ := hreal _ ne_zero_of_first_one _ (catVec_growth_stable ne_zero_of_first_one
    aplus_stable)
  have hne : i₁ ≠ i₂ := by
    rintro rfl; rw [hi₁] at hi₂; exact log_mu_lt_log_lam.ne' hi₂
  -- an exponent strictly between two others would have to differ from both values
  have ha : a ≠ 0 := by
    rintro rfl; rw [zero_mul] at hi₁ hi₂; exact log_mu_lt_log_lam.ne' (hi₁.symm.trans hi₂)
  by_contra hk2
  have hk3 : 3 ≤ k ∨ k < 2 := by omega
  rcases hk3 with hk3 | hk3
  · have h01 := hν (show (⟨0, by omega⟩ : Fin k) < ⟨1, by omega⟩ from by simp [Fin.lt_def])
    have h12 := hν (show (⟨1, by omega⟩ : Fin k) < ⟨2, by omega⟩ from by simp [Fin.lt_def])
    have hl := log_mu_lt_log_lam
    rcases hval ⟨0, by omega⟩ with e0 | e0 <;> rcases hval ⟨1, by omega⟩ with e1 | e1 <;>
      rcases hval ⟨2, by omega⟩ with e2 | e2 <;>
      rcases lt_or_gt_of_ne ha with ha' | ha' <;> nlinarith
  · have : i₁.val = i₂.val := by omega
    exact hne (Fin.ext this)

/-- **The two exponents and the slow direction.** For a strictly decreasing flag
`⊤ = W 0 ⊋ W 1 ⊋ W 2 = ⊥` with strictly decreasing exponents `ν`, on whose strata the growth rate
of `catℝ ^ n` is `a · ν i` (`a > 0`): `a · ν 0 = log λ`, `a · ν 1 = log μ`, and the slow level
`W 1` is the stable eigenline of `catℝ`. -/
theorem cat_flag_two {ν : Fin 2 → ℝ} (hν : StrictAnti ν)
    {W : Fin 3 → Submodule ℝ (EuclideanSpace ℝ (Fin 2))} (h0 : W 0 = ⊤)
    (h2 : W (Fin.last 2) = ⊥) {a : ℝ} (ha : 0 < a)
    (hgrow : ∀ i : Fin 2, ∀ v ∈ W i.castSucc, v ∉ W i.succ →
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ *
        Real.log ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (catℝ ^ n) v‖) atTop (𝓝 (a * ν i))) :
    a * ν 0 = Real.log lam ∧ a * ν 1 = Real.log mu ∧
      W 1 = Submodule.span ℝ {catStableVec} := by
  have hl := log_mu_lt_log_lam
  -- the stable eigenvector realises `log μ` on its stratum
  have hs0 : catStableVec ≠ 0 := by
    rw [catStableVec, Ne, WithLp.toLp_eq_zero]; exact ne_zero_of_first_one
  obtain ⟨i, hi, hi'⟩ := exists_stratum h0 h2 hs0
  have hsi : a * ν i = Real.log mu :=
    tendsto_nhds_unique (hgrow i _ hi hi')
      (catVec_growth_stable ne_zero_of_first_one aplus_stable)
  -- the expanding eigenvector realises `log λ` on its stratum
  have hu0 : catUnstableVec ≠ 0 := by
    rw [catUnstableVec, Ne, WithLp.toLp_eq_zero]; exact ne_zero_of_first_one
  obtain ⟨j, hj, hj'⟩ := exists_stratum h0 h2 hu0
  have huj : a * ν j = Real.log lam :=
    tendsto_nhds_unique (hgrow j _ hj hj') (catVec_growth_unstable aplus_unstable)
  have h01 : a * ν 1 < a * ν 0 := mul_lt_mul_of_pos_left (hν (by decide)) ha
  have hi01 : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  have hj01 : j = 0 ∨ j = 1 := by fin_cases j <;> simp
  have hij : i = 1 ∧ j = 0 := by
    rcases hi01 with rfl | rfl <;> rcases hj01 with rfl | rfl
    · exfalso; linarith
    · exfalso; linarith
    · exact ⟨rfl, rfl⟩
    · exfalso; linarith
  obtain ⟨rfl, rfl⟩ := hij
  refine ⟨huj, hsi, le_antisymm (fun v hv => ?_) ?_⟩
  · by_cases hv0 : v = 0
    · rw [hv0]; exact Submodule.zero_mem _
    have hv2 : v ∉ W (1 : Fin 2).succ := by
      change v ∉ W (Fin.last 2); rw [h2]; exact fun h => hv0 ((Submodule.mem_bot ℝ).mp h)
    have hg := hgrow 1 v hv hv2
    rw [← WithLp.toLp_ofLp (p := 2) v] at hg ⊢
    have hv0' : WithLp.ofLp v ≠ 0 := by
      intro h; apply hv0; rw [← WithLp.toLp_ofLp (p := 2) v, h]; rfl
    rcases catVec_rate_cases hv0' hg with h | h
    · exfalso; rw [hsi] at h; linarith [h.2]
    · exact mem_span_stable_of_aplus_eq_zero h.1
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    exact hi

/-! ## Ergodicity of the irrational-time maps of the unit-roof suspension flow -/

end ErgodicTheory.CatMapToral

/-- Normalise the circle measure to total mass `1` (`AddCircle.haarAddCircle`), matching the
`MeasureSpace UnitAddCircle` convention of `Examples/CatMap/Suspension/QuotientCocycle.lean`, so
that the ambient `volume : Measure T2` is the product Haar probability measure. -/
noncomputable local instance instMeasureSpaceUnitAddCircleCatOsel : MeasureSpace UnitAddCircle :=
  ⟨AddCircle.haarAddCircle⟩

local instance instIsAddHaarMeasure_catOsel :
    Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

local instance instIsProbabilityMeasure_catOsel :
    IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

namespace ErgodicTheory.CatMapToral

/-- The unit-roof cat-suspension flow on which `catQuotientFlowCocycle` lives. -/
local notation "catFlow" => suspensionFlow catTorusEquiv measurable_catRoof
  measurePreserving_catTorusEquiv catRoof_ge_one one_pos

/-- The invariant probability measure of the unit-roof cat suspension. -/
local notation "catMeasure" => suspensionMeasure catTorusEquiv measurable_catRoof
  (volume : Measure T2)

instance isProbabilityMeasure_catMeasure : IsProbabilityMeasure catMeasure :=
  isProbabilityMeasure_suspensionMeasure_constFun_one catTorusEquiv volume

/-- **Irrational-time ergodicity of the unit-roof cat suspension flow.** For every positive
irrational `u`, the time-`u` map of the unit-roof suspension flow over the Arnold cat map is
ergodic. (The time-`1` map is not: the base section is invariant.)

The fibre-rescaling equivalence `suspensionRescale` (roof `u⁻¹` to roof `1`) conjugates the
time-`1` map of the roof-`u⁻¹` suspension flow, which is ergodic by
`ergodic_catSuspension_timeOne_const_irrational`, to the time-`u` map of the unit-roof flow. -/
theorem ergodic_catSuspension_unitRoof_time {u : ℝ} (hu0 : 0 < u) (hu : Irrational u) :
    Ergodic (catFlow u) catMeasure := by
  have hr0 : 0 < u⁻¹ := inv_pos.mpr hu0
  have herg := ergodic_catSuspension_timeOne_const_irrational hr0 hu.inv
  set ρ := suspensionRescale catTorusEquiv hr0 with hρ
  have hmp : MeasurePreserving ρ
      (suspensionMeasure catTorusEquiv (measurable_constFun u⁻¹) volume)
      (suspensionMeasure catTorusEquiv (measurable_constFun (1 : ℝ)) volume) :=
    ⟨ρ.measurable, map_suspensionRescale_suspensionMeasure catTorusEquiv hr0⟩
  have hconj := hmp.ergodic_conjugate_iff.mpr herg
  have hcomp : ρ ∘ suspensionFlowMap catTorusEquiv (measurable_constFun u⁻¹) 1 ∘ ρ.symm
      = suspensionFlowMap catTorusEquiv (measurable_constFun (1 : ℝ)) u := by
    rw [← Function.comp_assoc, hρ, suspensionRescale_comp_suspensionFlowMap, one_div, inv_inv,
      Function.comp_assoc, MeasurableEquiv.self_comp_symm, Function.comp_id]
  rw [hcomp] at hconj
  exact hconj

/-! ## The cat quotient flow cocycle at integer and nonnegative times -/

/-- On the unit-roof suspension, the cat quotient flow cocycle at time `t ≥ 0` is a power of the
cat matrix, `catℝ ^ m` with `m ≤ t + 1` the number of base laps completed. -/
lemma catQuotientFlowCocycle_eq_pow {t : ℝ} (ht : 0 ≤ t)
    (q : SuspensionSpace catTorusEquiv measurable_catRoof) :
    ∃ m : ℕ, (m : ℝ) ≤ t + 1 ∧ catQuotientFlowCocycle t q = catℝ ^ m := by
  set f : ℝ := ((unitFwd catTorusEquiv q).2 : ℝ) with hf
  have hfmem := (unitFwd catTorusEquiv q).2.2
  have hf0 : 0 ≤ f := hfmem.1
  have hf1 : f < 1 := hfmem.2
  have hnn : 0 ≤ ⌊f + t⌋ := Int.floor_nonneg.mpr (by linarith)
  refine ⟨⌊f + t⌋.toNat, ?_, ?_⟩
  · have : ((⌊f + t⌋.toNat : ℕ) : ℝ) = (⌊f + t⌋ : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hnn]
    rw [this]
    linarith [Int.floor_le (f + t)]
  · change cocycleZ (fun _ : T2 => derivativeCocycle catLift 0) catTorusEquiv ⌊f + t⌋
      (unitFwd catTorusEquiv q).1 = _
    rw [← Int.toNat_of_nonneg hnn, cocycleZ_natCast, cocycle_const, derivativeCocycle_catLift,
      Int.toNat_natCast]

/-- At integer times the cat quotient flow cocycle is exactly the matrix power `catℝ ^ n`. -/
lemma catQuotientFlowCocycle_natCast (n : ℕ)
    (q : SuspensionSpace catTorusEquiv measurable_catRoof) :
    catQuotientFlowCocycle (n : ℝ) q = catℝ ^ n := by
  set f : ℝ := ((unitFwd catTorusEquiv q).2 : ℝ) with hf
  have hfmem := (unitFwd catTorusEquiv q).2.2
  have hfl : ⌊f + (n : ℝ)⌋ = (n : ℤ) := by
    rw [Int.floor_add_natCast, Int.floor_eq_zero_iff.mpr hfmem, zero_add]
  change cocycleZ (fun _ : T2 => derivativeCocycle catLift 0) catTorusEquiv ⌊f + (n : ℝ)⌋
    (unitFwd catTorusEquiv q).1 = _
  rw [hfl, cocycleZ_natCast, cocycle_const, derivativeCocycle_catLift]

/-- `log⁺ ‖Mᵐ‖ ≤ m · log⁺ ‖M‖` for a `2 × 2` matrix (L2 operator norm). -/
lemma posLog_norm_pow_le (M : Matrix (Fin 2) (Fin 2) ℝ) (m : ℕ) :
    Real.posLog ‖M ^ m‖ ≤ m * Real.posLog ‖M‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ]
    calc Real.posLog ‖M ^ m * M‖ ≤ Real.posLog (‖M ^ m‖ * ‖M‖) :=
          Real.posLog_le_posLog (by linarith [norm_nonneg (M ^ m * M)]) (norm_mul_le _ _)
      _ ≤ Real.posLog ‖M ^ m‖ + Real.posLog ‖M‖ := Real.posLog_mul
      _ ≤ m * Real.posLog ‖M‖ + Real.posLog ‖M‖ := by linarith
      _ = ((m + 1 : ℕ) : ℝ) * Real.posLog ‖M‖ := by push_cast; ring

/-- Uniform bound on `log⁺ ‖catQuotientFlowCocycle s q‖` for `s ∈ [0, S]`. -/
lemma posLog_catQuotientFlowCocycle_le {s S : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) S)
    (q : SuspensionSpace catTorusEquiv measurable_catRoof) :
    Real.posLog ‖catQuotientFlowCocycle s q‖ ≤ (S + 1) * Real.posLog ‖catℝ‖ := by
  obtain ⟨m, hm, heq⟩ := catQuotientFlowCocycle_eq_pow hs.1 q
  rw [heq]
  refine (posLog_norm_pow_le catℝ m).trans
    (mul_le_mul_of_nonneg_right (by linarith [hs.2]) Real.posLog_nonneg)

/-- Uniform bound on `log⁺ ‖(catQuotientFlowCocycle s q)⁻¹‖` for `s ∈ [0, S]`. -/
lemma posLog_inv_catQuotientFlowCocycle_le {s S : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) S)
    (q : SuspensionSpace catTorusEquiv measurable_catRoof) :
    Real.posLog ‖(catQuotientFlowCocycle s q)⁻¹‖ ≤ (S + 1) * Real.posLog ‖catℝ⁻¹‖ := by
  obtain ⟨m, hm, heq⟩ := catQuotientFlowCocycle_eq_pow hs.1 q
  rw [heq, ← Matrix.inv_pow']
  refine (posLog_norm_pow_le catℝ⁻¹ m).trans
    (mul_le_mul_of_nonneg_right (by linarith [hs.2]) Real.posLog_nonneg)

/-! ## The Oseledets filtration of the unit-roof cat suspension flow -/

/-- Joint measurability of the cat quotient flow cocycle in `(t, q)`. -/
lemma measurable_catQuotientFlowCocycle_uncurry :
    Measurable fun p : ℝ × SuspensionSpace catTorusEquiv measurable_catRoof =>
      catQuotientFlowCocycle p.1 p.2 :=
  measurable_quotientFlowCocycle_uncurry _ catTorusEquiv catSuspension_det_ne_zero
    measurable_const measurePreserving_catTorusEquiv

/-- Integer-time growth along the cat quotient flow cocycle is growth under `catℝ ^ n`. -/
lemma tendsto_catPow_of_flow {q : SuspensionSpace catTorusEquiv measurable_catRoof}
    {v : EuclideanSpace ℝ (Fin 2)} {L : ℝ}
    (h : Tendsto (fun t : ℝ => t⁻¹ *
      Real.log ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (catQuotientFlowCocycle t q) v‖) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ *
      Real.log ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (catℝ ^ n) v‖) atTop (𝓝 (1 * L)) := by
  rw [one_mul]
  have h' := h.comp tendsto_natCast_atTop_atTop
  simp only [Function.comp_def, catQuotientFlowCocycle_natCast] at h'
  exact h'

/-- **The Oseledets filtration of the cat-map suspension flow (unit roof).**

For the suspension flow `φ` of the Arnold cat map under the unit roof, with its invariant
probability measure `μ̂`, and the cat quotient flow cocycle `catQuotientFlowCocycle` (the
derivative cocycle `catℝ = !![2,1;1,1]` of the cat map, carried along the flow lines), the
continuous-flow multiplicative ergodic theorem holds with the explicit Lyapunov spectrum
`log((3 + √5)/2) > -log((3 + √5)/2)`:
there is a measurable flag `V 0 ⊇ V 1 ⊇ V 2` with

* flow equivariance at every point and every time: `A t q · V i q = V i (φ t q)` for all `q`
  and `t`;
* for `μ̂`-a.e. `q`: `V 0 q = ⊤`, `V 2 q = ⊥`, and the slow level `V 1 q` is the stable
  eigenline of `catℝ` (spanned by `catStableVec = ![1, (3 - √5)/2 - 2]`);
* every `v ∉ V 1 q` grows at the continuous-time rate `log((3 + √5)/2)`, and every nonzero
  `v ∈ V 1 q` at the rate `-log((3 + √5)/2)`.

The theorem is an instance of `oseledets_flow`: the flow is ergodic since its time-`√2` map is
(`ergodic_catSuspension_unitRoof_time`; the time-`1` map is not), the suspension space is standard
Borel, and the flow and the cocycle are jointly measurable. The cocycle is the `2 × 2` derivative
cocycle in the base directions; the flow direction (exponent `0`) is not part of it. -/
theorem catQuotientFlowCocycle_oseledets :
    ∃ V : Fin 3 → SuspensionSpace catTorusEquiv measurable_catRoof →
        Submodule ℝ (EuclideanSpace ℝ (Fin 2)),
      (∀ i, MeasurableSubspace fun q => V i q) ∧
      (∀ q t, ∀ i : Fin 3,
        Submodule.map (Matrix.toEuclideanCLM (𝕜 := ℝ) (catQuotientFlowCocycle t q)).toLinearMap
          (V i q) = V i (catFlow t q)) ∧
      ∀ᵐ q ∂catMeasure,
        V 0 q = ⊤ ∧ V 1 q = Submodule.span ℝ {catStableVec} ∧ V 2 q = ⊥ ∧
        (∀ v, v ∉ V 1 q → Tendsto (fun t : ℝ => t⁻¹ *
          Real.log ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (catQuotientFlowCocycle t q) v‖) atTop
            (𝓝 (Real.log ((3 + Real.sqrt 5) / 2)))) ∧
        (∀ v ∈ V 1 q, v ≠ 0 → Tendsto (fun t : ℝ => t⁻¹ *
          Real.log ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (catQuotientFlowCocycle t q) v‖) atTop
            (𝓝 (-Real.log ((3 + Real.sqrt 5) / 2)))) := by
  have hs2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have : StandardBorelSpace (SuspensionSpace catTorusEquiv measurable_catRoof) :=
    standardBorelSpace_suspensionSpace_const_roof catTorusEquiv measurable_catRoof rfl
  obtain ⟨k, ν, V, hν, hV, heq, hae⟩ := oseledets_flow catFlow
    (measurable_suspensionFlow_unitRoof_uncurry catTorusEquiv measurePreserving_catTorusEquiv)
    (MeasurePreservingFlow.isErgodic_of_ergodic catFlow
      (ergodic_catSuspension_unitRoof_time hs2 irrational_sqrt_two))
    catQuotientFlowCocycle
    measurable_catQuotientFlowCocycle_uncurry
    (fun _ => (1 + 1) * Real.posLog ‖catℝ‖) (fun _ => (1 + 1) * Real.posLog ‖catℝ⁻¹‖)
    (integrable_const _) (integrable_const _)
    (fun s hs q => posLog_catQuotientFlowCocycle_le hs q)
    (fun s hs q => posLog_inv_catQuotientFlowCocycle_le hs q)
  -- the length of the flag, read off at one typical point
  obtain ⟨q₀, h0, hk, hstrict, hgrow⟩ := hae.exists
  have hk2 : k = 2 := cat_flag_length (W := fun i => V i q₀) hν h0 hk hstrict
    (fun i v hv hv' => tendsto_catPow_of_flow (hgrow i v hv hv'))
  subst hk2
  obtain ⟨hν0, hν1, -⟩ := cat_flag_two (W := fun i => V i q₀) hν h0 hk one_pos
    (fun i v hv hv' => tendsto_catPow_of_flow (hgrow i v hv hv'))
  rw [one_mul] at hν0 hν1
  refine ⟨V, hV, heq, ?_⟩
  filter_upwards [hae] with q hq
  obtain ⟨h0, h2, hstrict, hgrow⟩ := hq
  obtain ⟨-, -, hV1⟩ := cat_flag_two (W := fun i => V i q) hν h0 h2 one_pos
    (fun i v hv hv' => tendsto_catPow_of_flow (hgrow i v hv hv'))
  refine ⟨h0, hV1, h2, fun v hv => ?_, fun v hv hv0 => ?_⟩
  · have h := hgrow 0 v (by change v ∈ V 0 q; rw [h0]; exact Submodule.mem_top) hv
    rw [hν0] at h
    exact h
  · have h := hgrow 1 v hv (by
      change v ∉ V (Fin.last 2) q; rw [h2]; exact fun h => hv0 ((Submodule.mem_bot ℝ).mp h))
    rw [hν1, log_mu_eq] at h
    exact h

/-! ## Constant roof `r`: the exponents `± log((3 + √5)/2) / r` -/

/-- The suspension flow of the cat map under the constant roof `τ ≡ r`. -/
noncomputable abbrev catRoofFlow {r : ℝ} (hr : 0 < r) :
    MeasurePreservingFlow (suspensionMeasure catTorusEquiv (measurable_constFun r)
      (volume : Measure T2)) :=
  suspensionFlow catTorusEquiv (measurable_constFun r) measurePreserving_catTorusEquiv
    (c := r) (fun _ => le_rfl) hr

/-- **The cat flow cocycle over the roof-`r` suspension.** The fibre-rescaling equivalence
`suspensionRescale` (roof `r` to roof `1`) turns the roof-`r` flow at time `t` into the unit-roof
flow at time `t / r`; this transports `catQuotientFlowCocycle`:
`catRoofFlowCocycle hr t q = catQuotientFlowCocycle (t / r) (ρ q)`. -/
noncomputable def catRoofFlowCocycle {r : ℝ} (hr : 0 < r) : FlowCocycle (catRoofFlow hr) 2 where
  toFun t q := catQuotientFlowCocycle (t / r) (suspensionRescale catTorusEquiv hr q)
  map_zero' q := by rw [zero_div]; exact catQuotientFlowCocycle.map_zero _
  cocycle' s t q := by
    have hint := congrFun (suspensionRescale_comp_suspensionFlowMap catTorusEquiv hr s) q
    simp only [Function.comp_apply] at hint
    change catQuotientFlowCocycle ((t + s) / r) (suspensionRescale catTorusEquiv hr q) =
      catQuotientFlowCocycle (t / r) (suspensionRescale catTorusEquiv hr
        (suspensionFlowMap catTorusEquiv (measurable_constFun r) s q)) *
      catQuotientFlowCocycle (s / r) (suspensionRescale catTorusEquiv hr q)
    rw [hint, add_div]
    exact catQuotientFlowCocycle.cocycle_apply (s / r) (t / r) _
  det_ne_zero' t q := catQuotientFlowCocycle.det_ne_zero _ _
  measurable' t :=
    (catQuotientFlowCocycle.measurable (t / r)).comp (suspensionRescale catTorusEquiv hr).measurable

/-- **Ergodicity of the time-`r√2` map of the roof-`r` cat suspension flow.** Under the
rescaling conjugacy it is the time-`√2` map of the unit-roof flow. -/
theorem ergodic_catRoofFlow_time {r : ℝ} (hr : 0 < r) :
    Ergodic (catRoofFlow hr (r * Real.sqrt 2))
      (suspensionMeasure catTorusEquiv (measurable_constFun r) volume) := by
  have hs2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have herg := ergodic_catSuspension_unitRoof_time hs2 irrational_sqrt_two
  set ρ := suspensionRescale catTorusEquiv hr with hρ
  have hmp : MeasurePreserving ρ
      (suspensionMeasure catTorusEquiv (measurable_constFun r) volume)
      (suspensionMeasure catTorusEquiv (measurable_constFun (1 : ℝ)) volume) :=
    ⟨ρ.measurable, map_suspensionRescale_suspensionMeasure catTorusEquiv hr⟩
  have hconj := hmp.symm.ergodic_conjugate_iff.mpr herg
  have hcomp : ρ.symm ∘ suspensionFlowMap catTorusEquiv (measurable_constFun (1 : ℝ))
        (Real.sqrt 2) ∘ ρ.symm.symm
      = suspensionFlowMap catTorusEquiv (measurable_constFun r) (r * Real.sqrt 2) := by
    have h := suspensionRescale_comp_suspensionFlowMap catTorusEquiv hr (r * Real.sqrt 2)
    rw [mul_div_cancel_left₀ _ hr.ne', ← hρ] at h
    rw [MeasurableEquiv.symm_symm, ← h, ← Function.comp_assoc,
      MeasurableEquiv.symm_comp_self, Function.id_comp]
  convert hconj using 1
  exact hcomp.symm

/-- Joint measurability of the roof-`r` cat suspension flow in `(t, q)`: it is conjugate by the
rescaling equivalence to the unit-roof flow at time `t / r`. -/
lemma measurable_catRoofFlow_uncurry {r : ℝ} (hr : 0 < r) :
    Measurable fun p : ℝ × SuspensionSpace catTorusEquiv (measurable_constFun r) =>
      catRoofFlow hr p.1 p.2 := by
  set ρ := suspensionRescale catTorusEquiv hr with hρ
  have h : (fun p : ℝ × SuspensionSpace catTorusEquiv (measurable_constFun r) =>
      catRoofFlow hr p.1 p.2) = fun p => ρ.symm (catFlow (p.1 / r) (ρ p.2)) := by
    funext p
    have hint := congrFun (suspensionRescale_comp_suspensionFlowMap catTorusEquiv hr p.1) p.2
    simp only [Function.comp_apply] at hint
    change suspensionFlowMap catTorusEquiv (measurable_constFun r) p.1 p.2 = _
    rw [← ρ.symm_apply_apply (suspensionFlowMap catTorusEquiv (measurable_constFun r) p.1 p.2),
      hρ, hint]
    rfl
  rw [h]
  exact ρ.symm.measurable.comp
    ((measurable_suspensionFlow_unitRoof_uncurry catTorusEquiv measurePreserving_catTorusEquiv).comp
      ((measurable_fst.div_const r).prodMk (ρ.measurable.comp measurable_snd)))

/-- Joint measurability of the roof-`r` cat flow cocycle in `(t, q)`. -/
lemma measurable_catRoofFlowCocycle_uncurry {r : ℝ} (hr : 0 < r) :
    Measurable fun p : ℝ × SuspensionSpace catTorusEquiv (measurable_constFun r) =>
      catRoofFlowCocycle hr p.1 p.2 := by
  have h : (fun p : ℝ × SuspensionSpace catTorusEquiv (measurable_constFun r) =>
      catRoofFlowCocycle hr p.1 p.2) = (fun p : ℝ × SuspensionSpace catTorusEquiv
        measurable_catRoof => catQuotientFlowCocycle p.1 p.2) ∘
      (fun p => (p.1 / r, suspensionRescale catTorusEquiv hr p.2)) := rfl
  rw [h]
  exact measurable_catQuotientFlowCocycle_uncurry.comp
    ((measurable_fst.div_const r).prodMk
      ((suspensionRescale catTorusEquiv hr).measurable.comp measurable_snd))

/-- Growth along `catRoofFlowCocycle` at the times `r n` is growth under `catℝ ^ n`, at `r` times
the rate. -/
lemma tendsto_catPow_of_roofFlow {r : ℝ} (hr : 0 < r)
    {q : SuspensionSpace catTorusEquiv (measurable_constFun r)}
    {v : EuclideanSpace ℝ (Fin 2)} {L : ℝ}
    (h : Tendsto (fun t : ℝ => t⁻¹ *
      Real.log ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (catRoofFlowCocycle hr t q) v‖) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ *
      Real.log ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (catℝ ^ n) v‖) atTop (𝓝 (r * L)) := by
  have h' := (h.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hr)).const_mul r
  refine h'.congr' (Eventually.of_forall fun n => ?_)
  simp only [Function.comp_apply]
  have hc : catRoofFlowCocycle hr (r * n) q = catℝ ^ n := by
    change catQuotientFlowCocycle (r * n / r) _ = _
    rw [mul_div_cancel_left₀ _ hr.ne']
    exact catQuotientFlowCocycle_natCast n _
  rw [hc, mul_inv, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]

/-- **The Oseledets filtration of the cat-map suspension flow under a constant roof `r > 0`.**

For the suspension flow of the Arnold cat map under the constant roof `τ ≡ r` and the transported
derivative cocycle `catRoofFlowCocycle`, the continuous-flow multiplicative ergodic theorem holds
with the explicit Lyapunov spectrum `log((3 + √5)/2) / r > -log((3 + √5)/2) / r`: the base
exponents `± log((3 + √5)/2)` of the cat map divided by the return time `r`. The flag
`V 0 ⊇ V 1 ⊇ V 2` is measurable and flow-equivariant at every point and every time, and for a.e.
`q` the slow level `V 1 q` is the stable eigenline of `catℝ`.

The time-`r√2` map is ergodic (`ergodic_catRoofFlow_time`), so the flow is ergodic and the theorem
is an instance of `oseledets_flow`; the exponents are identified by `cat_flag_two`. -/
theorem catRoofFlowCocycle_oseledets {r : ℝ} (hr : 0 < r) :
    ∃ V : Fin 3 → SuspensionSpace catTorusEquiv (measurable_constFun r) →
        Submodule ℝ (EuclideanSpace ℝ (Fin 2)),
      (∀ i, MeasurableSubspace fun q => V i q) ∧
      (∀ q t, ∀ i : Fin 3,
        Submodule.map (Matrix.toEuclideanCLM (𝕜 := ℝ) (catRoofFlowCocycle hr t q)).toLinearMap
          (V i q) = V i (catRoofFlow hr t q)) ∧
      ∀ᵐ q ∂suspensionMeasure catTorusEquiv (measurable_constFun r) volume,
        V 0 q = ⊤ ∧ V 1 q = Submodule.span ℝ {catStableVec} ∧ V 2 q = ⊥ ∧
        (∀ v, v ∉ V 1 q → Tendsto (fun t : ℝ => t⁻¹ *
          Real.log ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (catRoofFlowCocycle hr t q) v‖) atTop
            (𝓝 (Real.log ((3 + Real.sqrt 5) / 2) / r))) ∧
        (∀ v ∈ V 1 q, v ≠ 0 → Tendsto (fun t : ℝ => t⁻¹ *
          Real.log ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (catRoofFlowCocycle hr t q) v‖) atTop
            (𝓝 (-Real.log ((3 + Real.sqrt 5) / 2) / r))) := by
  have : Fact (0 < r) := ⟨hr⟩
  have hs2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hbd : ∀ s ∈ Set.Icc (0 : ℝ) 1, s / r ∈ Set.Icc (0 : ℝ) r⁻¹ := fun s hs =>
    ⟨div_nonneg hs.1 hr.le, by rw [div_eq_mul_inv]; nlinarith [hs.2, inv_pos.mpr hr]⟩
  have : StandardBorelSpace (SuspensionSpace catTorusEquiv (measurable_constFun (1 : ℝ))) :=
    standardBorelSpace_suspensionSpace_const_roof catTorusEquiv (measurable_constFun (1 : ℝ)) rfl
  have : StandardBorelSpace (SuspensionSpace catTorusEquiv (measurable_constFun r)) :=
    standardBorelSpace_of_measurableEquiv (suspensionRescale catTorusEquiv hr)
  obtain ⟨k, ν, V, hν, hV, heq, hae⟩ := oseledets_flow (catRoofFlow hr)
    (measurable_catRoofFlow_uncurry hr)
    ((catRoofFlow hr).isErgodic_of_ergodic (ergodic_catRoofFlow_time hr)) (catRoofFlowCocycle hr)
    (measurable_catRoofFlowCocycle_uncurry hr)
    (fun _ => (r⁻¹ + 1) * Real.posLog ‖catℝ‖) (fun _ => (r⁻¹ + 1) * Real.posLog ‖catℝ⁻¹‖)
    (integrable_const _) (integrable_const _)
    (fun s hs q => posLog_catQuotientFlowCocycle_le (hbd s hs) _)
    (fun s hs q => posLog_inv_catQuotientFlowCocycle_le (hbd s hs) _)
  obtain ⟨q₀, h0, hk, hstrict, hgrow⟩ := hae.exists
  have hk2 : k = 2 := cat_flag_length (W := fun i => V i q₀) hν h0 hk hstrict
    (fun i v hv hv' => tendsto_catPow_of_roofFlow hr (hgrow i v hv hv'))
  subst hk2
  obtain ⟨hν0, hν1, -⟩ := cat_flag_two (W := fun i => V i q₀) hν h0 hk hr
    (fun i v hv hv' => tendsto_catPow_of_roofFlow hr (hgrow i v hv hv'))
  have hν0' : ν 0 = Real.log ((3 + Real.sqrt 5) / 2) / r := by
    rw [eq_div_iff hr.ne', mul_comm]; exact hν0
  have hν1' : ν 1 = -Real.log ((3 + Real.sqrt 5) / 2) / r := by
    rw [eq_div_iff hr.ne', mul_comm, hν1, log_mu_eq]; rfl
  refine ⟨V, hV, heq, ?_⟩
  filter_upwards [hae] with q hq
  obtain ⟨h0, h2, hstrict, hgrow⟩ := hq
  obtain ⟨-, -, hV1⟩ := cat_flag_two (W := fun i => V i q) hν h0 h2 hr
    (fun i v hv hv' => tendsto_catPow_of_roofFlow hr (hgrow i v hv hv'))
  refine ⟨h0, hV1, h2, fun v hv => ?_, fun v hv hv0 => ?_⟩
  · have h := hgrow 0 v (by change v ∈ V 0 q; rw [h0]; exact Submodule.mem_top) hv
    rw [hν0'] at h
    exact h
  · have h := hgrow 1 v hv (by
      change v ∉ V (Fin.last 2) q; rw [h2]; exact fun h => hv0 ((Submodule.mem_bot ℝ).mp h))
    rw [hν1'] at h
    exact h

end ErgodicTheory.CatMapToral
