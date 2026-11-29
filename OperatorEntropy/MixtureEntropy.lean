/-
Copyright (c) 2026 Marcel Morgenstern. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcel Morgenstern
-/
module

public import OperatorEntropy.GramEntropy

/-!
# Entropy of mixtures and of nearly pure states

Two finite-dimensional upper bounds for the von Neumann entropy.

* `vonNeumannEntropy_le_mixture`: for a mixture `ρ = ∑ₐ pₐ σₐ` of density matrices,
  `S(ρ) ≤ ∑ₐ negMulLog pₐ + ∑ₐ pₐ S(σₐ)`. With the spectral decompositions
  `σₐ = Vₐ diag(λₐ) Vₐᴴ`, the matrix `B_{(a,k), j} = √(pₐ λₐₖ) conj (Vₐ)ⱼₖ` satisfies
  `ρ = Bᴴ B`, and `B Bᴴ` has diagonal `(pₐ λₐₖ)₍ₐ,ₖ₎`; so the bound follows from
  `vonNeumannEntropy_eq_of_gram` and the diagonal bound `vonNeumannEntropy_le_sum_negMulLog_diag`.
* `vonNeumannEntropy_le_of_re_quadForm`: if `⟨v, ρ v⟩ ≥ 1 - ε` for a vector `v` of norm at most
  `1`, then `S(ρ) ≤ ε + 2 |n| √ε`. The largest eigenvalue of `ρ` is at least `1 - ε`, its
  `negMulLog` is at most `ε`, and every other eigenvalue `λ ≤ ε` contributes
  `negMulLog λ ≤ 2 √λ ≤ 2 √ε`.
-/

@[expose] public section

open Matrix
open scoped ComplexOrder

noncomputable section

namespace OperatorEntropy

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ## Mixtures -/

/-- The columns of the eigenvector matrix of a density matrix are unit vectors. -/
theorem DensityMatrix.sum_star_eigVec_mul_self (σ : DensityMatrix n) (k : n) :
    ∑ j, star (σ.eigVec j k) * σ.eigVec j k = 1 := by
  have hU : σ.eigVec ∈ Matrix.unitaryGroup n ℂ := by
    unfold DensityMatrix.eigVec; exact SetLike.coe_mem _
  have hUU : star σ.eigVec * σ.eigVec = 1 := Unitary.star_mul_self_of_mem hU
  have h := congrFun (congrFun hUU k) k
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
  simpa only [Matrix.star_apply] using h

/-- **Entropy of a mixture.** If `ρ = ∑ₐ pₐ σₐ` with `pₐ ≥ 0`, then
`S(ρ) ≤ ∑ₐ negMulLog pₐ + ∑ₐ pₐ S(σₐ)`. -/
theorem vonNeumannEntropy_le_mixture {c : Type*} [Fintype c]
    (ρ : DensityMatrix n) (p : c → ℝ) (σ : c → DensityMatrix n) (hp : ∀ a, 0 ≤ p a)
    (hρ : ρ.val = ∑ a, (p a : ℂ) • (σ a).val) :
    vonNeumannEntropy ρ ≤ ∑ a, Real.negMulLog (p a) + ∑ a, p a * vonNeumannEntropy (σ a) := by
  classical
  obtain ⟨B, hB⟩ : ∃ B : Matrix (c × n) n ℂ, ∀ a k j,
      B (a, k) j = ((Real.sqrt (p a * (σ a).eig k) : ℝ) : ℂ) * star ((σ a).eigVec j k) :=
    ⟨fun ak j => ((Real.sqrt (p ak.1 * (σ ak.1).eig ak.2) : ℝ) : ℂ) *
      star ((σ ak.1).eigVec j ak.2), fun _ _ _ => rfl⟩
  have hsq : ∀ a k, ((Real.sqrt (p a * (σ a).eig k) : ℝ) : ℂ) *
      ((Real.sqrt (p a * (σ a).eig k) : ℝ) : ℂ) = (p a : ℂ) * ((σ a).eig k : ℂ) := fun a k => by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
    congr 1
    exact Real.mul_self_sqrt (mul_nonneg (hp a) ((σ a).eigenvalues_nonneg k))
  have hBB : ρ.val = Bᴴ * B := by
    ext i j
    rw [hρ, Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.smul_apply, DensityMatrix.val_eq_spectral (σ a), Matrix.mul_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.conjTranspose_apply, hB, hB]
    simp only [Matrix.mul_diagonal, Matrix.star_apply, star_mul', Complex.star_def,
      Complex.conj_ofReal, Complex.conj_conj, smul_eq_mul]
    linear_combination -(σ a).eigVec i k * (starRingEnd ℂ) ((σ a).eigVec j k) * hsq a k
  have htr : (B * Bᴴ).trace = 1 := by rw [Matrix.trace_mul_comm, ← hBB, ρ.trace_one]
  let τ : DensityMatrix (c × n) := ⟨B * Bᴴ, Matrix.posSemidef_self_mul_conjTranspose B, htr⟩
  have hdiag : ∀ a k, (τ.val (a, k) (a, k)).re = p a * (σ a).eig k := by
    intro a k
    change ((B * Bᴴ) (a, k) (a, k)).re = _
    have h : (B * Bᴴ) (a, k) (a, k) = ((p a * (σ a).eig k : ℝ) : ℂ) := by
      rw [Matrix.mul_apply, ← mul_one ((p a * (σ a).eig k : ℝ) : ℂ),
        ← (σ a).sum_star_eigVec_mul_self k, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.conjTranspose_apply, hB]
      simp only [star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_conj,
        Complex.ofReal_mul]
      linear_combination (starRingEnd ℂ) ((σ a).eigVec j k) * (σ a).eigVec j k * hsq a k
    rw [h, Complex.ofReal_re]
  calc vonNeumannEntropy ρ = vonNeumannEntropy τ := vonNeumannEntropy_eq_of_gram ρ τ B hBB rfl
    _ ≤ ∑ ak, Real.negMulLog (τ.val ak ak).re := vonNeumannEntropy_le_sum_negMulLog_diag τ
    _ = ∑ a, (Real.negMulLog (p a) + p a * vonNeumannEntropy (σ a)) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp_rw [hdiag, Real.negMulLog_mul, Finset.sum_add_distrib, ← Finset.sum_mul,
          ← Finset.mul_sum]
        rw [show ∑ k, (σ a).eig k = 1 from (σ a).sum_eigenvalues_eq_one, one_mul]
        rfl
    _ = _ := Finset.sum_add_distrib

/-- **Entropy of a mixture of states of bounded entropy.** If `ρ = ∑ₐ pₐ σₐ` with `pₐ ≥ 0` and
`S(σₐ) ≤ C` whenever `pₐ ≠ 0`, then `S(ρ) ≤ ∑ₐ negMulLog pₐ + C`. The weights sum to `1` because
`Tr ρ = 1 = Tr σₐ`. -/
theorem vonNeumannEntropy_le_mixture_of_le {c : Type*} [Fintype c]
    (ρ : DensityMatrix n) (p : c → ℝ) (σ : c → DensityMatrix n) (hp : ∀ a, 0 ≤ p a)
    (hρ : ρ.val = ∑ a, (p a : ℂ) • (σ a).val) {C : ℝ}
    (hS : ∀ a, p a ≠ 0 → vonNeumannEntropy (σ a) ≤ C) :
    vonNeumannEntropy ρ ≤ ∑ a, Real.negMulLog (p a) + C := by
  have hsum : ∑ a, p a = 1 := by
    have h := congrArg Matrix.trace hρ
    rw [ρ.trace_one, Matrix.trace_sum] at h
    simp only [Matrix.trace_smul, DensityMatrix.trace_one, smul_eq_mul, mul_one] at h
    exact_mod_cast h.symm
  refine (vonNeumannEntropy_le_mixture ρ p σ hp hρ).trans (add_le_add_right ?_ _)
  calc ∑ a, p a * vonNeumannEntropy (σ a) ≤ ∑ a, p a * C := by
        refine Finset.sum_le_sum fun a _ => ?_
        rcases eq_or_ne (p a) 0 with h | h
        · rw [h, zero_mul, zero_mul]
        · exact mul_le_mul_of_nonneg_left (hS a h) (hp a)
    _ = C := by rw [← Finset.sum_mul, hsum, one_mul]

/-! ## Nearly pure states -/

/-- `negMulLog x ≤ 1 - x` for `x ≥ 0`. -/
theorem negMulLog_le_one_sub {x : ℝ} (hx : 0 ≤ x) : Real.negMulLog x ≤ 1 - x := by
  rcases hx.eq_or_lt with rfl | hx
  · simp
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
  rw [Real.log_inv] at h
  have h2 : x * -Real.log x ≤ x * (x⁻¹ - 1) := mul_le_mul_of_nonneg_left h hx.le
  rw [mul_sub, mul_inv_cancel₀ hx.ne', mul_one] at h2
  rw [Real.negMulLog]
  linarith

/-- `negMulLog x ≤ 2 √x` for `x ≥ 0`. -/
theorem negMulLog_le_two_mul_sqrt {x : ℝ} (hx : 0 ≤ x) :
    Real.negMulLog x ≤ 2 * Real.sqrt x := by
  have hs := Real.sqrt_nonneg x
  have h : Real.negMulLog x = 2 * Real.sqrt x * Real.negMulLog (Real.sqrt x) := by
    conv_lhs => rw [← Real.mul_self_sqrt hx]
    rw [Real.negMulLog_mul]; ring
  rw [h]
  have h1 := negMulLog_le_one_sub hs
  nlinarith

omit [DecidableEq n] in
/-- A probability vector with one entry at least `1 - ε` has Shannon entropy at most
`ε + 2 |n| √ε`. -/
theorem sum_negMulLog_le_of_le_apply (q : n → ℝ) (hq : ∀ k, 0 ≤ q k) (hsum : ∑ k, q k = 1)
    {ε : ℝ} (k₀ : n) (hk₀ : 1 - ε ≤ q k₀) :
    ∑ k, Real.negMulLog (q k) ≤ ε + 2 * Fintype.card n * Real.sqrt ε := by
  classical
  have hrest : ∑ k ∈ Finset.univ.erase k₀, q k = 1 - q k₀ := by
    rw [← hsum, ← Finset.add_sum_erase _ _ (Finset.mem_univ k₀)]; ring
  have hle : ∀ k ∈ Finset.univ.erase k₀, q k ≤ ε := fun k hk => by
    have := Finset.single_le_sum (fun j _ => hq j) hk
    linarith
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀)]
  have h1 : Real.negMulLog (q k₀) ≤ ε := (negMulLog_le_one_sub (hq k₀)).trans (by linarith)
  have h2 : ∑ k ∈ Finset.univ.erase k₀, Real.negMulLog (q k)
      ≤ ∑ _k ∈ Finset.univ.erase k₀, 2 * Real.sqrt ε :=
    Finset.sum_le_sum fun k hk =>
      (negMulLog_le_two_mul_sqrt (hq k)).trans (by gcongr; exact hle k hk)
  have h3 : ∑ _k ∈ Finset.univ.erase k₀, 2 * Real.sqrt ε ≤ 2 * Fintype.card n * Real.sqrt ε := by
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ k₀)]
    have : (((Finset.univ : Finset n).card - 1 : ℕ) : ℝ) ≤ Fintype.card n := by
      exact_mod_cast (Nat.sub_le _ _).trans (Finset.card_univ (α := n)).le
    nlinarith [Real.sqrt_nonneg ε]
  linarith

/-- The quadratic form of a density matrix in the eigenbasis:
`⟨v, ρ v⟩ = ∑ₖ λₖ ‖(Uᴴ v)ₖ‖²`. -/
theorem DensityMatrix.re_quadForm_eq (ρ : DensityMatrix n) (v : n → ℂ) :
    (star v ⬝ᵥ (ρ.val *ᵥ v)).re = ∑ k, ρ.eig k * ‖(star ρ.eigVec *ᵥ v) k‖ ^ 2 := by
  set w := star ρ.eigVec *ᵥ v with hw
  have h : star v ⬝ᵥ (ρ.val *ᵥ v) = star w ⬝ᵥ (diagonal (fun k => (ρ.eig k : ℂ)) *ᵥ w) := by
    rw [hw, DensityMatrix.val_eq_spectral ρ, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.star_mulVec, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_conjTranspose]
  rw [h]
  simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk : star (w k) * ((ρ.eig k : ℂ) * w k) = ((ρ.eig k * ‖w k‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.conj_mul']
    ring
  rw [hk, Complex.ofReal_re]

/-- The eigenbasis coordinates of a vector have the same squared norm as the vector. -/
theorem DensityMatrix.sum_norm_sq_star_eigVec_mulVec (ρ : DensityMatrix n) (v : n → ℂ) :
    ∑ k, ‖(star ρ.eigVec *ᵥ v) k‖ ^ 2 = ∑ k, ‖v k‖ ^ 2 := by
  have hU : ρ.eigVec ∈ Matrix.unitaryGroup n ℂ := by
    unfold DensityMatrix.eigVec; exact SetLike.coe_mem _
  have hUU : ρ.eigVec * star ρ.eigVec = 1 := Unitary.mul_star_self_of_mem hU
  have h : star (star ρ.eigVec *ᵥ v) ⬝ᵥ (star ρ.eigVec *ᵥ v) = star v ⬝ᵥ v := by
    rw [Matrix.dotProduct_mulVec, Matrix.star_mulVec, Matrix.vecMul_vecMul,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose,
      ← Matrix.star_eq_conjTranspose, hUU, Matrix.vecMul_one]
  have hn : ∀ u : n → ℂ, star u ⬝ᵥ u = ((∑ k, ‖u k‖ ^ 2 : ℝ) : ℂ) := fun u => by
    simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum, Complex.ofReal_pow]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.star_def, Complex.conj_mul']
  rw [hn, hn] at h
  exact_mod_cast h

/-- **Entropy of a nearly pure state.** If `⟨v, ρ v⟩ ≥ 1 - ε` for a vector `v` with
`∑ᵢ ‖vᵢ‖² ≤ 1`, then `S(ρ) ≤ ε + 2 |n| √ε`. -/
theorem vonNeumannEntropy_le_of_re_quadForm (ρ : DensityMatrix n) (v : n → ℂ) {ε : ℝ}
    (hv : ∑ i, ‖v i‖ ^ 2 ≤ 1) (hε : 1 - ε ≤ (star v ⬝ᵥ (ρ.val *ᵥ v)).re) :
    vonNeumannEntropy ρ ≤ ε + 2 * Fintype.card n * Real.sqrt ε := by
  rcases isEmpty_or_nonempty n with hn | hn
  · have h := ρ.trace_one
    simp [Matrix.trace] at h
  obtain ⟨k₀, -, hk₀⟩ := Finset.exists_max_image Finset.univ ρ.eig Finset.univ_nonempty
  refine sum_negMulLog_le_of_le_apply ρ.eig ρ.eigenvalues_nonneg ρ.sum_eigenvalues_eq_one k₀ ?_
  rw [ρ.re_quadForm_eq] at hε
  refine hε.trans ?_
  calc ∑ k, ρ.eig k * ‖(star ρ.eigVec *ᵥ v) k‖ ^ 2
      ≤ ∑ k, ρ.eig k₀ * ‖(star ρ.eigVec *ᵥ v) k‖ ^ 2 :=
        Finset.sum_le_sum fun k _ =>
          mul_le_mul_of_nonneg_right (hk₀ k (Finset.mem_univ k)) (sq_nonneg _)
    _ = ρ.eig k₀ * ∑ k, ‖v k‖ ^ 2 := by rw [← Finset.mul_sum, ρ.sum_norm_sq_star_eigVec_mulVec]
    _ ≤ ρ.eig k₀ * 1 := mul_le_mul_of_nonneg_left hv (ρ.eigenvalues_nonneg k₀)
    _ = ρ.eig k₀ := mul_one _

end OperatorEntropy
