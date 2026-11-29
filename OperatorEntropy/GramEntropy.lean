/-
Copyright (c) 2026 Marcel Morgenstern. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcel Morgenstern
-/
module

public import OperatorEntropy.Klein
public import OperatorEntropy.RelativeEntropy

/-!
# Entropy of Gram matrices and the diagonal bound

Two finite-dimensional facts about the von Neumann entropy.

* `vonNeumannEntropy_le_sum_negMulLog_diag`: `S(ρ) ≤ ∑ᵢ negMulLog ρᵢᵢ`. The diagonal of `ρ` is
  the image of its spectrum under the doubly stochastic matrix `|Uₘₖ|²` (`U` the eigenvector
  unitary), so this is the scalar Klein inequality `klein_scalar`.
* `vonNeumannEntropy_eq_of_gram`: if `ρ = Aᴴ A` and `σ = A Aᴴ` for a rectangular matrix `A`, then
  `S(ρ) = S(σ)`. The characteristic polynomials satisfy
  `X ^ |κ| · χ(Aᴴ A) = X ^ |ι| · χ(A Aᴴ)` (`Matrix.charpoly_mul_comm'`), so the two spectra
  differ only by zeros, and `negMulLog 0 = 0`.

Together they bound the entropy of a Gram matrix `Aᴴ A` by the Shannon entropy of the diagonal of
`A Aᴴ`, which is how the entropy of a classical correlation matrix is compared with the entropy
of a partition in `ErgodicTheory.Quantum`.
-/

@[expose] public section

open Matrix Polynomial

noncomputable section

namespace OperatorEntropy

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The von Neumann entropy as a sum over the roots of the characteristic polynomial. -/
theorem vonNeumannEntropy_eq_sum_roots_charpoly (ρ : DensityMatrix n) :
    vonNeumannEntropy ρ = ((ρ.val.charpoly.roots).map fun z => Real.negMulLog z.re).sum := by
  rw [ρ.posSemidef.1.roots_charpoly_eq_eigenvalues, Multiset.map_map, vonNeumannEntropy,
    Finset.sum_eq_multiset_sum]
  congr 1

/-- **Entropy of a Gram matrix.** If `ρ = Aᴴ A` and `σ = A Aᴴ` for a matrix `A : Matrix κ ι ℂ`,
then `S(ρ) = S(σ)`: the two matrices have the same nonzero eigenvalues with multiplicity. -/
theorem vonNeumannEntropy_eq_of_gram {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (ρ : DensityMatrix ι) (σ : DensityMatrix κ) (A : Matrix κ ι ℂ)
    (hρ : ρ.val = Aᴴ * A) (hσ : σ.val = A * Aᴴ) :
    vonNeumannEntropy ρ = vonNeumannEntropy σ := by
  have hpoly := Matrix.charpoly_mul_comm' Aᴴ A
  rw [← hρ, ← hσ] at hpoly
  have hne : ∀ (m : ℕ) (p : ℂ[X]), p.Monic → (X ^ m * p : ℂ[X]) ≠ 0 :=
    fun m p hp => mul_ne_zero (pow_ne_zero _ X_ne_zero) hp.ne_zero
  have hroots := congrArg Polynomial.roots hpoly
  rw [roots_mul (hne _ _ (charpoly_monic _)), roots_mul (hne _ _ (charpoly_monic _)),
    roots_X_pow, roots_X_pow] at hroots
  have hsum := congrArg (fun s : Multiset ℂ => (s.map fun z => Real.negMulLog z.re).sum) hroots
  simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_nsmul, Multiset.sum_nsmul,
    Multiset.map_singleton, Multiset.sum_singleton, Complex.zero_re, Real.negMulLog_zero,
    smul_zero, zero_add] at hsum
  rw [vonNeumannEntropy_eq_sum_roots_charpoly, vonNeumannEntropy_eq_sum_roots_charpoly]
  exact hsum

/-- The diagonal entries of a density matrix are the eigenvalues averaged by the doubly
stochastic matrix `|Uₘₖ|²`, where `U` is the eigenvector unitary. -/
theorem DensityMatrix.re_val_apply_self (ρ : DensityMatrix n) (m : n) :
    (ρ.val m m).re = ∑ k, Complex.normSq (ρ.eigVec m k) * ρ.eig k := by
  have h : ρ.val m m = ∑ k, ((Complex.normSq (ρ.eigVec m k) * ρ.eig k : ℝ) : ℂ) := by
    conv_lhs => rw [DensityMatrix.val_eq_spectral ρ]
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_diagonal, Matrix.star_apply, Complex.star_def]
    push_cast
    rw [Complex.normSq_eq_conj_mul_self]
    ring
  rw [h, Complex.re_sum]
  simp only [Complex.ofReal_re]

/-- **Diagonal bound for the von Neumann entropy.** The entropy of a density matrix is at most
the Shannon entropy of its diagonal: `S(ρ) ≤ ∑ᵢ negMulLog (Re ρᵢᵢ)`. -/
theorem vonNeumannEntropy_le_sum_negMulLog_diag (ρ : DensityMatrix n) :
    vonNeumannEntropy ρ ≤ ∑ i, Real.negMulLog (ρ.val i i).re := by
  have hU : ρ.eigVec ∈ Matrix.unitaryGroup n ℂ := by
    unfold DensityMatrix.eigVec; exact SetLike.coe_mem _
  have hUU : star ρ.eigVec * ρ.eigVec = 1 := Unitary.star_mul_self_of_mem hU
  have hUU' : ρ.eigVec * star ρ.eigVec = 1 := Unitary.mul_star_self_of_mem hU
  obtain ⟨D, hD⟩ : ∃ D : n → n → ℝ, D = fun k m => Complex.normSq (ρ.eigVec m k) := ⟨_, rfl⟩
  have hrow : ∀ k, ∑ m, D k m = 1 := by
    intro k
    have h := congrFun (congrFun hUU k) k
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
    have h' : ((∑ m, D k m : ℝ) : ℂ) = 1 := by
      rw [← h, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [hD, Matrix.star_apply, Complex.star_def, Complex.normSq_eq_conj_mul_self]
    exact_mod_cast h'
  have hcol : ∀ m, ∑ k, D k m = 1 := by
    intro m
    have h := congrFun (congrFun hUU' m) m
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
    have h' : ((∑ k, D k m : ℝ) : ℂ) = 1 := by
      rw [← h, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hD, Matrix.star_apply, Complex.star_def, Complex.normSq_eq_conj_mul_self, mul_comm]
    exact_mod_cast h'
  have hdiag : ∀ m, (ρ.val m m).re = ∑ k, D k m * ρ.eig k := by
    subst hD; exact ρ.re_val_apply_self
  have hp : ∀ k, 0 ≤ ρ.eig k := ρ.eigenvalues_nonneg
  have hDnn : ∀ k m, 0 ≤ D k m := fun _ _ => by subst hD; exact Complex.normSq_nonneg _
  have hs : ∀ m, 0 ≤ (ρ.val m m).re := fun m => by
    rw [hdiag]; exact Finset.sum_nonneg fun k _ => mul_nonneg (hDnn k m) (hp k)
  have hsum : ∑ k, ρ.eig k = ∑ m, (ρ.val m m).re := by
    simp_rw [hdiag]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_mul, hrow, one_mul]
  have hsupp : ∀ m k, (ρ.val m m).re = 0 → D k m * ρ.eig k = 0 := by
    intro m k h0
    rw [hdiag] at h0
    exact (Finset.sum_eq_zero_iff_of_nonneg fun k _ => mul_nonneg (hDnn k m) (hp k)).mp h0 k
      (Finset.mem_univ k)
  have hK := klein_scalar ρ.eig (fun m => (ρ.val m m).re) D hp hs hDnn hrow hcol hsum hsupp
  simp_rw [← hdiag] at hK
  have hS : vonNeumannEntropy ρ = -∑ k, ρ.eig k * Real.log (ρ.eig k) := by
    rw [vonNeumannEntropy, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Real.negMulLog, DensityMatrix.eig, neg_mul]
  have hR : ∑ i, Real.negMulLog (ρ.val i i).re
      = -∑ m, (ρ.val m m).re * Real.log (ρ.val m m).re := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Real.negMulLog]; ring
  rw [hS, hR]
  linarith

end OperatorEntropy
