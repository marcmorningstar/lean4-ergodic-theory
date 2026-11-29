/-
Copyright (c) 2026 Marcel Morgenstern. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcel Morgenstern
-/
module

public import OperatorEntropy.GrowingTower.Tower

/-!
# The inclusions of the directed system of the one-sided qubit chain

The levels `A_n = M_{2^n}` of the qubit tower of `Tower.lean` (index type `Qbits n`, of
cardinality `2 ^ n`) carry the shift embedding `shiftAdjoinQubit : A_n ↪ A_{n+1}`, which adjoins a
qubit on the left (`A ↦ 1 ⊗ A`).  This file adds the inclusion `ι_n : A_n ↪ A_{n+1}` that appends
a site at the other end (`x ↦ x ⊗ 1`).  It is defined by reindexing along the recursive
equivalence `snocQbit`, which places the new factor in the innermost position of the nested
product `Qbits (n+1) = Fin 2 × ⋯ × Fin 1`.  (Reindexing by `Equiv.prodComm` alone would put the
new factor in the outermost position and give `shiftAdjoinQubit` again.)

## Main definitions

* `snocQbit`: the equivalence `Qbits (n+1) ≃ Qbits n × Fin 2` with the new factor innermost.
* `appendQubit`: the inclusion `x ↦ x ⊗ 1`, reindexed along `snocQbit`.

## Main results

* `appendQubit_one`, `appendQubit_mul`, `appendQubit_star`, `appendQubit_injective`: the inclusion
  is a unital injective `⋆`-homomorphism.
* `shiftAdjoinQubit_appendQubit`: the shift and the inclusion commute (both give `1 ⊗ M ⊗ 1`), so
  the shift is an endomorphism of the directed system `(A_n, ι_n)`.
* `appendQubit_maximallyMixed_pairing`: the maximally mixed (tracial) states are compatible with
  the inclusions.

## Implementation notes

The inductive limit `⋃_n A_n` (the quasi-local algebra) is not constructed: Mathlib's
`Ring.DirectLimit` requires a `CommRing`, and the matrix algebras are noncommutative.  The
statements are about the directed system of finite levels.

## References

* Connes–Narnhofer–Thirring, *Dynamical entropy of C\* algebras and von Neumann algebras*,
  Comm. Math. Phys. **112** (1987) 691–719.
* Bratteli–Robinson, *Operator Algebras and Quantum Statistical Mechanics II*.
-/

@[expose] public section

open Matrix
open scoped Kronecker

noncomputable section

namespace OperatorEntropy

/-! ## The far-end inclusion `A_n ↪ A_{n+1}` -/

/-- The recursive equivalence `Qbits (n+1) ≃ Qbits n × Fin 2` that places the new qubit in the
innermost position of the nested product `Qbits (n+1) = Fin 2 × ⋯ × Fin 1`.  At level `0` it is
`Equiv.prodComm` (`Fin 2 × Fin 1 ≃ Fin 1 × Fin 2`); the recursive step moves the new factor one
layer inwards via `Equiv.prodAssoc`. -/
def snocQbit : (n : ℕ) → (Qbits (n + 1) ≃ Qbits n × Fin 2)
  | 0 => Equiv.prodComm (Fin 2) (Qbits 0)
  | (n + 1) =>
      ((Equiv.refl (Fin 2)).prodCongr (snocQbit n)).trans
        (Equiv.prodAssoc (Fin 2) (Qbits n) (Fin 2)).symm

/-- The recursive step of `snocQbit`: on `Qbits (n+2) = Fin 2 × Qbits (n+1)` it sends `(a, w)` to
`((a, (snocQbit n w).1), (snocQbit n w).2)`, i.e. the outer factor `a` stays outermost and the
new factor `(snocQbit n w).2` is moved inwards. -/
theorem snocQbit_succ_apply {n : ℕ} (a : Fin 2) (w : Qbits (n + 1)) :
    snocQbit (n + 1) (a, w) = ((a, (snocQbit n w).1), (snocQbit n w).2) := rfl

/-- The inclusion `A_n ↪ A_{n+1}`, `x ↦ x ⊗ 1`, appending a qubit in the innermost position
(reindexed along `snocQbit`). -/
def appendQubit {n : ℕ} (M : Matrix (Qbits n) (Qbits n) ℂ) :
    Matrix (Qbits (n + 1)) (Qbits (n + 1)) ℂ :=
  (M ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)).submatrix (snocQbit n) (snocQbit n)

/-- The inclusion maps the identity to the identity. -/
theorem appendQubit_one (n : ℕ) : appendQubit (1 : Matrix (Qbits n) (Qbits n) ℂ) = 1 := by
  unfold appendQubit
  rw [Matrix.one_kronecker_one]
  exact Matrix.submatrix_one_equiv (snocQbit n)

/-- The inclusion is multiplicative. -/
theorem appendQubit_mul {n : ℕ} (M N : Matrix (Qbits n) (Qbits n) ℂ) :
    appendQubit (M * N) = appendQubit M * appendQubit N := by
  have hk : (M ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * (N ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))
      = (M * N) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  have hsm := Matrix.submatrix_mul (M ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))
      (N ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) (snocQbit n) (snocQbit n) (snocQbit n)
      (snocQbit n).bijective
  rw [hk] at hsm
  exact hsm

/-- The inclusion commutes with the conjugate transpose. -/
theorem appendQubit_star {n : ℕ} (M : Matrix (Qbits n) (Qbits n) ℂ) :
    (appendQubit M)ᴴ = appendQubit Mᴴ := by
  unfold appendQubit
  rw [Matrix.conjTranspose_submatrix, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]

/-- The inclusion is injective: `x ⊗ 1` (reindexed) determines `x` through the entry identity
`appendQubit x ((snocQbit n).symm (a, 0)) ((snocQbit n).symm (b, 0)) = x a b`. -/
theorem appendQubit_injective (n : ℕ) :
    Function.Injective (appendQubit (n := n)) := by
  intro M N h
  ext a b
  have hentry := congrFun (congrFun h ((snocQbit n).symm (a, 0))) ((snocQbit n).symm (b, 0))
  simpa only [appendQubit, Matrix.submatrix_apply, Equiv.apply_symm_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply_eq, mul_one] using hentry

/-- **Shift–inclusion compatibility.** The shift `shiftAdjoinQubit` (`A ↦ 1 ⊗ A`) and the
inclusion `appendQubit` (`x ↦ x ⊗ 1`) commute: both composites give `1 ⊗ M ⊗ 1`.  Hence the shift
is an endomorphism of the directed system of finite levels. -/
theorem shiftAdjoinQubit_appendQubit {n : ℕ} (M : Matrix (Qbits n) (Qbits n) ℂ) :
    shiftAdjoinQubit (appendQubit M) = appendQubit (shiftAdjoinQubit M) := by
  ext ⟨a, w⟩ ⟨a', w'⟩
  simp only [shiftAdjoinQubit, appendQubit, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
  -- the right side reduces definitionally (via `snocQbit_succ_apply`) to the reassociated product
  exact (mul_assoc _ _ _).symm

/-! ## Compatibility of the tracial state with the inclusions -/

/-- **The maximally mixed state is compatible with the inclusions.** Pairing the `(n+1)`-level
maximally mixed state with `appendQubit x` gives the `n`-level pairing with `x`, since the
appended site is maximally mixed.  This is a trace-pairing identity, the analogue for the
inclusions of `maximallyMixed_shiftAdjoinQubit_pairing` (`ChainState.lean`). -/
theorem appendQubit_maximallyMixed_pairing (n : ℕ) :
    ∀ x : Matrix (Qbits n) (Qbits n) ℂ,
      ((DensityMatrix.maximallyMixed : DensityMatrix (Qbits (n + 1))).val
          * appendQubit x).trace
        = ((DensityMatrix.maximallyMixed : DensityMatrix (Qbits n)).val * x).trace := by
  intro x
  have hL : ((DensityMatrix.maximallyMixed : DensityMatrix (Qbits (n + 1))).val
        * appendQubit x).trace
      = (((Fintype.card (Qbits (n + 1)) : ℝ)⁻¹ : ℝ) : ℂ) * (x.trace * 2) := by
    have hmm : (DensityMatrix.maximallyMixed : DensityMatrix (Qbits (n + 1))).val
        = ((Fintype.card (Qbits (n + 1)) : ℝ)⁻¹ : ℝ)
          • (1 : Matrix (Qbits (n + 1)) (Qbits (n + 1)) ℂ) := rfl
    have htr : (appendQubit x).trace = x.trace * 2 := by
      have hsub : ((x ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)).submatrix
          (snocQbit n) (snocQbit n)).trace
          = (x ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)).trace := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
        exact Equiv.sum_comp (snocQbit n)
          (fun j => (x ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) j j)
      calc (appendQubit x).trace
          = ((x ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)).submatrix
              (snocQbit n) (snocQbit n)).trace := rfl
        _ = (x ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)).trace := hsub
        _ = x.trace * 2 := by
            rw [Matrix.trace_kronecker, Matrix.trace_one, Fintype.card_fin]
            push_cast
            ring
    rw [hmm, Matrix.smul_mul, one_mul, Matrix.trace_smul, htr, Complex.real_smul]
  have hR : ((DensityMatrix.maximallyMixed : DensityMatrix (Qbits n)).val * x).trace
      = (((Fintype.card (Qbits n) : ℝ)⁻¹ : ℝ) : ℂ) * x.trace := by
    have hmm : (DensityMatrix.maximallyMixed : DensityMatrix (Qbits n)).val
        = ((Fintype.card (Qbits n) : ℝ)⁻¹ : ℝ) • (1 : Matrix (Qbits n) (Qbits n) ℂ) := rfl
    rw [hmm, Matrix.smul_mul, one_mul, Matrix.trace_smul, Complex.real_smul]
  rw [hL, hR, card_Qbits, card_Qbits]
  have h2 : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  push_cast
  rw [pow_succ]
  field_simp

end OperatorEntropy
