/-
Copyright (c) 2026 Marcel Morgenstern. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcel Morgenstern
-/
module

public import OperatorEntropy.AlickiFannes.Refinement
public import Mathlib.LinearAlgebra.Matrix.IsDiag

/-!
# A dynamics without a common invariant MASA with the dephasing

For an explicit inner automorphism `Ad(U)` of `M₂(ℂ)` and the dephasing
`E(M) = diagonal (diag M)` onto the diagonal maximal abelian subalgebra (MASA), neither of the two
natural candidate MASAs (the diagonal and the eigenbasis of `U`) is invariant under both maps:

* The diagonal MASA is not `Ad(U)`-invariant: `qDynamics = Ad(U)` does not preserve the diagonal
  subalgebra (`not_preservesDiag_qDynamics`); `U · diag(1,0) · Uᴴ` has a nonzero `(1,0)` entry.
* The eigenbasis MASA of `U` is not invariant under the dephasing.  The only `Ad(U)`-invariant MASA
  is the eigenbasis of `U`, i.e. the commutant of the eigenprojection `eigProj`, and
  `E(eigProj)` does not commute with `eigProj` (`dephase_eigProj_not_commute`).

The unitary is a Pythagorean `(3,4,5)` rotation of the eigenbasis composed with the
phase `diag(1, i)`; all entries lie in `ℚ(i)` (no square roots), so every claim reduces to
`norm_num` over the rationals.  Explicitly `U = V · diag(1, i) · Vᵀ` with the real orthogonal
`V = !![4/5, -3/5; 3/5, 4/5]`, and `eigProj = V · diag(1, 0) · Vᵀ = !![16/25, 12/25; 12/25, 9/25]`
is the eigenprojection onto the first eigenvector of `U`.

## Remarks

* The stronger statement that no MASA at all (among the unitary conjugates of the diagonal) is
  invariant under both maps also holds for this `U`, but is not formalized.  It follows from:
  (i) the dephasing-invariant MASAs of `M₂` are the diagonal MASA and the MASAs of bases mutually
  unbiased to the standard one; (ii) the only `Ad(U)`-invariant MASA is the eigenbasis of `U`
  (since `U²` is not scalar); and (iii) the eigenbasis of `U` is neither the standard basis nor
  unbiased to it, as `|V₀₀|² = 16/25 ≠ 1/2`.  Only the failure for the two candidate MASAs above is
  formalized here.
* For the Hadamard rotation the statement fails: the mutually unbiased basis is invariant under both
  the dephasing and the swap, so it is a common invariant MASA.  This is why a Pythagorean rotation
  is used.
* By Skolem–Noether every unital `⋆`-endomorphism of `Mₙ` is inner, hence preserves some MASA (the
  eigenbasis of the unitary).  The statement is therefore about the pair (dynamics, dephasing), not
  about a single map.

## References

* Alicki–Fannes, *Quantum Dynamical Systems*, OUP (2001).
* Durt–Englert–Bengtsson–Życzkowski, *On mutually unbiased bases*, Int. J. Quantum Inf. 8 (2010),
  for mutually unbiased bases.
-/

@[expose] public section

open Matrix

noncomputable section

namespace OperatorEntropy.AlickiFannes

/-! ## The unitary -/

/-- The dynamics unitary `U = V · diag(1, i) · Vᵀ`, with `V = !![4/5, -3/5; 3/5, 4/5]` the
Pythagorean `(3,4,5)` rotation.  All entries lie in `ℚ(i)`. -/
def dynU : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 25 : ℂ) • !![16 + 9 * Complex.I, 12 - 12 * Complex.I;
                    12 - 12 * Complex.I, 9 + 16 * Complex.I]

theorem dynU_star : dynUᴴ * dynU = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [dynU, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      Complex.ext_iff, Complex.normSq] <;> norm_num

theorem dynU_star' : dynU * dynUᴴ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [dynU, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      Complex.ext_iff, Complex.normSq] <;> norm_num

/-- The dynamics: conjugation by the unitary `dynU`. -/
def qDynamics : MatStarEndo 2 := adUnitary dynU dynU_star dynU_star'

/-! ## The diagonal MASA is not invariant under the dynamics -/

/-- A `*`-endomorphism preserves the diagonal MASA if it maps every diagonal matrix to a
diagonal matrix. -/
def PreservesDiag (Φ : MatStarEndo 2) : Prop :=
  ∀ A : Matrix (Fin 2) (Fin 2) ℂ, A.IsDiag → (Φ A).IsDiag

/-- The dynamics does not preserve the diagonal MASA: `qDynamics` maps the diagonal projection
`diag(1, 0)` to a matrix with nonzero `(1,0)` entry
`U₁₀ · conj U₀₀ = (12 - 12i)(16 - 9i)/625 = (84 - 300i)/625`. -/
theorem not_preservesDiag_qDynamics : ¬ PreservesDiag qDynamics := by
  intro h
  have hd : (!![(1 : ℂ), 0; 0, 0]).IsDiag := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  have h10 := h _ hd (show (1 : Fin 2) ≠ 0 by decide)
  simp only [qDynamics, adUnitary_apply] at h10
  norm_num [dynU, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
    Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, smul_eq_mul, Complex.ext_iff] at h10

/-! ## The eigenbasis MASA is not invariant under the dephasing -/

/-- The eigenprojection of `dynU` onto its first eigenvector, `eigProj = V · diag(1,0) · Vᵀ`; a real
rational symmetric idempotent.  Its commutant is the unique `Ad(dynU)`-invariant MASA. -/
def eigProj : Matrix (Fin 2) (Fin 2) ℂ :=
  !![16 / 25, 12 / 25; 12 / 25, 9 / 25]

/-- The dephasing `E(M) = diagonal (diag M)` does not map the eigenprojection `eigProj` of the
dynamics into its commutant: `E(eigProj)` does not commute with `eigProj`.  The commutator's
`(0,1)` entry is `eigProj₀₁ · (16/25 - 9/25) = (12/25)(7/25) ≠ 0`.  So the invariant MASA of the
dynamics is not invariant under the dephasing. -/
theorem dephase_eigProj_not_commute :
    ¬ (Matrix.diagonal (Matrix.diag eigProj) * eigProj
        = eigProj * Matrix.diagonal (Matrix.diag eigProj)) := by
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp only [eigProj, Matrix.mul_apply, Matrix.diagonal, Matrix.diag, Matrix.of_apply] at h01
  norm_num [Fin.sum_univ_two, Complex.ext_iff] at h01

/-! ## Both statements together -/

/-- For the pair (`qDynamics`, dephasing onto the diagonal), neither of the two candidate MASAs is
invariant under both maps:

* the diagonal MASA is not preserved by the dynamics (`not_preservesDiag_qDynamics`), and
* the eigenbasis MASA of the dynamics (commutant of `eigProj`) is not preserved by the dephasing
  (`dephase_eigProj_not_commute`).

See the module docstring for the stronger statement over all MASAs, which is not formalized. -/
theorem qDynamics_no_common_canonical_masa :
    ¬ PreservesDiag qDynamics ∧
      ¬ (Matrix.diagonal (Matrix.diag eigProj) * eigProj
          = eigProj * Matrix.diagonal (Matrix.diag eigProj)) :=
  ⟨not_preservesDiag_qDynamics, dephase_eigProj_not_commute⟩

end OperatorEntropy.AlickiFannes
