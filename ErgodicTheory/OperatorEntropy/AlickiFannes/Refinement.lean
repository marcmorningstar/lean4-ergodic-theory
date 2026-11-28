/-
Copyright (c) 2026 Marcel Morgenstern. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcel Morgenstern
-/
import ErgodicTheory.OperatorEntropy.Basic

/-!
# ALF refinement of an operational partition of unity

This module sets up the finite-dimensional Alicki–Fannes (ALF)
construction of quantum dynamical entropy (Alicki–Fannes, *Defining Quantum Dynamical
Entropy*, Lett. Math. Phys. **32** (1994); Ohya–Petz, *Quantum Entropy and Its Use*).

The dynamics is a unital `*`-algebra endomorphism `Φ` of the matrix algebra
`Matrix (Fin d) (Fin d) ℂ`.  An **operational partition of unity** is a finite family
`(xᵢ)` of operators with `∑ᵢ xᵢᴴ xᵢ = 1`.  Its **time-ordered refinement** along `Φ` is the
operator family

`refine Φ X (n) f = x_{f 0} · Φ(x_{f 1}) · Φ²(x_{f 2}) ⋯ Φⁿ⁻¹(x_{f (n-1)})`,

defined here by the telescoping recursion `refine (n+1) f = x_{f 0} · Φ(refine (n) (tail f))`.
The substantive result is the **telescoping identity**
`∑_f (refine n f)ᴴ (refine n f) = 1`, i.e. the refinement is again an operational partition of
unity.  It feeds the correlation density matrix of the companion `Construction` module.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace ErgodicTheory.OperatorEntropy.AlickiFannes

variable {d : ℕ}

/-- The dynamics: a unital `⋆`-algebra endomorphism of `Matrix (Fin d) (Fin d) ℂ`, i.e. Mathlib's
bundled `StarAlgHom` (`→⋆ₐ[ℂ]`).  This is a reducible abbreviation of the Mathlib type, not a new
structure. -/
abbrev MatStarEndo (d : ℕ) := Matrix (Fin d) (Fin d) ℂ →⋆ₐ[ℂ] Matrix (Fin d) (Fin d) ℂ

/-- A `⋆`-algebra homomorphism commutes with the conjugate transpose. -/
theorem MatStarEndo.map_conjTranspose (Φ : MatStarEndo d) (x : Matrix (Fin d) (Fin d) ℂ) :
    Φ xᴴ = (Φ x)ᴴ := by
  simpa only [Matrix.star_eq_conjTranspose] using map_star Φ x

/-- Conjugation `x ↦ U x Uᴴ` by a unitary `U` (`Uᴴ U = 1` and `U Uᴴ = 1`), as a unital
`⋆`-algebra endomorphism (`StarAlgHom`) of the matrix algebra. -/
def adUnitary (U : Matrix (Fin d) (Fin d) ℂ) (hL : Uᴴ * U = 1) (hR : U * Uᴴ = 1) :
    MatStarEndo d where
  toFun x := U * x * Uᴴ
  map_one' := by rw [mul_one, hR]
  map_mul' x y := by
    change U * (x * y) * Uᴴ = U * x * Uᴴ * (U * y * Uᴴ)
    simp only [mul_assoc]
    rw [← mul_assoc Uᴴ U, hL, one_mul]
  map_zero' := by rw [mul_zero, zero_mul]
  map_add' x y := by rw [mul_add, add_mul]
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, smul_mul_assoc, hR]
  map_star' x := by
    simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, mul_assoc]

@[simp] theorem adUnitary_apply (U : Matrix (Fin d) (Fin d) ℂ) (hL : Uᴴ * U = 1)
    (hR : U * Uᴴ = 1) (x : Matrix (Fin d) (Fin d) ℂ) :
    adUnitary U hL hR x = U * x * Uᴴ := rfl

/-- A finite operational partition of unity: a family `(op i)` of operators with
`∑ᵢ (op i)ᴴ (op i) = 1`. -/
structure OperationalPartition (d k : ℕ) where
  /-- The operators of the partition. -/
  op : Fin k → Matrix (Fin d) (Fin d) ℂ
  /-- The partition-of-unity relation. -/
  partUnity : ∑ i, (op i)ᴴ * (op i) = 1


/-- The time-ordered refinement of an operational partition `X` along the dynamics `Φ`:
`refine Φ X (n+1) f = x_{f 0} · Φ(refine Φ X n (tail f))`, with `refine Φ X 0 _ = 1`.  This
telescopes to `x_{f 0} · Φ(x_{f 1}) ⋯ Φⁿ⁻¹(x_{f (n-1)})`. -/
def refine (Φ : MatStarEndo d) {k : ℕ} (X : OperationalPartition d k) :
    (n : ℕ) → (Fin n → Fin k) → Matrix (Fin d) (Fin d) ℂ
  | 0,     _ => 1
  | n + 1, f => X.op (f 0) * Φ (refine Φ X n (Fin.tail f))

@[simp]
theorem refine_zero (Φ : MatStarEndo d) {k : ℕ} (X : OperationalPartition d k)
    (f : Fin 0 → Fin k) : refine Φ X 0 f = 1 := rfl

theorem refine_succ (Φ : MatStarEndo d) {k n : ℕ} (X : OperationalPartition d k)
    (f : Fin (n + 1) → Fin k) :
    refine Φ X (n + 1) f = X.op (f 0) * Φ (refine Φ X n (Fin.tail f)) := rfl

/-- The `n = 1` time-ordered refinement of any partition is just its selected operator:
`refine Φ X 1 f = X.op (f 0)`, since `refine Φ X 0 _ = 1` and `Φ 1 = 1`. -/
theorem refine_one {d k : ℕ} (Φ : MatStarEndo d) (X : OperationalPartition d k)
    (f : Fin 1 → Fin k) : refine Φ X 1 f = X.op (f 0) := by
  rw [refine_succ, refine_zero, map_one, mul_one]

/-- Application of the `Fin.cons` equivalence is `Fin.cons`. -/
theorem consEquiv_apply {k n : ℕ} (i : Fin k) (g : Fin n → Fin k) :
    (Fin.consEquiv (fun _ : Fin (n + 1) => Fin k)) (i, g) = Fin.cons i g := rfl

/-- **Telescoping identity.**  The time-ordered refinement of an operational partition of unity is
again an operational partition of unity: `∑_f (refine Φ X n f)ᴴ (refine Φ X n f) = 1`. -/
theorem sum_refine_conjTranspose_mul_refine (Φ : MatStarEndo d) {k n : ℕ}
    (X : OperationalPartition d k) :
    ∑ f : Fin n → Fin k, (refine Φ X n f)ᴴ * (refine Φ X n f) = 1 := by
  induction n with
  | zero =>
    rw [Fintype.sum_unique, refine_zero, conjTranspose_one, one_mul]
  | succ n ih =>
    have perG : ∀ g : Fin n → Fin k,
        ∑ i : Fin k, (refine Φ X (n + 1) (Fin.cons i g))ᴴ * refine Φ X (n + 1) (Fin.cons i g)
        = Φ ((refine Φ X n g)ᴴ * refine Φ X n g) := by
      intro g
      have hM : ∀ i : Fin k,
          (refine Φ X (n + 1) (Fin.cons i g))ᴴ * refine Φ X (n + 1) (Fin.cons i g)
          = (Φ (refine Φ X n g))ᴴ * ((X.op i)ᴴ * X.op i)
              * Φ (refine Φ X n g) := by
        intro i
        rw [refine_succ, Fin.cons_zero, Fin.tail_cons, conjTranspose_mul]
        simp only [mul_assoc]
      rw [Finset.sum_congr rfl (fun i _ => hM i), ← Finset.sum_mul, ← Finset.mul_sum,
        X.partUnity, mul_one, ← MatStarEndo.map_conjTranspose, ← map_mul]
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n + 1) => Fin k))
        (fun f => (refine Φ X (n + 1) f)ᴴ * refine Φ X (n + 1) f)]
    simp only [Fintype.sum_prod_type, consEquiv_apply]
    rw [Finset.sum_comm, Finset.sum_congr rfl (fun g _ => perG g),
      ← map_sum Φ (fun g => (refine Φ X n g)ᴴ * refine Φ X n g) Finset.univ, ih, map_one]

end ErgodicTheory.OperatorEntropy.AlickiFannes
