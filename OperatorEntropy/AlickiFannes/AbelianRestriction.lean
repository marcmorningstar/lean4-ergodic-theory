/-
Copyright (c) 2026 Marcel Morgenstern. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcel Morgenstern
-/
module

public import OperatorEntropy.AlickiFannes.SubadditivityCounterexample
public import OperatorEntropy.EntropyPure
public import Mathlib.LinearAlgebra.Matrix.IsDiag

/-!
# Correlation entropy of abelian and non-commuting partitions

This file shows, at each fixed resolution `n`, that the correlation entropy of the Alicki–Fannes
(ALF) construction detects non-commutativity of the operational partition.  The example is the
one of `SubadditivityCounterexample`: the identity dynamics `cexEndo` on
`Matrix (Fin 2) (Fin 2) ℂ` and the invariant pure state `cexState = |0⟩⟨0|`.

The comparison is between abelian (diagonal) operational partitions and the non-commuting
partition `cexPartition`:

* Abelian partitions give zero entropy.  For any operational partition `X` whose operators are all
  diagonal, the correlation density matrix `corrMatrix cexEndo cexState X n` is a rank-one
  idempotent at every resolution `n` (`corrMatrix_cex_idempotent`), so its von Neumann entropy is
  `0` (`cex_abelian_restriction_entropy_zero`).  Diagonality is preserved by the identity dynamics,
  the pure state reads off column `0`, and the resulting correlation matrix is the outer product
  `v vᴴ` with `⟨v, v⟩ = Tr = 1`, hence a projection.
* The non-commuting partition gives positive entropy.  For `cexPartition` (whose second operator
  is off-diagonal) the length-`2` correlation matrix is not idempotent, so its entropy is
  strictly positive (`entropy_corrMatrix_two_pos`, from `SubadditivityCounterexample`).

`vonNeumannEntropy_corrMatrix_cex_isDiag_eq_zero_and_pos` combines the two facts.  The
comparison is made at fixed resolution because the ALF entropy rate itself vanishes in finite
dimension (`alfDynamicalEntropy_eq_zero`, `FiniteDimZero`), for abelian and non-commuting
partitions alike.

References: Alicki–Fannes, *Defining quantum dynamical entropy*, Lett. Math. Phys. **32** (1994);
Alicki–Fannes, *Quantum Dynamical Systems*, OUP (2001).
-/

@[expose] public section

open Matrix Real
open scoped ComplexOrder

noncomputable section

namespace OperatorEntropy.AlickiFannes

/-- The product of two diagonal matrices is diagonal. -/
private theorem isDiag_mul {ι : Type*} [Fintype ι]
    {A B : Matrix ι ι ℂ} (hA : A.IsDiag) (hB : B.IsDiag) : (A * B).IsDiag := by
  intro i j hij
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  by_cases hl : i = l
  · rw [← hl, hB hij, mul_zero]
  · rw [hA hl, zero_mul]

/-- **Diagonality is preserved by the refinement of a diagonal partition.**  Under the identity
dynamics `cexEndo`, the time-ordered refinement of an operational partition whose operators are all
diagonal is a product of diagonal matrices, hence diagonal, at every length. -/
theorem refine_cex_isDiag {k : ℕ} (X : OperationalPartition 2 k)
    (hX : ∀ i, (X.op i).IsDiag) : ∀ (n : ℕ) (f : Fin n → Fin k),
    (refine cexEndo X n f).IsDiag
  | 0, _ => by rw [refine_zero]; exact isDiag_one
  | n + 1, f => by
      rw [refine_succ, cexEndo_apply]
      exact isDiag_mul (hX (f 0)) (refine_cex_isDiag X hX n (Fin.tail f))

/-- The vector `v` of the rank-one correlation matrix: the `(0, 0)` entry of the refinement word.
For a diagonal partition the correlation matrix is `v vᴴ`. -/
def cexVec {k : ℕ} (X : OperationalPartition 2 k) (n : ℕ) (f : Fin n → Fin k) : ℂ :=
  (refine cexEndo X n f) 0 0

/-- **Rank-one correlation matrix.**  For a diagonal operational partition, the pure state
`cexState` pairs the two refinement words into the outer product `⟨g, f⟩ ↦ conj(v g) · v f`,
where `v` is the `(0, 0)` entry: the off-diagonal `(1, 0)` contribution of `cex_trace` vanishes by
diagonality. -/
theorem corrVal_cex_apply {k : ℕ} (X : OperationalPartition 2 k)
    (hX : ∀ i, (X.op i).IsDiag) (n : ℕ) (g f : Fin n → Fin k) :
    corrVal cexEndo cexState X n g f = star (cexVec X n g) * cexVec X n f := by
  rw [corrVal_apply, cex_trace, refine_cex_isDiag X hX n g (show (1 : Fin 2) ≠ 0 by decide)]
  simp only [cexVec, star_zero, zero_mul, add_zero]

/-- **The abelian correlation matrix is a projection.**  For a diagonal operational partition the
correlation density matrix is the outer product `v vᴴ` with `⟨v, v⟩ = Tr = 1`, hence idempotent:
`M² = M` at every resolution `n`. -/
theorem corrMatrix_cex_idempotent {k : ℕ} (X : OperationalPartition 2 k)
    (hX : ∀ i, (X.op i).IsDiag) (n : ℕ) :
    (corrMatrix cexEndo cexState X n).val * (corrMatrix cexEndo cexState X n).val
      = (corrMatrix cexEndo cexState X n).val := by
  rw [corrMatrix_val]
  have hdiag : ∑ h : Fin n → Fin k, corrVal cexEndo cexState X n h h = 1 := by
    have h1 : (corrVal cexEndo cexState X n).trace
        = ∑ h, corrVal cexEndo cexState X n h h := by
      simp only [Matrix.trace, Matrix.diag_apply]
    rw [← h1]; exact corrVal_trace_one cexEndo cexState X n
  have hsum : ∑ h : Fin n → Fin k, cexVec X n h * star (cexVec X n h) = 1 := by
    rw [← hdiag]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [corrVal_cex_apply X hX n h h]; ring
  ext g f
  rw [Matrix.mul_apply]
  have hL : ∀ h : Fin n → Fin k,
      corrVal cexEndo cexState X n g h * corrVal cexEndo cexState X n h f
        = star (cexVec X n g) * cexVec X n f * (cexVec X n h * star (cexVec X n h)) := by
    intro h
    rw [corrVal_cex_apply X hX n g h, corrVal_cex_apply X hX n h f]; ring
  rw [Finset.sum_congr rfl fun h _ => hL h, ← Finset.mul_sum, hsum, mul_one,
    corrVal_cex_apply X hX n g f]

/-- Under the identity dynamics and the invariant pure state, every operational partition with
diagonal operators has zero correlation entropy at every resolution `n`: the correlation matrix
is a rank-one projection. -/
theorem cex_abelian_restriction_entropy_zero {k : ℕ} (X : OperationalPartition 2 k)
    (hX : ∀ i, (X.op i).IsDiag) (n : ℕ) :
    vonNeumannEntropy (corrMatrix cexEndo cexState X n) = 0 :=
  vonNeumannEntropy_eq_zero_of_sq_eq _ (corrMatrix_cex_idempotent X hX n)

/-- Correlation entropy is strictly positive at resolution `2` on the non-commuting partition
`cexPartition`, while it vanishes at every resolution on every abelian (diagonal) operational
partition (for the identity dynamics and the state `|0⟩⟨0|`).  The ALF entropy rate itself is `0`
in finite dimension (`alfDynamicalEntropy_eq_zero`). -/
theorem vonNeumannEntropy_corrMatrix_cex_isDiag_eq_zero_and_pos :
    (∀ {k : ℕ} (X : OperationalPartition 2 k), (∀ i, (X.op i).IsDiag) →
        ∀ n, vonNeumannEntropy (corrMatrix cexEndo cexState X n) = 0)
      ∧ 0 < vonNeumannEntropy (corrMatrix cexEndo cexState cexPartition 2) :=
  ⟨fun {_} X hX n => cex_abelian_restriction_entropy_zero X hX n, entropy_corrMatrix_two_pos⟩

end OperatorEntropy.AlickiFannes
