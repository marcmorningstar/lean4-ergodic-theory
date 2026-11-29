/-
Copyright (c) 2026 Marcel Morgenstern. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcel Morgenstern
-/
import OperatorEntropy.AlickiFannes.FiniteDimZero
import ErgodicTheory.Quantum.AbelianCorner
import Mathlib.LinearAlgebra.Matrix.IsDiag

/-!
# Diagonal partitions of a finite permutation system

This file uses `OperatorEntropy.AlickiFannes.FiniteDimZero` (the ALF entropy rate vanishes in
finite dimension) and `ErgodicTheory.Quantum.AbelianCorner` to compare, for a permutation `σ` of
`Fin d` preserving a probability vector `μ`, Alicki–Fannes entropies over diagonal partitions with
the Kolmogorov–Sinai entropy:

* `alfDynamicalEntropyAbelian_eq_zero`: the abelian-corner ALF entropy (supremum over projection
  partitions) is `0`.
* `alfDynamicalEntropyAbelianFull`: the abelian sup taken over **all** operational partitions whose
  operators are diagonal (partitions of unity in the diagonal subalgebra, not only projections),
  with `alfDynamicalEntropyAbelianFull_eq_zero` and `alfDynamicalEntropyAbelian_le_full` (each
  projection partition is diagonal).
* `alfDynamicalEntropyAbelianFull_eq_ksEntropy`: the full diagonal sup equals the classical
  Kolmogorov–Sinai entropy `h(⇑σ)`.
* `ksEntropy_perm_eq_alfDynamicalEntropy_adPerm`: the KS entropy of `σ` equals the ALF dynamical
  entropy of `Ad P_σ` over all operational partitions of `M_d(ℂ)` (both are `0`).

All these entropies are `0`: in finite dimension the ALF entropy vanishes because
`rank(ρ[X⁽ⁿ⁾]) ≤ (dim H)²` (Alicki–Fannes, *Quantum Dynamical Systems*, OUP 2001;
Neshveyev–Størmer, *Dynamical Entropy in Operator Algebras*, Springer 2006), and the
Kolmogorov–Sinai entropy of a permutation of a finite set is `0`.  The information at fixed
resolution is in the bound `vonNeumannEntropy_corrMatrix_le_log` (`FiniteDimZero`) and the
identity `vonNeumannEntropy_corrMatrix_eq_ksEntropySeq` (`AbelianCorner`).  The equality of the
Alicki–Fannes and Kolmogorov–Sinai entropies of a general classical system is
`ksEntropy_eq_alfDynamicalEntropy` (`ErgodicTheory.Quantum.ClassicalUpperBound`).
-/

open Matrix MeasureTheory Function Real
open scoped ComplexOrder ENNReal

noncomputable section

namespace ErgodicTheory.Quantum

open OperatorEntropy OperatorEntropy.AlickiFannes

variable {d : ℕ}

/-- The abelian-corner ALF dynamical entropy vanishes in finite dimension: every projection
partition already has entropy rate `0` by `alfEntropyPartition_eq_zero`, and the constant cell map
`Fin d → Fin 1` witnesses nonemptiness. -/
theorem alfDynamicalEntropyAbelian_eq_zero (μ : Fin d → ℝ≥0∞) (hμ : ∑ i, μ i = 1)
    (σ : Equiv.Perm (Fin d)) :
    alfDynamicalEntropyAbelian μ hμ σ = 0 := by
  unfold alfDynamicalEntropyAbelian
  refine le_antisymm ?_ ?_
  · refine iSup_le fun k => iSup_le fun c => ?_
    rw [alfEntropyPartition_eq_zero]
    exact le_of_eq EReal.coe_zero
  · refine le_iSup_of_le 1 (le_iSup_of_le (fun _ => (0 : Fin 1)) ?_)
    rw [alfEntropyPartition_eq_zero]
    exact le_of_eq EReal.coe_zero.symm

/-- The ALF dynamical entropy over diagonal partitions: the supremum of the partition entropy
rate over all operational partitions whose operators are diagonal, not only the projection
partitions of `alfDynamicalEntropyAbelian`. -/
def alfDynamicalEntropyAbelianFull (μ : Fin d → ℝ≥0∞) (hμ : ∑ i, μ i = 1)
    (σ : Equiv.Perm (Fin d)) : EReal :=
  ⨆ k : ℕ, ⨆ X : {X : OperationalPartition d k // ∀ i, (X.op i).IsDiag},
    ((alfEntropyPartition (adPerm σ) (densityOfPMF μ hμ) X.1 : ℝ) : EReal)

/-- The full abelian-corner ALF dynamical entropy vanishes in finite dimension: every diagonal
operational partition has entropy rate `0`, and the diagonal projection partition of the constant
cell map witnesses nonemptiness. -/
theorem alfDynamicalEntropyAbelianFull_eq_zero (μ : Fin d → ℝ≥0∞) (hμ : ∑ i, μ i = 1)
    (σ : Equiv.Perm (Fin d)) :
    alfDynamicalEntropyAbelianFull μ hμ σ = 0 := by
  unfold alfDynamicalEntropyAbelianFull
  refine le_antisymm ?_ ?_
  · refine iSup_le fun k => iSup_le fun X => ?_
    rw [alfEntropyPartition_eq_zero]
    exact le_of_eq EReal.coe_zero
  · refine le_iSup_of_le 1 (le_iSup_of_le ⟨projPartition (fun _ : Fin d => (0 : Fin 1)),
      fun i => by rw [projPartition_op]; exact Matrix.isDiag_diagonal _⟩ ?_)
    rw [alfEntropyPartition_eq_zero]
    exact le_of_eq EReal.coe_zero.symm

/-- The ALF entropy over projection partitions is at most that over all diagonal partitions,
since every projection partition `projPartition c` is diagonal (`Matrix.isDiag_diagonal`). -/
theorem alfDynamicalEntropyAbelian_le_full (μ : Fin d → ℝ≥0∞) (hμ : ∑ i, μ i = 1)
    (σ : Equiv.Perm (Fin d)) :
    alfDynamicalEntropyAbelian μ hμ σ ≤ alfDynamicalEntropyAbelianFull μ hμ σ := by
  unfold alfDynamicalEntropyAbelian alfDynamicalEntropyAbelianFull
  refine iSup_le fun k => iSup_le fun c => ?_
  refine le_iSup_of_le k (le_iSup_of_le ⟨projPartition c, fun i => ?_⟩ ?_)
  · rw [projPartition_op]; exact Matrix.isDiag_diagonal _
  · exact le_rfl

/-- The ALF dynamical entropy over diagonal partitions equals the Kolmogorov–Sinai entropy of
`⇑σ`.  Both sides are `0`: the left by `alfDynamicalEntropyAbelianFull_eq_zero`, the right because
the KS entropy of a permutation of a finite set is `0` (via
`alfDynamicalEntropyAbelian_eq_ksEntropy`). -/
theorem alfDynamicalEntropyAbelianFull_eq_ksEntropy
    (μ : Fin d → ℝ≥0∞) (hμ : ∑ i, μ i = 1)
    (σ : Equiv.Perm (Fin d)) (hinv : ∀ i, μ (σ i) = μ i) (hpos : ∀ i, 0 < μ i) :
    haveI := probMeasure_isProb μ hμ
    alfDynamicalEntropyAbelianFull μ hμ σ
      = ErgodicTheory.Entropy.ksEntropy (measurePreserving_perm μ σ hinv) := by
  have := probMeasure_isProb μ hμ
  rw [alfDynamicalEntropyAbelianFull_eq_zero,
    ← alfDynamicalEntropyAbelian_eq_ksEntropy μ hμ σ hinv hpos, alfDynamicalEntropyAbelian_eq_zero]

/-- **KS entropy of a finite permutation and ALF entropy of `Ad P_σ`.** For a permutation
`σ` of `Fin d` preserving a probability vector `μ` with full support, the Kolmogorov–Sinai entropy
of `σ` equals the ALF dynamical entropy of `Ad P_σ` in the diagonal state `ρ_μ` (supremum over all
operational partitions of `M_d(ℂ)`). Both sides are `0`: the KS entropy of a permutation of a
finite set, and the ALF entropy of any dynamics in finite dimension (`alfDynamicalEntropy_eq_zero`).
The equality between KS entropy and an ALF entropy of a general classical system is
`ksEntropy_eq_alfDynamicalEntropy`. -/
theorem ksEntropy_perm_eq_alfDynamicalEntropy_adPerm
    (μ : Fin d → ℝ≥0∞) (hμ : ∑ i, μ i = 1)
    (σ : Equiv.Perm (Fin d)) (hinv : ∀ i, μ (σ i) = μ i) (hpos : ∀ i, 0 < μ i) :
    haveI := probMeasure_isProb μ hμ
    ErgodicTheory.Entropy.ksEntropy (measurePreserving_perm μ σ hinv)
      = alfDynamicalEntropy (adPerm σ) (densityOfPMF μ hμ) := by
  have := probMeasure_isProb μ hμ
  rw [← alfDynamicalEntropyAbelian_eq_ksEntropy μ hμ σ hinv hpos,
    alfDynamicalEntropyAbelian_eq_zero, alfDynamicalEntropy_eq_zero]

end ErgodicTheory.Quantum
