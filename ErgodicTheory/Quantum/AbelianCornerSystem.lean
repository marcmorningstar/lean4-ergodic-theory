/-
Copyright (c) 2026 Marcel Morgenstern. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcel Morgenstern
-/
import OperatorEntropy.AlickiFannes.FiniteDimZero
import ErgodicTheory.Quantum.AbelianCorner
import Mathlib.LinearAlgebra.Matrix.IsDiag

/-!
# The full abelian corner: finite-dimensional ALF entropy collapses to classical KS entropy

Building on `FiniteDimZero` (the ALF entropy rate vanishes in finite dimension) and
`AbelianCorner` (the per-resolution diagonal collapse and the abelian-corner identity), this module
records the *full* system-level statements the abelian-corner story asks for, now that both sides
are known to be `0`.

Concretely, for a permutation `σ` of `Fin d` preserving a probability vector `μ`:

* `alfDynamicalEntropyAbelian_eq_zero`: the abelian-corner ALF entropy (supremum over projection
  partitions) is `0`.
* `alfDynamicalEntropyAbelianFull`: the abelian sup taken over **all** operational partitions whose
  operators are diagonal (soft/POVM partitions of the diagonal subalgebra), with
  `alfDynamicalEntropyAbelianFull_eq_zero` and the free monotonicity
  `alfDynamicalEntropyAbelian_le_full` (each projection partition is diagonal).
* `alfDynamicalEntropyAbelianFull_eq_ksEntropy`: the full diagonal sup equals the classical
  Kolmogorov–Sinai entropy `h(⇑σ)`.
* `ksEntropy_perm_eq_alfDynamicalEntropy_adPerm`: the KS entropy of `σ` equals the ALF dynamical
  entropy of `Ad P_σ` over all operational partitions of `M_d(ℂ)` (both are `0`).

As with `AbelianCorner`, the system-level equalities here are `0 = 0` collapses:
in finite dimension the AF entropy of a system vanishes because `rank(ρ[X⁽ⁿ⁾]) ≤ (dim H)²`
(Alicki–Fannes, *Quantum Dynamical Systems*, OUP 2001) and the ALF entropy of a finite-dimensional
algebra is `0` (Neshveyev–Størmer, *Dynamical Entropy in Operator Algebras*, Springer 2006);
likewise the Kolmogorov–Sinai entropy of a permutation of a finite set is `0`.  The statements
that are not `0 = 0` live one level down, in the per-resolution rank/entropy bound
`vonNeumannEntropy_corrMatrix_le_log` (`FiniteDimZero`) and the classical-corner identity
`vonNeumannEntropy_corrMatrix_eq_ksEntropySeq` (`AbelianCorner`).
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

/-- The **full abelian-corner ALF dynamical entropy**: the supremum of the partition entropy rate
over **all** operational partitions whose operators are diagonal (soft/POVM partitions of the
diagonal subalgebra), not merely the sharp projection partitions of `alfDynamicalEntropyAbelian`. -/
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

/-- **Free monotonicity.**  The abelian-corner ALF entropy is dominated by the full diagonal
version, since every projection partition `projPartition c` is diagonal
(`Matrix.isDiag_diagonal`). -/
theorem alfDynamicalEntropyAbelian_le_full (μ : Fin d → ℝ≥0∞) (hμ : ∑ i, μ i = 1)
    (σ : Equiv.Perm (Fin d)) :
    alfDynamicalEntropyAbelian μ hμ σ ≤ alfDynamicalEntropyAbelianFull μ hμ σ := by
  unfold alfDynamicalEntropyAbelian alfDynamicalEntropyAbelianFull
  refine iSup_le fun k => iSup_le fun c => ?_
  refine le_iSup_of_le k (le_iSup_of_le ⟨projPartition c, fun i => ?_⟩ ?_)
  · rw [projPartition_op]; exact Matrix.isDiag_diagonal _
  · exact le_rfl

/-- **Full abelian-corner identity.**  The full diagonal ALF dynamical entropy equals the classical
Kolmogorov–Sinai entropy of `⇑σ`.  Both sides are `0`: the left by
`alfDynamicalEntropyAbelianFull_eq_zero` (finite-dimensional degeneracy), the right because the KS
entropy of a permutation of a finite set is `0` (via the existing abelian-corner identity). -/
theorem alfDynamicalEntropyAbelianFull_eq_ksEntropy
    (μ : Fin d → ℝ≥0∞) (hμ : ∑ i, μ i = 1)
    (σ : Equiv.Perm (Fin d)) (hinv : ∀ i, μ (σ i) = μ i) (hpos : ∀ i, 0 < μ i) :
    haveI := probMeasure_isProb μ hμ
    alfDynamicalEntropyAbelianFull μ hμ σ
      = ErgodicTheory.Entropy.ksEntropy (measurePreserving_perm μ σ hinv) := by
  have := probMeasure_isProb μ hμ
  rw [alfDynamicalEntropyAbelianFull_eq_zero,
    ← alfDynamicalEntropyAbelian_eq_ksEntropy μ hμ σ hinv hpos, alfDynamicalEntropyAbelian_eq_zero]

/-- **Remark: KS entropy of a finite permutation and ALF entropy of `Ad P_σ`.** For a permutation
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
