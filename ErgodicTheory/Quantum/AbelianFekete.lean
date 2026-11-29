/-
Copyright (c) 2026 Marcel Morgenstern. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcel Morgenstern
-/
module

public import ErgodicTheory.Quantum.AbelianCorner

/-!
# Subadditivity of the Alicki–Fannes entropy sequence for diagonal partitions

For a permutation `σ` of `Fin d` preserving a probability vector `μ` and a projection partition
`projPartition c`, `vonNeumannEntropy_corrMatrix_eq_ksEntropySeq` identifies the von Neumann
entropy of the ALF correlation matrix `corrMatrix (adPerm σ) (densityOfPMF μ) (projPartition c) n`
with the Shannon entropy `ksEntropySeq n` of the `n`-fold join of the classical system
`(⇑σ, probMeasure μ)`.  This gives two properties of the quantum entropy sequence:

* `subadditive_vonNeumannEntropy_corrMatrix_abelian`: the sequence
  `n ↦ vonNeumannEntropy (corrMatrix … n)` is `Subadditive` (`u (m + n) ≤ u m + u n`), by the
  classical inequality `ksEntropySeq_subadditive`.
* `tendsto_alfEntropyPartition_abelian`: hence `n ↦ vonNeumannEntropy (corrMatrix … n) / n`
  converges to the ALF entropy rate
  `alfEntropyPartition (adPerm σ) (densityOfPMF μ) (projPartition c)` (Fekete's lemma); the rate,
  defined as a `limsup`, is a limit.

For general (non-commuting) operational partitions the sequence need not be subadditive
(`OperatorEntropy.AlickiFannes.not_subadditive_alf_entropySeq`).

## References

* Robert Alicki and Mark Fannes, *Quantum Dynamical Systems*, Oxford University Press (2001).
-/

@[expose] public section

open Matrix MeasureTheory Function Real
open scoped ComplexOrder ENNReal

noncomputable section

namespace ErgodicTheory.Quantum

open OperatorEntropy OperatorEntropy.AlickiFannes

variable {d k : ℕ}

/-- **Subadditivity for projection partitions.** The von Neumann entropy
sequence `n ↦ S(corrMatrix (adPerm σ) ρ_μ (projPartition c) n)` of the ALF correlation matrices is
`Subadditive`: `S(m + n) ≤ S(m) + S(n)`. By `vonNeumannEntropy_corrMatrix_eq_ksEntropySeq` this
sequence is the join entropy sequence `ksEntropySeq` of the measure-preserving system
`(⇑σ, probMeasure μ)`, which is subadditive (`ksSubadditive`).  For general operational
partitions subadditivity fails (`OperatorEntropy.AlickiFannes.not_subadditive_alf_entropySeq`). -/
theorem subadditive_vonNeumannEntropy_corrMatrix_abelian
    (μ : Fin d → ℝ≥0∞) (hμ : ∑ i, μ i = 1)
    (σ : Equiv.Perm (Fin d)) (hinv : ∀ i, μ (σ i) = μ i) (c : Fin d → Fin k) :
    Subadditive (fun n => vonNeumannEntropy
      (corrMatrix (adPerm σ) (densityOfPMF μ hμ) (projPartition c) n)) := by
  have := probMeasure_isProb μ hμ
  have hfun : (fun n => vonNeumannEntropy
        (corrMatrix (adPerm σ) (densityOfPMF μ hμ) (projPartition c) n))
      = ErgodicTheory.Entropy.ksEntropySeq (measurePreserving_perm μ σ hinv)
          (projMeasurePartition μ c) := by
    funext n
    exact vonNeumannEntropy_corrMatrix_eq_ksEntropySeq μ hμ σ hinv c n
  rw [hfun]
  exact ErgodicTheory.Entropy.ksSubadditive (measurePreserving_perm μ σ hinv)
    (projMeasurePartition μ c)

/-- **Convergence of the ALF entropy rate for projection partitions.** The averaged von Neumann
entropies `n ↦ S(corrMatrix (adPerm σ) ρ_μ (projPartition c) n) / n` converge to the ALF entropy
rate `alfEntropyPartition (adPerm σ) ρ_μ (projPartition c)`, which is defined as a `limsup`.  By
`vonNeumannEntropy_corrMatrix_eq_ksEntropySeq` the sequence is the classical subadditive join
entropy sequence, to which Fekete's lemma (`tendsto_ksEntropySeq`) applies. -/
theorem tendsto_alfEntropyPartition_abelian
    (μ : Fin d → ℝ≥0∞) (hμ : ∑ i, μ i = 1)
    (σ : Equiv.Perm (Fin d)) (hinv : ∀ i, μ (σ i) = μ i) (c : Fin d → Fin k) :
    Filter.Tendsto (fun n => vonNeumannEntropy
        (corrMatrix (adPerm σ) (densityOfPMF μ hμ) (projPartition c) n) / (n : ℝ))
      Filter.atTop
      (nhds (alfEntropyPartition (adPerm σ) (densityOfPMF μ hμ) (projPartition c))) := by
  have := probMeasure_isProb μ hμ
  rw [alfEntropyPartition_eq_ksEntropyPartition μ hμ σ hinv c]
  have hfun : ∀ n,
      vonNeumannEntropy (corrMatrix (adPerm σ) (densityOfPMF μ hμ) (projPartition c) n)
        = ErgodicTheory.Entropy.ksEntropySeq (measurePreserving_perm μ σ hinv)
            (projMeasurePartition μ c) n :=
    vonNeumannEntropy_corrMatrix_eq_ksEntropySeq μ hμ σ hinv c
  simp_rw [hfun]
  exact ErgodicTheory.Entropy.tendsto_ksEntropySeq (measurePreserving_perm μ σ hinv)
    (projMeasurePartition μ c)

end ErgodicTheory.Quantum
