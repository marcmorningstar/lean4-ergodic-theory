/-
Copyright (c) 2026 Marcel Morgenstern. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcel Morgenstern
-/
import ErgodicTheory.OperatorEntropy.GrowingTower.Tower
import ErgodicTheory.OperatorEntropy.GrowingTower.DephasingLift
import ErgodicTheory.OperatorEntropy.AlickiFannes.NonCommutativeCertificate

/-!
# Faithful blocks and the base-factor non-commutativity certificate of the qubit chain

Two ingredients used by the quantum Bernoulli shift (`GrowingTower/QuantumBernoulli.lean`):

* `rhoPow_posDef` — the length-`n` block `ρ^{⊗n}` of a faithful single-qubit state is faithful,
  so the seal theorems (which need a faithful block) apply at every level of the chain.
* `BaseNonCommutative` / `baseNonCommutative` — the single-qubit dynamics `qDynamics` does not
  preserve the canonical (diagonal) MASA and the seal's eigenprojection is off-diagonal
  (`AlickiFannes.qDynamics_seal_no_common_canonical_masa`).

The data-carrying `GrowingQuantumWorld` (a faithful, genuinely mixed one-site state together with
its quantum Bernoulli shift, positive mean entropy and the per-level seal against every channel)
lives in `QuantumBernoulli.lean`, where the mean entropy is available.
-/

open Matrix Real
open scoped ComplexOrder Kronecker

noncomputable section

namespace ErgodicTheory.OperatorEntropy

/-! ## Positive definiteness of the length-`n` block state -/

/-- **The length-`n` block `ρ^{⊗ n}` of a faithful single-qubit state is positive definite.**
By induction: the base block on `Fin 1` is the maximally mixed (scalar) state, positive definite;
the inductive step is a Kronecker product of positive-definite factors. -/
theorem rhoPow_posDef (ρ : DensityMatrix (Fin 2)) (hρ : ρ.val.PosDef) (n : ℕ) :
    (rhoPow ρ n).val.PosDef := by
  induction n with
  | zero => exact DensityMatrix.maximallyMixed_posDef
  | succ k ih => exact Matrix.PosDef.kronecker hρ ih

/-! ## The base-factor non-commutativity certificate -/

/-- **The base-factor non-commutativity certificate.**  The single-qubit dynamics does
not preserve the canonical MASA, and the seal's eigenprojection is off-diagonal. -/
def BaseNonCommutative : Prop :=
  ¬ AlickiFannes.PreservesDiag AlickiFannes.qDynamics ∧
    ¬ (Matrix.diagonal (Matrix.diag AlickiFannes.eigProj) * AlickiFannes.eigProj
        = AlickiFannes.eigProj * Matrix.diagonal (Matrix.diag AlickiFannes.eigProj))

/-- The base-factor non-commutativity certificate holds. -/
theorem baseNonCommutative : BaseNonCommutative :=
  AlickiFannes.qDynamics_seal_no_common_canonical_masa

end ErgodicTheory.OperatorEntropy
