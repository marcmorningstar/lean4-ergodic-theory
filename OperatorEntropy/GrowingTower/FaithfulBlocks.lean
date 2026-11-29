/-
Copyright (c) 2026 Marcel Morgenstern. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcel Morgenstern
-/
import OperatorEntropy.GrowingTower.Tower
import OperatorEntropy.GrowingTower.DephasingLift
import OperatorEntropy.AlickiFannes.NonCommutativeCertificate

/-!
# Faithful block states and a non-commutativity statement for the qubit chain

Two facts used for the quantum Bernoulli shift (`GrowingTower/QuantumBernoulli.lean`):

* `rhoPow_posDef`: the length-`n` block `ρ^{⊗n}` of a faithful single-qubit state is faithful,
  so the no-recovery theorems of `DephasingLift.lean`, which need a faithful block state, apply
  at every level of the chain.
* `BaseNonCommutative`, `baseNonCommutative`: the single-qubit dynamics `qDynamics` does not
  preserve the diagonal MASA, and the dephasing does not preserve the MASA of the eigenbasis of
  the dynamics (`AlickiFannes.qDynamics_seal_no_common_canonical_masa`).

The structure `GrowingQuantumWorld`, which collects a faithful non-pure one-site state with its
quantum Bernoulli shift, positive mean entropy and the no-recovery statement at every level, is
defined in `QuantumBernoulli.lean`.
-/

open Matrix Real
open scoped ComplexOrder Kronecker

noncomputable section

namespace OperatorEntropy

/-! ## Positive definiteness of the length-`n` block state -/

/-- **The length-`n` block `ρ^{⊗ n}` of a faithful single-qubit state is positive definite.**
By induction: the base block on `Fin 1` is the maximally mixed (scalar) state, positive definite;
the inductive step is a Kronecker product of positive-definite factors. -/
theorem rhoPow_posDef (ρ : DensityMatrix (Fin 2)) (hρ : ρ.val.PosDef) (n : ℕ) :
    (rhoPow ρ n).val.PosDef := by
  induction n with
  | zero => exact DensityMatrix.maximallyMixed_posDef
  | succ k ih => exact Matrix.PosDef.kronecker hρ ih

/-! ## Non-commutativity of the single-qubit dynamics and the dephasing -/

/-- The single-qubit dynamics `qDynamics` does not preserve the diagonal MASA, and the dephased
eigenprojection `diagonal (diag eigProj)` does not commute with `eigProj`, so the dephasing does not
preserve the MASA of the eigenbasis of `qDynamics`. -/
def BaseNonCommutative : Prop :=
  ¬ AlickiFannes.PreservesDiag AlickiFannes.qDynamics ∧
    ¬ (Matrix.diagonal (Matrix.diag AlickiFannes.eigProj) * AlickiFannes.eigProj
        = AlickiFannes.eigProj * Matrix.diagonal (Matrix.diag AlickiFannes.eigProj))

/-- `BaseNonCommutative` holds. -/
theorem baseNonCommutative : BaseNonCommutative :=
  AlickiFannes.qDynamics_seal_no_common_canonical_masa

end OperatorEntropy
