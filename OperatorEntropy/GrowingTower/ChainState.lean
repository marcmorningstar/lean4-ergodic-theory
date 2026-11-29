/-
Copyright (c) 2026 Marcel Morgenstern. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcel Morgenstern
-/
module

public import OperatorEntropy.GrowingTower.Tower

/-!
# Shift-invariant product states of the one-sided qubit chain

This file shows that the product states `rhoPow ρ` of `Tower.lean` are shift-invariant in the
pairing sense:

`τ_{n+1}(shiftAdjoinQubit x) = τ_n(x)`,     where `τ_n(y) := trace ((rhoPow ρ n).val * y)`

(`rhoPow_shiftAdjoinQubit_pairing`).  Evaluating the state of level `n + 1` on an observable that
does not act on the new qubit gives the expectation at level `n`; this is the dual form of the
marginal consistency `rhoPow_partialTraceLeft`.

The maximally mixed (tracial) states are closed under the tensor product
(`kron_maximallyMixed`), so `rhoPow maximallyMixed n = maximallyMixed` for every `n`
(`rhoPow_maximallyMixed`), and the pairing identity specializes to
`maximallyMixed_shiftAdjoinQubit_pairing`.

## Implementation notes

As in `ChainAlgebra.lean`, the infinite chain algebra `⊗_ℕ M₂` and its limit state are not
constructed; the statements concern the finite levels.

## References

* Connes–Narnhofer–Thirring, *Dynamical entropy of C\*-algebras and von Neumann algebras*,
  Comm. Math. Phys. **112** (1987).
* Bratteli–Robinson, *Operator Algebras and Quantum Statistical Mechanics II*.
-/

@[expose] public section

open Matrix Real
open scoped ComplexOrder Kronecker

noncomputable section

namespace OperatorEntropy

/-! ## The tracial (maximally mixed) product state -/

/-- The maximally mixed state is closed under the tensor product: `mm ⊗ mm = mm`.  Concretely
`(a⁻¹ • 1) ⊗ₖ (b⁻¹ • 1) = (a·b)⁻¹ • 1` with `a = card nA`, `b = card nB`. -/
theorem kron_maximallyMixed {nA : Type*} [Fintype nA] [DecidableEq nA] [Nonempty nA]
    {nB : Type*} [Fintype nB] [DecidableEq nB] [Nonempty nB] :
    (DensityMatrix.maximallyMixed : DensityMatrix nA).kron
        (DensityMatrix.maximallyMixed : DensityMatrix nB)
      = DensityMatrix.maximallyMixed := by
  apply DensityMatrix.ext
  simp only [DensityMatrix.kron, DensityMatrix.maximallyMixed]
  rw [Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.one_kronecker_one, smul_smul,
    Fintype.card_prod, Nat.cast_mul, mul_inv]

/-- The `n`-fold product of the maximally mixed single-qubit state is the maximally mixed state on
the whole block. -/
theorem rhoPow_maximallyMixed (n : ℕ) :
    rhoPow (DensityMatrix.maximallyMixed : DensityMatrix (Fin 2)) n
      = DensityMatrix.maximallyMixed := by
  induction n with
  | zero => rfl
  | succ k ih => rw [rhoPow, ih]; exact kron_maximallyMixed

/-! ## Shift-invariance of the product states (the pairing identity) -/

/-- **Shift-invariance of product states.**  Pairing `rhoPow ρ (n+1)` with an observable
`shiftAdjoinQubit x = 1 ⊗ x` that acts trivially on the new qubit gives the pairing of
`rhoPow ρ n` with `x`:
`trace ((rhoPow ρ (n+1)).val * (1 ⊗ x)) = trace ((rhoPow ρ n).val * x)`.  This is the dual form
of the marginal consistency `rhoPow_partialTraceLeft`. -/
theorem rhoPow_shiftAdjoinQubit_pairing (ρ : DensityMatrix (Fin 2)) (n : ℕ)
    (x : Matrix (Qbits n) (Qbits n) ℂ) :
    ((rhoPow ρ (n + 1)).val * shiftAdjoinQubit x).trace
      = ((rhoPow ρ n).val * x).trace := by
  have key :
      (ρ.val ⊗ₖ (rhoPow ρ n).val * ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ x)).trace
        = ((rhoPow ρ n).val * x).trace := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.trace_kronecker, ρ.trace_one, one_mul]
  rw [rhoPow]
  exact key

/-- **Shift-invariance of the tracial state.**  The maximally mixed family is shift-invariant in
the pairing sense: `trace (mm_{n+1} · (1 ⊗ x)) = trace (mm_n · x)`.  Specializes
`rhoPow_shiftAdjoinQubit_pairing` at the tracial (maximally mixed) reference state. -/
theorem maximallyMixed_shiftAdjoinQubit_pairing (n : ℕ)
    (x : Matrix (Qbits n) (Qbits n) ℂ) :
    ((DensityMatrix.maximallyMixed : DensityMatrix (Qbits (n + 1))).val
        * shiftAdjoinQubit x).trace
      = ((DensityMatrix.maximallyMixed : DensityMatrix (Qbits n)).val * x).trace := by
  have h := rhoPow_shiftAdjoinQubit_pairing
    (DensityMatrix.maximallyMixed : DensityMatrix (Fin 2)) n x
  rwa [rhoPow_maximallyMixed, rhoPow_maximallyMixed] at h

end OperatorEntropy
