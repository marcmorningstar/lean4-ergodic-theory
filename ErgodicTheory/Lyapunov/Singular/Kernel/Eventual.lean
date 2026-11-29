/-
Copyright (c) 2026 Marcel Morgenstern. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcel Morgenstern
-/
module

public import Mathlib.LinearAlgebra.Dimension.Constructions
public import ErgodicTheory.Lyapunov.Singular.Kernel.Submodule

/-!
# The eventual (stabilized) kernel of a singular linear cocycle

This file defines the eventual kernel of a matrix cocycle: the supremum (union) over all step
counts `n` of the kernels `ErgodicTheory.cocycleKer A T n x`, i.e. the set of directions that the
matrix products eventually collapse. Since the kernel family is monotone (`cocycleKer_le_add`:
once a direction is collapsed it stays collapsed), the supremum is a union. For a singular
cocycle these are the directions with exponent `−∞` in the Oseledets filtration (Quas,
*Multiplicative Ergodic Theorems and Applications*, lecture notes, Universidade de São Paulo,
2013, Theorem 2).

## Main definitions

* `ErgodicTheory.eventualKer`: the eventual kernel `⨆ n, cocycleKer A T n x`.

## Main results

* `ErgodicTheory.cocycleKer_mono`: the step-kernel family `fun n => cocycleKer A T n x` is
  monotone in the step count `n` (collapsed directions stay collapsed).
* `ErgodicTheory.cocycleKer_le_eventualKer`: each finite-step kernel `cocycleKer A T n x`
  sits inside the eventual kernel `eventualKer A T x`.
* `ErgodicTheory.finrank_eventualKer_le`: the eventual kernel has dimension at most `d`.

Equivariance and measurability of the eventual kernel are proved in
`Lyapunov/Singular/Kernel/Equivariant.lean` and `Lyapunov/Singular/Kernel/EventualProjector.lean`.
-/

@[expose] public section

namespace ErgodicTheory

variable {X : Type*} {d : ℕ}

/-- **Kernel monotonicity in the step count.** The step-kernel family
`fun n => cocycleKer A T n x` is monotone: as the cocycle composes along the orbit, once a
direction is collapsed it stays collapsed, so the kernel can only grow. Proved from the
one-step inclusion `cocycleKer A T n x ≤ cocycleKer A T (1 + n) x` (an instance of
`cocycleKer_le_add`). -/
theorem cocycleKer_mono (A : X → Matrix (Fin d) (Fin d) ℝ) (T : X → X) (x : X) :
    Monotone (fun n => cocycleKer A T n x) := by
  refine monotone_nat_of_le_succ fun n => ?_
  show cocycleKer A T n x ≤ cocycleKer A T (n + 1) x
  rw [Nat.add_comm n 1]
  exact cocycleKer_le_add A T 1 n x

/-- The eventual kernel of the cocycle at `x`: the supremum (union) over all step
counts `n` of the finite-step kernels `cocycleKer A T n x`, i.e. the directions the cocycle
eventually collapses. Because the step-kernel family is monotone (`cocycleKer_mono`), in the
finite-dimensional space `Fin d → ℝ` this supremum is attained at a finite step. -/
noncomputable def eventualKer (A : X → Matrix (Fin d) (Fin d) ℝ) (T : X → X) (x : X) :
    Submodule ℝ (Fin d → ℝ) :=
  ⨆ n, cocycleKer A T n x

/-- Each finite-step kernel `cocycleKer A T n x` sits inside the eventual kernel
`eventualKer A T x`: the eventual kernel is the union of all step-kernels. -/
theorem cocycleKer_le_eventualKer (A : X → Matrix (Fin d) (Fin d) ℝ) (T : X → X) (n : ℕ)
    (x : X) :
    cocycleKer A T n x ≤ eventualKer A T x :=
  le_iSup (fun k => cocycleKer A T k x) n

/-- The eventual kernel has dimension at most `d`: it is a submodule of the ambient
`d`-dimensional space `Fin d → ℝ`. -/
theorem finrank_eventualKer_le (A : X → Matrix (Fin d) (Fin d) ℝ) (T : X → X) (x : X) :
    Module.finrank ℝ (eventualKer A T x) ≤ d := by
  have h := Submodule.finrank_le (eventualKer A T x)
  rwa [Module.finrank_fin_fun] at h

end ErgodicTheory
