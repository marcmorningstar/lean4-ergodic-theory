/-
Copyright (c) 2026 Marcel Morgenstern. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcel Morgenstern
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import ErgodicTheory.Cocycle.Basic

/-!
# The collapsing-kernel submodule of a singular linear cocycle

This file defines the kernel submodule `ErgodicTheory.cocycleKer A T n x` of a matrix cocycle,
the set of vectors annihilated by the `n`-step cocycle. Its union over `n` is the eventual
kernel, the set of directions the matrix products eventually collapse.

The main result is monotonicity along the orbit: once a direction is collapsed by the cocycle
it stays collapsed, so the kernel can only grow as the cocycle composes (`cocycleKer_le_add`).
The rank–nullity identity `finrank (cocycleKer) = d - cocycleRank` (`finrank_cocycleKer`)
gives its dimension.

## Main definitions

* `ErgodicTheory.cocycleKer`: the kernel `LinearMap.ker (cocycle A T n x).mulVecLin` of the
  `n`-step cocycle — the directions collapsed after `n` steps.

## Main results

* `ErgodicTheory.cocycleKer_zero`: `cocycleKer A T 0 x = ⊥` (the zero-step cocycle is the
  identity, with trivial kernel).
* `ErgodicTheory.cocycleKer_le_add`: kernel monotonicity —
  `cocycleKer A T n x ≤ cocycleKer A T (m + n) x`: collapsed directions stay collapsed,
  so the kernel only grows as the cocycle composes along the orbit.
* `ErgodicTheory.finrank_cocycleKer`: the rank–nullity identity
  `finrank (cocycleKer A T n x) = d - (cocycle A T n x).rank` — the kernel dimension is
  the corank of the `n`-step cocycle.

## References

* A. Quas, *Multiplicative Ergodic Theorems and Applications* (lecture notes, Universidade de
  São Paulo, 2013), Theorem 2.
-/

@[expose] public section

namespace ErgodicTheory

variable {X : Type*} {d : ℕ}

/-- The kernel submodule of the `n`-step cocycle: the directions in `ℝ^d` (here
`Fin d → ℝ`) collapsed to `0` by `cocycle A T n x`. -/
noncomputable def cocycleKer (A : X → Matrix (Fin d) (Fin d) ℝ) (T : X → X) (n : ℕ)
    (x : X) : Submodule ℝ (Fin d → ℝ) :=
  LinearMap.ker (cocycle A T n x).mulVecLin

/-- Membership in the cocycle kernel: `v` is collapsed iff the matrix-vector product
`A⁽ⁿ⁾(x) ·ᵥ v` vanishes. -/
theorem mem_cocycleKer {A : X → Matrix (Fin d) (Fin d) ℝ} {T : X → X} {n : ℕ} {x : X}
    {v : Fin d → ℝ} : v ∈ cocycleKer A T n x ↔ (cocycle A T n x).mulVec v = 0 := by
  rw [cocycleKer, LinearMap.mem_ker, Matrix.mulVecLin_apply]

/-- The zero-step cocycle is the identity, so its kernel is trivial. -/
@[simp] theorem cocycleKer_zero (A : X → Matrix (Fin d) (Fin d) ℝ) (T : X → X) (x : X) :
    cocycleKer A T 0 x = ⊥ := by
  rw [cocycleKer, cocycle_zero, Matrix.mulVecLin_one, LinearMap.ker_id]

/-- **Kernel monotonicity along the orbit.** The kernel of the `n`-step cocycle is
contained in the kernel of the `(m + n)`-step cocycle: once a direction is collapsed by
`cocycle A T n x` it stays collapsed under the later block `cocycle A T m (T^[n] x)`, so
the kernel can only grow as the cocycle composes. -/
theorem cocycleKer_le_add (A : X → Matrix (Fin d) (Fin d) ℝ) (T : X → X) (m n : ℕ)
    (x : X) :
    cocycleKer A T n x ≤ cocycleKer A T (m + n) x := by
  rw [cocycleKer, cocycleKer, cocycle_add, Matrix.mulVecLin_mul]
  exact LinearMap.ker_le_ker_comp _ _

/-- **Rank–nullity for the cocycle kernel.** The kernel dimension is the corank of the
`n`-step cocycle: `finrank (cocycleKer A T n x) = d - (cocycle A T n x).rank`. -/
theorem finrank_cocycleKer (A : X → Matrix (Fin d) (Fin d) ℝ) (T : X → X) (n : ℕ)
    (x : X) :
    Module.finrank ℝ (cocycleKer A T n x) = d - (cocycle A T n x).rank := by
  have h := LinearMap.finrank_range_add_finrank_ker (cocycle A T n x).mulVecLin
  rw [Module.finrank_fin_fun] at h
  have hrank : (cocycle A T n x).rank
      = Module.finrank ℝ (LinearMap.range (cocycle A T n x).mulVecLin) := rfl
  have hker : Module.finrank ℝ (cocycleKer A T n x)
      = Module.finrank ℝ (LinearMap.ker (cocycle A T n x).mulVecLin) := rfl
  rw [hker, hrank]
  omega

end ErgodicTheory
