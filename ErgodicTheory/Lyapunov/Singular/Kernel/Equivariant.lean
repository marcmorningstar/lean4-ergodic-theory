/-
Copyright (c) 2026 Marcel Morgenstern. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcel Morgenstern
-/
module

public import Mathlib.Data.Matrix.Mul
public import ErgodicTheory.Lyapunov.Singular.Kernel.Eventual

/-!
# Equivariance of the kernel stratum of a singular linear cocycle

For a non-invertible (singular) cocycle the Oseledets multiplicative ergodic theorem gives a
filtration `ℝ^d = V₁(ω) ⊃ V₂(ω) ⊃ ⋯ ⊃ V_{k+1}(ω) = {0}` that is equivariant:
`A_ω V_j(ω) ⊆ V_j(σ ω)` (Quas, *Multiplicative Ergodic Theorems and Applications*, lecture
notes, Universidade de São Paulo, 2013, Theorem 2). This file proves the corresponding property
for the kernels of the cocycle: the generator `A x` maps the `n`-step kernel
`cocycleKer A T (n+1) x` into the kernel `cocycleKer A T n (T x)` over the shifted base point,
and consequently maps the eventual kernel `eventualKer A T x` into `eventualKer A T (T x)`.

The proof uses the cocycle decomposition `cocycle A T (n+1) x = cocycle A T n (T x) * A x`
(`cocycle_succ`): a vector collapsed by the `(n+1)`-step cocycle at `x` has its `A x`-image
collapsed by the `n`-step cocycle at `T x`.

## Main results

* `ErgodicTheory.cocycle_succ_mulVec`: the kernel-shift identity
  `(cocycle A T (n+1) x).mulVec v = (cocycle A T n (T x)).mulVec ((A x).mulVec v)` — the
  `(n+1)`-step action factors as the `A x` action followed by the `n`-step action at `T x`.
* `ErgodicTheory.mapsTo_cocycleKer`: per-step equivariance —
  `A x` maps `cocycleKer A T (n+1) x` into `cocycleKer A T n (T x)`.
* `ErgodicTheory.eventualKer_equivariant`: equivariance of the eventual kernel —
  `A x` maps `eventualKer A T x` into `eventualKer A T (T x)`.
-/

@[expose] public section

namespace ErgodicTheory

variable {X : Type*} {d : ℕ}

/-- **Kernel-shift identity.** The `(n+1)`-step cocycle action factors as the generator
action `A x` followed by the `n`-step action over the shifted point `T x`:
`(cocycle A T (n+1) x).mulVec v = (cocycle A T n (T x)).mulVec ((A x).mulVec v)`. This is the
matrix-vector form of the cocycle decomposition `cocycle A T (n+1) x = cocycle A T n (T x) *
A x` (`cocycle_succ`), via `Matrix.mulVec_mulVec`. -/
theorem cocycle_succ_mulVec (A : X → Matrix (Fin d) (Fin d) ℝ) (T : X → X) (n : ℕ)
    (x : X) (v : Fin d → ℝ) :
    (cocycle A T (n + 1) x).mulVec v
      = (cocycle A T n (T x)).mulVec ((A x).mulVec v) := by
  rw [cocycle_succ, ← Matrix.mulVec_mulVec]

/-- **Per-step equivariance of the kernel stratum.** The generator `A x` maps the
`(n+1)`-step kernel `cocycleKer A T (n+1) x` into the one-shorter kernel
`cocycleKer A T n (T x)` over the shifted base point `T x`: a direction collapsed by the
`(n+1)`-step cocycle at `x` has its `A x`-image collapsed by the `n`-step cocycle at `T x`. -/
theorem mapsTo_cocycleKer (A : X → Matrix (Fin d) (Fin d) ℝ) (T : X → X) (n : ℕ) (x : X) :
    Set.MapsTo (A x).mulVec (cocycleKer A T (n + 1) x) (cocycleKer A T n (T x)) := by
  intro v hv
  rw [SetLike.mem_coe, mem_cocycleKer] at hv ⊢
  rw [← cocycle_succ_mulVec]
  exact hv

/-- **Equivariance of the eventual kernel.** The generator `A x` maps the eventual
kernel `eventualKer A T x` into the eventual kernel `eventualKer A T (T x)` over the shifted
base point: the directions the cocycle ultimately collapses over `x` are pushed forward by
`A x` to directions ultimately collapsed over `T x`. -/
theorem eventualKer_equivariant (A : X → Matrix (Fin d) (Fin d) ℝ) (T : X → X) (x : X) :
    Set.MapsTo (A x).mulVec (eventualKer A T x) (eventualKer A T (T x)) := by
  intro v hv
  rw [SetLike.mem_coe, eventualKer,
    Submodule.mem_iSup_of_directed _ (cocycleKer_mono A T x).directed_le] at hv
  obtain ⟨n, hn⟩ := hv
  have hn1 : v ∈ cocycleKer A T (n + 1) x := cocycleKer_mono A T x (Nat.le_succ n) hn
  have himg : (A x).mulVec v ∈ cocycleKer A T n (T x) :=
    mapsTo_cocycleKer A T n x hn1
  exact cocycleKer_le_eventualKer A T n (T x) himg

end ErgodicTheory
