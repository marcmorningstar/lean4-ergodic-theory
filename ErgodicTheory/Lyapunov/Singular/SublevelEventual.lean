/-
Copyright (c) 2026 Marcel Morgenstern. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcel Morgenstern
-/
module

public import ErgodicTheory.Lyapunov.Singular.SublevelProjector

/-!
# The threshold-`t` Gram sublevel family as a measurable building block of the singular flag

For a non-invertible (singular) cocycle the Oseledets multiplicative ergodic theorem gives a
measurable filtration `ℝ^d = V₁(ω) ⊇ ⋯ ⊇ V_{k+1}(ω) = {0}` instead of a direct-sum decomposition
(Quas, *Multiplicative Ergodic Theorems and Applications*, Universidade de São Paulo lecture
notes, 2013, Theorem 2; after Oseledec and Raghunathan). The intermediate slow spaces `V_j(ω)`
are approximated at step `n` by spectral subspaces of the cocycle Gram matrix
`(cocycle A T n x)ᵀ (cocycle A T n x)`.

`ErgodicTheory.Lyapunov.Singular.SublevelProjector` defines, for each fixed step `n` and
threshold `t ≥ 0`, the spectral `≤ t` subspace `cocycleSublevelEuclid A T n t x` and proves it
measurable. This file records that measurability under the name
`measurableSubspace_cocycleSublevel`.

## Implementation notes

For the kernel stratum (threshold `0`) the limit `n → ∞` is taken in
`Lyapunov/Singular/Kernel/EventualProjector.lean` using that the kernel `cocycleKerEuclid A T n x`
increases with `n` (`cocycleKerEuclid_mono`), so that the star projections converge
(`Submodule.starProjection_tendsto_closure_iSup`).

For a fixed positive threshold `t` the family `n ↦ cocycleSublevelEuclid A T n t x` is not monotone
in general: the singular values of `cocycle A T (n+1) x = cocycle A T n (T x) · A x` are not nested
between those of `cocycle A T n x`, so a direction can enter or leave the `≤ t` sublevel as `n`
grows. Likewise, for `t > 0` the cocycle step `A x` need not map
`cocycleSublevelEuclid A T (n+1) t x` into `cocycleSublevelEuclid A T n t (T x)`, since `A x`
rescales lengths while the threshold stays fixed (for `t = 0` the inclusion holds,
`mapsTo_cocycleKer` in `Lyapunov/Singular/Kernel/Equivariant.lean`).

The limiting slow spaces are therefore constructed at the Lyapunov scale, with a cut between two
consecutive exponents, in `Lyapunov/Singular/SlowSpace.lean` and
`Lyapunov/Singular/BandLimit.lean`.

## Main results

* `ErgodicTheory.measurableSubspace_cocycleSublevel`: for each fixed step `n` and threshold `t`, the
  threshold-`t` Gram sublevel family `x ↦ cocycleSublevelEuclid A T n t x` is a
  `MeasurableSubspace`.
-/

@[expose] public section

open MeasureTheory

namespace ErgodicTheory

variable {X : Type*} {d : ℕ}

/-- For each fixed step `n` and threshold `t`, the family `x ↦ cocycleSublevelEuclid A T n t x`
(the spectral `≤ t` subspace of the cocycle Gram matrix `(cocycle A T n x)ᵀ (cocycle A T n x)`,
as a subspace of `EuclideanSpace ℝ (Fin d)`) is a `MeasurableSubspace`. This is
`measurableSubspace_cocycleSublevelEuclid`. -/
theorem measurableSubspace_cocycleSublevel [MeasurableSpace X]
    {A : X → Matrix (Fin d) (Fin d) ℝ} (hA : Measurable A) {T : X → X} (hT : Measurable T) (n : ℕ)
    (t : ℝ) :
    MeasurableSubspace (fun x => cocycleSublevelEuclid A T n t x) :=
  measurableSubspace_cocycleSublevelEuclid hA hT n t

end ErgodicTheory
