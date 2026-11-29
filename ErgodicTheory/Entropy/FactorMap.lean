/-
Copyright (c) 2026 Marcel Morgenstern. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcel Morgenstern
-/
module

public import Mathlib.Dynamics.Ergodic.MeasurePreserving

/-!
# Factor maps and invariant sub-σ-algebras

A *factor map* (or *morphism of measure-preserving systems*) from a system `(α, T, μ)` to a
system `(β, S, ν)` is a measure-preserving map `π : α → β` that intertwines the two dynamics,
`π ∘ T = S ∘ π`. This file packages that data as `ErgodicTheory.Entropy.IsFactorMap` and proves the
basic correspondence between factor maps and *invariant* sub-σ-algebras of the source: the
σ-algebra `comap π 𝓑` pulled back from the target is invariant under `T`, in the sense that
pulling it back once more along `T` only shrinks it (`comap T (comap π 𝓑) ≤ comap π 𝓑`). This is
exactly the hypothesis `comap T 𝒜 ≤ 𝒜` used for relative Kolmogorov–Sinai entropy.

## Implementation notes

The intertwining relation is the pointwise equality `π ∘ T = S ∘ π`, not the almost-everywhere
relation `π ∘ T =ᵐ[μ] S ∘ π`. The correspondence lemma needs this: `MeasurableSpace.comap` is
defined on preimages, and an almost-everywhere equality of functions does not in general yield
equality of the comap σ-algebras. With the pointwise identity, the lemma is a rewrite by
`MeasurableSpace.comap_comp` followed by `MeasurableSpace.comap_mono`.

The target dynamics `S` is also required to be measurable; this gives the σ-algebra contraction
`comap S 𝓑 ≤ 𝓑` used in the correspondence lemma.

## Main definitions

* `ErgodicTheory.Entropy.IsFactorMap`: `π : α → β` is a factor map from `(α, T, μ)` to `(β, S, ν)`
  when it is measure preserving, the target map `S` is measurable, and it intertwines the dynamics,
  `π ∘ T = S ∘ π`.

## Main results

* `ErgodicTheory.Entropy.IsFactorMap.invariant_comap`: the pulled-back σ-algebra `comap π 𝓑` is
  `T`-invariant, `comap T (comap π 𝓑) ≤ comap π 𝓑`.
* `ErgodicTheory.Entropy.IsFactorMap.measurable_comap_le`: `comap π 𝓑` is a sub-σ-algebra of the
  source measurable structure.

## References

* Peter Walters, *An Introduction to Ergodic Theory*, Graduate Texts in Mathematics **79**,
  Springer (1982), Ch. 4.
-/

@[expose] public section

open MeasureTheory

namespace ErgodicTheory.Entropy

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
variable {μ : Measure α} {ν : Measure β} {T : α → α} {S : β → β} {π : α → β}

/-- `π : α → β` is a factor map from the measure-preserving system `(α, T, μ)` to the system
`(β, S, ν)` when it pushes `μ` forward to `ν`, the target dynamics `S` is measurable, and `π`
intertwines the dynamics, `π ∘ T = S ∘ π`.

The intertwining is required as an everywhere equality (not only `=ᵐ[μ]`); this makes the
pulled-back σ-algebra invariant. Measurability of `S` gives `comap S 𝓑 ≤ 𝓑`, used in
`IsFactorMap.invariant_comap`. -/
def IsFactorMap (π : α → β) (T : α → α) (S : β → β) (μ : Measure α) (ν : Measure β) : Prop :=
  MeasurePreserving π μ ν ∧ Measurable S ∧ π ∘ T = S ∘ π

/-- The σ-algebra `comap π 𝓑` pulled back from the target along a factor map is invariant under
the source dynamics `T`: pulling it back once more along `T` only shrinks it. This is the
`comap T 𝒜 ≤ 𝒜` hypothesis of relative Kolmogorov–Sinai entropy.

The proof rewrites `comap T (comap π 𝓑) = comap (π ∘ T) 𝓑 = comap (S ∘ π) 𝓑 = comap π (comap S 𝓑)`
using the everywhere intertwining `π ∘ T = S ∘ π`, then applies `comap_mono` to the contraction
`comap S 𝓑 ≤ 𝓑`, which is the measurability of `S`. -/
lemma IsFactorMap.invariant_comap (h : IsFactorMap π T S μ ν) :
    MeasurableSpace.comap T (MeasurableSpace.comap π (‹MeasurableSpace β›)) ≤
      MeasurableSpace.comap π (‹MeasurableSpace β›) := by
  rw [MeasurableSpace.comap_comp, h.2.2, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono h.2.1.comap_le

/-- The pulled-back σ-algebra `comap π 𝓑` of a factor map is a sub-σ-algebra of the
source measurable structure, since the measure-preserving `π` is in particular measurable. -/
lemma IsFactorMap.measurable_comap_le (h : IsFactorMap π T S μ ν) :
    MeasurableSpace.comap π (‹MeasurableSpace β›) ≤ ‹MeasurableSpace α› :=
  h.1.measurable.comap_le

/-- The target dynamics of a factor map of a measure-preserving system is measure preserving:
`S_* ν = S_* π_* μ = π_* T_* μ = π_* μ = ν`. So the hypothesis `MeasurePreserving S ν ν` of the
factor-map theorems is always satisfiable from `IsFactorMap π T S μ ν` and
`MeasurePreserving T μ μ`. -/
lemma IsFactorMap.measurePreserving (h : IsFactorMap π T S μ ν)
    (hT : MeasurePreserving T μ μ) : MeasurePreserving S ν ν := by
  refine ⟨h.2.1, ?_⟩
  rw [← h.1.map_eq, Measure.map_map h.2.1 h.1.measurable, ← h.2.2,
    ← Measure.map_map h.1.measurable hT.measurable, hT.map_eq]

end ErgodicTheory.Entropy
