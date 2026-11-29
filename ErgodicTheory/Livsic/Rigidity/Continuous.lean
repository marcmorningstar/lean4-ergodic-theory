/-
Copyright (c) 2026 Marcel Morgenstern. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcel Morgenstern
-/
module

public import ErgodicTheory.Livsic.Defs
public import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Livšic rigidity for continuous transfer functions

This file treats continuous transfer functions in measurable Livšic rigidity. Using the
definitions of `ErgodicTheory.Livsic.Defs` (`IsCoboundary`, `HasVanishingPeriodicSums`, the
telescoping identity `birkhoffSum_eq_of_coboundary` and the easy direction
`IsCoboundary.hasVanishingPeriodicSums`), it proves:

> If a continuous transfer function `u` solves the cohomological equation `φ = u ∘ T − u`
> only `μ`-almost-everywhere, for a fully supported measure `μ` (`μ.IsOpenPosMeasure`) and a
> continuous `φ`, then `φ` has vanishing periodic sums: `birkhoffSum T φ n p = 0` for every
> `n`-periodic point `p`.

## Three cases of measurable Livšic rigidity

The Livšic regularity theory splits by the regularity one assumes of the a.e. transfer function
`u` solving `φ = u ∘ T − u`:

1. **Continuous `u` (this file).** If `u` is *continuous* and `μ` is fully supported, then
   the a.e. equation upgrades to an *everywhere* equation (`Continuous.ae_eq_iff_eq`), so `φ` is a
   coboundary and `IsCoboundary.hasVanishingPeriodicSums` finishes. No ergodicity,
   hyperbolicity, or recurrence is needed.
2. **Bounded measurable `u`** (`ErgodicTheory.Livsic.Rigidity.Bounded`). `u` measurable but
   bounded; the everywhere upgrade is unavailable, and one instead runs a periodic-orbit
   shadowing argument on cylinders of the full shift, using that the endpoint difference
   `u (T^[N] x) − u x` is controlled uniformly in `N` because `u` is bounded.
3. **Unbounded measurable `u`** (`ErgodicTheory.Livsic.Rigidity.MeasurableBernoulli`). The
   uniform endpoint control fails, and the theorem is the classical Livšic *regularity* theorem
   (Katok–Hasselblatt, Theorem 19.2.4). It is proved by a Lusin-continuity argument on the
   two-sided natural extension (stable/unstable essential-oscillation bounds, reverse Fatou and
   truncation): `livsic_measurable_rigidity`.

## Main definitions

* `ErgodicTheory.IsAeCoboundaryOf μ T φ u` — witnessed a.e. coboundary of the given `u` (generic,
  parallel to `IsCoboundary`).
* `ErgodicTheory.IsAeCoboundary μ T φ` — `φ` is an a.e. coboundary of a *measurable* `u`.

(`HasVanishingPeriodicSums` and `IsCoboundary` are defined in `ErgodicTheory.Livsic.Defs`.)

## Main results

* `ErgodicTheory.Livsic.hasVanishingPeriodicSums_of_continuous_coboundary` — Livšic rigidity for
  continuous solutions.

## References

* A. N. Livšic, *Cohomology of dynamical systems*, Math. USSR-Izv. **6** (1972), 1278–1301.
* A. Katok, B. Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems*, CUP (1995),
  Theorem 19.2.4.
* A. Wilkinson, *The cohomological equation for partially hyperbolic diffeomorphisms*, Astérisque
  (2013), §2.
-/

@[expose] public section

open MeasureTheory Filter Function
open scoped Topology

namespace ErgodicTheory

variable {X : Type*} [MeasurableSpace X]

/-- **Witnessed a.e. coboundary.** `φ` equals `u ∘ T − u` on a set of full `μ`-measure. Fully
generic (no dynamical hypotheses), the a.e. analogue of `IsCoboundary`. -/
def IsAeCoboundaryOf (μ : Measure X) (T : X → X) (φ u : X → ℝ) : Prop :=
  φ =ᵐ[μ] fun x => u (T x) - u x

/-- **Measurable a.e. coboundary.** `φ` is the a.e. coboundary of *some* measurable transfer
function `u`. This is the hypothesis of the measurable-Livšic rigidity theorem. -/
def IsAeCoboundary (μ : Measure X) (T : X → X) (φ : X → ℝ) : Prop :=
  ∃ u : X → ℝ, Measurable u ∧ IsAeCoboundaryOf μ T φ u

namespace Livsic

/-! ### Livšic rigidity for continuous solutions -/

variable [TopologicalSpace X] {μ : Measure X} [μ.IsOpenPosMeasure]

/-- **Livšic rigidity for continuous solutions.** If `φ` is continuous and equals the coboundary of
a continuous `u` only `μ`-a.e., then — because `μ` is fully supported, so a.e.-equal continuous
functions are equal — `φ` is an *everywhere* coboundary, hence (via the telescoping
direction `IsCoboundary.hasVanishingPeriodicSums`) has vanishing periodic sums. -/
theorem hasVanishingPeriodicSums_of_continuous_coboundary {T : X → X} {φ u : X → ℝ}
    (hT : Continuous T) (hu : Continuous u) (hφ : Continuous φ)
    (hcob : IsAeCoboundaryOf μ T φ u) :
    HasVanishingPeriodicSums T φ := by
  -- Upgrade the a.e. equation to a pointwise (everywhere) equation, then use the easy direction.
  have hpt : ∀ x, φ x = u (T x) - u x :=
    fun x => congrFun ((Continuous.ae_eq_iff_eq μ hφ ((hu.comp hT).sub hu)).1 hcob) x
  exact IsCoboundary.hasVanishingPeriodicSums ⟨u, hpt⟩

end Livsic

end ErgodicTheory
