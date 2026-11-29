/-
Copyright (c) 2026 Marcel Morgenstern. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcel Morgenstern
-/
module

public import ErgodicTheory.Livsic.Defs
public import ErgodicTheory.Livsic.HolderExtend
public import ErgodicTheory.Livsic.Abstract
public import ErgodicTheory.Livsic.ShiftMetric
public import ErgodicTheory.Livsic.DenseOrbit
public import ErgodicTheory.Livsic.FullShiftClosing
public import ErgodicTheory.Livsic.Rigidity.Continuous
public import ErgodicTheory.Livsic.Rigidity.Bounded
public import ErgodicTheory.Livsic.FullShift
public import ErgodicTheory.Livsic.ErgodicDenseOrbit
public import ErgodicTheory.Livsic.DoublingClosing
public import ErgodicTheory.Livsic.Doubling
public import ErgodicTheory.Livsic.SubshiftFiniteType
public import ErgodicTheory.Livsic.SubshiftDenseOrbit
public import ErgodicTheory.Livsic.BiShift.Metric
public import ErgodicTheory.Livsic.BiShift.Closing
public import ErgodicTheory.Livsic.BiShift.DenseOrbit
public import ErgodicTheory.Livsic.BiShift.FullShift
public import ErgodicTheory.Livsic.Flow.Coboundary
public import ErgodicTheory.Livsic.Flow.HolderConstRoof
public import ErgodicTheory.Livsic.Flow.HolderVarRoof
public import ErgodicTheory.Livsic.Rigidity.Measurable
public import ErgodicTheory.Livsic.BiShift.Factor
public import ErgodicTheory.Livsic.BiShift.ProductStructure
public import ErgodicTheory.Livsic.BiShift.StableOscillation
public import ErgodicTheory.Livsic.BiShift.UnstableOscillation
public import ErgodicTheory.Livsic.BiShift.MeasurableRigidity
public import ErgodicTheory.Livsic.Rigidity.MeasurableBernoulli

/-!
# The Livšic cohomological rigidity theorem

This is the aggregator module for the **Livšic (Livshits) theorem**: over a
hyperbolic-type map `T : X → X`, a Hölder observable `φ` is a Hölder coboundary `φ = u ∘ T − u`
**iff** all of its periodic Birkhoff sums vanish. It collects the abstract theorem, its metric
substrate on the one-sided full shift, the full-shift instance, and the measurable-rigidity
results.

## Layout

* `ErgodicTheory.Livsic.Defs` — the vocabulary (`IsCoboundary`, `IsHolderCoboundary`,
  `HasVanishingPeriodicSums`, the abstracted summed exponential closing property `ExpClosing`), the
  trivial telescoping direction, and the bare obstruction certificate
  `not_isCoboundary_of_periodicSum_ne_zero`.
* `ErgodicTheory.Livsic.HolderExtend` — the McShane–Whitney Hölder extension theorem
  `exists_holderWith_extension`, the extension step used by the abstract theorem.
* `ErgodicTheory.Livsic.Abstract` — the substantive direction (Katok–Hasselblatt 19.2.1) and the
  equivalence `isHolderCoboundary_iff` for an abstract compact system with a dense orbit.
* `ErgodicTheory.Livsic.ShiftMetric` — the `PiNat` metric facts about the full shift
  (`lipschitzWith_two_shiftMap`, the coordinate-agreement ↔ distance dictionary, the ultrametric
  instance).
* `ErgodicTheory.Livsic.DenseOrbit` — a dense forward shift orbit over any nonempty encodable
  alphabet, plus the concrete non-vacuity potentials on `Shift (Fin 2)`.
* `ErgodicTheory.Livsic.FullShiftClosing` — the exponential closing property for the one-sided full
  shift (`expClosing_shiftMap`), by pure periodization.
* `ErgodicTheory.Livsic.Rigidity.Continuous` — rigidity for continuous transfer functions.
* `ErgodicTheory.Livsic.Rigidity.Bounded` — rigidity for bounded measurable transfer functions,
  via periodic-orbit shadowing on cylinders of a fully supported Bernoulli measure.
* `ErgodicTheory.Livsic.FullShift` — the instance `livsic_fullShift` (and its `Fin m`
  specialization), the `Shift (Fin 2)` non-vacuity examples, and the two rigidity corollaries over
  a fully supported Bernoulli measure.
* `ErgodicTheory.Livsic.ErgodicDenseOrbit` — the generic topological-dynamics input
  `ergodic_exists_denseRange_iterate`: an ergodic map on a second-countable open-positive
  probability space has a point with dense forward orbit (feeds the doubling-map and cat-map
  instances).
* `ErgodicTheory.Livsic.DoublingClosing` / `ErgodicTheory.Livsic.Doubling` — the **smooth expanding
  instance** for the doubling map `y ↦ 2 • y` on `UnitAddCircle`: the rounding closing
  construction `expClosing_doublingMap` and the equivalence `livsic_doublingMap`, with the
  obstruction example `const_one_not_isCoboundary_doublingMap` and the positive example
  `norm_coboundary_isHolderCoboundary`.
* `ErgodicTheory.Livsic.SubshiftFiniteType` / `ErgodicTheory.Livsic.SubshiftDenseOrbit` — the
  **one-sided subshifts of finite type**: the `δ = 1/2` closing property
  `expClosing_sftShiftMap` (admissible with no connecting word or irreducibility hypothesis), the
  conditional equivalence `livsic_sft`, the dense-orbit construction
  `exists_denseRange_sftShiftMap_orbit` under a `SafeSymbol`, and the **golden-mean shift**
  instance `livsic_goldenMean` (with the properness certificate `goldenMean_proper`).
* `ErgodicTheory.Livsic.BiShift.Metric` / `…BiShift.Closing` / `…BiShift.DenseOrbit` /
  `…BiShift.FullShift` — the **two-sided (invertible) full shift**: the `ℤ`-indexed
  θ-ultrametric substrate, the min-regime two-sided closing property `expClosing_biShiftMap`, the
  bilateral dense orbit `exists_denseRange_biShiftMap_orbit`, and the equivalence
  `livsic_biShift` with its rigidity corollaries
  `isHolderCoboundary_of_continuous_aeCoboundary_biShift` and
  `isHolderCoboundary_of_bounded_aeCoboundary_biShift` over a fully supported two-sided Bernoulli
  measure (`isOpenPosMeasure_bernZ`).
* `ErgodicTheory.Livsic.Flow.Coboundary` — the **flow-coboundary obstruction**: the
  regularity-free flow coboundary `IsFlowCoboundary Φ F` (the flow analogue of `IsCoboundary`,
  `u (Φ t q) − u q = ∫₀ᵗ F (Φ s q) ds`) and its periodic-orbit obstruction
  `not_isFlowCoboundary_of_periodicOrbitIntegral_ne_zero` (a nonzero closed-orbit integral defeats
  every transfer function). The suspension-flow version — the induced base
  observable and both obstruction directions on the mapping-torus flow — lives in
  `ErgodicTheory.Continuous.Suspension.Livsic.PeriodicObstruction`.
* `ErgodicTheory.Livsic.Rigidity.Measurable` — **measurable solutions** (uniqueness modulo
  constants `aeCoboundary_unique_mod_const` via Bernoulli ergodicity, and conditional regularity
  `measurable_solution_ae_eq_holder`).
* `ErgodicTheory.Livsic.BiShift.Factor` / `…BiShift.ProductStructure` /
  `…BiShift.StableOscillation` / `…BiShift.UnstableOscillation` / `…BiShift.MeasurableRigidity` /
  `ErgodicTheory.Livsic.Rigidity.MeasurableBernoulli` — **measurable rigidity for unbounded transfer
  functions**
  (the classical Livšic *regularity* theorem, Katok–Hasselblatt 19.2.4). Working through the
  two-sided natural extension (`toShift` factor over the past ⊗ future Bernoulli product structure
  `joinPF`), the two symmetric essential-oscillation bounds (`stable_pair_osc`, same-future pairs;
  `unstable_pair_osc`, same-past pairs — the classical **Lusin theorem**
  `ErgodicTheory.lusin_continuousOn` of
  `ErgodicTheory.MeasureTheory.LusinContinuousOn` + reverse Fatou, no Birkhoff ergodic theorem, no
  boundedness of the transfer function) feed the Fubini glue to make a merely **measurable** a.e.
  transfer function essentially bounded; a clamp then discharges vanishing periodic sums. The
  main result is the full equivalence
  `livsic_measurable_rigidity`: over a fully supported Bernoulli measure a Hölder observable
  admits a measurable a.e. transfer function **iff** all of its periodic Birkhoff sums vanish.

The full shift is the simplest mixing subshift of finite type (no admissibility bookkeeping), so its
closing property holds with no hypothesis. Further instances: the two-sided full shift, the general
one-sided SFT (with the golden-mean instance), the doubling map and the Arnold cat map
(`ErgodicTheory.Examples.CatMap.Closing`).

## References

* A. N. Livšic, *Cohomology of dynamical systems*, Math. USSR-Izv. **6** (1972), 1278–1301.
* A. Katok, B. Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems*, CUP (1995),
  Theorems 19.2.1 and 19.2.4.
* W. Parry, M. Pollicott, *Zeta functions and the periodic orbit structure of hyperbolic dynamics*,
  Astérisque **187–188** (1990), Ch. 3, Prop. 3.7.
-/

@[expose] public section
