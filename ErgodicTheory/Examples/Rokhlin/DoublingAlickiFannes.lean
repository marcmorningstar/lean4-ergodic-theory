/-
Copyright (c) 2026 Marcel Morgenstern. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcel Morgenstern
-/
module

public import ErgodicTheory.Examples.Rokhlin.DoublingInterval
public import ErgodicTheory.Quantum.ClassicalUpperBound

/-!
# The Alicki–Fannes entropy of the doubling map

An instance of the Alicki–Fannes theorem for classical systems
(`ErgodicTheory.Quantum.ksEntropy_eq_alfDynamicalEntropyClassical`): the Alicki–Fannes dynamical
entropy of the abelian system of the doubling map `x ↦ 2x mod 1` of `[0, 1)` with Lebesgue measure
is `log 2`, its Kolmogorov–Sinai entropy (`ksEntropy_doublingInterval`).  In particular the
supremum defining `alfDynamicalEntropyClassical` is finite and nonzero here.
-/

@[expose] public section

namespace ErgodicTheory.Examples.Rokhlin

/-- **The Alicki–Fannes entropy of the doubling map is `log 2`.** -/
theorem alfDynamicalEntropyClassical_doublingInterval :
    ErgodicTheory.Quantum.alfDynamicalEntropyClassical intervalMeasure
        ergodic_doublingInterval.toMeasurePreserving = ((Real.log 2 : ℝ) : EReal) := by
  rw [← ErgodicTheory.Quantum.ksEntropy_eq_alfDynamicalEntropyClassical,
    ksEntropy_doublingInterval]

end ErgodicTheory.Examples.Rokhlin
