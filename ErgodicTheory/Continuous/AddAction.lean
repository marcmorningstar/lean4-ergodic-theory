/-
Copyright (c) 2026 Marcel Morgenstern. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcel Morgenstern
-/
module

public import ErgodicTheory.Continuous.ErgodicFlow
public import Mathlib.MeasureTheory.Group.Action

/-!
# Measure-preserving flows and additive actions of `ℝ`

A `MeasurePreservingFlow μ` is the same thing as an additive action of `ℝ` on `X` each of whose
translations `x ↦ t +ᵥ x` preserves `μ`. This file gives both directions, so that results stated
for `MeasurePreservingFlow` apply to `AddAction ℝ X` with a `VAddInvariantMeasure`.

## Main definitions

* `ErgodicTheory.MeasurePreservingFlow.ofAddAction` — the flow of an additive action of `ℝ` by
  measure-preserving maps.
* `ErgodicTheory.MeasurePreservingFlow.ofVAddInvariantMeasure` — the flow of a measurable additive
  action of `ℝ` with an invariant measure.
* `ErgodicTheory.MeasurePreservingFlow.toAddAction` — the additive action of `ℝ` defined by a
  flow.

## Main results

* `ErgodicTheory.MeasurePreservingFlow.measurePreserving_vadd` — the translations of
  `φ.toAddAction` preserve the measure.
* `ErgodicTheory.MeasurePreservingFlow.ofAddAction_toAddAction`,
  `ErgodicTheory.MeasurePreservingFlow.toAddAction_ofAddAction` — the two constructions are inverse
  to each other.
-/

@[expose] public section

open MeasureTheory

namespace ErgodicTheory.MeasurePreservingFlow

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- The measure-preserving flow of an additive action of `ℝ` on `X` whose translations preserve
`μ`. -/
def ofAddAction [AddAction ℝ X] (μ : Measure X)
    (h : ∀ t : ℝ, MeasurePreserving (fun x : X => t +ᵥ x) μ μ) : MeasurePreservingFlow μ where
  toFun t x := t +ᵥ x
  map_zero' := funext fun x => zero_vadd ℝ x
  map_add' s t := funext fun x => add_vadd s t x
  measurePreserving' := h

@[simp]
theorem ofAddAction_apply [AddAction ℝ X] (h : ∀ t : ℝ, MeasurePreserving (fun x : X => t +ᵥ x) μ μ)
    (t : ℝ) (x : X) : ofAddAction μ h t x = t +ᵥ x := rfl

/-- The measure-preserving flow of a measurable additive action of `ℝ` with invariant measure
`μ`. -/
def ofVAddInvariantMeasure [AddAction ℝ X] [MeasurableConstVAdd ℝ X] (μ : Measure X)
    [VAddInvariantMeasure ℝ X μ] : MeasurePreservingFlow μ :=
  ofAddAction μ fun t => measurePreserving_vadd t μ

@[simp]
theorem ofVAddInvariantMeasure_apply [AddAction ℝ X] [MeasurableConstVAdd ℝ X]
    [VAddInvariantMeasure ℝ X μ] (t : ℝ) (x : X) : ofVAddInvariantMeasure μ t x = t +ᵥ x := rfl

/-- The additive action of `ℝ` on `X` defined by a measure-preserving flow. -/
abbrev toAddAction (φ : MeasurePreservingFlow μ) : AddAction ℝ X where
  vadd t x := φ t x
  zero_vadd x := φ.apply_zero x
  add_vadd s t x := φ.apply_add s t x

/-- The translations of the additive action defined by a flow are its time-`t` maps. -/
theorem toAddAction_vadd (φ : MeasurePreservingFlow μ) (t : ℝ) (x : X) :
    letI := φ.toAddAction
    t +ᵥ x = φ t x := rfl

/-- The translations of the additive action defined by a flow preserve the measure. -/
theorem measurePreserving_vadd (φ : MeasurePreservingFlow μ) (t : ℝ) :
    letI := φ.toAddAction
    MeasurePreserving (fun x : X => t +ᵥ x) μ μ :=
  φ.measurePreserving t

/-- The flow of the additive action defined by `φ` is `φ`. -/
theorem ofAddAction_toAddAction (φ : MeasurePreservingFlow μ) :
    letI := φ.toAddAction
    ofAddAction μ φ.measurePreserving_vadd = φ := rfl

/-- The additive action defined by the flow of an additive action is the original action. -/
theorem toAddAction_ofAddAction [inst : AddAction ℝ X]
    (h : ∀ t : ℝ, MeasurePreserving (fun x : X => t +ᵥ x) μ μ) :
    (ofAddAction μ h).toAddAction = inst := rfl

/-- A flow coming from an additive action is ergodic iff every measurable set invariant under all
translations is null or conull. -/
theorem isErgodic_ofAddAction_iff [AddAction ℝ X]
    (h : ∀ t : ℝ, MeasurePreserving (fun x : X => t +ᵥ x) μ μ) :
    (ofAddAction μ h).IsErgodic ↔
      ∀ ⦃s : Set X⦄, MeasurableSet s → (∀ t : ℝ, (fun x : X => t +ᵥ x) ⁻¹' s = s) →
        μ s = 0 ∨ μ sᶜ = 0 := Iff.rfl

end ErgodicTheory.MeasurePreservingFlow
