/-
Copyright (c) 2026 Marcel Morgenstern. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcel Morgenstern
-/
module

public import ErgodicTheory.Continuous.Suspension.FlowMeasurePreserving
public import ErgodicTheory.Continuous.Suspension.Cocycle.Return
public import ErgodicTheory.Cocycle.FurstenbergKesten

/-!
# Measurability of the return time and the return-time exponent ratio

For each lap index `n`, the return time `returnTime T hτ n x` is measurable in `x`: it equals
`roofSum T hτ (n : ℤ) x = -(suspensionAct T hτ (n : ℤ) (x, 0)).2`, and the suspension action is
measurable (`measurable_suspensionAct`,
`ErgodicTheory.Continuous.Suspension.FlowMeasurePreserving`). Hence the ratio
`x ↦ Real.log ‖cocycle A (⇑T) n x‖ / returnTime T hτ n x` is measurable, using
`measurable_logNorm_cocycle` (`ErgodicTheory.Cocycle.FurstenbergKesten`). These are the inputs to
`MeasureTheory.measurableSet_tendsto` for the return-time exponent set.

## Main results

* `ErgodicTheory.measurable_returnTime`: the return time `x ↦ returnTime T hτ n x` is measurable.
* `ErgodicTheory.measurable_logNorm_div_returnTime`: the return-time exponent ratio
  `x ↦ Real.log ‖cocycle A (⇑T) n x‖ / returnTime T hτ n x` is measurable.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix.Norms.L2Operator

namespace ErgodicTheory

variable {X : Type*} [MeasurableSpace X]

/-- For each lap index `n`, the return time `returnTime T hτ n x` is a measurable function of `x`,
since `returnTime T hτ n x = -(suspensionAct T hτ (n : ℤ) (x, 0)).2`. -/
theorem measurable_returnTime (T : X ≃ᵐ X) {τ : X → ℝ} (hτ : Measurable τ) (n : ℕ) :
    Measurable (fun x => returnTime T hτ n x) := by
  have hact : Measurable (fun x : X => suspensionAct T hτ (n : ℤ) (x, (0 : ℝ))) :=
    (measurable_suspensionAct T hτ (n : ℤ)).comp (measurable_id.prodMk measurable_const)
  have : (fun x => returnTime T hτ n x)
      = fun x => -(suspensionAct T hτ (n : ℤ) (x, (0 : ℝ))).2 := by
    funext x; rfl
  rw [this]
  exact (hact.snd).neg

/-- For each lap index `n`, `x ↦ Real.log ‖cocycle A (⇑T) n x‖ / returnTime T hτ n x` is
measurable. -/
theorem measurable_logNorm_div_returnTime {d : ℕ} {A : X → Matrix (Fin d) (Fin d) ℝ}
    (hA : Measurable A) (T : X ≃ᵐ X) {τ : X → ℝ} (hτ : Measurable τ) (n : ℕ) :
    Measurable (fun x => Real.log ‖cocycle A (⇑T) n x‖ / returnTime T hτ n x) :=
  (measurable_logNorm_cocycle (T := (⇑T)) hA T.measurable n).div
    (measurable_returnTime T hτ n)

end ErgodicTheory
