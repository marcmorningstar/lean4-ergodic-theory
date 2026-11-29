/-
Copyright (c) 2026 Marcel Morgenstern. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcel Morgenstern
-/
module

public import ErgodicTheory.Continuous.Suspension.FlowMeasurePreserving
public import ErgodicTheory.Continuous.Suspension.Exponent.BoundedRoof

/-!
# The cross-section embedding into the suspension space

This module embeds the base `X` into the suspension quotient space `ErgodicTheory.SuspensionSpace`
as the height-`0` cross-section, relates it to the suspension flow and to the invariant
probability measure `ErgodicTheory.suspensionMeasure`, and restates the special-flow exponent
`λ_flow = λ_base / ∫τ` (`ErgodicTheory.coverCocycle_tendsto_exponent_of_bddRoof`, a `μ`-a.e.
statement over the base) at section points.

This is the Ambrose–Kakutani cross-section / flow-under-a-roof construction of Cornfeld–Fomin–Sinai,
*Ergodic Theory* (Springer 1982), Ch. 11 (special/suspension flows), the first-return / ceiling
construction underlying Abramov's entropy formula `h(flow) = h(base)/∫τ` (L.M. Abramov, *On the
entropy of a flow*, Dokl. Akad. Nauk SSSR **128** (1959) 873–875) and its Lyapunov-exponent
analogue `λ_flow = λ_base / ∫τ`.

## The cross-section embedding

The base `X` embeds into the suspension as the height-`0` cross-section `x ↦ [x, 0]`:

`suspensionSection T hτ x := suspensionMk T hτ (x, 0)`.

This is the Ambrose–Kakutani cross-section read inside the quotient:

* it is measurable (`measurable_suspensionSection`), being `suspensionMk ∘ (· , 0)`;
* the suspension flow carries the section to height `t`: `ζ_t [x, 0] = [x, t]`
  (`suspensionFlowMap_section`); in particular the flow over the roof time lands back on the section
  at the base image, `ζ_(τ x) [x, 0] = [T x, 0]` (`suspensionFlowMap_roof_section`);
* the section realizes the orbit gluing `(x, τ x) ∼ (T x, 0)` that defines the suspension:
  `[x, τ x] = [T x, 0]` (`suspensionMk_roof_eq_section_base`).

## The section measure

The suspension measure is `μ̂ = (∫τ)⁻¹ · ((μ × volume)|_𝓕 ↦ π)` for the fundamental box
`𝓕 = suspensionDomain τ`. Its total mass is `1` (`isProbabilityMeasure_suspensionMeasure`) and the
raw measure's mass is the box mass `(μ × volume) 𝓕 = ofReal (∫τ)` (`suspensionMeasure₀_univ`).
The lemmas `suspensionMeasure₀_univ_eq_ofReal_integral` and `suspensionMeasure_univ_eq_one`
restate these two facts in terms of `∫τ`.

## The exponent at section points

`coverCocycle_tendsto_exponent_section` restates the bounded-roof exponent theorem
`coverCocycle_tendsto_exponent_of_bddRoof` with its starting cover point named as the section point
`(x, 0)` whose quotient class is `suspensionSection T hτ x`: the growth rate
`Real.log ‖coverCocycle (x, 0) t‖ / t → λ_base / ∫τ` is read from the base cross-section, the
orbit representative of `[x, 0] ∈ SuspensionSpace`.

## Implementation notes

The cross-section image `suspensionSection '' univ` is a `μ̂`-null set, so the section statement
is not directly a `μ̂`-a.e. statement; it is spread along the fibres by the disintegration of `μ̂`
over the fundamental box (`ErgodicTheory.Continuous.Suspension.Disintegration`).

The matrix cover cocycle `coverCocycle` does not descend to the quotient as a matrix-valued
function: the orbit gluing `(x, τ x) ∼ (T x, 0)` re-bases the accumulated matrix by the base step
`A x` (this is `coverCocycle_section_returnTime` specialized to one lap). Only the scalar growth
rate is orbit-invariant (the `log‖·‖ / t` limit is unchanged by left-multiplication by the fixed
matrix `cocycle A T n x`), which is why the exponent, not the matrix cocycle, is read at section
points.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal Matrix.Norms.L2Operator

namespace ErgodicTheory

variable {X : Type*} [MeasurableSpace X]

section CrossSection

variable (T : X ≃ᵐ X) {τ : X → ℝ} (hτ : Measurable τ)

/-- The **height-`0` cross-section embedding** of the base into the suspension space:
`suspensionSection T hτ x = [x, 0]`, the orbit class of the base point `x` placed at height `0`
along the flow direction. This is the Ambrose–Kakutani cross-section read inside the quotient
`SuspensionSpace`. -/
def suspensionSection (x : X) : SuspensionSpace T hτ :=
  suspensionMk T hτ (x, 0)

@[simp] theorem suspensionSection_apply (x : X) :
    suspensionSection T hτ x = suspensionMk T hτ (x, 0) := rfl

include hτ in
/-- The cross-section embedding `x ↦ [x, 0]` is measurable: it is the measurable quotient
projection `suspensionMk` (`measurable_suspensionMk`) composed with the measurable height-`0`
inclusion `x ↦ (x, 0)`. -/
theorem measurable_suspensionSection : Measurable (suspensionSection T hτ) :=
  (measurable_suspensionMk T hτ).comp (measurable_id.prodMk measurable_const)

/-- **The flow carries the section to height `t`.** Starting from the cross-section point `[x, 0]`,
the suspension flow over time `t` reaches `[x, t]`: `ζ_t [x, 0] = [x, t]`. This is the descent
identity `suspensionFlowMap_mk` with the translation `S t (x, 0) = (x, t)` evaluated. -/
theorem suspensionFlowMap_section (t : ℝ) (x : X) :
    suspensionFlowMap T hτ t (suspensionSection T hτ x) = suspensionMk T hτ (x, t) := by
  rw [suspensionSection_apply, suspensionFlowMap_mk, suspensionTranslate_apply, zero_add]

/-- **The orbit gluing realized on the section.** The defining suspension identification
`(x, τ x) ∼ (T x, 0)` says the ceiling point above `x` is the base point above `T x`:
`[x, τ x] = [T x, 0] = suspensionSection (T x)`. The orbit witness is one step of the generator,
`suspensionGen (x, τ x) = (T x, τ x − τ x) = (T x, 0)`. -/
theorem suspensionMk_roof_eq_section_base (x : X) :
    suspensionMk T hτ (x, τ x) = suspensionSection T hτ (T x) := by
  let := suspensionAddAction T hτ
  rw [suspensionSection_apply]
  refine Quotient.sound ?_
  -- The orbit witness is `-1`: one inverse step of the generator carries `(T x, 0)` to `(x, τ x)`.
  change ∃ n : ℤ, n +ᵥ (T x, (0 : ℝ)) = (x, τ x)
  refine ⟨-1, ?_⟩
  change suspensionAct T hτ (-1) (T x, (0 : ℝ)) = (x, τ x)
  rw [suspensionAct_neg_one, suspensionGen_symm_apply, MeasurableEquiv.symm_apply_apply,
    zero_add]

/-- **The flow over one roof time returns to the section at the base image.** Flowing for time
`τ x` from the section point `[x, 0]` lands back on the cross-section, at the base image `T x`:
`ζ_(τ x) [x, 0] = [T x, 0] = suspensionSection (T x)`. This is the first-return map of the
Ambrose–Kakutani cross-section: it composes `suspensionFlowMap_section` (the flow reaches
`[x, τ x]`) with the orbit gluing `suspensionMk_roof_eq_section_base`. -/
theorem suspensionFlowMap_roof_section (x : X) :
    suspensionFlowMap T hτ (τ x) (suspensionSection T hτ x) = suspensionSection T hτ (T x) := by
  rw [suspensionFlowMap_section, suspensionMk_roof_eq_section_base T hτ x]

end CrossSection

section MeasureBridge

variable (T : X ≃ᵐ X) {τ : X → ℝ} (hτ : Measurable τ) (μ : Measure X)

/-- **Total mass of the raw suspension measure.** The raw quotient measure `μ̂₀` assigns
to the whole suspension space the base–roof box mass `∫τ`:
`μ̂₀ univ = ENNReal.ofReal (∫ x, τ x ∂μ)`. This is the normalising constant of the suspension's
invariant probability measure (a restatement of `suspensionMeasure₀_univ`, the Fubini box mass
`measure_suspensionDomain` carried through `suspensionMeasure₀_univ_eq_measure_box`). -/
theorem suspensionMeasure₀_univ_eq_ofReal_integral (hτ_nonneg : ∀ x, 0 ≤ τ x)
    (hτ_int : Integrable τ μ) :
    suspensionMeasure₀ T hτ μ univ = ENNReal.ofReal (∫ x, τ x ∂μ) :=
  suspensionMeasure₀_univ T hτ μ hτ_nonneg hτ_int

/-- **The suspension probability normalisation.** Against the invariant probability measure `μ̂`,
the whole suspension space has unit mass: `μ̂ univ = 1`. This is the normalised companion of
`suspensionMeasure₀_univ_eq_ofReal_integral`: dividing the box mass `∫τ` out of the
raw measure yields a probability measure (a restatement of `suspensionMeasure_univ`). -/
theorem suspensionMeasure_univ_eq_one (hτ_nonneg : ∀ x, 0 ≤ τ x)
    (hτ_int : Integrable τ μ) (hτ_pos : 0 < ∫ x, τ x ∂μ) :
    suspensionMeasure T hτ μ univ = 1 :=
  suspensionMeasure_univ T hτ μ hτ_nonneg hτ_int hτ_pos

end MeasureBridge

section SectionExponent

variable {d : ℕ} (A : X → Matrix (Fin d) (Fin d) ℝ) (T : X ≃ᵐ X) {τ : X → ℝ}
  (hτ : Measurable τ) {c C : ℝ}

/-- **The full-time special-flow exponent at the cross-section points.**
This restates `coverCocycle_tendsto_exponent_of_bddRoof` with the starting cover point named as the
section point `(x, 0)`, whose quotient class is `suspensionSection T hτ x ∈ SuspensionSpace`. Under
the base growth rate `lam`, the convergent roof average `∫τ ≠ 0`, and the bounded roof `c ≤ τ ≤ C`,
the cover flow cocycle log-norm rescaled by the real elapsed flow time converges `μ`-a.e. to
`lam / ∫τ`:
`Real.log ‖coverCocycle (x, 0) t‖ / t → lam / ∫τ` as the real `t → ∞`,
read from the cross-section orbit representative of `[x, 0]`.

Only the scalar growth rate, not the matrix cover cocycle, descends to `SuspensionSpace` (the
matrix cover cocycle re-bases by the base step along the gluing, see the module docstring). -/
theorem coverCocycle_tendsto_exponent_section (hc : ∀ x, c ≤ τ x) (hcpos : 0 < c)
    (hC : ∀ x, τ x ≤ C) {μ : Measure X} {lam : ℝ}
    (hgrow : ∀ᵐ x ∂μ,
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * Real.log ‖cocycle A (⇑T) n x‖) atTop (𝓝 lam))
    (hroof : ∀ᵐ x ∂μ,
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * roofSum T hτ (n : ℤ) x) atTop (𝓝 (∫ y, τ y ∂μ)))
    (hτne : (∫ y, τ y ∂μ) ≠ 0) :
    ∀ᵐ x ∂μ, suspensionSection T hτ x = suspensionMk T hτ (x, 0) ∧
      Tendsto (fun t : ℝ => Real.log ‖coverCocycle A T hτ hc hcpos (x, 0) t‖ / t)
        atTop (𝓝 (lam / ∫ y, τ y ∂μ)) := by
  have hexp := coverCocycle_tendsto_exponent_of_bddRoof A T hτ hc hcpos hC hgrow hroof hτne
  filter_upwards [hexp] with x hx
  exact ⟨suspensionSection_apply T hτ x, hx⟩

end SectionExponent

end ErgodicTheory
