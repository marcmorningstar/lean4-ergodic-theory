/-
Copyright (c) 2026 Marcel Morgenstern. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcel Morgenstern
-/
module

public import ErgodicTheory.Continuous.Suspension.Exponent.QuotientImage
public import ErgodicTheory.Continuous.Suspension.Exponent.ExponentSet

/-!
# The space-level special-flow exponent

For a cocycle `A` over an invertible base `T` with bounded roof `c ≤ τ ≤ C` (`0 < c`), this module
shows that for `μ̂ = suspensionMeasure`-almost every orbit class `q ∈ SuspensionSpace T hτ`, the
flow exponent is `λ_base / ∫τ`, and that `q` lies on the `suspensionFlow`-orbit of a cross-section
point. This is the Lyapunov analogue of Abramov's entropy formula `h(flow) = h(base)/∫τ`
(L. M. Abramov, *On the entropy of a flow*, Dokl. Akad. Nauk SSSR **128** (1959) 873–875), in the
special-flow setting of Cornfeld–Fomin–Sinai, *Ergodic Theory* (Springer 1982), Ch. 11.

The first section derives the statement from
`ErgodicTheory.ae_suspensionMeasure_hasFlowExponent_of_measurableSet_image`
(`ErgodicTheory.Continuous.Suspension.Exponent.QuotientValue`) by supplying the measurability of
the quotient image of the exponent set, `measurableSet_suspensionMk_exponent_image`
(`ErgodicTheory.Continuous.Suspension.Exponent.QuotientImage`). The second section replaces the
remaining hypothesis on the measurability of the base exponent set by `Measurable A`, using
`measurableSet_coverCocycle_exponent` (`ErgodicTheory.Continuous.Suspension.Exponent.ExponentSet`).

`HasFlowExponent q L` asserts that *some* representative `(x, s)` of `q` carries the cover-cocycle
growth rate `L`. Via the cross-section embedding `suspensionSection x = [x, 0]` and the flow
identity `ζ_t [x, 0] = [x, t]` (`suspensionFlowMap_section`), this representative is the image
`q = ζ_s (suspensionSection x)` of a cross-section point under the `MeasurePreservingFlow`
`suspensionFlow`.

## Main results

* `ErgodicTheory.ae_suspensionMeasure_hasFlowExponent_of_measurableSet`: for `μ̂`-a.e. `q`,
  `HasFlowExponent q (λ_base / ∫τ)`, assuming measurability of the base exponent set.
* `ErgodicTheory.ae_suspensionMeasure_hasFlowExponent_flowOrbit`: for `μ̂`-a.e. `q`, there are
  `x` and `s` with `q = suspensionFlow s (suspensionSection x)` and
  `HasFlowExponent q (λ_base / ∫τ)`.
* `ErgodicTheory.ae_suspensionMeasure_hasFlowExponent_of_measurable`,
  `ErgodicTheory.ae_suspensionMeasure_hasFlowExponent_flowOrbit_of_measurable`: the same
  statements with the measurability hypothesis replaced by `Measurable A`.

## Implementation notes

The exponent is stated for orbit classes through `HasFlowExponent`, not as the norm growth of a
`FlowCocycle` over `SuspensionSpace`: the matrix cover cocycle does not descend to the quotient
(only its scalar growth rate is orbit-invariant).
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal Matrix.Norms.L2Operator

namespace ErgodicTheory

variable {X : Type*} [MeasurableSpace X] {d : ℕ} (A : X → Matrix (Fin d) (Fin d) ℝ)
  (T : X ≃ᵐ X) {τ : X → ℝ} (hτ : Measurable τ) {c C : ℝ}

section MeasurableExponentSet

variable {μ : Measure X} [SFinite μ] {lam : ℝ}

include hτ in
omit [SFinite μ] in
/-- **Space-level special-flow Lyapunov exponent.** Under a bounded roof `c ≤ τ ≤ C`
(`0 < c`), positive integral `0 < ∫τ`, measurability `hPmeas` of the base exponent set, and the
base-a.e. Birkhoff limits (discrete growth rate `→ λ_base`, roof average `→ ∫τ`), for
`μ̂ = suspensionMeasure`-almost every orbit class `q`, `HasFlowExponent q (λ_base / ∫τ)`.

`HasFlowExponent` is existential over representatives: *some* representative of `q` realises
`λ_base / ∫τ`. The proof applies `ae_suspensionMeasure_hasFlowExponent_of_measurableSet_image` with
the quotient-image
measurability supplied by `measurableSet_suspensionMk_exponent_image`. -/
theorem ae_suspensionMeasure_hasFlowExponent_of_measurableSet (hc : ∀ x, c ≤ τ x) (hcpos : 0 < c)
    (hC : ∀ x, τ x ≤ C)
    (hPmeas : MeasurableSet
      {x : X | Tendsto (fun t : ℝ => Real.log ‖coverCocycle A T hτ hc hcpos (x, 0) t‖ / t)
        atTop (𝓝 (lam / ∫ y, τ y ∂μ))})
    (hgrow : ∀ᵐ x ∂μ,
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * Real.log ‖cocycle A (⇑T) n x‖) atTop (𝓝 lam))
    (hroof : ∀ᵐ x ∂μ,
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * roofSum T hτ (n : ℤ) x) atTop (𝓝 (∫ y, τ y ∂μ)))
    (hτ_pos : 0 < ∫ y, τ y ∂μ) :
    ∀ᵐ q ∂suspensionMeasure T hτ μ,
      HasFlowExponent A T hτ hc hcpos q (lam / ∫ y, τ y ∂μ) :=
  ae_suspensionMeasure_hasFlowExponent_of_measurableSet_image A T hτ hc hcpos hC hPmeas
    (measurableSet_suspensionMk_exponent_image A T hτ μ hc hcpos hPmeas)
    hgrow hroof hτ_pos

include hτ in
/-- For `μ̂`-almost every orbit class `q ∈ SuspensionSpace`, `q` lies on the
`suspensionFlow`-orbit of a base cross-section point and carries the flow exponent `λ_base / ∫τ`:
there are `x : X` and `s : ℝ` with

`q = suspensionFlow hT hc hcpos s (suspensionSection x)`  and  `HasFlowExponent q (λ_base / ∫τ)`.

The representative `(x, s)` from `ae_suspensionMeasure_hasFlowExponent_of_measurableSet` is
rewritten
as `ζ_s (suspensionSection x)` by `suspensionFlowMap_section`. -/
theorem ae_suspensionMeasure_hasFlowExponent_flowOrbit (hT : MeasurePreserving T μ μ)
    (hc : ∀ x, c ≤ τ x) (hcpos : 0 < c) (hC : ∀ x, τ x ≤ C)
    (hPmeas : MeasurableSet
      {x : X | Tendsto (fun t : ℝ => Real.log ‖coverCocycle A T hτ hc hcpos (x, 0) t‖ / t)
        atTop (𝓝 (lam / ∫ y, τ y ∂μ))})
    (hgrow : ∀ᵐ x ∂μ,
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * Real.log ‖cocycle A (⇑T) n x‖) atTop (𝓝 lam))
    (hroof : ∀ᵐ x ∂μ,
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * roofSum T hτ (n : ℤ) x) atTop (𝓝 (∫ y, τ y ∂μ)))
    (hτ_pos : 0 < ∫ y, τ y ∂μ) :
    ∀ᵐ q ∂suspensionMeasure T hτ μ, ∃ (x : X) (s : ℝ),
      q = suspensionFlow T hτ hT hc hcpos s (suspensionSection T hτ x) ∧
        HasFlowExponent A T hτ hc hcpos q (lam / ∫ y, τ y ∂μ) := by
  have hae := ae_suspensionMeasure_hasFlowExponent_of_measurableSet A T hτ hc hcpos hC hPmeas
    hgrow hroof hτ_pos
  filter_upwards [hae] with q hq
  -- Unpack the `HasFlowExponent` witness `(x, s)` of `q` (keeping `hq` for the exponent field).
  obtain ⟨x, s, hmk, _⟩ := id hq
  refine ⟨x, s, ?_, hq⟩
  -- `suspensionFlow s (suspensionSection x) = ζ_s [x, 0] = [x, s] = q`.
  rw [show suspensionFlow T hτ hT hc hcpos s (suspensionSection T hτ x)
      = suspensionFlowMap T hτ s (suspensionSection T hτ x) from rfl,
    suspensionFlowMap_section T hτ s x, hmk]

end MeasurableExponentSet

end ErgodicTheory

/-!
## Measurability of the base exponent set from `Measurable A`

The hypothesis `hPmeas` (measurability of
`{x | Real.log ‖coverCocycle A T hτ hc hcpos (x, 0) t‖ / t → λ_base/∫τ}`) follows from
`hA : Measurable A` by `measurableSet_coverCocycle_exponent`
(`ErgodicTheory.Continuous.Suspension.Exponent.ExponentSet`), which rewrites the exponent set
pointwise as the discrete return-time exponent set and applies
`MeasureTheory.measurableSet_tendsto`.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal Matrix.Norms.L2Operator

namespace ErgodicTheory

variable {X : Type*} [MeasurableSpace X] {d : ℕ} (A : X → Matrix (Fin d) (Fin d) ℝ)
  (T : X ≃ᵐ X) {τ : X → ℝ} (hτ : Measurable τ) {c C : ℝ}

section MeasurableCocycle

variable {μ : Measure X} [SFinite μ] {lam : ℝ}

include hτ in
omit [SFinite μ] in
/-- **Space-level special-flow Lyapunov exponent.** Under a bounded roof `c ≤ τ ≤ C`
(`0 < c`), positive integral `0 < ∫τ`, a measurable generator `A`, and the base-a.e. Birkhoff
limits (discrete growth rate `→ λ_base`, roof average `→ ∫τ`), for `μ̂ = suspensionMeasure`-almost
every orbit class `q`, `HasFlowExponent q (λ_base / ∫τ)`.

This is `ae_suspensionMeasure_hasFlowExponent_of_measurableSet` with `hPmeas` supplied by
`measurableSet_coverCocycle_exponent`. -/
theorem ae_suspensionMeasure_hasFlowExponent_of_measurable (hA : Measurable A) (hc : ∀ x, c ≤ τ x)
    (hcpos : 0 < c) (hC : ∀ x, τ x ≤ C)
    (hgrow : ∀ᵐ x ∂μ,
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * Real.log ‖cocycle A (⇑T) n x‖) atTop (𝓝 lam))
    (hroof : ∀ᵐ x ∂μ,
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * roofSum T hτ (n : ℤ) x) atTop (𝓝 (∫ y, τ y ∂μ)))
    (hτ_pos : 0 < ∫ y, τ y ∂μ) :
    ∀ᵐ q ∂suspensionMeasure T hτ μ,
      HasFlowExponent A T hτ hc hcpos q (lam / ∫ y, τ y ∂μ) :=
  ae_suspensionMeasure_hasFlowExponent_of_measurableSet A T hτ hc hcpos hC
    (measurableSet_coverCocycle_exponent hA T hτ hc hcpos hC (lam / ∫ y, τ y ∂μ))
    hgrow hroof hτ_pos

include hτ in
/-- For a measurable generator `A` and `μ̂`-almost every orbit class `q ∈ SuspensionSpace`, `q`
lies on the `suspensionFlow`-orbit of a base cross-section point and carries the flow exponent
`λ_base / ∫τ`: there are `x : X` and `s : ℝ` with

`q = suspensionFlow hT hc hcpos s (suspensionSection x)`  and  `HasFlowExponent q (λ_base / ∫τ)`.

This is `ae_suspensionMeasure_hasFlowExponent_flowOrbit` with `hPmeas` supplied by
`measurableSet_coverCocycle_exponent`. -/
theorem ae_suspensionMeasure_hasFlowExponent_flowOrbit_of_measurable (hA : Measurable A)
    (hT : MeasurePreserving T μ μ) (hc : ∀ x, c ≤ τ x) (hcpos : 0 < c) (hC : ∀ x, τ x ≤ C)
    (hgrow : ∀ᵐ x ∂μ,
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * Real.log ‖cocycle A (⇑T) n x‖) atTop (𝓝 lam))
    (hroof : ∀ᵐ x ∂μ,
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * roofSum T hτ (n : ℤ) x) atTop (𝓝 (∫ y, τ y ∂μ)))
    (hτ_pos : 0 < ∫ y, τ y ∂μ) :
    ∀ᵐ q ∂suspensionMeasure T hτ μ, ∃ (x : X) (s : ℝ),
      q = suspensionFlow T hτ hT hc hcpos s (suspensionSection T hτ x) ∧
        HasFlowExponent A T hτ hc hcpos q (lam / ∫ y, τ y ∂μ) :=
  ae_suspensionMeasure_hasFlowExponent_flowOrbit A T hτ hT hc hcpos hC
    (measurableSet_coverCocycle_exponent hA T hτ hc hcpos hC (lam / ∫ y, τ y ∂μ))
    hgrow hroof hτ_pos

end MeasurableCocycle

end ErgodicTheory
