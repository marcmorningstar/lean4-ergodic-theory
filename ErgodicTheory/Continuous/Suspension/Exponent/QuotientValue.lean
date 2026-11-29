/-
Copyright (c) 2026 Marcel Morgenstern. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcel Morgenstern
-/
module

public import ErgodicTheory.Continuous.Suspension.Exponent.OnQuotient
public import ErgodicTheory.Continuous.Suspension.Disintegration

/-!
# The space-level special-flow Lyapunov exponent value `λ_base / ∫τ`

For the suspension space `SuspensionSpace T hτ` of the base map `T` under the roof `τ`, with
invariant probability measure `μ̂ = suspensionMeasure`, this module proves
`HasFlowExponent q (λ_base / ∫τ)` for `μ̂`-almost every orbit class `q`, where `λ_base` is the a.e.
growth rate of the base cocycle. This is the Lyapunov-exponent analogue of Abramov's entropy
formula `h(flow) = h(base)/∫τ` (L. M. Abramov, *On the entropy of a flow*, Dokl. Akad. Nauk SSSR
**128** (1959) 873–875), in the special-flow setting of Cornfeld–Fomin–Sinai, *Ergodic Theory*
(Springer 1982), Ch. 11; see also Bessa–Varandas.

The proof combines:

* the cross-section exponent `coverCocycle_tendsto_exponent_of_bddRoof`
  (`ErgodicTheory.Continuous.Suspension.Exponent.BoundedRoof`): for base-`μ`-a.e. `x`,
  `Real.log ‖coverCocycle (x, 0) t‖ / t → λ_base / ∫τ`;
* the transfer `ae_suspensionMeasure_section_exponent_set`
  (`ErgodicTheory.Continuous.Suspension.Disintegration`) from a base-a.e. set to a `μ̂`-a.e. set of
  orbit classes having a representative `(x, s)` whose first coordinate carries the section
  exponent;
* `tendsto_coverCocycle_exponent_of_section`: the growth rate at `(x, 0)` equals the growth rate
  at `(x, s)` for every height `s`, since `coverCocycle (x, s) t = coverCocycle (x, 0) (s + t)` and
  `(s + t) / t → 1`.

## Main results

* `ErgodicTheory.tendsto_coverCocycle_exponent_of_section`: if
  `Real.log ‖coverCocycle (x, 0) t‖ / t → L`, then `Real.log ‖coverCocycle (x, s) t‖ / t → L` for
  every height `s`.
* `ErgodicTheory.ae_suspensionMeasure_hasFlowExponent_of_measurableSet_image`: under a bounded roof
  `c ≤ τ ≤ C` with
  `0 < c`, positive integral `0 < ∫τ`, and the base-a.e. limits of the growth rate and the roof
  average, for `μ̂`-a.e. `q ∈ SuspensionSpace`, `HasFlowExponent q (λ_base / ∫τ)`.

## Implementation notes

`ae_suspensionMeasure_hasFlowExponent_of_measurableSet_image` takes the measurability `hmeas` of the
lifted exponent set
on the quotient as a hypothesis; it is supplied by `measurableSet_suspensionMk_exponent_image`
(`ErgodicTheory.Continuous.Suspension.Exponent.QuotientImage`). `HasFlowExponent` is existential
over representatives; see `ErgodicTheory.Continuous.Suspension.Exponent.QuotientFunction` for the
exponent as a function on the quotient.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal Matrix.Norms.L2Operator

namespace ErgodicTheory

variable {X : Type*} [MeasurableSpace X] {d : ℕ} (A : X → Matrix (Fin d) (Fin d) ℝ)
  (T : X ≃ᵐ X) {τ : X → ℝ} (hτ : Measurable τ) {c C : ℝ}

section HeightShift

/-- If `Real.log ‖coverCocycle (x, 0) t‖ / t → L`, then `Real.log ‖coverCocycle (x, s) t‖ / t → L`
for every height `s`.

Since `coverCocycle (x, s) t = coverCocycle (x, 0) (s + t)`, the height-`s` ratio at time `t` is
the section ratio at time `s + t` times `(s + t) / t = 1 + s / t → 1`. -/
theorem tendsto_coverCocycle_exponent_of_section (hc : ∀ x, c ≤ τ x) (hcpos : 0 < c) (x : X)
    (s : ℝ) {L : ℝ}
    (hL : Tendsto (fun t : ℝ => Real.log ‖coverCocycle A T hτ hc hcpos (x, 0) t‖ / t)
      atTop (𝓝 L)) :
    Tendsto (fun t : ℝ => Real.log ‖coverCocycle A T hτ hc hcpos (x, s) t‖ / t) atTop (𝓝 L) := by
  -- The section ratio at total time `s + t` tends to `L` (precompose with `t ↦ s + t → atTop`).
  have hshift : Tendsto
      (fun t : ℝ => Real.log ‖coverCocycle A T hτ hc hcpos (x, 0) (s + t)‖ / (s + t))
      atTop (𝓝 L) :=
    hL.comp (tendsto_atTop_add_const_left atTop s tendsto_id)
  -- The rescaling factor `(s + t) / t = 1 + s / t → 1`.
  have hzero : Tendsto (fun t : ℝ => s / t) atTop (𝓝 0) :=
    Tendsto.div_atTop tendsto_const_nhds tendsto_id
  have hrescale : Tendsto (fun t : ℝ => (s + t) / t) atTop (𝓝 1) := by
    have hsum : Tendsto (fun t : ℝ => s / t + 1) atTop (𝓝 (0 + 1)) :=
      hzero.add tendsto_const_nhds
    have hrw : (fun t : ℝ => (s + t) / t) =ᶠ[atTop] fun t : ℝ => s / t + 1 := by
      filter_upwards [eventually_ne_atTop (0 : ℝ)] with t ht
      field_simp
    rw [zero_add] at hsum
    exact hsum.congr' hrw.symm
  -- The product tends to `L · 1 = L`; identify it with the height-`s` ratio.
  have hprod : Tendsto
      (fun t : ℝ =>
        (Real.log ‖coverCocycle A T hτ hc hcpos (x, 0) (s + t)‖ / (s + t)) * ((s + t) / t))
      atTop (𝓝 (L * 1)) :=
    hshift.mul hrescale
  rw [mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ne_atTop (0 : ℝ),
    (tendsto_atTop_add_const_left atTop s tendsto_id).eventually_ne_atTop (0 : ℝ)]
    with t ht hst
  -- `coverCocycle (x, s) t = coverCocycle (x, 0) (s + t)`, then cancel the `(s + t)` factor.
  have hcc : coverCocycle A T hτ hc hcpos (x, s) t
      = coverCocycle A T hτ hc hcpos (x, 0) (s + t) := by
    simp only [coverCocycle, zero_add]
  rw [id] at hst
  rw [hcc]
  field_simp

end HeightShift

section SpaceExponentValue

variable {μ : Measure X} [SFinite μ] {lam : ℝ}

include hτ in
omit [SFinite μ] in
/-- **Space-level special-flow Lyapunov exponent.** Let `μ̂ = suspensionMeasure` on
`SuspensionSpace T hτ`. Assume a bounded roof `c ≤ τ ≤ C` (`0 < c`), `0 < ∫τ`, measurability
`hmeas` of the lifted exponent set on the quotient, and the base-a.e. limits of the discrete growth
rate (`→ λ_base`) and the roof average (`→ ∫τ`). Then
`∀ᵐ q ∂μ̂, HasFlowExponent q (λ_base / ∫τ)`.

`HasFlowExponent` is existential over representatives. The proof transfers
`coverCocycle_tendsto_exponent_of_bddRoof` by `ae_suspensionMeasure_section_exponent_set`, which
gives for `μ̂`-a.e. `q` a representative `(x, s)` with the section exponent at `(x, 0)`, and
applies `tendsto_coverCocycle_exponent_of_section`. -/
theorem ae_suspensionMeasure_hasFlowExponent_of_measurableSet_image (hc : ∀ x, c ≤ τ x)
    (hcpos : 0 < c)
    (hC : ∀ x, τ x ≤ C)
    (hPmeas : MeasurableSet
      {x : X | Tendsto (fun t : ℝ => Real.log ‖coverCocycle A T hτ hc hcpos (x, 0) t‖ / t)
        atTop (𝓝 (lam / ∫ y, τ y ∂μ))})
    (hmeas : MeasurableSet
      {q : SuspensionSpace T hτ | ∃ p : X × ℝ, suspensionMk T hτ p = q ∧
        Tendsto (fun t : ℝ => Real.log ‖coverCocycle A T hτ hc hcpos (p.1, 0) t‖ / t)
          atTop (𝓝 (lam / ∫ y, τ y ∂μ))})
    (hgrow : ∀ᵐ x ∂μ,
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * Real.log ‖cocycle A (⇑T) n x‖) atTop (𝓝 lam))
    (hroof : ∀ᵐ x ∂μ,
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * roofSum T hτ (n : ℤ) x) atTop (𝓝 (∫ y, τ y ∂μ)))
    (hτ_pos : 0 < ∫ y, τ y ∂μ) :
    ∀ᵐ q ∂suspensionMeasure T hτ μ,
      HasFlowExponent A T hτ hc hcpos q (lam / ∫ y, τ y ∂μ) := by
  -- The disintegration: for `μ̂`-a.e. `q`, a box representative carries the section exponent.
  have hset := ae_suspensionMeasure_section_exponent_set A T hτ hc hcpos hC hPmeas hmeas
    hgrow hroof hτ_pos
  filter_upwards [hset] with q hq
  obtain ⟨p, hpq, hpexp⟩ := hq
  -- The representative `(p.1, p.2) = p` of `q` is a `HasFlowExponent` witness: height-shift the
  -- section exponent at `(p.1, 0)` up to the cover-cocycle exponent at `p = (p.1, p.2)`.
  refine ⟨p.1, p.2, ?_, ?_⟩
  · rw [Prod.mk.eta]; exact hpq
  · exact tendsto_coverCocycle_exponent_of_section A T hτ hc hcpos p.1 p.2 hpexp

end SpaceExponentValue

end ErgodicTheory
