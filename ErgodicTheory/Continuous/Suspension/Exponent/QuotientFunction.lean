/-
Copyright (c) 2026 Marcel Morgenstern. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcel Morgenstern
-/
module

public import ErgodicTheory.Continuous.Suspension.Exponent.OnQuotient
public import ErgodicTheory.Continuous.Suspension.Exponent.SpaceLevel
public import ErgodicTheory.Cocycle.FurstenbergKesten

/-!
# The flow exponent as a function on the suspension quotient

This module extends the invariance of the growth rate `lim (1/t) log ‖coverCocycle p t‖` from
forward orbit steps (`ErgodicTheory.Continuous.Suspension.Exponent.OnQuotient`) to arbitrary orbit
steps, and defines the flow exponent as a function `flowExponentAt : SuspensionSpace T hτ → ℝ`.

Orbit equivalence in `SuspensionSpace` unfolds to some `m : ℤ` with
`suspensionAct m (x₂, s₂) = (x₁, s₁)`. For `0 ≤ m`, `tendsto_exponent_iff_of_orbitRel` applies
`tendsto_exponent_iff_of_suspensionAct` at `(x₂, s₂)`; for `m ≤ 0` it applies it to
`suspensionAct (-m) (x₁, s₁) = (x₂, s₂)` at `(x₁, s₁)`. The hypothesis `∀ x, (A x).det ≠ 0`
supplies the invertibility and positivity side conditions at both representatives
(`coverCocycle_norm_pos`).

`flowExponentAt` is the `Quotient.lift` of `repExponent`, the limit of the growth rate at a
representative, with value `0` when the limit does not exist.

## Main definitions

* `ErgodicTheory.repExponent`: the growth rate `p ↦ lim (1/t) log ‖coverCocycle p t‖` at a
  representative (`0` if the limit does not exist).
* `ErgodicTheory.flowExponentAt`: the flow exponent `SuspensionSpace T hτ → ℝ`, the
  `Quotient.lift` of `repExponent`, defined when `A x` is invertible for all `x`.

## Main results

* `ErgodicTheory.tendsto_exponent_iff_of_orbitRel`: for any `m : ℤ` connecting two cover points,
  the growth rates at the two points converge to the same limits.
* `ErgodicTheory.flowExponentAt_eq_of_hasFlowExponent`: `flowExponentAt q = L` whenever
  `HasFlowExponent q L`.
* `ErgodicTheory.ae_flowExponentAt_eq_base_div_roof`: for `suspensionMeasure`-almost every orbit
  class `q`, `flowExponentAt q = λ_base / ∫τ`.

## Implementation notes

`repExponent` is defined by `dite` and `Exists.choose` rather than `limUnder`, because its value
off the convergence locus must be the same for all representatives of a class.

## References

* I. P. Cornfeld, S. V. Fomin, Ya. G. Sinai, *Ergodic Theory*, Springer 1982, Ch. 11.
* M. Bessa, P. Varandas (Lyapunov exponents of suspension flows).
* L. M. Abramov, *On the entropy of a flow*, Dokl. Akad. Nauk SSSR **128** (1959) 873–875.
-/

@[expose] public section

open Filter Topology MeasureTheory
open scoped ENNReal Matrix.Norms.L2Operator

namespace ErgodicTheory

section Quotient

variable {X : Type*} [MeasurableSpace X] {d : ℕ} (A : X → Matrix (Fin d) (Fin d) ℝ)
  (T : X ≃ᵐ X) {τ : X → ℝ} (hτ : Measurable τ) {c C : ℝ}

/-- If `A x` is invertible for every `x`, then `0 < ‖coverCocycle p t‖` for every cover point `p`
and flow time `t`: the cover cocycle is an iterate `cocycle A T (lapCount …) p.1` of the base
cocycle, whose norm is positive by `norm_cocycle_pos`. -/
theorem coverCocycle_norm_pos [NeZero d] (hA : ∀ x, (A x).det ≠ 0) (hc : ∀ x, c ≤ τ x)
    (hcpos : 0 < c) (p : X × ℝ) (t : ℝ) :
    0 < ‖coverCocycle A T hτ hc hcpos p t‖ := by
  have hrw : coverCocycle A T hτ hc hcpos p t
      = cocycle A (⇑T) (lapCount T hτ hc hcpos (p.2 + t) p.1) p.1 := by
    simp only [coverCocycle, flowCocycleSection, suspensionCocycleReturn_returnTime]
  rw [hrw]; exact norm_cocycle_pos hA _ _

/-- Eventually as `t → ∞`, `returnTime T hτ n x ≤ s + t`. This is the side condition `hret` of
`tendsto_exponent_iff_of_suspensionAct`. -/
theorem eventually_returnTime_le (n : ℕ) (x : X) (s : ℝ) :
    ∀ᶠ t : ℝ in atTop, returnTime T hτ n x ≤ s + t := by
  filter_upwards [eventually_ge_atTop (returnTime T hτ n x - s)] with t ht
  linarith

/-- If `suspensionAct T hτ m (x₂, s₂) = (x₁, s₁)` for some `m : ℤ` and `A x` is invertible for all
`x`, then the growth rates at `(x₁, s₁)` and at `(x₂, s₂)` converge to the same limits. For
`0 ≤ m` this is `tendsto_exponent_iff_of_suspensionAct` at `(x₂, s₂)`; for `m ≤ 0` it is the same
lemma applied to `suspensionAct T hτ (-m) (x₁, s₁) = (x₂, s₂)`. The side conditions follow from
`coverCocycle_norm_pos`. -/
theorem tendsto_exponent_iff_of_orbitRel [NeZero d] (hA : ∀ x, (A x).det ≠ 0)
    (hc : ∀ x, c ≤ τ x) (hcpos : 0 < c) (m : ℤ) (x₁ x₂ : X) (s₁ s₂ : ℝ)
    (hm : suspensionAct T hτ m (x₂, s₂) = (x₁, s₁)) {L : ℝ} :
    Tendsto (fun t : ℝ => Real.log ‖coverCocycle A T hτ hc hcpos (x₁, s₁) t‖ / t) atTop (𝓝 L)
      ↔ Tendsto (fun t : ℝ => Real.log ‖coverCocycle A T hτ hc hcpos (x₂, s₂) t‖ / t)
        atTop (𝓝 L) := by
  have hpos : ∀ (p : X × ℝ) (t : ℝ), 0 < ‖coverCocycle A T hτ hc hcpos p t‖ :=
    fun p t => coverCocycle_norm_pos A T hτ hA hc hcpos p t
  rcases le_total 0 m with hmpos | hmneg
  · -- `0 ≤ m`: apply the forward iff at base `(x₂, s₂)`.
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, (n : ℤ) = m := ⟨m.toNat, Int.toNat_of_nonneg hmpos⟩
    have hU : IsUnit (cocycle A (⇑T) n x₂).det := (det_cocycle_ne_zero hA n x₂).isUnit
    have hret : ∀ᶠ t : ℝ in atTop, returnTime T hτ n x₂ ≤ s₂ + t :=
      eventually_returnTime_le T hτ n x₂ s₂
    have hp : ∀ᶠ t : ℝ in atTop, 0 < ‖coverCocycle A T hτ hc hcpos (x₂, s₂) t‖ :=
      Eventually.of_forall (hpos (x₂, s₂))
    have hq : ∀ᶠ t : ℝ in atTop,
        0 < ‖coverCocycle A T hτ hc hcpos (suspensionAct T hτ (n : ℤ) (x₂, s₂)) t‖ :=
      Eventually.of_forall (hpos (suspensionAct T hτ (n : ℤ) (x₂, s₂)))
    have hiff :=
      tendsto_exponent_iff_of_suspensionAct A T hτ hc hcpos n x₂ s₂ hU hret hp hq (L := L)
    rw [hm] at hiff
    exact hiff.symm
  · -- `m ≤ 0`: invert the connection and apply the forward iff at base `(x₁, s₁)`.
    have hm2 : suspensionAct T hτ (-m) (x₁, s₁) = (x₂, s₂) := by
      rw [← hm, ← suspensionAct_add, neg_add_cancel, suspensionAct_zero]
    obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = -m := ⟨(-m).toNat, Int.toNat_of_nonneg (by linarith)⟩
    rw [← hn] at hm2
    have hU : IsUnit (cocycle A (⇑T) n x₁).det := (det_cocycle_ne_zero hA n x₁).isUnit
    have hret : ∀ᶠ t : ℝ in atTop, returnTime T hτ n x₁ ≤ s₁ + t :=
      eventually_returnTime_le T hτ n x₁ s₁
    have hp : ∀ᶠ t : ℝ in atTop, 0 < ‖coverCocycle A T hτ hc hcpos (x₁, s₁) t‖ :=
      Eventually.of_forall (hpos (x₁, s₁))
    have hq : ∀ᶠ t : ℝ in atTop,
        0 < ‖coverCocycle A T hτ hc hcpos (suspensionAct T hτ (n : ℤ) (x₁, s₁)) t‖ :=
      Eventually.of_forall (hpos (suspensionAct T hτ (n : ℤ) (x₁, s₁)))
    have hiff :=
      tendsto_exponent_iff_of_suspensionAct A T hτ hc hcpos n x₁ s₁ hU hret hp hq (L := L)
    rw [hm2] at hiff
    exact hiff

open Classical in
/-- The growth rate `lim (1/t) log ‖coverCocycle p t‖` at a cover point `p`, or `0` if the limit
does not exist. -/
noncomputable def repExponent (hc : ∀ x, c ≤ τ x) (hcpos : 0 < c) (p : X × ℝ) : ℝ :=
  if h : ∃ L, Tendsto (fun t : ℝ => Real.log ‖coverCocycle A T hτ hc hcpos p t‖ / t) atTop (𝓝 L)
  then h.choose else 0

/-- The flow exponent on the suspension quotient: the `Quotient.lift` of `repExponent` to a
function `SuspensionSpace T hτ → ℝ`. It is well defined by `tendsto_exponent_iff_of_orbitRel` and
`tendsto_nhds_unique`, using that `A x` is invertible for all `x`. -/
noncomputable def flowExponentAt [NeZero d] (hA : ∀ x, (A x).det ≠ 0)
    (hc : ∀ x, c ≤ τ x) (hcpos : 0 < c) : SuspensionSpace T hτ → ℝ :=
  letI := suspensionAddAction T hτ
  Quotient.lift (repExponent A T hτ hc hcpos) (fun a b hab => by
    obtain ⟨ax, as⟩ := a
    obtain ⟨bx, bs⟩ := b
    change (ax, as) ∈ AddAction.orbit ℤ (bx, bs) at hab
    rw [AddAction.mem_orbit_iff] at hab
    obtain ⟨m, hm⟩ := hab
    have hm' : suspensionAct T hτ m (bx, bs) = (ax, as) := hm
    have hiff : ∀ L : ℝ,
        Tendsto (fun t : ℝ => Real.log ‖coverCocycle A T hτ hc hcpos (ax, as) t‖ / t)
            atTop (𝓝 L) ↔
          Tendsto (fun t : ℝ => Real.log ‖coverCocycle A T hτ hc hcpos (bx, bs) t‖ / t)
            atTop (𝓝 L) :=
      fun L => tendsto_exponent_iff_of_orbitRel A T hτ hA hc hcpos m ax bx as bs hm' (L := L)
    by_cases h₁ : ∃ L, Tendsto
        (fun t : ℝ => Real.log ‖coverCocycle A T hτ hc hcpos (ax, as) t‖ / t) atTop (𝓝 L)
    · have h₂ : ∃ L, Tendsto
          (fun t : ℝ => Real.log ‖coverCocycle A T hτ hc hcpos (bx, bs) t‖ / t) atTop (𝓝 L) := by
        obtain ⟨L, hL⟩ := h₁; exact ⟨L, (hiff L).mp hL⟩
      simp only [repExponent, dite_eq_left h₁, dite_eq_left h₂]
      exact tendsto_nhds_unique ((hiff h₁.choose).mp h₁.choose_spec) h₂.choose_spec
    · have h₂ : ¬ ∃ L, Tendsto
          (fun t : ℝ => Real.log ‖coverCocycle A T hτ hc hcpos (bx, bs) t‖ / t) atTop (𝓝 L) := by
        rintro ⟨L, hL⟩; exact h₁ ⟨L, (hiff L).mpr hL⟩
      simp only [repExponent, dite_eq_right h₁, dite_eq_right h₂])

@[simp] theorem flowExponentAt_mk [NeZero d] (hA : ∀ x, (A x).det ≠ 0)
    (hc : ∀ x, c ≤ τ x) (hcpos : 0 < c) (p : X × ℝ) :
    flowExponentAt A T hτ hA hc hcpos (suspensionMk T hτ p) = repExponent A T hτ hc hcpos p :=
  rfl

/-- If the cover-cocycle growth rate at `p` converges to `L`, then `flowExponentAt` of the orbit
class of `p` is `L`. -/
theorem flowExponentAt_eq_of_tendsto [NeZero d] (hA : ∀ x, (A x).det ≠ 0)
    (hc : ∀ x, c ≤ τ x) (hcpos : 0 < c) (p : X × ℝ) {L : ℝ}
    (hL : Tendsto (fun t : ℝ => Real.log ‖coverCocycle A T hτ hc hcpos p t‖ / t) atTop (𝓝 L)) :
    flowExponentAt A T hτ hA hc hcpos (suspensionMk T hτ p) = L := by
  rw [flowExponentAt_mk]
  have hex : ∃ L', Tendsto
      (fun t : ℝ => Real.log ‖coverCocycle A T hτ hc hcpos p t‖ / t) atTop (𝓝 L') := ⟨L, hL⟩
  simp only [repExponent, dite_eq_left hex]
  exact tendsto_nhds_unique hex.choose_spec hL

/-- If `HasFlowExponent q L`, then `flowExponentAt q = L`. -/
theorem flowExponentAt_eq_of_hasFlowExponent [NeZero d] (hA : ∀ x, (A x).det ≠ 0)
    (hc : ∀ x, c ≤ τ x) (hcpos : 0 < c) {q : SuspensionSpace T hτ} {L : ℝ}
    (hq : HasFlowExponent A T hτ hc hcpos q L) :
    flowExponentAt A T hτ hA hc hcpos q = L := by
  obtain ⟨x, s, hmk, hL⟩ := hq
  rw [← hmk]
  exact flowExponentAt_eq_of_tendsto A T hτ hA hc hcpos (x, s) hL

section FlowExponentFunction

variable {μ : Measure X} [SFinite μ] {lam : ℝ}

include hτ in
omit [SFinite μ] in
/-- **Special-flow Lyapunov exponent on the quotient.** Under a bounded roof `c ≤ τ ≤ C`
(`0 < c`), positive integral `0 < ∫τ`, a measurable generator `A` with `(A x).det ≠ 0` for all `x`,
and the base-a.e. Birkhoff limits (discrete growth rate `→ λ_base`, roof average `→ ∫τ`), for
`suspensionMeasure`-almost every orbit class `q`, `flowExponentAt q = λ_base / ∫τ`:
`∀ᵐ q ∂suspensionMeasure T hτ μ, flowExponentAt q = λ_base / ∫τ`.

This follows from `ae_suspensionMeasure_hasFlowExponent_of_measurable` and
`flowExponentAt_eq_of_hasFlowExponent`. -/
theorem ae_flowExponentAt_eq_base_div_roof [NeZero d] (hAdet : ∀ x, (A x).det ≠ 0)
    (hA : Measurable A) (hc : ∀ x, c ≤ τ x) (hcpos : 0 < c) (hC : ∀ x, τ x ≤ C)
    (hgrow : ∀ᵐ x ∂μ,
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * Real.log ‖cocycle A (⇑T) n x‖) atTop (𝓝 lam))
    (hroof : ∀ᵐ x ∂μ,
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * roofSum T hτ (n : ℤ) x) atTop (𝓝 (∫ y, τ y ∂μ)))
    (hτ_pos : 0 < ∫ y, τ y ∂μ) :
    ∀ᵐ q ∂suspensionMeasure T hτ μ,
      flowExponentAt A T hτ hAdet hc hcpos q = lam / ∫ y, τ y ∂μ := by
  filter_upwards [ae_suspensionMeasure_hasFlowExponent_of_measurable A T hτ hA hc hcpos hC
    hgrow hroof hτ_pos] with q hq
  exact flowExponentAt_eq_of_hasFlowExponent A T hτ hAdet hc hcpos hq

end FlowExponentFunction

end Quotient

end ErgodicTheory
