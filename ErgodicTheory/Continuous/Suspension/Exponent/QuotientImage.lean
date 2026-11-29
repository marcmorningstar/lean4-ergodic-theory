/-
Copyright (c) 2026 Marcel Morgenstern. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcel Morgenstern
-/
module

public import ErgodicTheory.Continuous.Suspension.Exponent.QuotientValue

/-!
# Measurability of quotient images in the suspension space

This module proves that the image under the quotient projection `suspensionMk` of a measurable set
in `X × ℝ` is measurable in `SuspensionSpace T hτ`. In particular it supplies the hypothesis
`hmeas` of `ErgodicTheory.ae_suspensionMeasure_hasFlowExponent_of_measurableSet_image`
(`ErgodicTheory.Continuous.Suspension.Exponent.QuotientValue`). See Cornfeld–Fomin–Sinai,
*Ergodic Theory* (Springer 1982), Ch. 11, for special flows.

A set `U` in the orbit quotient is measurable iff `suspensionMk ⁻¹' U` is measurable
(`measurableSet_quotient`). For `U = suspensionMk '' S` the preimage is the orbit saturation

`suspensionMk ⁻¹' (suspensionMk '' S) = ⋃ n : ℤ, suspensionAct T hτ n '' S`

(`AddAction.quotient_preimage_image_eq_union_add`), a countable union. Each translate is measurable
because `suspensionAct n` is a measurable equivalence (`suspensionActEquiv`, with inverse
`suspensionAct (-n)`).

## Main results

* `ErgodicTheory.suspensionActEquiv`: the suspension action `suspensionAct T hτ n` as a
  `MeasurableEquiv` of `X × ℝ`, with inverse `suspensionAct T hτ (-n)`.
* `ErgodicTheory.measurableSet_suspensionAct_image`: `S` measurable ⇒ `suspensionAct T hτ n '' S`
  measurable.
* `ErgodicTheory.preimage_image_suspensionMk`: the orbit-saturation identity
  `suspensionMk ⁻¹' (suspensionMk '' S) = ⋃ n : ℤ, suspensionAct T hτ n '' S`.
* `ErgodicTheory.measurableSet_suspensionMk_image`: `S` measurable ⇒ `suspensionMk T hτ '' S`
  measurable.
* `ErgodicTheory.measurableSet_suspensionMk_exponent_image`: the lifted exponent set of
  `ae_suspensionMeasure_hasFlowExponent_of_measurableSet_image` is measurable if the base exponent
  set is.
-/

@[expose] public section

open MeasureTheory Set
open scoped Matrix.Norms.L2Operator

namespace ErgodicTheory

variable {X : Type*} [MeasurableSpace X]

section ActEquiv

variable (T : X ≃ᵐ X) {τ : X → ℝ} (hτ : Measurable τ)

/-- The suspension action `suspensionAct T hτ n` as a measurable equivalence of `X × ℝ`, with
inverse `suspensionAct T hτ (-n)` (by `suspensionAct_add` and `suspensionAct_zero`). -/
noncomputable def suspensionActEquiv (n : ℤ) : (X × ℝ) ≃ᵐ (X × ℝ) where
  toFun := suspensionAct T hτ n
  invFun := suspensionAct T hτ (-n)
  left_inv p := by
    rw [← suspensionAct_add, neg_add_cancel, suspensionAct_zero]
  right_inv p := by
    rw [← suspensionAct_add, add_neg_cancel, suspensionAct_zero]
  measurable_toFun := measurable_suspensionAct T hτ n
  measurable_invFun := measurable_suspensionAct T hτ (-n)

@[simp] theorem suspensionActEquiv_apply (n : ℤ) (p : X × ℝ) :
    suspensionActEquiv T hτ n p = suspensionAct T hτ n p := rfl

include hτ in
/-- The image of a measurable set under the suspension action `suspensionAct T hτ n` is measurable:
`suspensionAct n` is a measurable equivalence (`suspensionActEquiv`), hence a measurable embedding,
so it preserves measurability of images. -/
theorem measurableSet_suspensionAct_image (n : ℤ) {S : Set (X × ℝ)} (hS : MeasurableSet S) :
    MeasurableSet (suspensionAct T hτ n '' S) := by
  have himg : suspensionAct T hτ n '' S = suspensionActEquiv T hτ n '' S := rfl
  rw [himg]
  exact (suspensionActEquiv T hτ n).measurableEmbedding.measurableSet_image.mpr hS

end ActEquiv

section QuotientImage

variable (T : X ≃ᵐ X) {τ : X → ℝ} (hτ : Measurable τ)

/-- **Orbit-saturation identity.** The preimage under `suspensionMk` of `suspensionMk '' S` is the
union of the translates `suspensionAct T hτ n '' S` over `n : ℤ`. This is
`AddAction.quotient_preimage_image_eq_union_add` for the suspension orbit relation. -/
theorem preimage_image_suspensionMk (S : Set (X × ℝ)) :
    suspensionMk T hτ ⁻¹' (suspensionMk T hτ '' S) = ⋃ n : ℤ, suspensionAct T hτ n '' S := by
  let := suspensionAddAction T hτ
  have hsat := AddAction.quotient_preimage_image_eq_union_add (G := ℤ) (α := X × ℝ) S
  -- `(n +ᵥ ·) = suspensionAct n` as functions, rewrite the saturation union into `suspensionAct`.
  have hact : ∀ n : ℤ, (fun p : X × ℝ => n +ᵥ p) = suspensionAct T hτ n := fun n =>
    funext fun p => suspension_vadd_eq_act T hτ n p
  simp only [hact] at hsat
  -- `suspensionMk = Quotient.mk'` for the suspension orbit relation, so the LHS matches `hsat`.
  exact hsat

include hτ in
/-- The image under `suspensionMk` of a measurable set `S` in `X × ℝ` is measurable in the
suspension space. Its preimage is the countable union `⋃ n : ℤ, suspensionAct n '' S`
(`preimage_image_suspensionMk`) of measurable sets (`measurableSet_suspensionAct_image`). -/
theorem measurableSet_suspensionMk_image {S : Set (X × ℝ)} (hS : MeasurableSet S) :
    MeasurableSet (suspensionMk T hτ '' S) := by
  let := suspensionAddAction T hτ
  -- A quotient set is measurable iff its `suspensionMk`-preimage is (coinduced structure).
  refine measurableSet_quotient (s := AddAction.orbitRel ℤ (X × ℝ))
    (t := suspensionMk T hτ '' S) |>.mpr ?_
  -- `Quotient.mk'' = suspensionMk`, so the preimage is the orbit-saturation: a countable union
  -- of measurable translates.
  have hpre : suspensionMk T hτ ⁻¹' (suspensionMk T hτ '' S)
      = ⋃ n : ℤ, suspensionAct T hτ n '' S := preimage_image_suspensionMk T hτ S
  change MeasurableSet (suspensionMk T hτ ⁻¹' (suspensionMk T hτ '' S))
  rw [hpre]
  exact MeasurableSet.iUnion fun n => measurableSet_suspensionAct_image T hτ n hS

end QuotientImage

section ExponentImage

variable {d : ℕ} (A : X → Matrix (Fin d) (Fin d) ℝ) (T : X ≃ᵐ X) {τ : X → ℝ}
  (hτ : Measurable τ) {c : ℝ} (μ : Measure X) {lam : ℝ}

open Filter Topology in
include hτ in
/-- The lifted exponent set of `ae_suspensionMeasure_hasFlowExponent_of_measurableSet_image`,

`{q | ∃ p, suspensionMk p = q ∧ <section exponent at p.1>}`,

is measurable if the base exponent set is (`hPmeas`). It is the image under `suspensionMk` of the
cylinder `Prod.fst ⁻¹'` (base exponent set), which is measurable by
`measurableSet_suspensionMk_image`. -/
theorem measurableSet_suspensionMk_exponent_image (hc : ∀ x, c ≤ τ x) (hcpos : 0 < c)
    (hPmeas : MeasurableSet
      {x : X | Tendsto (fun t : ℝ => Real.log ‖coverCocycle A T hτ hc hcpos (x, 0) t‖ / t)
        atTop (𝓝 (lam / ∫ y, τ y ∂μ))}) :
    MeasurableSet
      {q : SuspensionSpace T hτ | ∃ p : X × ℝ, suspensionMk T hτ p = q ∧
        Tendsto (fun t : ℝ => Real.log ‖coverCocycle A T hτ hc hcpos (p.1, 0) t‖ / t)
          atTop (𝓝 (lam / ∫ y, τ y ∂μ))} := by
  -- The base set, as a subset of `X × ℝ`: the section exponent depends only on the first
  -- coordinate, so it is the preimage of the base exponent set under `Prod.fst`.
  set P : Set X :=
    {x : X | Tendsto (fun t : ℝ => Real.log ‖coverCocycle A T hτ hc hcpos (x, 0) t‖ / t)
      atTop (𝓝 (lam / ∫ y, τ y ∂μ))} with hP
  have hbase : MeasurableSet (Prod.fst ⁻¹' P : Set (X × ℝ)) :=
    measurable_fst hPmeas
  -- The lifted quotient set is the image of that base cylinder under `suspensionMk`.
  have himg : {q : SuspensionSpace T hτ | ∃ p : X × ℝ, suspensionMk T hτ p = q ∧
      Tendsto (fun t : ℝ => Real.log ‖coverCocycle A T hτ hc hcpos (p.1, 0) t‖ / t)
        atTop (𝓝 (lam / ∫ y, τ y ∂μ))}
      = suspensionMk T hτ '' (Prod.fst ⁻¹' P) := by
    ext q
    constructor
    · rintro ⟨p, hpq, hp⟩
      exact ⟨p, hp, hpq⟩
    · rintro ⟨p, hp, hpq⟩
      exact ⟨p, hpq, hp⟩
  rw [himg]
  exact measurableSet_suspensionMk_image T hτ hbase

end ExponentImage

end ErgodicTheory
