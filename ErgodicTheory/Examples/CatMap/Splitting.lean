/-
Copyright (c) 2026 Marcel Morgenstern. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcel Morgenstern
-/
module

public import ErgodicTheory.Examples.CatMap.DerivativeCocycle
public import ErgodicTheory.TwoSided.SplittingAngle
public import ErgodicTheory.Lyapunov.Extensions.Restriction

/-!
# The two-sided Oseledets theorems over the cat map

The Arnold cat map, packaged as the measurable equivalence `catTorusEquiv : 𝕋² ≃ᵐ 𝕋²`, is an
invertible ergodic system for Haar measure, and the constant cocycle `catℝ = !![2,1;1,1]` over it
satisfies the standing hypotheses of the two-sided theorems. This module records the resulting
instances.

## Main results

* `ErgodicTheory.CatMapToral.ergodic_catTorusEquiv` — `catTorusEquiv` is ergodic for Haar measure.
* `ErgodicTheory.CatMapToral.catTorus_oseledets_splitting_angle` — the conclusion of
  `ErgodicTheory.oseledets_splitting_angle` for the constant cocycle `catℝ` over `catTorusEquiv`.
* `ErgodicTheory.CatMapToral.catTorus_restricted_strict_filtration` — the conclusion of
  `ErgodicTheory.restricted_strict_filtration` for the invariant subbundle `𝕋² × ℝ²` of the same
  cocycle.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator

/-- The circle measure normalised to total mass `1` (`AddCircle.haarAddCircle`), as in
`ErgodicTheory/Examples/CatMap/Toral.lean`, so that `volume : Measure T2` is the product Haar
probability measure for which `ergodic_catTorus` is stated. -/
noncomputable local instance instMeasureSpaceUnitAddCircleSplitting :
    MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance instIsAddHaarMeasureUnitAddCircleSplitting :
    Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

local instance instIsProbabilityMeasureUnitAddCircleSplitting :
    IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

namespace ErgodicTheory.CatMapToral

/-- The cat map, packaged as the measurable equivalence `catTorusEquiv`, is ergodic for Haar
measure. -/
theorem ergodic_catTorusEquiv : Ergodic catTorusEquiv (volume : Measure T2) := by
  have h : ⇑catTorusEquiv = catTorus := funext catTorusEquiv_apply
  rw [h]
  exact ergodic_catTorus

/-- **The two-sided Oseledets splitting with sub-exponential angles for the cat map.** The
constant cocycle `catℝ` over the invertible ergodic base `catTorusEquiv` satisfies the
hypotheses of `oseledets_splitting_angle`, so it has a measurable equivariant splitting with
two-sided exact growth rates and sub-exponential angles. -/
theorem catTorus_oseledets_splitting_angle :
    ∃ (k : ℕ) (lam : Fin k → ℝ)
      (E : Fin k → T2 → Submodule ℝ (EuclideanSpace ℝ (Fin 2))),
      StrictAnti lam ∧
      (∀ i, MeasurableSubspace fun x => E i x) ∧
      (∀ᵐ x ∂(volume : Measure T2),
        DirectSum.IsInternal (fun i => E i x) ∧
        (∀ i, E i x ≠ ⊥) ∧
        (∀ i, Submodule.map (Matrix.toEuclideanCLM (𝕜 := ℝ) catℝ).toLinearMap (E i x)
          = E i (catTorusEquiv x)) ∧
        (∀ i, ∀ v ∈ E i x, v ≠ 0 →
          Tendsto
            (fun n : ℕ => (n : ℝ)⁻¹ *
              Real.log ‖Matrix.toEuclideanCLM (𝕜 := ℝ)
                (cocycle (fun _ => catℝ) catTorusEquiv n x) v‖)
            atTop (𝓝 (lam i)) ∧
          Tendsto
            (fun n : ℕ => (n : ℝ)⁻¹ *
              Real.log ‖Matrix.toEuclideanCLM (𝕜 := ℝ)
                (cocycle (fun _ => catℝ) catTorusEquiv n ((⇑catTorusEquiv.symm)^[n] x))⁻¹ v‖)
            atTop (𝓝 (-lam i)))) ∧
      ∀ I : Finset (Fin k), ∀ᵐ x ∂(volume : Measure T2),
        (I.Nonempty → 0 < sinMinAngle (⨆ i ∈ I, E i x) (⨆ j ∈ Iᶜ, E j x)) ∧
        Tendsto (fun n : ℕ => (n : ℝ)⁻¹ *
          Real.log (sinMinAngle (⨆ i ∈ I, E i ((⇑catTorusEquiv)^[n] x))
            (⨆ j ∈ Iᶜ, E j ((⇑catTorusEquiv)^[n] x))))
          atTop (𝓝 0) :=
  oseledets_splitting_angle ergodic_catTorusEquiv (fun _ => catℝ)
    (const_det_ne_zero catℝ_det_ne_zero) (const_measurable catℝ) (const_integrableLogNorm catℝ)
    (const_integrableLogNorm_inv catℝ)

/-- The whole bundle `x ↦ ℝ²` is an invariant subbundle of the constant cocycle `catℝ` over the
cat map. -/
noncomputable def catTorusTopSubbundle :
    InvariantSubbundle (volume : Measure T2) catTorus (fun _ => catℝ) where
  W := fun _ => ⊤
  meas := measurable_const
  invariant_ae := Eventually.of_forall fun _ => by
    rw [Submodule.map_top, LinearMap.range_eq_top]
    exact LinearMap.injective_iff_surjective.mp (injective_toEuclideanLin catℝ_det_ne_zero)

/-- **The restricted Oseledets filtration for the cat map**, for the invariant subbundle `ℝ²`:
the conclusion of `restricted_strict_filtration`. -/
theorem catTorus_restricted_strict_filtration :
    ∃ (k' : ℕ) (lam' : Fin k' → ℝ)
      (vprime : Fin (k' + 1) → T2 → Submodule ℝ (EuclideanSpace ℝ (Fin 2))),
      StrictAnti lam' ∧
      (∀ i, MeasurableSubspace fun x => vprime i x) ∧
      ∀ᵐ x ∂(volume : Measure T2),
        vprime 0 x = catTorusTopSubbundle.W x ∧ vprime (Fin.last k') x = ⊥ ∧
        (∀ i : Fin k', vprime i.succ x < vprime i.castSucc x) ∧
        (∀ i : Fin (k' + 1),
          Submodule.map (Matrix.toEuclideanCLM (𝕜 := ℝ) catℝ).toLinearMap (vprime i x)
            = vprime i (catTorus x)) ∧
        (∀ i : Fin k', ∀ v ∈ (vprime i.castSucc x : Set (EuclideanSpace ℝ (Fin 2))),
            v ∉ vprime i.succ x →
            Tendsto
              (fun n : ℕ => (n : ℝ)⁻¹ *
                Real.log ‖Matrix.toEuclideanCLM (𝕜 := ℝ)
                  (cocycle (fun _ => catℝ) catTorus n x) v‖)
              atTop (𝓝 (lam' i))) ∧
        (∀ i, vprime i x ≤ catTorusTopSubbundle.W x) :=
  restricted_strict_filtration ergodic_catTorus (const_det_ne_zero catℝ_det_ne_zero)
    (const_measurable catℝ) (const_integrableLogNorm catℝ) (const_integrableLogNorm_inv catℝ)
    catTorusTopSubbundle

end ErgodicTheory.CatMapToral
