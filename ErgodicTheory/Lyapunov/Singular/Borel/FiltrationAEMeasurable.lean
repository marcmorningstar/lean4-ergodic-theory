/-
Copyright (c) 2026 Marcel Morgenstern. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcel Morgenstern
-/
module

public import ErgodicTheory.Lyapunov.Singular.Borel.MeasurableProjection
public import ErgodicTheory.Lyapunov.Singular.Borel.LambdaBarEReal
public import ErgodicTheory.Lyapunov.Singular.Borel.StarProjectionPolar

/-!
# A.e.-measurable projectors from measurable graphs

For a subspace-valued family `V` over a standard Borel base with a measurable graph
`{(x, v) | v ∈ V x}`, this module shows that the orthogonal projector `x ↦ orthProjMatrix (V x)` is
`AEMeasurable` for every s-finite measure, via the universal measurability of analytic sets
(`MeasureTheory.AnalyticSet.nullMeasurableSet`, proved in
`ErgodicTheory.MeasureTheory.AnalyticUniversallyMeasurable`): the distance maps
`x ↦ infDist c (V x)` are `AEMeasurable`, and the polarisation identity
`ErgodicTheory.starProjection_apply_coord` writes each entry of the projector as a fixed real
combination of them. The `Measurable` version (compact sections, Novikov) is in
`ErgodicTheory.Lyapunov.Singular.Borel.Filtration`.

## Main results

* `ErgodicTheory.aemeasurable_orthProjMatrix_of_measurableGraph`: a measurable graph at a standard
  Borel base yields `AEMeasurable (fun x => orthProjMatrix (V x)) μ` for every s-finite `μ`.
-/

@[expose] public section

open Metric MeasureTheory Submodule Set

namespace ErgodicTheory

variable {X : Type*} [MeasurableSpace X] {d : ℕ}
variable {V : X → Submodule ℝ (EuclideanSpace ℝ (Fin d))}

/-! ### From a measurable graph to an a.e.-measurable projector -/

section AEMeasurableProjector

variable [TopologicalSpace X] [PolishSpace X] [BorelSpace X]

/-- **A measurable graph yields an a.e.-measurable projector.** Over a
standard Borel base `X` and for every measure `μ`, a measurable graph `{(x, v) | v ∈ V x}` makes
the orthogonal-projection matrix `x ↦ orthProjMatrix (V x)` `AEMeasurable`.

Each entry is a projected-basis coordinate (`ErgodicTheory.orthProjMatrix_apply`), which
the polarisation identity `starProjection_apply_coord` writes as a fixed real combination of the
`AEMeasurable` distance maps `x ↦ infDist c (V x)` (`aemeasurable_infDist_of_measurableGraph`);
`AEMeasurable` arithmetic and `aemeasurable_pi_iff` (Matrix carries the Pi structure) conclude.
This is the a.e. analogue of `ErgodicTheory.MeasurableSubspace`. -/
theorem aemeasurable_orthProjMatrix_of_measurableGraph (μ : Measure X) [SFinite μ]
    (hgraph : MeasurableSet {p : X × EuclideanSpace ℝ (Fin d) | p.2 ∈ V p.1}) :
    AEMeasurable (fun x => orthProjMatrix (V x)) μ := by
  -- Reduce to entrywise `AEMeasurable` (Matrix carries the Pi structure, defeq to `m → n → ℝ`).
  refine AEMeasurable.of_eval fun a => AEMeasurable.of_eval fun b => ?_
  -- Rewrite the entry via the projected-basis coordinate and the polarisation identity.
  have hcoord : (fun x => orthProjMatrix (V x) a b)
      = fun x => ((‖(EuclideanSpace.single a (1 : ℝ))‖ ^ 2
            - infDist (EuclideanSpace.single a (1 : ℝ)) (V x : Set _) ^ 2)
          + (‖(EuclideanSpace.single b (1 : ℝ))‖ ^ 2
            - infDist (EuclideanSpace.single b (1 : ℝ)) (V x : Set _) ^ 2)
          - (‖(EuclideanSpace.single a (1 : ℝ)) - (EuclideanSpace.single b (1 : ℝ))‖ ^ 2
            - infDist ((EuclideanSpace.single a (1 : ℝ)) - (EuclideanSpace.single b (1 : ℝ)))
              (V x : Set _) ^ 2)) / 2 := by
    funext x
    rw [orthProjMatrix_apply]
    exact starProjection_apply_coord (V x) (EuclideanSpace.single b (1 : ℝ)) a
  rw [hcoord]
  -- Each `infDist c (V ·)` is `AEMeasurable`; constants and arithmetic preserve it.
  have ha : AEMeasurable (fun x => infDist (EuclideanSpace.single a (1 : ℝ)) (V x : Set _)) μ :=
    aemeasurable_infDist_of_measurableGraph μ hgraph _
  have hb : AEMeasurable (fun x => infDist (EuclideanSpace.single b (1 : ℝ)) (V x : Set _)) μ :=
    aemeasurable_infDist_of_measurableGraph μ hgraph _
  have hab : AEMeasurable (fun x => infDist
      ((EuclideanSpace.single a (1 : ℝ)) - (EuclideanSpace.single b (1 : ℝ))) (V x : Set _)) μ :=
    aemeasurable_infDist_of_measurableGraph μ hgraph _
  exact ((((aemeasurable_const.sub (ha.pow_const 2)).add
    (aemeasurable_const.sub (hb.pow_const 2))).sub
      (aemeasurable_const.sub (hab.pow_const 2))).div_const 2)

end AEMeasurableProjector

end ErgodicTheory
