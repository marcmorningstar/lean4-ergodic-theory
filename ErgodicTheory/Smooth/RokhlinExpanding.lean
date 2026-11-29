/-
Copyright (c) 2026 Marcel Morgenstern. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcel Morgenstern
-/
module

public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Function.Jacobian
public import ErgodicTheory.Entropy.Partition.Basic
public import ErgodicTheory.Entropy.Conditional.Basic
public import ErgodicTheory.Entropy.GeneratorTheorem
public import ErgodicTheory.Entropy.Partition.JoinSigmaAlgebra
public import ErgodicTheory.Krieger.SMB.Sharp
public import ErgodicTheory.Smooth.Expanding

/-!
# Rokhlin's and Pesin's entropy formula for a piecewise expanding map

This file proves Rokhlin's entropy formula
`h_μ(T, ξ) = ∫ log |det Dₓ T| dμ` for an absolutely continuous self-map
`T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)` with a generating (mod 0) partition `ξ`
on whose cells `T` is injective and differentiable, and, combining it with the Kolmogorov–Sinai
generator theorem and the exponent-sum identity, Pesin's entropy formula `h_μ(T) = ∑ λ⁺` for
piecewise differentiable, uniformly expanding `T`. The steps are: the absolutely continuous
density, the partition predicates, the per-cell Jacobian–measure identity, the identity between
conditional entropy and the Jacobian integral, and the assembly into the per-partition formula and
Pesin's formula for expanding maps.

`T` is only required to be differentiable within each cell `ξᵢ ∩ U`, where `U` is a measurable set
of full `μ`-measure, with derivative given by a field `D x` that need not be `fderiv ℝ T x` (at a
cell boundary `T` may fail to be differentiable, and `fderiv` is then `0`). The derivative is only
required to be nonsingular `μ`-almost everywhere: on the `μ`-null critical set the density vanishes
Lebesgue-almost everywhere. A typical instance is a piecewise affine map of the interval, such as
the doubling map `x ↦ 2x mod 1` (`ErgodicTheory.Examples.Rokhlin.ksEntropy_doublingInterval`).

## The absolutely-continuous density layer

When `μ ≪ volume` (and `μ` is finite, hence has a Lebesgue decomposition w.r.t. `volume`), the
Radon–Nikodym density `ρ := μ.rnDeriv volume` recovers `μ` as `volume.withDensity ρ`, and `ρ` is
strictly positive `μ`-almost everywhere. These are thin wrappers over
`MeasureTheory.Measure.withDensity_rnDeriv_eq` and `MeasureTheory.Measure.rnDeriv_pos`.

No integrability of `log ρ` is recorded here, since it can fail for `C¹` absolutely continuous
systems; it is a separate hypothesis of the later steps.

## The partition predicates

`IsInjectivityPartition μ T ξ` states that `T` is injective on each cell of the finite measurable
partition `ξ`. `IsPiecewiseDiffPartition μ T D U ξ` states that, for a measurable set `U` of full
`μ`-measure, `T` is injective on each `ξᵢ ∩ U` and has derivative `D x` within `ξᵢ ∩ U` at each of
its points. These are the hypotheses of the change-of-variables lemma
`MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul` on the sets `ξᵢ ∩ U`. A globally
differentiable map with an injectivity partition satisfies the second predicate with
`D = fderiv ℝ T` and `U = univ` (`IsInjectivityPartition.isPiecewiseDiffPartition`). No Markov
condition (`T '' ξᵢ` a union of cells) is required, since the conditional-expectation argument
needs only injectivity, and generation is a separate hypothesis of the final formula.

## Main definitions

* `ErgodicTheory.IsInjectivityPartition` — injectivity of `T` on the cells of a finite measurable
  partition.
* `ErgodicTheory.IsPiecewiseDiffPartition` — injectivity and differentiability (with derivative
  `D`) of `T` on the cells of a finite measurable partition, off a `μ`-null set.

## Main results

* `ErgodicTheory.withDensity_rnDeriv_volume_eq` — `volume.withDensity (μ.rnDeriv volume) = μ` for an
  absolutely continuous finite measure.
* `ErgodicTheory.rnDeriv_volume_pos` — the Radon–Nikodym density is `μ`-a.e. strictly positive.
* `ErgodicTheory.measure_cell_inter_preimage_eq_setLIntegral_transfer` — the per-cell
  change-of-variables identity recovering `μ (ξᵢ ∩ T⁻¹' B)` from the branch transfer density.
* `ErgodicTheory.condEntropy_comap_eq_integral_log_abs_det_of_piecewise` — the
  partition-independent identity `H(ξ | comap T mα) = ∫ log|det D| dμ` (Coudène Prop 12.1), and
  its globally differentiable case `ErgodicTheory.condEntropy_comap_eq_integral_log_abs_det`.
* `ErgodicTheory.condEntropy_strictFuture_eq_comap_of_generatingMod0` — for a partition generating
  mod 0, conditioning on the strict future is conditioning on `comap T mα`.
* `ErgodicTheory.ksEntropyPartition_eq_integral_log_abs_det` — the per-partition Rokhlin
  formula `h(T, ξ) = ∫ log|det D| dμ` for a partition generating mod 0.
* `ErgodicTheory.pesin_formula_expanding` — Pesin's formula for piecewise differentiable
  uniformly expanding maps, `h_μ(T) = ∑ λ⁺ = ∫ log|det A| dμ`, where the matrix field `A`
  represents the derivative on the cells.
-/

@[expose] public section

open MeasureTheory Function
open scoped ENNReal

namespace ErgodicTheory

/-! ### The absolutely-continuous density layer -/

section Density

variable {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]

/-- For a finite measure `μ` absolutely continuous w.r.t. Lebesgue `volume`, the
Radon–Nikodym density `ρ := μ.rnDeriv volume` recovers `μ`:
`volume.withDensity (μ.rnDeriv volume) = μ`. A thin wrapper over
`MeasureTheory.Measure.withDensity_rnDeriv_eq` (`μ` is finite, hence has a Lebesgue
decomposition w.r.t. `volume`). -/
lemma withDensity_rnDeriv_volume_eq (hac : μ ≪ volume) :
    volume.withDensity (μ.rnDeriv volume) = μ :=
  Measure.withDensity_rnDeriv_eq μ volume hac

/-- The Radon–Nikodym density `μ.rnDeriv volume` of an absolutely continuous finite measure is
strictly positive `μ`-almost everywhere. A thin wrapper over
`MeasureTheory.Measure.rnDeriv_pos`. -/
lemma rnDeriv_volume_pos (hac : μ ≪ volume) :
    ∀ᵐ x ∂μ, 0 < μ.rnDeriv volume x :=
  Measure.rnDeriv_pos hac

end Density

/-! ### The partition predicates -/

/-- An **injectivity partition** for a self-map `T` and a finite measurable partition `ξ`:
`T` is injective on each cell `ξ.cells i` (field `inj`). Together with global differentiability of
`T` it gives an `IsPiecewiseDiffPartition` (`IsInjectivityPartition.isPiecewiseDiffPartition`). No
Markov condition and no generating hypothesis are included here. -/
structure IsInjectivityPartition {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {ι : Type*} [Fintype ι] (ξ : ErgodicTheory.Entropy.MeasurePartition μ ι) : Prop where
  /-- `T` is injective on each cell of the partition. -/
  inj : ∀ i, Set.InjOn T (ξ.cells i)

/-- The cells of an injectivity partition are measurable (they are cells of a
`MeasurePartition`). -/
theorem IsInjectivityPartition.meas {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {ι : Type*} [Fintype ι]
    {ξ : ErgodicTheory.Entropy.MeasurePartition μ ι} (_ : IsInjectivityPartition μ T ξ) (i : ι) :
    MeasurableSet (ξ.cells i) :=
  ξ.measurable i

/-- A **piecewise differentiable injectivity partition** for a self-map `T`, a derivative field
`D`, a set `U` and a finite measurable partition `ξ`: `U` is measurable of full `μ`-measure, and on
each piece `ξᵢ ∩ U` the map `T` is injective and has derivative `D x` within `ξᵢ ∩ U` at every
point `x` of the piece. These are the hypotheses (`hf'`, `hf`) of the change-of-variables lemma
`MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul` on the pieces. Piecewise affine
maps of an interval, with `U` the interval and `D` the piecewise constant slope, are examples;
`T` need not be continuous or differentiable at the boundary of a cell. -/
structure IsPiecewiseDiffPartition {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (D : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (U : Set (EuclideanSpace ℝ (Fin d)))
    {ι : Type*} [Fintype ι] (ξ : ErgodicTheory.Entropy.MeasurePartition μ ι) : Prop where
  /-- The set `U` is measurable. -/
  measurableSet : MeasurableSet U
  /-- The set `U` has full `μ`-measure. -/
  ae_mem : ∀ᵐ x ∂μ, x ∈ U
  /-- `T` is injective on each piece `ξᵢ ∩ U`. -/
  injOn : ∀ i, Set.InjOn T (ξ.cells i ∩ U)
  /-- `T` has derivative `D x` within the piece `ξᵢ ∩ U` at each of its points. -/
  hasFDerivWithinAt : ∀ i, ∀ x ∈ ξ.cells i ∩ U, HasFDerivWithinAt T (D x) (ξ.cells i ∩ U) x

section PiecewiseDiff

variable {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {D : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {U : Set (EuclideanSpace ℝ (Fin d))} {ι : Type*} [Fintype ι]
    {ξ : ErgodicTheory.Entropy.MeasurePartition μ ι}

/-- The pieces `ξᵢ ∩ U` of a piecewise differentiable injectivity partition are measurable. -/
theorem IsPiecewiseDiffPartition.measurableSet_piece (hξ : IsPiecewiseDiffPartition μ T D U ξ)
    (i : ι) : MeasurableSet (ξ.cells i ∩ U) :=
  (ξ.measurable i).inter hξ.measurableSet

/-- `T` is continuous on each piece `ξᵢ ∩ U` of a piecewise differentiable injectivity partition.
-/
theorem IsPiecewiseDiffPartition.continuousOn (hξ : IsPiecewiseDiffPartition μ T D U ξ) (i : ι) :
    ContinuousOn T (ξ.cells i ∩ U) :=
  fun x hx => (hξ.hasFDerivWithinAt i x hx).continuousWithinAt

/-- The set `U` of a piecewise differentiable injectivity partition has `μ`-null complement. -/
theorem IsPiecewiseDiffPartition.measure_compl (hξ : IsPiecewiseDiffPartition μ T D U ξ) :
    μ Uᶜ = 0 :=
  mem_ae_iff.1 hξ.ae_mem

/-- An injectivity partition of a differentiable map is a piecewise differentiable injectivity
partition with derivative field `fderiv ℝ T` and `U = univ`. -/
theorem IsInjectivityPartition.isPiecewiseDiffPartition (hξ : IsInjectivityPartition μ T ξ)
    (hdiff : Differentiable ℝ T) :
    IsPiecewiseDiffPartition μ T (fderiv ℝ T) Set.univ ξ where
  measurableSet := MeasurableSet.univ
  ae_mem := Filter.Eventually.of_forall fun x => Set.mem_univ x
  injOn i := (hξ.inj i).mono Set.inter_subset_left
  hasFDerivWithinAt _ x _ := (hdiff x).hasFDerivAt.hasFDerivWithinAt

end PiecewiseDiff

/-! ### The per-cell Jacobian–measure identity -/

section Jacobian

variable {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    {T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {D : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {U : Set (EuclideanSpace ℝ (Fin d))} {ι : Type*} [Fintype ι]

/-- **The change-of-variables identity behind Rokhlin's formula (per-cell version).**

Let `μ ≪ volume` be a finite measure with density `ρ := μ.rnDeriv volume`, `T` a measurable map and
`ξ` a piecewise differentiable injectivity partition for `T` with derivative field `D` (measurable
determinant, nonsingular `μ`-a.e.) and full-measure set `U`. Then the measure `μ (ξᵢ ∩ T⁻¹' B)` is
the integral over the image `T '' (ξᵢ ∩ U) ∩ B` of the **per-branch transfer density**
`ρ (g⁻¹ y) / |det D (g⁻¹ y)|`, where `g⁻¹ = Function.invFunOn T (ξᵢ ∩ U)` is the branch of the
inverse of `T` on the piece.

Writing `S := ξᵢ ∩ U ∩ T⁻¹' B`, we have `μ (ξᵢ ∩ T⁻¹' B) = μ S` (`U` is conull),
`μ S = ∫_S ρ ∂volume` and, by `MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul`
applied to `T` on `S` with the transfer density as the integrand,
`∫_{T '' S} (transfer) = ∫_S |det D_x| · (transfer ∘ T)`. On `S` the inverse branch collapses
(`invFunOn T (ξᵢ ∩ U) (T x) = x`), so the integrand becomes `|det D_x| · ρ x / |det D_x| = ρ x`.
This cancellation needs `det D_x ≠ 0`; it is only required `μ`-almost everywhere (`hdet`), because
on the `μ`-null critical set `{det D = 0}` the density `ρ` vanishes `volume`-almost everywhere. -/
theorem measure_cell_inter_preimage_eq_setLIntegral_transfer
    (hac : μ ≪ volume) (hTm : Measurable T) (hDm : Measurable fun x => (D x).det)
    (ξ : ErgodicTheory.Entropy.MeasurePartition μ ι)
    (hξ : IsPiecewiseDiffPartition μ T D U ξ) (i : ι)
    (hdet : ∀ᵐ x ∂μ, (D x).det ≠ 0)
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB : MeasurableSet B) :
    μ (ξ.cells i ∩ T ⁻¹' B)
      = ∫⁻ y in T '' (ξ.cells i ∩ U) ∩ B,
          (μ.rnDeriv volume) (Function.invFunOn T (ξ.cells i ∩ U) y)
            / ENNReal.ofReal |(D (Function.invFunOn T (ξ.cells i ∩ U) y)).det| ∂volume := by
  set ρ := μ.rnDeriv volume with hρ
  -- The piece `C = ξᵢ ∩ U` and the branch of the inverse of `T` on it.
  set C := ξ.cells i ∩ U with hC
  set j : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    Function.invFunOn T C with hj
  -- The transfer density `g y = ρ (j y) / ofReal |det (D (j y))|`.
  set g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
    fun y => ρ (j y) / ENNReal.ofReal |(D (j y)).det| with hg
  -- `S := C ∩ T⁻¹' B`, a measurable set.
  have hSmeas : MeasurableSet (C ∩ T ⁻¹' B) := (hξ.measurableSet_piece i).inter (hTm hB)
  set S := C ∩ T ⁻¹' B with hS
  -- `HasFDerivWithinAt` of `T` on `S`, inherited from the piece.
  have hHasFD : ∀ x ∈ S, HasFDerivWithinAt T (D x) S x := fun x hx =>
    (hξ.hasFDerivWithinAt i x hx.1).mono Set.inter_subset_left
  -- `InjOn T S`, inherited from the piece.
  have hInjS : Set.InjOn T S := (hξ.injOn i).mono Set.inter_subset_left
  -- Step 0: removing the `μ`-null set `Uᶜ`.
  have hstep0 : μ (ξ.cells i ∩ T ⁻¹' B) = μ S := by
    rw [hS, hC, Set.inter_right_comm, measure_inter_conull hξ.measure_compl]
  -- Step 1: `μ S = ∫_S ρ ∂volume`.
  have hstep1 : μ S = ∫⁻ x in S, ρ x ∂volume := by
    conv_lhs => rw [← withDensity_rnDeriv_volume_eq hac]
    rw [withDensity_apply ρ hSmeas]
  -- Step 2: the image of `S` under `T` is `T '' C ∩ B`.
  have hstep2 : T '' S = T '' C ∩ B := by
    rw [hS, Set.image_inter_preimage]
  -- Step 3: the change-of-variables formula applied to `T` on `S` with integrand `g`.
  have hcov : ∫⁻ y in T '' S, g y ∂volume
      = ∫⁻ x in S, ENNReal.ofReal |(D x).det| * g (T x) ∂volume :=
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hSmeas hHasFD hInjS g
  -- Step 4: on `S ⊆ C` the integrand `ofReal|det D_x| * g (T x)` collapses to `ρ x`.
  -- The density vanishes `volume`-a.e. on the (`μ`-null) critical set `{det D = 0}`.
  have hZmeas : MeasurableSet {x : EuclideanSpace ℝ (Fin d) | (D x).det = 0} :=
    measurableSet_eq_fun hDm measurable_const
  have hρZ : ∀ᵐ x ∂volume, (D x).det = 0 → ρ x = 0 := by
    have hμZ : μ {x | (D x).det = 0} = 0 := by
      rw [ae_iff] at hdet; simpa only [not_not] using hdet
    conv_lhs at hμZ => rw [← withDensity_rnDeriv_volume_eq hac]
    rw [withDensity_apply ρ hZmeas, setLIntegral_eq_zero_iff hZmeas
      (Measure.measurable_rnDeriv μ volume)] at hμZ
    filter_upwards [hμZ] with x hx hx0 using hx hx0
  have hcollapse : ∫⁻ x in S, ENNReal.ofReal |(D x).det| * g (T x) ∂volume
      = ∫⁻ x in S, ρ x ∂volume := by
    refine setLIntegral_congr_fun_ae hSmeas ?_
    filter_upwards [hρZ] with x hxZ hx
    -- `invFunOn T C (T x) = x` by the left-inverse property of `invFunOn` on `C`.
    have hjx : j (T x) = x := (hξ.injOn i).leftInvOn_invFunOn hx.1
    rw [hg]
    simp only [hjx]
    by_cases hd : (D x).det = 0
    · rw [hxZ hd, hd, abs_zero, ENNReal.ofReal_zero, zero_mul]
    -- The nonzero, finite ENNReal `ofReal |det D_x|`.
    have hposR : 0 < |(D x).det| := abs_pos.mpr hd
    have hne0 : ENNReal.ofReal |(D x).det| ≠ 0 := (ENNReal.ofReal_ne_zero_iff.mpr hposR)
    have hnetop : ENNReal.ofReal |(D x).det| ≠ ∞ := ENNReal.ofReal_ne_top
    exact ENNReal.mul_div_cancel hne0 hnetop
  -- Assemble: `μ S = ∫_S ρ = ∫_S |det|·(g∘T) = ∫_{T''S} g = ∫_{T''C ∩ B} g`.
  rw [hstep0, hstep1, ← hcollapse, ← hcov, hstep2]

end Jacobian

/-! ### The conditional-entropy = Jacobian-integral identity (Coudène Prop 12.1) -/

section CondEntropyJacobian

open ErgodicTheory.Entropy ProbabilityTheory MeasurableSpace

variable {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    {T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {D : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {U : Set (EuclideanSpace ℝ (Fin d))}
    {ι : Type*} [Fintype ι] {ξ : ErgodicTheory.Entropy.MeasurePartition μ ι}

/-- The **per-branch transfer density** on the piece `ξᵢ ∩ U`:
`transferDensity ξ U i T D y = ρ(branchᵢ y) / ofReal|det D(branchᵢ y)|`, where
`branchᵢ = invFunOn T (ξᵢ ∩ U)` is the inverse branch of `T` on the piece. This is the integrand of
`measure_cell_inter_preimage_eq_setLIntegral_transfer`. -/
noncomputable def transferDensity (ξ : ErgodicTheory.Entropy.MeasurePartition μ ι)
    (U : Set (EuclideanSpace ℝ (Fin d))) (i : ι)
    (T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (D : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  (μ.rnDeriv volume) (Function.invFunOn T (ξ.cells i ∩ U) y)
    / ENNReal.ofReal |(D (Function.invFunOn T (ξ.cells i ∩ U) y)).det|

/-- The **per-image branch weight** `wᵢ y = (T''(ξᵢ ∩ U)).indicator (transferDensity / ρ) y`. On
the image `T''(ξᵢ ∩ U)` it is the relative weight of the `i`-th preimage branch; off it, `0`.
Postcomposed with `T` this is the candidate for the conditional probability
`E(1_{ξᵢ}|comap T mα)`. -/
noncomputable def branchWeight (ξ : ErgodicTheory.Entropy.MeasurePartition μ ι)
    (U : Set (EuclideanSpace ℝ (Fin d))) (i : ι)
    (T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (D : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  (T '' (ξ.cells i ∩ U)).indicator
    (fun y => transferDensity ξ U i T D y / (μ.rnDeriv volume) y) y

omit [IsProbabilityMeasure μ] in
/-- The inner density `a ↦ ρ a / ofReal|det D a|` is measurable: a quotient of the measurable
Radon–Nikodym density by the measurable determinant data. -/
lemma measurable_innerDensity (hDm : Measurable fun x => (D x).det) :
    Measurable (fun a : EuclideanSpace ℝ (Fin d) =>
      (μ.rnDeriv volume) a / ENNReal.ofReal |(D a).det|) := by
  exact (Measure.measurable_rnDeriv μ volume).div
    (ENNReal.measurable_ofReal.comp ((continuous_abs.measurable).comp hDm))

omit [IsProbabilityMeasure μ] in
/-- The image `T '' (ξᵢ ∩ U)` of a piece is measurable: `T` is continuous and injective on the
measurable piece `ξᵢ ∩ U`, so the image is Borel by the Lusin–Souslin theorem
(`MeasurableSet.image_of_continuousOn_injOn`). -/
lemma measurableSet_image_cell (hξ : IsPiecewiseDiffPartition μ T D U ξ) (i : ι) :
    MeasurableSet (T '' (ξ.cells i ∩ U)) :=
  (hξ.measurableSet_piece i).image_of_continuousOn_injOn (hξ.continuousOn i) (hξ.injOn i)

omit [IsProbabilityMeasure μ] in
/-- On the image `T '' (ξᵢ ∩ U)`, the `transferDensity` agrees with the measurable extension
`Function.extend ((ξᵢ ∩ U).restrict T) (a ↦ ρ a / ofReal|det D a|) 0`: the embedding
`e = (ξᵢ ∩ U).restrict T` is injective and hits `y` at the subtype point
`⟨invFunOn T (ξᵢ ∩ U) y, _⟩`, so `extend` evaluates the inner density at that preimage, which is
the transfer integrand. -/
lemma transferDensity_eq_extend
    (hξ : IsPiecewiseDiffPartition μ T D U ξ) (i : ι) {y : EuclideanSpace ℝ (Fin d)}
    (hy : y ∈ T '' (ξ.cells i ∩ U)) :
    transferDensity ξ U i T D y
      = Function.extend ((ξ.cells i ∩ U).domRestrict T)
          (fun a => (μ.rnDeriv volume) (a : EuclideanSpace ℝ (Fin d))
            / ENNReal.ofReal |(D (a : EuclideanSpace ℝ (Fin d))).det|) 0 y := by
  -- The preimage branch lands back in the cell, with `T (branch y) = y`.
  have hmem : Function.invFunOn T (ξ.cells i ∩ U) y ∈ ξ.cells i ∩ U := Function.invFunOn_mem hy
  have hTbranch : T (Function.invFunOn T (ξ.cells i ∩ U) y) = y := Function.invFunOn_eq hy
  have hinj : Function.Injective ((ξ.cells i ∩ U).domRestrict T) :=
    (Set.injOn_iff_injective.1 (hξ.injOn i))
  -- `y = e ⟨branch y, hmem⟩`, so `extend e g 0 y = g ⟨branch y, hmem⟩` (defeq to transferDensity).
  have hye : ((ξ.cells i ∩ U).domRestrict T) ⟨Function.invFunOn T (ξ.cells i ∩ U) y, hmem⟩
      = y := by
    rw [Set.domRestrict_apply]; exact hTbranch
  conv_rhs => rw [← hye, hinj.extend_apply]
  rfl

omit [IsProbabilityMeasure μ] in
/-- `branchWeight` is measurable: it is the indicator on the (measurable) image cell of the
quotient of the measurable extension of the transfer integrand by the density `ρ`. -/
lemma measurable_branchWeight (hDm : Measurable fun x => (D x).det)
    (hξ : IsPiecewiseDiffPartition μ T D U ξ) (i : ι) :
    Measurable (branchWeight ξ U i T D) := by
  -- The measurable embedding `e = ξᵢ.restrict T` and the measurable extension of the integrand.
  have hemb : MeasurableEmbedding ((ξ.cells i ∩ U).domRestrict T) :=
    ContinuousOn.measurableEmbedding (hξ.measurableSet_piece i) (hξ.continuousOn i)
        (hξ.injOn i)
  have hext : Measurable
      (Function.extend ((ξ.cells i ∩ U).domRestrict T)
        (fun a => (μ.rnDeriv volume) (a : EuclideanSpace ℝ (Fin d))
          / ENNReal.ofReal |(D (a : EuclideanSpace ℝ (Fin d))).det|) 0) :=
    hemb.measurable_extend ((measurable_innerDensity hDm).comp measurable_subtype_coe)
      measurable_zero
  -- Rewrite `branchWeight` as the indicator of the measurable `hext / ρ`: on `T''ξᵢ` the numerator
  -- `transferDensity` equals `hext`, and the indicator zeroes everything off `T''ξᵢ`.
  have heq : branchWeight ξ U i T D
      = (T '' (ξ.cells i ∩ U)).indicator
          (fun y => Function.extend ((ξ.cells i ∩ U).domRestrict T)
            (fun a => (μ.rnDeriv volume) (a : EuclideanSpace ℝ (Fin d))
              / ENNReal.ofReal |(D (a : EuclideanSpace ℝ (Fin d))).det|) 0 y
            / (μ.rnDeriv volume) y) := by
    funext y
    rw [branchWeight]
    by_cases hy : y ∈ T '' (ξ.cells i ∩ U)
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy,
        transferDensity_eq_extend hξ i hy]
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy]
  rw [heq]
  exact Measurable.indicator (hext.div (Measure.measurable_rnDeriv μ volume))
    (measurableSet_image_cell hξ i)

/-- The set `{ρ = 0}` carries no `μ`-mass: `μ {ρ = 0} = ∫⁻_{ρ=0} ρ ∂volume = 0`, since `ρ = 0`
on that set and `μ = volume.withDensity ρ`. -/
lemma measure_rnDeriv_eq_zero (hac : μ ≪ volume) :
    μ {y | (μ.rnDeriv volume) y = 0} = 0 := by
  set ρ := μ.rnDeriv volume with hρ
  have hms : MeasurableSet {y | ρ y = 0} :=
    (Measure.measurable_rnDeriv μ volume) (measurableSet_singleton 0)
  have hμwd : μ = volume.withDensity ρ := (withDensity_rnDeriv_volume_eq hac).symm
  rw [hμwd, withDensity_apply ρ hms]
  exact setLIntegral_eq_zero hms (fun y hy => hy)

/-- **The core change of variables.** For a measurable set `B`, the
`μ`-integral of the per-image branch weight over `B` recovers the measure of the slice of the
`i`-th cell that maps into `B`:
`∫⁻ y in B, branchWeight ξ U i T D y ∂μ = μ (ξ.cells i ∩ T⁻¹' B)`.

Route: rewrite the `μ`-integral as a `volume`-integral of `ρ · branchWeight`
(`setLIntegral_rnDeriv_mul`); on the image cell `ρ · branchWeight = transferDensity` `volume`-a.e.
(the density ratio `ρ · (transfer / ρ)` collapses where `0 < ρ < ∞`, and the discarded `{ρ = 0}`
part carries no transfer mass by the per-cell identity applied to `{ρ = 0}`, while `{ρ = ∞}` is
`volume`-null);
finally `∫⁻_{T''ξᵢ ∩ B} transferDensity = μ (ξᵢ ∩ T⁻¹B)` is exactly the per-cell identity
`measure_cell_inter_preimage_eq_setLIntegral_transfer`. -/
lemma branchWeight_setLIntegral_eq (hT : MeasurePreserving T μ μ) (hac : μ ≪ volume)
    (hDm : Measurable fun x => (D x).det) (hξ : IsPiecewiseDiffPartition μ T D U ξ) (i : ι)
    (hdet : ∀ᵐ x ∂μ, (D x).det ≠ 0)
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB : MeasurableSet B) :
    ∫⁻ y in B, branchWeight ξ U i T D y ∂μ = μ (ξ.cells i ∩ T ⁻¹' B) := by
  set ρ := μ.rnDeriv volume with hρ
  have hcellMeas : MeasurableSet (T '' (ξ.cells i ∩ U)) := measurableSet_image_cell hξ i
  have hrho0Meas : MeasurableSet {y | ρ y = 0} :=
    (Measure.measurable_rnDeriv μ volume) (measurableSet_singleton 0)
  -- Step A: `∫⁻_B branchWeight dμ = ∫⁻_B ρ · branchWeight dvolume`.
  rw [← setLIntegral_rnDeriv_mul hac (measurable_branchWeight hDm hξ i).aemeasurable hB]
  -- `transferDensity` is `volume`-a.e. `0` on `T''ξᵢ ∩ {ρ = 0}`
  -- (the per-cell identity with `B := {ρ = 0}`).
  have hzeroInt :
      ∫⁻ y in T '' (ξ.cells i ∩ U) ∩ {y | ρ y = 0}, transferDensity ξ U i T D y ∂volume = 0 := by
    have h53 := measure_cell_inter_preimage_eq_setLIntegral_transfer hac hT.measurable hDm ξ hξ i
      hdet hrho0Meas
    have hle : μ (ξ.cells i ∩ T ⁻¹' {y | ρ y = 0}) = 0 := by
      refine measure_mono_null Set.inter_subset_right ?_
      rw [hT.measure_preimage hrho0Meas.nullMeasurableSet]
      exact measure_rnDeriv_eq_zero hac
    rw [hle] at h53; exact h53.symm
  -- `transferDensity` is `AEMeasurable` on `T''ξᵢ` (equals the measurable extension there).
  have htransAEmeas :
      AEMeasurable (transferDensity ξ U i T D) (volume.restrict (T '' (ξ.cells i ∩ U))) := by
    have hemb : MeasurableEmbedding ((ξ.cells i ∩ U).domRestrict T) :=
      ContinuousOn.measurableEmbedding (hξ.measurableSet_piece i) (hξ.continuousOn i)
        (hξ.injOn i)
    have hext : Measurable
        (Function.extend ((ξ.cells i ∩ U).domRestrict T)
          (fun a => (μ.rnDeriv volume) (a : EuclideanSpace ℝ (Fin d))
            / ENNReal.ofReal |(D (a : EuclideanSpace ℝ (Fin d))).det|) 0) :=
      hemb.measurable_extend ((measurable_innerDensity hDm).comp measurable_subtype_coe)
        measurable_zero
    refine ⟨_, hext, ?_⟩
    rw [Filter.EventuallyEq, ae_restrict_iff' hcellMeas]
    exact Filter.Eventually.of_forall fun y hy => transferDensity_eq_extend hξ i hy
  -- Hence `transferDensity =ᵐ 0` on `T''ξᵢ ∩ {ρ = 0}`.
  have htransAEzero :
      ∀ᵐ y ∂volume, y ∈ T '' (ξ.cells i ∩ U) → ρ y = 0 → transferDensity ξ U i T D y = 0 := by
    have hsub : AEMeasurable (transferDensity ξ U i T D)
        (volume.restrict (T '' (ξ.cells i ∩ U) ∩ {y | ρ y = 0})) :=
      htransAEmeas.mono_measure (Measure.restrict_mono Set.inter_subset_left le_rfl)
    have hz := (setLIntegral_eq_zero_iff' (hcellMeas.inter hrho0Meas) hsub).mp hzeroInt
    filter_upwards [hz] with y hy hyc hyr
    exact hy ⟨hyc, hyr⟩
  -- Step B: `ρ · branchWeight =ᵐ[volume] (T''ξᵢ).indicator transferDensity`.
  have hfin : ∀ᵐ y ∂volume, ρ y ≠ ∞ := Measure.rnDeriv_ne_top μ volume
  have hae : (fun y => ρ y * branchWeight ξ U i T D y)
      =ᵐ[volume] (T '' (ξ.cells i ∩ U)).indicator (transferDensity ξ U i T D) := by
    filter_upwards [hfin, htransAEzero] with y hyfin hyzero
    by_cases hy : y ∈ T '' (ξ.cells i ∩ U)
    · rw [branchWeight, Set.indicator_of_mem hy, Set.indicator_of_mem hy]
      exact ENNReal.mul_div_cancel' (fun h0 => hyzero hy h0) (fun htop => absurd htop hyfin)
    · rw [branchWeight, Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, mul_zero]
  -- Assemble: a.e. rewrite, indicator restriction, then the per-cell identity.
  rw [lintegral_congr_ae (ae_restrict_of_ae hae), setLIntegral_indicator hcellMeas]
  -- `∫⁻_{T''ξᵢ ∩ B} transferDensity = μ (ξᵢ ∩ T⁻¹B)` is exactly the per-cell identity.
  exact (measure_cell_inter_preimage_eq_setLIntegral_transfer
    hac hT.measurable hDm ξ hξ i hdet hB).symm

/-- The **conditional probability candidate** `condProb ξ U i T D x`, the real value
`(branchWeight ξ U i T D (T x)).toReal` of the per-image branch weight at the image point. By
`branchWeight_setLIntegral_eq` this is the conditional probability of `ξᵢ` given `comap T mα`. -/
noncomputable def condProb (ξ : ErgodicTheory.Entropy.MeasurePartition μ ι)
    (U : Set (EuclideanSpace ℝ (Fin d))) (i : ι)
    (T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (D : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (branchWeight ξ U i T D (T x)).toReal

/-- The branch weight is `μ`-a.e. finite (its `μ`-integral over the whole space is `μ ξᵢ ≤ 1`). -/
lemma branchWeight_lt_top_ae (hT : MeasurePreserving T μ μ) (hac : μ ≪ volume)
    (hDm : Measurable fun x => (D x).det) (hξ : IsPiecewiseDiffPartition μ T D U ξ) (i : ι)
    (hdet : ∀ᵐ x ∂μ, (D x).det ≠ 0) :
    ∀ᵐ y ∂μ, branchWeight ξ U i T D y ≠ ∞ := by
  have hint : ∫⁻ y, branchWeight ξ U i T D y ∂μ ≠ ∞ := by
    rw [← setLIntegral_univ]
    rw [branchWeight_setLIntegral_eq hT hac hDm hξ i hdet MeasurableSet.univ]
    exact measure_ne_top μ _
  exact ae_lt_top (measurable_branchWeight hDm hξ i) hint |>.mono fun y hy => hy.ne

/-- The set-integral of `condProb` over a generator `T⁻¹' B` recovers `μ.real (ξᵢ ∩ T⁻¹B)`:
push the `μ`-integral of `(branchWeight ∘ T).toReal` through `integral_toReal` to the lintegral
`∫⁻_{T⁻¹B} branchWeight (T ·) ∂μ`, change variables by measure-preservation (`setLIntegral_map`,
`map T μ = μ`) to `∫⁻_B branchWeight ∂μ = μ (ξᵢ ∩ T⁻¹B)` (`branchWeight_setLIntegral_eq`). -/
lemma condProb_setIntegral_eq (hT : MeasurePreserving T μ μ) (hac : μ ≪ volume)
    (hDm : Measurable fun x => (D x).det) (hξ : IsPiecewiseDiffPartition μ T D U ξ) (i : ι)
    (hdet : ∀ᵐ x ∂μ, (D x).det ≠ 0)
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB : MeasurableSet B) :
    ∫ x in T ⁻¹' B, condProb ξ U i T D x ∂μ
      = ∫ x in T ⁻¹' B, (ξ.cells i).indicator (fun _ => (1 : ℝ)) x ∂μ := by
  have hTmeas : Measurable T := hT.measurable
  -- The lintegral of `branchWeight ∘ T` over `T⁻¹B` equals `μ (ξᵢ ∩ T⁻¹B)`.
  have hmap : ∫⁻ x in T ⁻¹' B, branchWeight ξ U i T D (T x) ∂μ
      = ∫⁻ y in B, branchWeight ξ U i T D y ∂μ := by
    have h := setLIntegral_map hB (measurable_branchWeight hDm hξ i) hTmeas (μ := μ)
    rw [hT.map_eq] at h; exact h.symm
  have hlint : ∫⁻ x in T ⁻¹' B, branchWeight ξ U i T D (T x) ∂μ = μ (ξ.cells i ∩ T ⁻¹' B) := by
    rw [hmap, branchWeight_setLIntegral_eq hT hac hDm hξ i hdet hB]
  -- The integrand `branchWeight ∘ T` is a.e.-finite on `T⁻¹B` (its lintegral there is `≤ 1`).
  have hfin : ∀ᵐ x ∂(μ.restrict (T ⁻¹' B)), branchWeight ξ U i T D (T x) < ∞ := by
    refine ae_lt_top ((measurable_branchWeight hDm hξ i).comp hTmeas) ?_
    rw [hlint]; exact measure_ne_top μ _
  -- LHS via `integral_toReal`; RHS is the indicator set-integral.
  have hamb : AEMeasurable (fun x => branchWeight ξ U i T D (T x)) (μ.restrict (T ⁻¹' B)) :=
    ((measurable_branchWeight hDm hξ i).comp hTmeas).aemeasurable
  -- RHS: `∫_{T⁻¹B} 1_{ξᵢ} = μ.real (ξᵢ ∩ T⁻¹B)`.
  have hrhs : ∫ x in T ⁻¹' B, (ξ.cells i).indicator (fun _ => (1 : ℝ)) x ∂μ
      = (μ (ξ.cells i ∩ T ⁻¹' B)).toReal := by
    rw [integral_indicator (ξ.measurable i), setIntegral_const, smul_eq_mul, mul_one,
      measureReal_def, Measure.restrict_apply (ξ.measurable i)]
  rw [hrhs]
  unfold condProb
  rw [integral_toReal hamb hfin, hlint]

/-- `condProb` is integrable on any `μ`-finite measurable set (it is nonnegative and bounded in
`L¹` by the kernel mass; here we use that it is a bounded-by-`(branchWeight∘T).toReal`, finite-
integral function — its global `μ`-integral is `μ ξᵢ ≤ 1`). -/
lemma condProb_integrableOn (hT : MeasurePreserving T μ μ) (hac : μ ≪ volume)
    (hDm : Measurable fun x => (D x).det) (hξ : IsPiecewiseDiffPartition μ T D U ξ) (i : ι)
    (hdet : ∀ᵐ x ∂μ, (D x).det ≠ 0) (s : Set (EuclideanSpace ℝ (Fin d))) :
    IntegrableOn (condProb ξ U i T D) s μ := by
  have hTmeas : Measurable T := hT.measurable
  refine Integrable.integrableOn ?_
  -- `condProb` is measurable, nonnegative, and has finite `μ`-lintegral `μ ξᵢ`.
  refine ⟨(((measurable_branchWeight hDm hξ i).comp hTmeas).ennreal_toReal).aestronglyMeasurable,
    ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have hbound : ∀ x, ‖condProb ξ U i T D x‖ₑ ≤ branchWeight ξ U i T D (T x) := by
    intro x
    rw [show condProb ξ U i T D x = (branchWeight ξ U i T D (T x)).toReal from rfl,
      Real.eNorm_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_toReal_le
  have hmapU : ∫⁻ x, branchWeight ξ U i T D (T x) ∂μ = ∫⁻ y, branchWeight ξ U i T D y ∂μ := by
    have h := lintegral_map (measurable_branchWeight hDm hξ i) hTmeas (μ := μ)
    rw [hT.map_eq] at h; exact h.symm
  calc ∫⁻ x, ‖condProb ξ U i T D x‖ₑ ∂μ
      ≤ ∫⁻ x, branchWeight ξ U i T D (T x) ∂μ := lintegral_mono hbound
    _ = ∫⁻ y, branchWeight ξ U i T D y ∂μ := hmapU
    _ = μ (ξ.cells i ∩ T ⁻¹' Set.univ) := by
          rw [← setLIntegral_univ, branchWeight_setLIntegral_eq hT hac hDm hξ i hdet
            MeasurableSet.univ]
    _ < ∞ := measure_lt_top μ _

/-- **Conditional probability identification.** The regular-conditional kernel mass of the
cell `ξᵢ` given the comap-of-`T` σ-algebra equals, `μ`-a.e., the branch-weight candidate
`condProb`. The candidate is `comap T mα`-measurable (a measurable function of `T x`) and, on every
generator `T⁻¹' B`, has set-integral `μ (ξᵢ ∩ T⁻¹B)` by `branchWeight_setLIntegral_eq`;
uniqueness of the conditional expectation (`ae_eq_condExp_of_forall_setIntegral_eq`) and
`condExpKernel_ae_eq_condExp` then pin the kernel mass to `condProb`. -/
lemma condExpKernel_cell_ae_eq_condProb (hT : MeasurePreserving T μ μ) (hac : μ ≪ volume)
    (hDm : Measurable fun x => (D x).det) (hξ : IsPiecewiseDiffPartition μ T D U ξ) (i : ι)
    (hdet : ∀ᵐ x ∂μ, (D x).det ≠ 0) :
    (fun ω => (condExpKernel μ (MeasurableSpace.comap T inferInstance) ω (ξ.cells i)).toReal)
      =ᵐ[μ] condProb ξ U i T D := by
  have hTmeas : Measurable T := hT.measurable
  have h𝒜le : MeasurableSpace.comap T (inferInstance : MeasurableSpace (EuclideanSpace ℝ (Fin d)))
      ≤ (inferInstance : MeasurableSpace (EuclideanSpace ℝ (Fin d))) := hTmeas.comap_le
  have hσf : SigmaFinite (μ.trim h𝒜le) := by
    have : IsFiniteMeasure (μ.trim h𝒜le) := isFiniteMeasure_trim h𝒜le
    infer_instance
  -- `condProb` is `comap T mα`-measurable (a measurable function precomposed with `T`).
  have hcpMeas : Measurable[MeasurableSpace.comap T inferInstance] (condProb ξ U i T D) :=
    ((measurable_branchWeight hDm hξ i).ennreal_toReal).comp (Measurable.of_comap_le le_rfl)
  -- The kernel mass equals `μ⟦ξᵢ | comap T mα⟧` a.e.
  have hkernel : (fun ω => ((condExpKernel μ (MeasurableSpace.comap T inferInstance) ω)
      (ξ.cells i)).toReal) =ᵐ[μ] μ⟦ξ.cells i | MeasurableSpace.comap T inferInstance⟧ := by
    simpa only [measureReal_def] using condExpKernel_ae_eq_condExp h𝒜le (ξ.measurable i)
  -- `condProb = μ⟦ξᵢ | comap T mα⟧` a.e. by uniqueness of conditional expectation.
  have hcp : condProb ξ U i T D =ᵐ[μ] μ⟦ξ.cells i | MeasurableSpace.comap T inferInstance⟧ := by
    refine ae_eq_condExp_of_forall_setIntegral_eq h𝒜le
      ((integrable_const (1 : ℝ)).indicator (ξ.measurable i)) ?_ ?_
      hcpMeas.aestronglyMeasurable
    · intro s hs _
      exact condProb_integrableOn hT hac hDm hξ i hdet s
    · intro s hs _
      obtain ⟨B, hB, rfl⟩ := hs
      exact condProb_setIntegral_eq hT hac hDm hξ i hdet hB
  exact hkernel.trans hcp.symm

omit [IsProbabilityMeasure μ] in
/-- **The density-ratio orientation, pinned on the piece `ξᵢ ∩ U`.** For `x ∈ ξᵢ ∩ U`, the
branch weight evaluated at the image collapses (the inverse branch returns `x`):
`branchWeight ξ U i T D (T x) = (ρ x / ofReal|det D x|) / ρ (T x)`. The numerator density `ρ` sits
at `x`, the denominator `ρ` at `T x` — the orientation that makes `∫ (log ρ∘T − log ρ)` telescope to
`0` under `T`-invariance. -/
lemma branchWeight_comp_eq_on_cell
    (hξ : IsPiecewiseDiffPartition μ T D U ξ) (i : ι) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ ξ.cells i ∩ U) :
    branchWeight ξ U i T D (T x)
      = (μ.rnDeriv volume) x / ENNReal.ofReal |(D x).det| / (μ.rnDeriv volume) (T x) := by
  have hmem : T x ∈ T '' (ξ.cells i ∩ U) := ⟨x, hx, rfl⟩
  have hbranch : Function.invFunOn T (ξ.cells i ∩ U) (T x) = x :=
    (hξ.injOn i).leftInvOn_invFunOn hx
  simp only [branchWeight, Set.indicator_of_mem hmem, transferDensity, hbranch]

omit [IsProbabilityMeasure μ] in
/-- **The log density-ratio identity on `ξᵢ ∩ U`.** For `x ∈ ξᵢ ∩ U` with `ρ x, ρ (T x) > 0`,
`log (condProb ξ U i T D x) = log (ρ x).toReal − log |det D x| − log (ρ (T x)).toReal`. -/
lemma log_condProb_eq_on_cell
    (hξ : IsPiecewiseDiffPartition μ T D U ξ) (i : ι)
    {x : EuclideanSpace ℝ (Fin d)} (hdetx : (D x).det ≠ 0)
    (hx : x ∈ ξ.cells i ∩ U) (hρx : (μ.rnDeriv volume) x ≠ 0) (hρxtop : (μ.rnDeriv volume) x ≠ ∞)
    (hρTx : (μ.rnDeriv volume) (T x) ≠ 0) (hρTxtop : (μ.rnDeriv volume) (T x) ≠ ∞) :
    Real.log (condProb ξ U i T D x)
      = Real.log ((μ.rnDeriv volume) x).toReal - Real.log |(D x).det|
        - Real.log ((μ.rnDeriv volume) (T x)).toReal := by
  have hdetpos : 0 < |(D x).det| := abs_pos.mpr hdetx
  have hρxpos : 0 < ((μ.rnDeriv volume) x).toReal := ENNReal.toReal_pos hρx hρxtop
  have hρTxpos : 0 < ((μ.rnDeriv volume) (T x)).toReal := ENNReal.toReal_pos hρTx hρTxtop
  have hval : condProb ξ U i T D x = ((μ.rnDeriv volume) x).toReal / |(D x).det|
        / ((μ.rnDeriv volume) (T x)).toReal := by
    rw [condProb, branchWeight_comp_eq_on_cell hξ i hx, ENNReal.toReal_div, ENNReal.toReal_div,
      ENNReal.toReal_ofReal hdetpos.le]
  rw [hval, Real.log_div (ne_of_gt (div_pos hρxpos hdetpos)) hρTxpos.ne',
    Real.log_div hρxpos.ne' (ne_of_gt hdetpos)]

/-- The **Jacobian log-cocycle** `jacLog T D μ x = log |det D x| + log ρ(Tx) − log ρ(x)`. Its
`μ`-mean is `∫ log|det D| dμ`, because the bracket `∫ (log ρ∘T − log ρ)` telescopes to `0` under
`T`-invariance (the orientation pinned by `log_condProb_eq_on_cell`). -/
noncomputable def jacLog (T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (D : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.log |(D x).det| + Real.log ((μ.rnDeriv volume) (T x)).toReal
    - Real.log ((μ.rnDeriv volume) x).toReal

omit [IsProbabilityMeasure μ] in
@[simp] lemma jacLog_apply (T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (D : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (ν : Measure (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) :
    jacLog T D ν x = Real.log |(D x).det| + Real.log ((ν.rnDeriv volume) (T x)).toReal
      - Real.log ((ν.rnDeriv volume) x).toReal := rfl

omit [IsProbabilityMeasure μ] in
/-- The `μ`-integral of the Jacobian log-cocycle is the integral of `log|det D|`: the
`log ρ∘T − log ρ` bracket telescopes to `0` by `T`-invariance (`integral_map` with `map T μ = μ`),
using `hlogρ : log ρ ∈ L¹(μ)` (without it the bracket is `∞ − ∞`) and
`hlogdet : log|det D| ∈ L¹(μ)`. -/
lemma integral_jacLog_eq (hT : MeasurePreserving T μ μ)
    (hlogρ : Integrable (fun x => Real.log ((μ.rnDeriv volume) x).toReal) μ)
    (hlogdet : Integrable (fun x => Real.log |(D x).det|) μ) :
    ∫ x, jacLog T D μ x ∂μ = ∫ x, Real.log |(D x).det| ∂μ := by
  have hTmeas : Measurable T := hT.measurable
  -- `∫ logρ∘T = ∫ logρ` by `T`-invariance.
  have hfm : AEStronglyMeasurable (fun x => Real.log ((μ.rnDeriv volume) x).toReal)
      (Measure.map T μ) := by rw [hT.map_eq]; exact hlogρ.aestronglyMeasurable
  have hcomp : ∫ x, Real.log ((μ.rnDeriv volume) (T x)).toReal ∂μ
      = ∫ x, Real.log ((μ.rnDeriv volume) x).toReal ∂μ := by
    rw [← integral_map hTmeas.aemeasurable hfm, hT.map_eq]
  have hlogρcomp : Integrable (fun x => Real.log ((μ.rnDeriv volume) (T x)).toReal) μ :=
    hT.integrable_comp_of_integrable hlogρ
  -- Split the integral and telescope, with the minuend `F` as an explicit lambda.
  have hFint : Integrable (fun x => Real.log |(D x).det|
      + Real.log ((μ.rnDeriv volume) (T x)).toReal) μ := hlogdet.add hlogρcomp
  calc ∫ x, jacLog T D μ x ∂μ
      = ∫ x, ((Real.log |(D x).det| + Real.log ((μ.rnDeriv volume) (T x)).toReal)
          - Real.log ((μ.rnDeriv volume) x).toReal) ∂μ := by simp only [jacLog_apply]
    _ = (∫ x, (Real.log |(D x).det| + Real.log ((μ.rnDeriv volume) (T x)).toReal) ∂μ)
          - ∫ x, Real.log ((μ.rnDeriv volume) x).toReal ∂μ := integral_sub hFint hlogρ
    _ = ((∫ x, Real.log |(D x).det| ∂μ)
          + ∫ x, Real.log ((μ.rnDeriv volume) (T x)).toReal ∂μ)
          - ∫ x, Real.log ((μ.rnDeriv volume) x).toReal ∂μ := by
          rw [integral_add hlogdet hlogρcomp]
    _ = ∫ x, Real.log |(D x).det| ∂μ := by rw [hcomp]; ring

omit [IsProbabilityMeasure μ] in
/-- `jacLog` is `μ`-integrable (sum of `log|det D|`, `log ρ∘T`, `log ρ`, each in `L¹`). -/
lemma integrable_jacLog (hT : MeasurePreserving T μ μ)
    (hlogρ : Integrable (fun x => Real.log ((μ.rnDeriv volume) x).toReal) μ)
    (hlogdet : Integrable (fun x => Real.log |(D x).det|) μ) :
    Integrable (jacLog T D μ) μ := by
  have hlogρcomp : Integrable (fun x => Real.log ((μ.rnDeriv volume) (T x)).toReal) μ :=
    hT.integrable_comp_of_integrable hlogρ
  exact (hlogdet.add hlogρcomp).sub hlogρ

/-- **The per-cell pull-out identity.** For each cell `i`, the `μ`-mean of `negMulLog (condProb i)`
equals the set-integral of the Jacobian log-cocycle over the cell:
`∫ negMulLog (condProb ξ U i T D x) ∂μ = ∫_{ξᵢ} jacLog T D μ x ∂μ`.

Pull-out: `condProb i = E(1_{ξᵢ} | comap T mα)` a.e., and `log (condProb i)` is
`comap T mα`-measurable, so `∫ condProb i · log (condProb i) = ∫ 1_{ξᵢ} · log (condProb i)`
(`condExp_mul_of_stronglyMeasurable_left` + `integral_condExp`). On `ξᵢ`,
`log (condProb i) = −jacLog` (`log_condProb_eq_on_cell`, the pinned orientation), and
`negMulLog t = −t · log t`, so the term becomes `∫_{ξᵢ} jacLog`. -/
lemma integral_negMulLog_condProb_eq (hT : MeasurePreserving T μ μ) (hac : μ ≪ volume)
    (hDm : Measurable fun x => (D x).det) (hξ : IsPiecewiseDiffPartition μ T D U ξ) (i : ι)
    (hdet : ∀ᵐ x ∂μ, (D x).det ≠ 0)
    (hlogρ : Integrable (fun x => Real.log ((μ.rnDeriv volume) x).toReal) μ)
    (hlogdet : Integrable (fun x => Real.log |(D x).det|) μ) :
    ∫ x, Real.negMulLog (condProb ξ U i T D x) ∂μ = ∫ x in ξ.cells i, jacLog T D μ x ∂μ := by
  classical
  have hTmeas : Measurable T := hT.measurable
  have h𝒜le : MeasurableSpace.comap T (inferInstance : MeasurableSpace (EuclideanSpace ℝ (Fin d)))
      ≤ (inferInstance : MeasurableSpace (EuclideanSpace ℝ (Fin d))) := hTmeas.comap_le
  have hσf : SigmaFinite (μ.trim h𝒜le) := by
    have : IsFiniteMeasure (μ.trim h𝒜le) := isFiniteMeasure_trim h𝒜le
    infer_instance
  have hcondProb_eq :
      condProb ξ U i T D =ᵐ[μ] μ⟦ξ.cells i | MeasurableSpace.comap T inferInstance⟧ :=
    (condExpKernel_cell_ae_eq_condProb hT hac hDm hξ i hdet).symm.trans
      (condExpKernel_ae_eq_condExp h𝒜le (ξ.measurable i))
  -- `log (condProb i)` is `comap T mα`-measurable.
  have hcpMeas𝒜 : Measurable[MeasurableSpace.comap T inferInstance] (condProb ξ U i T D) :=
    ((measurable_branchWeight hDm hξ i).ennreal_toReal).comp (Measurable.of_comap_le le_rfl)
  have hlogMeas : Measurable[MeasurableSpace.comap T inferInstance]
      (fun x => Real.log (condProb ξ U i T D x)) := Real.measurable_log.comp hcpMeas𝒜
  -- `jacLog` is `μ`-integrable and `log (condProb i) = −jacLog` on `ξᵢ` a.e.
  have hjacInt : Integrable (jacLog T D μ) μ := integrable_jacLog hT hlogρ hlogdet
  have hlogcp_cell : (fun x => Real.log (condProb ξ U i T D x)) =ᵐ[μ.restrict (ξ.cells i)]
      (fun x => -jacLog T D μ x) := by
    have hρtop : ∀ᵐ x ∂μ, (μ.rnDeriv volume) x ≠ ∞ :=
      (Measure.rnDeriv_ne_top μ volume).filter_mono
        (Measure.ae_le_iff_absolutelyContinuous.mpr hac)
    rw [Filter.EventuallyEq, ae_restrict_iff' (ξ.measurable i)]
    filter_upwards [rnDeriv_volume_pos hac, hρtop,
      hT.quasiMeasurePreserving.tendsto_ae.eventually (rnDeriv_volume_pos hac),
      hT.quasiMeasurePreserving.tendsto_ae.eventually hρtop, hdet, hξ.ae_mem]
      with x hx hxt hTx hTxt hdx hxU
    intro hxcell
    rw [log_condProb_eq_on_cell hξ i hdx ⟨hxcell, hxU⟩ hx.ne' hxt hTx.ne' hTxt, jacLog]
    ring
  -- `log (condProb i)` is `IntegrableOn ξᵢ` (it equals `−jacLog` there).
  have hlogcpOn : IntegrableOn (fun x => Real.log (condProb ξ U i T D x)) (ξ.cells i) μ :=
    (hjacInt.neg.integrableOn).congr hlogcp_cell.symm
  -- The product `log (condProb i) · 1_{ξᵢ}` is `μ`-integrable.
  have hprodInt : Integrable
      (fun x => Real.log (condProb ξ U i T D x) * (ξ.cells i).indicator (fun _ => (1 : ℝ)) x)
      μ := by
    have hrw : (fun x => Real.log (condProb ξ U i T D x)
          * (ξ.cells i).indicator (fun _ => (1 : ℝ)) x)
        = (ξ.cells i).indicator (fun x => Real.log (condProb ξ U i T D x)) := by
      funext x; by_cases hx : x ∈ ξ.cells i
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, mul_one]
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, mul_zero]
    rw [hrw, integrable_indicator_iff (ξ.measurable i)]; exact hlogcpOn
  -- Pull-out: `∫ log(condProb)·condProb = ∫_{ξᵢ} log(condProb)`.
  have hpull : ∫ x, Real.log (condProb ξ U i T D x) * condProb ξ U i T D x ∂μ
      = ∫ x in ξ.cells i, Real.log (condProb ξ U i T D x) ∂μ := by
    have hg : Integrable ((ξ.cells i).indicator (fun _ => (1 : ℝ))) μ :=
      (integrable_const (1 : ℝ)).indicator (ξ.measurable i)
    -- `μ[(log condProb)·1_{ξᵢ} | comap T mα] =ᵐ (log condProb) · μ[1_{ξᵢ} | comap T mα]`.
    have hmul := condExp_mul_of_stronglyMeasurable_left
      (m := MeasurableSpace.comap T inferInstance) (μ := μ)
      hlogMeas.stronglyMeasurable hprodInt hg
    -- `μ[1_{ξᵢ} | ·] = μ⟦ξᵢ | ·⟧ =ᵐ condProb`, so the RHS is `(log condProb)·condProb`.
    have hmul' : μ[(fun x => Real.log (condProb ξ U i T D x)) *
          (ξ.cells i).indicator (fun _ => (1 : ℝ)) | MeasurableSpace.comap T inferInstance]
        =ᵐ[μ] (fun x => Real.log (condProb ξ U i T D x) * condProb ξ U i T D x) := by
      filter_upwards [hmul, hcondProb_eq] with x hx hxc
      rw [hx]; simp only [Pi.mul_apply]; rw [← hxc]
    -- `∫ log·condProb = ∫ E(log·1_{ξᵢ}|·) = ∫ log·1_{ξᵢ} = ∫_{ξᵢ} log`.
    rw [← integral_congr_ae hmul', integral_condExp h𝒜le]
    have hind : (fun x => Real.log (condProb ξ U i T D x))
        * (ξ.cells i).indicator (fun _ => (1 : ℝ))
        = (ξ.cells i).indicator (fun x => Real.log (condProb ξ U i T D x)) := by
      funext x; simp only [Pi.mul_apply]; by_cases hx : x ∈ ξ.cells i
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, mul_one]
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, mul_zero]
    rw [hind, integral_indicator (ξ.measurable i)]
  -- Assemble: `negMulLog t = -(t·log t)`; rewrite, pull out, and use `log = −jacLog` on `ξᵢ`.
  simp only [Real.negMulLog_eq_neg]
  rw [integral_neg]
  have hcomm : (fun x => condProb ξ U i T D x * Real.log (condProb ξ U i T D x))
      = (fun x => Real.log (condProb ξ U i T D x) * condProb ξ U i T D x) := by funext x; ring
  rw [hcomm, hpull, setIntegral_congr_ae (ξ.measurable i)
    ((ae_restrict_iff' (ξ.measurable i)).1 hlogcp_cell), integral_neg]
  ring

/-- **The conditional-entropy = Jacobian-integral identity (Coudène Prop 12.1), piecewise form.**
Let `μ ≪ volume` be an invariant probability measure of `T` and `ξ` a piecewise differentiable
injectivity partition for `T` with derivative field `D` (measurable determinant, nonsingular
`μ`-a.e.), with `μ`-integrable `log ρ` and `log|det D|`. Then the conditional Shannon entropy of
`ξ` given the comap-of-`T` σ-algebra equals the integral of `log|det D|`:
`H(ξ | comap T mα) = ∫ log|det D| dμ`.

No generating hypothesis is needed. The proof: the condEntropy integrand
`∑ᵢ negMulLog (κ ω ξᵢ).toReal` has each kernel mass identified with the branch-weight candidate
`condProb i` (`condExpKernel_cell_ae_eq_condProb`); the per-cell pull-out
(`integral_negMulLog_condProb_eq`) turns each summand into `∫_{ξᵢ} jacLog`; the cells partition the
space a.e. so the sum is `∫ jacLog`; and `∫ jacLog = ∫ log|det D|` (`integral_jacLog_eq`, the
`log ρ∘T − log ρ` bracket telescoping to `0` by `T`-invariance). -/
theorem condEntropy_comap_eq_integral_log_abs_det_of_piecewise (hT : MeasurePreserving T μ μ)
    (hac : μ ≪ volume) (hDm : Measurable fun x => (D x).det)
    (hξ : IsPiecewiseDiffPartition μ T D U ξ)
    (hdet : ∀ᵐ x ∂μ, (D x).det ≠ 0)
    (hlogρ : Integrable (fun x => Real.log ((μ.rnDeriv volume) x).toReal) μ)
    (hlogdet : Integrable (fun x => Real.log |(D x).det|) μ) :
    ErgodicTheory.Entropy.condEntropy μ (MeasurableSpace.comap T inferInstance) ξ.cells
      = ∫ x, Real.log |(D x).det| ∂μ := by
  classical
  have hTmeas : Measurable T := hT.measurable
  -- Replace each kernel mass by `condProb i` a.e.
  have hintegrand : (fun ω => ∑ i, Real.negMulLog
        ((condExpKernel μ (MeasurableSpace.comap T inferInstance) ω) (ξ.cells i)).toReal)
      =ᵐ[μ] fun ω => ∑ i, Real.negMulLog (condProb ξ U i T D ω) := by
    have hall : ∀ i, (fun ω => ((condExpKernel μ (MeasurableSpace.comap T inferInstance) ω)
        (ξ.cells i)).toReal) =ᵐ[μ] condProb ξ U i T D :=
      fun i => condExpKernel_cell_ae_eq_condProb hT hac hDm hξ i hdet
    filter_upwards [ae_all_iff.2 hall] with ω hω
    exact Finset.sum_congr rfl fun i _ => by rw [hω i]
  rw [condEntropy_def, integral_congr_ae hintegrand]
  -- Move the integral inside the finite sum.
  have hintegrableTerm : ∀ i, Integrable (fun ω => Real.negMulLog (condProb ξ U i T D ω)) μ := by
    intro i
    refine ((integrable_negMulLog_condExpKernel
      (𝒜 := MeasurableSpace.comap T inferInstance) hTmeas.comap_le (ξ.measurable i)).congr ?_)
    filter_upwards [condExpKernel_cell_ae_eq_condProb hT hac hDm hξ i hdet] with ω hω
    rw [hω]
  rw [integral_finsetSum _ (fun i _ => hintegrableTerm i)]
  -- Each summand is `∫_{ξᵢ} jacLog`; sum over the a.e.-partition is `∫ jacLog`.
  have hterm : ∀ i, ∫ ω, Real.negMulLog (condProb ξ U i T D ω) ∂μ
      = ∫ x in ξ.cells i, jacLog T D μ x ∂μ :=
    fun i => integral_negMulLog_condProb_eq hT hac hDm hξ i hdet hlogρ hlogdet
  simp_rw [hterm]
  -- `∑ᵢ ∫_{ξᵢ} jacLog = ∫_{⋃ ξᵢ} jacLog = ∫ jacLog` (a.e.-partition, `jacLog` integrable).
  have hjacInt : Integrable (jacLog T D μ) μ := integrable_jacLog hT hlogρ hlogdet
  have hsum : ∑ i, ∫ x in ξ.cells i, jacLog T D μ x ∂μ = ∫ x, jacLog T D μ x ∂μ := by
    rw [← setIntegral_univ (μ := μ), ← ξ.cover,
      integral_iUnion_ae (fun i => (ξ.measurable i).nullMeasurableSet) ξ.aedisjoint
        (by rw [ξ.cover]; exact hjacInt.integrableOn)]
    exact (tsum_fintype _).symm
  rw [hsum, integral_jacLog_eq hT hlogρ hlogdet]

/-- **The conditional-entropy = Jacobian-integral identity (Coudène Prop 12.1).**
For an absolutely continuous invariant probability measure of a differentiable self-map `T` with an
injectivity partition `ξ`, `μ`-a.e. nonsingular derivative and `μ`-integrable `log ρ` and
`log|det DT|`, the conditional Shannon entropy of `ξ` given the comap-of-`T` σ-algebra equals the
integral of `log|det DT|`: `H(ξ | comap T mα) = ∫ log|det DT| dμ`. This is the case
`D = fderiv ℝ T`, `U = univ` of `condEntropy_comap_eq_integral_log_abs_det_of_piecewise`. -/
theorem condEntropy_comap_eq_integral_log_abs_det (hT : MeasurePreserving T μ μ) (hac : μ ≪ volume)
    (hdiff : Differentiable ℝ T) (hξ : IsInjectivityPartition μ T ξ)
    (hdet : ∀ᵐ x ∂μ, (fderiv ℝ T x).det ≠ 0)
    (hlogρ : Integrable (fun x => Real.log ((μ.rnDeriv volume) x).toReal) μ)
    (hlogdet : Integrable (fun x => Real.log |(fderiv ℝ T x).det|) μ) :
    ErgodicTheory.Entropy.condEntropy μ (MeasurableSpace.comap T inferInstance) ξ.cells
      = ∫ x, Real.log |(fderiv ℝ T x).det| ∂μ :=
  condEntropy_comap_eq_integral_log_abs_det_of_piecewise hT hac
    (ContinuousLinearMap.continuous_det.measurable.comp (measurable_fderiv ℝ T))
    (hξ.isPiecewiseDiffPartition hdiff) hdet hlogρ hlogdet

end CondEntropyJacobian


/-! ### Conditioning on σ-algebras that agree modulo null sets -/

section CondEntropyMod0

open ErgodicTheory.Entropy ProbabilityTheory

/-- **Conditional entropy only sees the conditioning σ-algebra modulo null sets.** If `𝒜 ≤ ℬ` and
every `ℬ`-measurable set agrees `μ`-a.e. with an `𝒜`-measurable set, then
`H(s | 𝒜) = H(s | ℬ)` for every finite family of measurable sets `s`. The conditional
probabilities `μ⟦sᵢ | 𝒜⟧` and `μ⟦sᵢ | ℬ⟧` agree a.e.: the former is `ℬ`-measurable and has the
right integral over every `ℬ`-measurable set, which can be replaced by an a.e. equal `𝒜`-measurable
one (`ae_eq_condExp_of_forall_setIntegral_eq`). -/
lemma condEntropy_eq_of_le_of_le_eventuallyMeasurableSpace {α ι : Type*} [Fintype ι]
    {𝒜 ℬ : MeasurableSpace α} [mα : MeasurableSpace α] [StandardBorelSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] (h𝒜ℬ : 𝒜 ≤ ℬ) (hℬ : ℬ ≤ mα)
    (hℬ𝒜 : ℬ ≤ eventuallyMeasurableSpace 𝒜 (ae μ)) {s : ι → Set α}
    (hs : ∀ i, MeasurableSet (s i)) :
    condEntropy μ 𝒜 s = condEntropy μ ℬ s := by
  have h𝒜 : 𝒜 ≤ mα := h𝒜ℬ.trans hℬ
  have : IsFiniteMeasure (μ.trim h𝒜) := isFiniteMeasure_trim h𝒜
  have : IsFiniteMeasure (μ.trim hℬ) := isFiniteMeasure_trim hℬ
  have hcell : ∀ i, (fun ω => (@condExpKernel α mα _ μ _ 𝒜 ω (s i)).toReal)
      =ᵐ[μ] fun ω => (@condExpKernel α mα _ μ _ ℬ ω (s i)).toReal := by
    intro i
    have hf : Integrable ((s i).indicator fun _ => (1 : ℝ)) μ :=
      (integrable_const (1 : ℝ)).indicator (hs i)
    have h1 : (fun ω => (@condExpKernel α mα _ μ _ 𝒜 ω (s i)).toReal) =ᵐ[μ] μ⟦s i | 𝒜⟧ :=
      condExpKernel_ae_eq_condExp h𝒜 (hs i)
    have h2 : (fun ω => (@condExpKernel α mα _ μ _ ℬ ω (s i)).toReal) =ᵐ[μ] μ⟦s i | ℬ⟧ :=
      condExpKernel_ae_eq_condExp hℬ (hs i)
    have h3 : μ⟦s i | 𝒜⟧ =ᵐ[μ] μ⟦s i | ℬ⟧ := by
      refine ae_eq_condExp_of_forall_setIntegral_eq hℬ hf
        (fun t _ _ => integrable_condExp.integrableOn) ?_
        (stronglyMeasurable_condExp.mono h𝒜ℬ).aestronglyMeasurable
      intro t ht _
      obtain ⟨t', ht', htt'⟩ := hℬ𝒜 t ht
      rw [setIntegral_congr_set htt', setIntegral_condExp h𝒜 hf ht',
        setIntegral_congr_set htt'.symm]
    exact h1.trans (h3.trans h2.symm)
  rw [condEntropy_def, condEntropy_def]
  refine integral_congr_ae ?_
  filter_upwards [ae_all_iff.2 hcell] with ω hω
  exact Finset.sum_congr rfl fun i _ => by rw [hω i]

end CondEntropyMod0

/-! ### The σ-algebra glue identifying the strict-future filtration -/

section StrictFutureSigma

open ErgodicTheory.Entropy MeasurableSpace

variable {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    {T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {m : ℕ}

omit [IsProbabilityMeasure μ] in
/-- **The strict-future filtration is the `T`-comap of the forward saturation.** For a
measure-preserving system and a finite partition `ξ`, the supremum of the increasing filtration
`k ↦ σ((⋁₀ᵏ⁻¹ T⁻ʲξ) pulled back by T)` (the σ-algebra of the strict future `σ(⋁_{j≥1} T⁻ʲξ)`)
equals `comap T (⨆ k, comap (T^[k]) σ(ξ))`.

The σ-algebra chain: `σ((ksJoin ξ k).pullback) = comap T (σ(ksJoin ξ k))`
(`generatedSigmaAlgebra_pullback_eq_pulledBack` then `comap_generatedSigmaAlgebra_pulledBack`);
commute `comap T` out of the supremum (`comap_iSup`); and collapse the inner supremum
`⨆ k, σ(ksJoin ξ k) = ⨆ k, comap (T^[k]) σ(ξ)` (`iSup_generatedSigmaAlgebra_ksJoin_eq`). -/
lemma strictFuture_eq_comap_iSup (hT : MeasurePreserving T μ μ)
    (ξ : ErgodicTheory.Entropy.MeasurePartition μ (Fin m)) :
    (⨆ k, ErgodicTheory.Entropy.generatedSigmaAlgebra μ
        ((ErgodicTheory.Entropy.ksJoin hT ξ k).pullback hT))
      = MeasurableSpace.comap T
          (⨆ k, MeasurableSpace.comap (T^[k])
            (ErgodicTheory.Entropy.generatedSigmaAlgebra μ ξ)) := by
  have hterm : ∀ k : ℕ, generatedSigmaAlgebra μ ((ksJoin hT ξ k).pullback hT)
      = MeasurableSpace.comap T (generatedSigmaAlgebra μ (ksJoin hT ξ k)) := by
    intro k
    rw [ErgodicTheory.Krieger.generatedSigmaAlgebra_pullback_eq_pulledBack hT (ksJoin hT ξ k),
      comap_generatedSigmaAlgebra_pulledBack hT (ksJoin hT ξ k)]
  simp_rw [hterm, ← MeasurableSpace.comap_iSup, iSup_generatedSigmaAlgebra_ksJoin_eq hT ξ]

omit [IsProbabilityMeasure μ] in
/-- **The strict-future filtration is the `T`-comap of the ambient σ-algebra (for a generator).**
For a measure-preserving system with a one-sided generating finite partition `ξ`, the σ-algebra of
the strict future `⨆ k, σ((ksJoin ξ k).pullback)` equals `comap T mα`. This is
`strictFuture_eq_comap_iSup` followed by the generator hypothesis
`⨆ k, comap (T^[k]) σ(ξ) = mα`. -/
lemma strictFuture_eq_comap_of_generating (hT : MeasurePreserving T μ μ)
    (ξ : ErgodicTheory.Entropy.MeasurePartition μ (Fin m))
    (hgen : ErgodicTheory.Entropy.IsGenerating μ T ξ) :
    (⨆ k, ErgodicTheory.Entropy.generatedSigmaAlgebra μ
        ((ErgodicTheory.Entropy.ksJoin hT ξ k).pullback hT))
      = MeasurableSpace.comap T inferInstance := by
  rw [strictFuture_eq_comap_iSup hT ξ, hgen]

/-- **Conditioning on the strict future, for a generator mod 0.** For a measure-preserving
system with a finite partition `ξ` generating mod 0, the conditional entropy of `ξ` given the
strict future `⨆ k, σ((ksJoin ξ k).pullback)` equals the conditional entropy given `comap T mα`.
The strict future is `comap T 𝒢` with `𝒢 := ⨆ k, comap (T^[k]) σ(ξ)`
(`strictFuture_eq_comap_iSup`); every set `T⁻¹' B` of `comap T mα` agrees a.e. with `T⁻¹' B'` for
a `𝒢`-measurable `B'` a.e. equal to `B`, since `T` is measure preserving. Conclude by
`condEntropy_eq_of_le_of_le_eventuallyMeasurableSpace`. -/
lemma condEntropy_strictFuture_eq_comap_of_generatingMod0 (hT : MeasurePreserving T μ μ)
    (ξ : ErgodicTheory.Entropy.MeasurePartition μ (Fin m))
    (hgen : ErgodicTheory.Entropy.IsGeneratingMod0 μ T ξ) :
    ErgodicTheory.Entropy.condEntropy μ (⨆ k, ErgodicTheory.Entropy.generatedSigmaAlgebra μ
        ((ErgodicTheory.Entropy.ksJoin hT ξ k).pullback hT)) ξ.cells
      = ErgodicTheory.Entropy.condEntropy μ (MeasurableSpace.comap T inferInstance) ξ.cells := by
  have h𝒢le : (⨆ k, MeasurableSpace.comap (T^[k]) (generatedSigmaAlgebra μ ξ))
      ≤ (inferInstance : MeasurableSpace (EuclideanSpace ℝ (Fin d))) :=
    iSup_le fun k => (MeasurableSpace.comap_mono (generatedSigmaAlgebra_le ξ)).trans
      (hT.measurable.iterate k).comap_le
  rw [strictFuture_eq_comap_iSup hT ξ]
  refine condEntropy_eq_of_le_of_le_eventuallyMeasurableSpace (MeasurableSpace.comap_mono h𝒢le)
    hT.measurable.comap_le ?_ ξ.measurable
  rintro _ ⟨B, hB, rfl⟩
  obtain ⟨B', hB', hBB'⟩ := hgen B hB
  exact ⟨T ⁻¹' B', ⟨B', hB', rfl⟩, hT.quasiMeasurePreserving.preimage_ae_eq hBB'⟩

/-- The `ContinuousLinearMap` determinant of `Matrix.toEuclideanCLM M` is the matrix determinant
of `M`: its `LinearMap`-coercion is `toEuclideanLin M`, whose determinant (`LinearMap.det_toLin`
against the standard orthonormal basis) is `M.det`. -/
lemma det_toEuclideanCLM {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    (Matrix.toEuclideanCLM (𝕜 := ℝ) M).det = M.det := by
  have h1 : (Matrix.toEuclideanCLM (𝕜 := ℝ) M).det
      = LinearMap.det (Matrix.toEuclideanLin M) := by
    rw [ContinuousLinearMap.det, Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
  rw [h1, Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin]

/-- The `ContinuousLinearMap` determinant of `fderiv ℝ T x` equals the matrix determinant of the
derivative cocycle generator `derivativeCocycle T x`, the matrix representing `Dₓ T` through
`toEuclideanCLM` (`det_toEuclideanCLM`). -/
lemma det_fderiv_eq_det_derivativeCocycle
    {d : ℕ} {T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (x : EuclideanSpace ℝ (Fin d)) :
    (fderiv ℝ T x).det = (ErgodicTheory.derivativeCocycle T x).det := by
  rw [← det_toEuclideanCLM, ErgodicTheory.toEuclideanCLM_derivativeCocycle]

end StrictFutureSigma

/-! ### The per-partition Rokhlin formula -/

section PartitionRokhlinFormula

open ErgodicTheory.Entropy MeasurableSpace

variable {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    {T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {D : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {U : Set (EuclideanSpace ℝ (Fin d))} {m : ℕ}
    {ξ : ErgodicTheory.Entropy.MeasurePartition μ (Fin m)}

/-- **The per-partition Rokhlin formula.** Let `μ ≪ volume` be an invariant probability measure of
`T` and `ξ` a finite partition generating mod 0 which is a piecewise differentiable injectivity
partition for `T` with derivative field `D` (measurable determinant, nonsingular `μ`-a.e.), with
`μ`-integrable `log ρ` and `log|det D|`. Then the Kolmogorov–Sinai entropy of `T` relative to `ξ`
equals the integrated volume distortion: `h(T, ξ) = ∫ log |det D x| dμ`.

Assembled from the sharp-rate identity
`ksEntropyPartition hT ξ = condEntropy μ (⨆ k, σ((ksJoin ξ k).pullback)) ξ.cells`
(`ksEntropyPartition_eq_condEntropy_iSup`), the passage from the strict future to `comap T mα`
(`condEntropy_strictFuture_eq_comap_of_generatingMod0`, using `hgen`), and the Jacobian identity
(`condEntropy_comap_eq_integral_log_abs_det_of_piecewise`). A literal generator is a generator
mod 0 (`IsGenerating.isGeneratingMod0`), and a differentiable `T` with an injectivity partition
has `D = fderiv ℝ T`, `U = univ` (`IsInjectivityPartition.isPiecewiseDiffPartition`). -/
theorem ksEntropyPartition_eq_integral_log_abs_det
    (hT : MeasurePreserving T μ μ) (hac : μ ≪ volume) (hDm : Measurable fun x => (D x).det)
    (hξ : IsPiecewiseDiffPartition μ T D U ξ) (hdet : ∀ᵐ x ∂μ, (D x).det ≠ 0)
    (hgen : ErgodicTheory.Entropy.IsGeneratingMod0 μ T ξ)
    (hlogρ : Integrable (fun x => Real.log ((μ.rnDeriv volume) x).toReal) μ)
    (hlogdet : Integrable (fun x => Real.log |(D x).det|) μ) :
    ErgodicTheory.Entropy.ksEntropyPartition hT ξ = ∫ x, Real.log |(D x).det| ∂μ := by
  rw [ErgodicTheory.Krieger.ksEntropyPartition_eq_condEntropy_iSup hT ξ,
    condEntropy_strictFuture_eq_comap_of_generatingMod0 hT ξ hgen,
    condEntropy_comap_eq_integral_log_abs_det_of_piecewise hT hac hDm hξ hdet hlogρ hlogdet]

/-- **Rokhlin's entropy formula.** Under the hypotheses of
`ksEntropyPartition_eq_integral_log_abs_det`, the Kolmogorov–Sinai entropy of the system is the
integrated volume distortion: `h_μ(T) = ∫ log |det D x| dμ`. This combines the per-partition
formula with the generator theorem `ksEntropy_eq_ksEntropyPartition_of_generatingMod0`. -/
theorem ksEntropy_eq_integral_log_abs_det
    (hT : MeasurePreserving T μ μ) (hac : μ ≪ volume) (hDm : Measurable fun x => (D x).det)
    (hξ : IsPiecewiseDiffPartition μ T D U ξ) (hdet : ∀ᵐ x ∂μ, (D x).det ≠ 0)
    (hgen : ErgodicTheory.Entropy.IsGeneratingMod0 μ T ξ)
    (hlogρ : Integrable (fun x => Real.log ((μ.rnDeriv volume) x).toReal) μ)
    (hlogdet : Integrable (fun x => Real.log |(D x).det|) μ) :
    ErgodicTheory.Entropy.ksEntropy hT = ((∫ x, Real.log |(D x).det| ∂μ : ℝ) : EReal) := by
  rw [ksEntropy_eq_ksEntropyPartition_of_generatingMod0 hT ξ hgen,
    ksEntropyPartition_eq_integral_log_abs_det hT hac hDm hξ hdet hgen hlogρ hlogdet]

end PartitionRokhlinFormula

/-! ### Pesin's entropy formula for piecewise expanding maps -/

section Pesin

open ErgodicTheory.Entropy

/-- **Pesin's entropy formula for an absolutely continuous piecewise expanding map.**

Let `T` be a self-map of `EuclideanSpace ℝ (Fin d)` with an ergodic invariant probability measure
`μ ≪ volume`, and let `A` be a measurable, invertible, log-integrable matrix field representing the
derivative of `T` on the pieces `ξᵢ ∩ U` of a finite partition `ξ` generating mod 0: `ξ` is a
piecewise differentiable injectivity partition for `T` with derivative field
`x ↦ Matrix.toEuclideanCLM (A x)` and full-measure set `U`. Assume `A x` expands every vector by
`K > 1` at `μ`-almost every `x` and `log ρ ∈ L¹(μ)` for `ρ = dμ/d volume`. Then the
Kolmogorov–Sinai entropy equals the sum of the (all positive) Lyapunov exponents of `A`, which is
the integrated log-Jacobian: `h_μ(T) = ∑ λ⁺ = ∫ log |det A| dμ`.

The hypotheses allow `T` to be discontinuous or non-differentiable on the boundaries of the cells:
the doubling map `x ↦ 2x mod 1` of `[0, 1)` is an instance
(`ErgodicTheory.Examples.Rokhlin.pesin_formula_doublingInterval`). The proof combines Rokhlin's
formula `ksEntropy_eq_integral_log_abs_det` with `sumPosExp_eq_integral_log_abs_det_of_expanding`;
the determinants are aligned by `det_toEuclideanCLM`. -/
theorem pesin_formula_expanding {d : ℕ} [NeZero d]
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    {T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hErg : Ergodic T μ) (hac : μ ≪ volume)
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} (hA : ∀ x, (A x).det ≠ 0)
    (hAm : Measurable A) (hint : ErgodicTheory.IntegrableLogNorm A μ)
    (hint' : ErgodicTheory.IntegrableLogNorm (fun x => (A x)⁻¹) μ)
    {U : Set (EuclideanSpace ℝ (Fin d))} {m : ℕ}
    {ξ : ErgodicTheory.Entropy.MeasurePartition μ (Fin m)}
    (hξ : IsPiecewiseDiffPartition μ T (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (A x)) U ξ)
    (hgen : ErgodicTheory.Entropy.IsGeneratingMod0 μ T ξ)
    {K : ℝ} (hK : 1 < K)
    (hexp : ∀ᵐ x ∂μ, ∀ v, K * ‖v‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A x) v‖)
    (hlogρ : Integrable (fun x => Real.log ((μ.rnDeriv volume) x).toReal) μ) :
    ErgodicTheory.Entropy.ksEntropy hErg.toMeasurePreserving
        = ((ErgodicTheory.sumPosExp hErg hA hAm hint hint' : ℝ) : EReal) ∧
      ErgodicTheory.sumPosExp hErg hA hAm hint hint' = ∫ x, Real.log |(A x).det| ∂μ := by
  have hdetD : (fun x => (Matrix.toEuclideanCLM (𝕜 := ℝ) (A x)).det) = fun x => (A x).det :=
    funext fun x => det_toEuclideanCLM (A x)
  have hsum := sumPosExp_eq_integral_log_abs_det_of_expanding hErg hA hAm hint hint' hK hexp
  refine ⟨?_, hsum⟩
  have hDm : Measurable fun x => (Matrix.toEuclideanCLM (𝕜 := ℝ) (A x)).det := by
    rw [hdetD]; exact ErgodicTheory.measurable_det.comp hAm
  have hdet : ∀ᵐ x ∂μ, (Matrix.toEuclideanCLM (𝕜 := ℝ) (A x)).det ≠ 0 :=
    Filter.Eventually.of_forall fun x => by rw [det_toEuclideanCLM]; exact hA x
  have hlogdet : Integrable (fun x => Real.log |(Matrix.toEuclideanCLM (𝕜 := ℝ) (A x)).det|) μ := by
    simp only [det_toEuclideanCLM]
    exact integrable_log_abs_det hErg.toMeasurePreserving hA hAm hint hint'
  rw [ksEntropy_eq_integral_log_abs_det hErg.toMeasurePreserving hac hDm hξ hdet hgen hlogρ
    hlogdet, hsum]
  simp only [det_toEuclideanCLM]

end Pesin

end ErgodicTheory
