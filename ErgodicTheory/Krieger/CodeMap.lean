/-
Copyright (c) 2026 Marcel Morgenstern. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcel Morgenstern
-/
module

public import ErgodicTheory.Krieger.GeneratingMod0

/-!
# Code partitions and itineraries

A measurable code `c : α → Fin k` determines the `Fin k`-valued code partition
`codePartition c hc` with cells `c ⁻¹' {j}`, and the two-sided itinerary map
`itin e c : α → (ℤ → Fin k)`, `x ↦ (n ↦ c (eⁿ x))`. In Krieger's finite generator theorem
(`ErgodicTheory.Krieger.StageLemma`) the generator is the code partition of a limit code, and the
coding steps are phrased through the two-sided saturation `twoSidedSat e (codePartition c hc)`.

The one structural fact proved here, `measurable_itin`, is that the itinerary map is measurable
from `(α, twoSidedSat e (codePartition c hc))` to the product space `ℤ → Fin k`: each coordinate
`x ↦ c (eⁿ x)` has singleton preimages `(eⁿ)⁻¹(c ⁻¹' {j})`, which are measurable for the `n`-th
term of the saturation. Consequently, composing any product-measurable decoder with `itin e c`
produces a `twoSidedSat`-measurable set.

## Main definitions and results

* `ErgodicTheory.Krieger.codePartition`: the code partition of a measurable code.
* `ErgodicTheory.Krieger.itin`: the two-sided itinerary map.
* `ErgodicTheory.Krieger.measurable_itin`: measurability of the itinerary map for the two-sided
  saturation.
-/

@[expose] public section

open MeasureTheory Function MeasurableSpace Filter

namespace ErgodicTheory.Krieger

variable {α : Type*} {k : ℕ} [mα : MeasurableSpace α] {μ : Measure α}

open ErgodicTheory.Entropy

/-! ### The code partition from a measurable code symbol -/

/-- **The code partition** of a measurable code symbol `c : α → Fin k`: the `Fin k`-valued partition
whose `j`-th cell is the level set `c ⁻¹' {j} = {x | c x = j}`. Each cell is measurable (preimage of
a singleton under the measurable `c`); the cells are pairwise disjoint (distinct singletons are
disjoint) and cover `α` (every point has a code symbol). This is the partition `P` that the symbolic
code reads off; the `Fin k` index is the alphabet of the code. -/
noncomputable def codePartition (c : α → Fin k) (hc : Measurable c) :
    MeasurePartition μ (Fin k) where
  cells := fun j => c ⁻¹' {j}
  measurable := fun j => hc (measurableSet_singleton j)
  aedisjoint := by
    intro i j hij
    simp only [onFun, AEDisjoint]
    have : (c ⁻¹' {i}) ∩ (c ⁻¹' {j}) = ∅ := by
      rw [← Set.preimage_inter,
        show ({i} : Set (Fin k)) ∩ {j} = ∅ from Set.singleton_inter_eq_empty.mpr hij]
      exact Set.preimage_empty
    rw [this]; simp
  cover := by ext x; simp

@[simp] lemma codePartition_cells (c : α → Fin k) (hc : Measurable c) (j : Fin k) :
    (codePartition (μ := μ) c hc).cells j = c ⁻¹' {j} := rfl

/-! ### The itinerary map and its measurability in the two-sided saturation -/

/-- **The two-sided `P`-itinerary map** `itin e c : α → (ℤ → Fin k)`, sending a point `x` to its
two-sided code itinerary `n ↦ c (eⁿ x)`. A decoder of the symbolic code is a (product-)measurable
function of this itinerary; `measurable_itin` shows that composing such a decoder with `itin`
produces a set measurable in the two-sided saturation σ-algebra. -/
noncomputable def itin (e : α ≃ᵐ α) (c : α → Fin k) : α → (ℤ → Fin k) :=
  fun x n => c (ziter e n x)

@[simp] lemma itin_apply (e : α ≃ᵐ α) (c : α → Fin k) (x : α) (n : ℤ) :
    itin e c x n = c (ziter e n x) := rfl

/-- **The itinerary coordinate is measurable for the `n`-th saturation term.** The map
`x ↦ c (eⁿ x)` is measurable from `(α, comap (eⁿ) σ(P))` to the discrete `Fin k`: since `Fin k` is
countable it suffices to check that each singleton preimage `{x | c (eⁿ x) = j}` is
`comap (eⁿ) σ(P)`-measurable, and that set is `(eⁿ)⁻¹(P.cells j)` with `P.cells j ∈ σ(P)`. -/
theorem measurable_itin_coord (e : α ≃ᵐ α) (c : α → Fin k) (hc : Measurable c) (n : ℤ) :
    @Measurable α (Fin k)
      (MeasurableSpace.comap (ziter e n) (generatedSigmaAlgebra μ (codePartition (μ := μ) c hc))) _
      (fun x => itin e c x n) := by
  refine @measurable_to_countable' (Fin k) α _ _
    (MeasurableSpace.comap (ziter e n) (generatedSigmaAlgebra μ (codePartition (μ := μ) c hc)))
    (fun x => itin e c x n) ?_
  intro j
  have hset : (fun x => itin e c x n) ⁻¹' {j}
      = (ziter e n) ⁻¹' ((codePartition (μ := μ) c hc).cells j) := by
    ext x; simp [codePartition_cells, itin, Set.mem_preimage]
  rw [hset]
  exact ⟨(codePartition (μ := μ) c hc).cells j,
    MeasurableSpace.measurableSet_generateFrom ⟨j, rfl⟩, rfl⟩

/-- **Measurability of the itinerary map.** The two-sided itinerary map
`itin e c` is measurable from `(α, twoSidedSat e P)` to the product space `(ℤ → Fin k)`. Each
coordinate is measurable for the `n`-th saturation term `comap (eⁿ) σ(P)`
(`measurable_itin_coord`), which sits below `twoSidedSat e P` (`le_iSup`); `measurable_pi_iff`
assembles the coordinates. This is what lets a product-measurable decoder of the itinerary pull
back to a `twoSidedSat e P`-measurable set. -/
theorem measurable_itin (e : α ≃ᵐ α) (c : α → Fin k) (hc : Measurable c) :
    @Measurable α (ℤ → Fin k) (twoSidedSat e (codePartition (μ := μ) c hc)) _ (itin e c) := by
  refine (@measurable_pi_iff α ℤ (fun _ => Fin k)
    (twoSidedSat e (codePartition (μ := μ) c hc)) _ (itin e c)).mpr ?_
  intro n
  exact (measurable_itin_coord e c hc n).mono
    (le_iSup (fun m : ℤ => MeasurableSpace.comap (ziter e m)
      (generatedSigmaAlgebra μ (codePartition (μ := μ) c hc))) n) le_rfl

end ErgodicTheory.Krieger
