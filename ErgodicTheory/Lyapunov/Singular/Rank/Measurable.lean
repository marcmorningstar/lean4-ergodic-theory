/-
Copyright (c) 2026 Marcel Morgenstern. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcel Morgenstern
-/
module

public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import ErgodicTheory.Cocycle.Norm
public import ErgodicTheory.Lyapunov.Singular.Rank.Basic

/-!
# Measurability of the singular rank data

This file proves measurability results for the rank of a measurable matrix family, based on
determinants of minors: `r ≤ (A x).rank` iff some `r × r` minor of `A x` has nonzero
determinant, so each rank level set is a finite union of the measurable sets
`{x | minor-det ≠ 0}`. Here we prove the measurability of the minor determinants and the
full-rank case `A.rank = d ↔ A.det ≠ 0` (`Matrix.rank_eq_card_iff_det_ne_zero`); the general
minor characterisation of rank and the measurability of `x ↦ cocycleRank A T n x` are in
`ErgodicTheory.Lyapunov.Singular.Rank.Minor`.

## Main results

* `ErgodicTheory.measurable_minor_det`: for a measurable matrix family `A`, the
  determinant of any fixed `r × r` minor `x ↦ ((A x).submatrix s t).det` is
  measurable.
* `ErgodicTheory.measurableSet_minor_det_ne_zero`: the set where a fixed minor is
  nondegenerate, `{x | ((A x).submatrix s t).det ≠ 0}`, is measurable.
* `Matrix.rank_eq_card_iff_det_ne_zero`: for a square matrix over a field,
  `A.rank = Fintype.card n ↔ A.det ≠ 0` (the full-rank determinantal criterion).
* `ErgodicTheory.measurableSet_cocycleRank_eq_full`: the full-rank set
  `{x | cocycleRank A T n x = d}` is measurable.
-/

@[expose] public section

open MeasureTheory

namespace Matrix

variable {n R : Type*} [Fintype n] [DecidableEq n] [Field R]

-- candidate for Mathlib
/-- **Full-rank determinantal criterion.** A square matrix over a field has full
rank iff its determinant is nonzero. This is the full-rank case of the
determinantal characterisation of rank (`Matrix.le_rank_iff_exists_submatrix_det_ne_zero`). -/
theorem rank_eq_card_iff_det_ne_zero (A : Matrix n n R) :
    A.rank = Fintype.card n ↔ A.det ≠ 0 := by
  constructor
  · intro hrank hdet
    -- full rank ⇒ `range A.mulVecLin = ⊤` ⇒ `A.mulVecLin` injective ⇒ `det ≠ 0`.
    have htop : LinearMap.range A.mulVecLin = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [Module.finrank_pi (R := R)]
      exact hrank
    have hsurj : Function.Surjective A.mulVecLin := LinearMap.range_eq_top.1 htop
    have hinj : Function.Injective A.mulVecLin :=
      LinearMap.injective_iff_surjective.2 hsurj
    obtain ⟨v, hv, hAv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
    refine hv (hinj ?_)
    rw [A.mulVecLin.map_zero, Matrix.mulVecLin_apply, hAv]
  · intro hdet
    have : IsUnit A := A.isUnit_iff_isUnit_det.2 (isUnit_iff_ne_zero.2 hdet)
    exact A.rank_of_isUnit this

end Matrix

namespace ErgodicTheory

variable {X : Type*} {d : ℕ}

/-- **Measurability of a single minor's determinant.** For a measurable matrix
family `A`, the determinant of the fixed `r × r` minor selected by `s, t` depends
measurably on `x`. Each minor entry is `(A x) (s i) (t j)`, a measurable coordinate
of `A x`, and the determinant is a polynomial in those entries. -/
theorem measurable_minor_det [MeasurableSpace X] {r : ℕ}
    {A : X → Matrix (Fin d) (Fin d) ℝ} (hA : Measurable A)
    (s t : Fin r → Fin d) :
    Measurable (fun x => ((A x).submatrix s t).det) := by
  have hsub : Measurable (fun x => (A x).submatrix s t) := by
    refine measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j => ?_
    simp only [Matrix.submatrix_apply]
    exact (measurable_matrix_entry (s i) (t j)).comp hA
  exact measurable_det.comp hsub

/-- **The nondegenerate-minor set is measurable.** The set of base points where a
fixed `r × r` minor of `A x` has nonzero determinant is measurable: it is the
preimage of the measurable set `{0}ᶜ` under the measurable minor-determinant. -/
theorem measurableSet_minor_det_ne_zero [MeasurableSpace X] {r : ℕ}
    {A : X → Matrix (Fin d) (Fin d) ℝ} (hA : Measurable A)
    (s t : Fin r → Fin d) :
    MeasurableSet {x | ((A x).submatrix s t).det ≠ 0} := by
  have : {x | ((A x).submatrix s t).det ≠ 0}
      = (fun x => ((A x).submatrix s t).det) ⁻¹' {0}ᶜ := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_compl_iff,
      Set.mem_singleton_iff]
  rw [this]
  exact (measurableSet_singleton 0).compl.preimage (measurable_minor_det hA s t)

/-- **The full-rank set of the cocycle is measurable.** The set where the `n`-step cocycle
has full rank `d` is measurable. By the full-rank determinantal criterion
`Matrix.rank_eq_card_iff_det_ne_zero` it equals `{x | (cocycle A T n x).det ≠ 0}`,
the preimage of `{0}ᶜ` under the measurable determinant of the (measurable) cocycle. -/
theorem measurableSet_cocycleRank_eq_full [MeasurableSpace X]
    {A : X → Matrix (Fin d) (Fin d) ℝ} (hA : Measurable A) {T : X → X}
    (hT : Measurable T) (n : ℕ) :
    MeasurableSet {x | cocycleRank A T n x = d} := by
  have hset : {x | cocycleRank A T n x = d}
      = (fun x => (cocycle A T n x).det) ⁻¹' {0}ᶜ := by
    ext x
    rw [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff, cocycleRank]
    have h := Matrix.rank_eq_card_iff_det_ne_zero (cocycle A T n x)
    rw [Fintype.card_fin] at h
    exact h
  rw [hset]
  exact (measurableSet_singleton 0).compl.preimage
    (measurable_det.comp (measurable_cocycle hA hT n))

end ErgodicTheory
