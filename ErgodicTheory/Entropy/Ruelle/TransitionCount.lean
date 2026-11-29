/-
Copyright (c) 2026 Marcel Morgenstern. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcel Morgenstern
-/
module

public import ErgodicTheory.Entropy.Conditional.ChainRule
public import ErgodicTheory.Entropy.Partition.JoinSubadditive
public import ErgodicTheory.Entropy.KolmogorovSinai.Bounds

/-!
# Partition entropy bounded by the averaged one-step transition count

For a measure-preserving map `T` of a probability space and a finite measurable partition `P`,
let the transition count of the cell `Pᵢ` be the number of cells `Pⱼ` that `T` sends a
positive-measure part of `Pᵢ` into:

`Nᵢ = #{j | μ (Pᵢ ∩ T⁻¹ Pⱼ) ≠ 0}`.

This file proves the classical counting bound behind Ruelle's inequality (Mañé, *Ergodic theory
and differentiable dynamics*, Lemma IV.12.4; Katok–Hasselblatt, Thm. S.2.13):

`h(P, T) ≤ ∑ᵢ μ(Pᵢ) · log Nᵢ`.

Only cells of positive measure and transitions of positive measure are counted, so the bound is
insensitive to null sets.

## Proof

By the chain rule `H(α ∨ β) = H(α) + ∑ₐ μ(Aₐ) H(β | Aₐ)`
(`entropy_join_eq_add_condEntropyGivenPartition`) and the Jensen bound
`H(β | Aₐ) ≤ log #{b | μ(Aₐ ∩ B_b) ≠ 0}` (`condEntropyOnCell_le_log`), adding one more
time step to the iterated join `⋁ₖ₌₀ᵐ⁻¹ T⁻ᵏP` costs at most
`∑ₐ μ(Cₐ) log N_{a(m-1)}`: an atom `Cₐ` lies inside `T^{-(m-1)} P_{a(m-1)}`, so it can only meet
those `T⁻ᵐ Pⱼ` with `μ(P_{a(m-1)} ∩ T⁻¹Pⱼ) ≠ 0`. Grouping the atoms by their last symbol and using
`T`-invariance of `μ` gives `∑ᵢ μ(Pᵢ) log Nᵢ`. Induction and the Fekete limit conclude.

## Main definitions

* `ErgodicTheory.Entropy.transitionCount`: the one-step transition count `Nᵢ`.

## Main results

* `ErgodicTheory.Entropy.condEntropyOnCell_le_log`: the conditional entropy of a partition on a
  cell is at most the log of the number of cells it meets in positive measure.
* `ErgodicTheory.Entropy.ksEntropySeq_succ_le`: the one-step increment bound.
* `ErgodicTheory.Entropy.ksEntropyPartition_le_transitionCount`:
  `h(P, T) ≤ ∑ᵢ μ(Pᵢ) log (max 1 Nᵢ)`.

## References

* R. Mañé, *Ergodic theory and differentiable dynamics*, Springer 1987, §IV.12.
* A. Katok, B. Hasselblatt, *Introduction to the modern theory of dynamical systems*, CUP 1995,
  Supplement, Thm. S.2.13.
-/

@[expose] public section

open MeasureTheory Function Filter Topology

namespace ErgodicTheory.Entropy

variable {α : Type*} {ι κ : Type*} [MeasurableSpace α]

/-- **Jensen bound for a finite probability vector with small support.** If `p ≥ 0` sums to `1`
and vanishes outside the finset `S`, then `∑ negMulLog (p j) ≤ log #S`. -/
lemma sum_negMulLog_le_log_card [Fintype κ] (p : κ → ℝ) (S : Finset κ)
    (hp : ∀ j, 0 ≤ p j) (hsum : ∑ j, p j = 1) (hS : ∀ j ∉ S, p j = 0) :
    ∑ j, Real.negMulLog (p j) ≤ Real.log S.card := by
  have hSne : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have : ∑ j, p j = 0 := Finset.sum_eq_zero fun j _ => hS j (by simp [h])
    rw [hsum] at this
    exact one_ne_zero this
  have hH : ∑ j, Real.negMulLog (p j) = ∑ j ∈ S, Real.negMulLog (p j) :=
    (Finset.sum_subset S.subset_univ fun j _ hj => by rw [hS j hj, Real.negMulLog_zero]).symm
  have hsumS : ∑ j ∈ S, p j = 1 := by
    rw [← hsum]; exact Finset.sum_subset S.subset_univ fun j _ hj => hS j hj
  set k : ℝ := (S.card : ℝ) with hk
  have hk_pos : 0 < k := by rw [hk]; exact_mod_cast Finset.card_pos.mpr hSne
  have hjensen :
      (∑ j ∈ S, k⁻¹ • Real.negMulLog (p j)) ≤ Real.negMulLog (∑ j ∈ S, k⁻¹ • p j) := by
    refine Real.concaveOn_negMulLog.le_map_sum (fun j _ => (inv_pos.mpr hk_pos).le) ?_
      (fun j _ => Set.mem_Ici.mpr (hp j))
    rw [Finset.sum_const, nsmul_eq_mul, ← hk, mul_inv_cancel₀ hk_pos.ne']
  have hLHS : (∑ j ∈ S, k⁻¹ • Real.negMulLog (p j)) = k⁻¹ * ∑ j, Real.negMulLog (p j) := by
    rw [hH, Finset.mul_sum]; simp only [smul_eq_mul]
  have hRHS : Real.negMulLog (∑ j ∈ S, k⁻¹ • p j) = k⁻¹ * Real.log k := by
    simp only [smul_eq_mul, ← Finset.mul_sum, hsumS, mul_one]
    rw [Real.negMulLog, Real.log_inv]; ring
  rw [hLHS, hRHS] at hjensen
  exact le_of_mul_le_mul_left hjensen (inv_pos.mpr hk_pos)

/-- **Conditional entropy on a cell is at most the log of the number of positive-measure
intersections.** For a measurable set `A` and a finite measurable partition `Q`, if at most `n`
cells `Q_b` meet `A` in positive measure (and `n ≥ 1`), then `H(Q | A) ≤ log n`. -/
lemma condEntropyOnCell_le_log [Fintype κ] {μ : Measure α} [IsFiniteMeasure μ]
    (Q : MeasurePartition μ κ) {A : Set α} (hA : MeasurableSet A) {n : ℕ} (hn : 1 ≤ n)
    (hcount : (Finset.univ.filter fun b => μ (A ∩ Q.cells b) ≠ 0).card ≤ n) :
    condEntropyOnCell μ A Q.cells ≤ Real.log n := by
  classical
  have hlogn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  by_cases hA0 : (μ A).toReal = 0
  · simp only [condEntropyOnCell, hA0, div_zero, Real.negMulLog_zero, Finset.sum_const_zero]
    exact hlogn
  set S := Finset.univ.filter fun b => μ (A ∩ Q.cells b) ≠ 0
  have hsum : ∑ b, (μ (A ∩ Q.cells b)).toReal / (μ A).toReal = 1 := by
    rw [← Finset.sum_div, ← ENNReal.toReal_sum (fun b _ => measure_ne_top μ _),
      ← Q.measure_eq_sum_inter hA, div_self hA0]
  have hS : ∀ b ∉ S, (μ (A ∩ Q.cells b)).toReal / (μ A).toReal = 0 := by
    intro b hb
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hb
    simp [hb]
  refine (sum_negMulLog_le_log_card _ S (fun b => by positivity) hsum hS).trans ?_
  rcases Nat.eq_zero_or_pos S.card with h0 | hpos
  · rw [h0, Nat.cast_zero, Real.log_zero]; exact hlogn
  · exact Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hcount)

open Classical in
/-- The one-step transition count of the cell `Pᵢ`: the number of cells `Pⱼ` such that a
positive-measure part of `Pᵢ` is mapped by `T` into `Pⱼ`, i.e. `#{j | μ (Pᵢ ∩ T⁻¹ Pⱼ) ≠ 0}`. -/
noncomputable def transitionCount [Fintype ι] {μ : Measure α} {T : α → α}
    (P : MeasurePartition μ ι) (i : ι) : ℕ :=
  (Finset.univ.filter fun j => μ (P.cells i ∩ T ⁻¹' P.cells j) ≠ 0).card

/-- The weight `log (max 1 Nᵢ)` attached to a cell; it is nonnegative. -/
lemma log_max_one_transitionCount_nonneg [Fintype ι] {μ : Measure α} {T : α → α}
    (P : MeasurePartition μ ι) (i : ι) :
    0 ≤ Real.log (max 1 (transitionCount (T := T) P i) : ℕ) :=
  Real.log_nonneg (by exact_mod_cast le_max_left _ _)

/-- The atoms of the `m`-fold join lie inside the pullback of their last symbol. -/
lemma ksJoin_cells_subset_last [Fintype ι] {μ : Measure α} {T : α → α}
    (hT : MeasurePreserving T μ μ) (P : MeasurePartition μ ι) {m : ℕ} (a : Fin (m + 1) → ι) :
    (ksJoin hT P (m + 1)).cells a ⊆ (T^[m]) ⁻¹' P.cells (a (Fin.last m)) := by
  rw [ksJoin_cells, ksJoinCells_apply]
  exact Set.iInter_subset_of_subset (Fin.last m) (by simp)

/-- **One-step increment bound.** Adding one more time step to the iterated join costs at most
the averaged log transition count:
`H(⋁ₖ₌₀ᵐ⁺¹ T⁻ᵏP) ≤ H(⋁ₖ₌₀ᵐ T⁻ᵏP) + ∑ᵢ μ(Pᵢ) log (max 1 Nᵢ)`. -/
lemma ksEntropySeq_succ_le [Fintype ι] {μ : Measure α} [IsProbabilityMeasure μ] {T : α → α}
    (hT : MeasurePreserving T μ μ) (P : MeasurePartition μ ι) (m : ℕ) :
    ksEntropySeq hT P (m + 1 + 1) ≤ ksEntropySeq hT P (m + 1)
      + ∑ i, (μ (P.cells i)).toReal * Real.log (max 1 (transitionCount (T := T) P i) : ℕ) := by
  classical
  set A := ksJoin hT P (m + 1) with hAdef
  set Q : MeasurePartition μ (Fin 1 → ι) := (ksJoin hT P 1).pullback (hT.iterate (m + 1))
    with hQ
  set w : ι → ℝ := fun i => Real.log (max 1 (transitionCount (T := T) P i) : ℕ) with hw
  have hw0 : ∀ i, 0 ≤ w i := fun i => log_max_one_transitionCount_nonneg P i
  -- Rewrite the `(m+2)`-entropy as the entropy of `A ∨ Q`.
  have hreindex : ksEntropySeq hT P (m + 1 + 1) = entropy μ (joinCells A.cells Q.cells) := by
    rw [ksEntropySeq, ← entropy_reindex μ (Fin.appendEquiv (m + 1) 1)
      (ksJoin hT P (m + 1 + 1)).cells, entropy_def, entropy_def]
    refine Finset.sum_congr rfl fun p _ => ?_
    obtain ⟨a, b⟩ := p
    have hcell : (ksJoin hT P (m + 1 + 1)).cells (Fin.appendEquiv (m + 1) 1 (a, b))
        = joinCells A.cells Q.cells (a, b) := by
      simp only [ksJoin_cells, joinCells_apply, hQ, hAdef, MeasurePartition.pullback_cells]
      exact ksJoinCells_append P.cells T (m + 1) 1 a b
    rw [hcell]
  rw [hreindex, entropy_join_eq_add_condEntropyGivenPartition, ksEntropySeq,
    condEntropyGivenPartition]
  gcongr
  -- Per-atom bound `μ(Cₐ) H(Q | Cₐ) ≤ μ(Cₐ) w(a last)`.
  have hcell : ∀ a, (μ (A.cells a)).toReal * condEntropyOnCell μ (A.cells a) Q.cells
      ≤ (μ (A.cells a)).toReal * w (a (Fin.last m)) := by
    intro a
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    refine condEntropyOnCell_le_log Q (A.measurable a) (le_max_left _ _) ?_
    refine (Finset.card_le_card_of_injOn (fun b => b 0) ?_ ?_).trans (le_max_right _ _)
    · intro b hb
      simp only [Finset.coe_filter, Finset.mem_univ, true_and] at hb ⊢
      intro h0
      apply hb
      refine measure_mono_null
        (Set.inter_subset_inter (ksJoin_cells_subset_last hT P a) subset_rfl) ?_
      · -- `μ (T^{-m} Pᵢ ∩ T^{-(m+1)} (ksJoin 1 b)) = μ (Pᵢ ∩ T⁻¹ P_{b 0})`.
        have hpre : (T^[m]) ⁻¹' P.cells (a (Fin.last m)) ∩ Q.cells b
            = (T^[m]) ⁻¹' (P.cells (a (Fin.last m)) ∩ T ⁻¹' P.cells (b 0)) := by
          simp only [hQ, MeasurePartition.pullback_cells, ksJoin_cells, ksJoinCells_apply,
            Set.preimage_inter, Set.preimage_iInter]
          congr 1
          ext x
          simp only [Set.mem_iInter, Set.mem_preimage]
          constructor
          · intro h
            have := h 0
            simpa [← Function.iterate_succ_apply' T m] using this
          · intro h k
            rw [Subsingleton.elim k 0]
            simpa [← Function.iterate_succ_apply' T m] using h
        rw [hpre, (hT.iterate m).measure_preimage
          ((P.measurable _).inter ((P.measurable _).preimage hT.measurable)).nullMeasurableSet]
        exact h0
    · intro b _ b' _ h
      funext k
      rw [Subsingleton.elim k 0]
      exact h
  refine (Finset.sum_le_sum fun a _ => hcell a).trans ?_
  -- Group atoms by their last symbol.
  rw [← Finset.sum_fiberwise Finset.univ (fun a : Fin (m + 1) → ι => a (Fin.last m))]
  refine Finset.sum_le_sum fun i _ => ?_
  have hfib : ∀ a ∈ Finset.univ.filter (fun a : Fin (m + 1) → ι => a (Fin.last m) = i),
      (μ (A.cells a)).toReal * w (a (Fin.last m)) = (μ (A.cells a)).toReal * w i := by
    intro a ha
    rw [(Finset.mem_filter.mp ha).2]
  rw [Finset.sum_congr rfl hfib, ← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (hw0 i)
  -- `∑_{a(m)=i} μ(Cₐ) ≤ μ(T^{-m} Pᵢ) = μ(Pᵢ)`.
  rw [← ENNReal.toReal_sum (fun a _ => measure_ne_top μ _)]
  refine ENNReal.toReal_mono (measure_ne_top μ _) ?_
  rw [← measure_biUnion_finset₀ (fun a _ b _ hab => A.aedisjoint hab)
    (fun a _ => (A.measurable a).nullMeasurableSet)]
  calc μ (⋃ a ∈ Finset.univ.filter (fun a : Fin (m + 1) → ι => a (Fin.last m) = i), A.cells a)
      ≤ μ ((T^[m]) ⁻¹' P.cells i) := by
        refine measure_mono (Set.iUnion₂_subset fun a ha => ?_)
        rw [← (Finset.mem_filter.mp ha).2]
        exact ksJoin_cells_subset_last hT P a
    _ = μ (P.cells i) := (hT.iterate m).measure_preimage (P.measurable i).nullMeasurableSet

/-- **Linear growth bound for the iterated-join entropy.**
`H(⋁ₖ₌₀ᵐ T⁻ᵏP) ≤ H(P) + m · ∑ᵢ μ(Pᵢ) log (max 1 Nᵢ)`. -/
lemma ksEntropySeq_succ_le_entropy_add [Fintype ι] {μ : Measure α} [IsProbabilityMeasure μ]
    {T : α → α} (hT : MeasurePreserving T μ μ) (P : MeasurePartition μ ι) (m : ℕ) :
    ksEntropySeq hT P (m + 1) ≤ entropy μ P.cells
      + m * ∑ i, (μ (P.cells i)).toReal * Real.log (max 1 (transitionCount (T := T) P i) : ℕ) := by
  induction m with
  | zero => simp [ksEntropySeq_one]
  | succ m ih =>
    refine (ksEntropySeq_succ_le hT P m).trans ?_
    rw [Nat.cast_succ]
    linarith

/-- **Ruelle's counting bound.** The Kolmogorov–Sinai entropy of `T` relative to `P` is at most
the `μ`-average of the log one-step transition counts:

`h(P, T) ≤ ∑ᵢ μ(Pᵢ) · log (max 1 #{j | μ(Pᵢ ∩ T⁻¹Pⱼ) ≠ 0})`. -/
theorem ksEntropyPartition_le_transitionCount [Fintype ι] {μ : Measure α}
    [IsProbabilityMeasure μ] {T : α → α} (hT : MeasurePreserving T μ μ)
    (P : MeasurePartition μ ι) :
    ksEntropyPartition hT P
      ≤ ∑ i, (μ (P.cells i)).toReal * Real.log (max 1 (transitionCount (T := T) P i) : ℕ) := by
  set c := ∑ i, (μ (P.cells i)).toReal * Real.log (max 1 (transitionCount (T := T) P i) : ℕ)
  set H := entropy μ P.cells
  -- `H(⋁ₖ₌₀ⁿ⁻¹) / n ≤ H / n + c` for `n ≥ 1`, and the right side tends to `c`.
  have hbound : ∀ᶠ n : ℕ in atTop, ksEntropySeq hT P n / n ≤ H / n + c := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hpos : (0 : ℝ) < (m + 1 : ℕ) := by positivity
    have hc0 : 0 ≤ c := Finset.sum_nonneg fun i _ =>
      mul_nonneg ENNReal.toReal_nonneg (log_max_one_transitionCount_nonneg P i)
    rw [div_le_iff₀ hpos, add_mul, div_mul_cancel₀ _ hpos.ne']
    have := ksEntropySeq_succ_le_entropy_add hT P m
    have hm : (m : ℝ) * c ≤ ((m + 1 : ℕ) : ℝ) * c :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ m) hc0
    linarith
  have hlim : Tendsto (fun n : ℕ => H / n + c) atTop (𝓝 c) := by
    simpa using (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).add_const c
  exact le_of_tendsto_of_tendsto (tendsto_ksEntropySeq hT P) hlim hbound

end ErgodicTheory.Entropy
