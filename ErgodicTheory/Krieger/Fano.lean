/-
Copyright (c) 2026 Marcel Morgenstern. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcel Morgenstern
-/
module

public import ErgodicTheory.Krieger.CodeMap
public import ErgodicTheory.Entropy.Conditional.ChainRule

/-!
# A Fano-type inequality for code partitions

If two measurable codes `q g : α → Fin n` disagree only on a set of measure `δ`, then the
conditional entropy of the code partition of `q` given that of `g` is at most
`δ (1 + 2 log n) + negMulLog δ`, which tends to `0` with `δ`. This is the estimate that restores
the entropy budget after an approximate coding step in Krieger's finite generator theorem.

The proof is elementary: the tangent-line bound for the concave function `negMulLog`
(`negMulLog_le_tangent`) and the resulting bound for a finite sum of `negMulLog` terms with a
given total (`sum_negMulLog_le`), applied cell by cell of `g`.

## Main results

* `ErgodicTheory.Krieger.negMulLog_le_tangent`, `ErgodicTheory.Krieger.sum_negMulLog_le`.
* `ErgodicTheory.Krieger.condEntropyGivenPartition_codePartition_le`: the Fano-type bound.
-/

@[expose] public section

open MeasureTheory Real

namespace ErgodicTheory.Krieger

open ErgodicTheory.Entropy

/-- **Tangent-line bound for `negMulLog`.** For `x > 0` and `y ≥ 0`,
`negMulLog y ≤ negMulLog x - (y - x) (log x + 1)`; equivalently `y log (x / y) ≤ x - y`. -/
lemma negMulLog_le_tangent {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) :
    negMulLog y ≤ negMulLog x - (y - x) * (log x + 1) := by
  rcases hy.eq_or_lt with rfl | hy
  · simp only [negMulLog]; nlinarith
  · have h := Real.log_le_sub_one_of_pos (div_pos hx hy)
    rw [Real.log_div hx.ne' hy.ne'] at h
    have h' : y * (log x - log y) ≤ x - y := by
      have := mul_le_mul_of_nonneg_left h hy.le
      have hyx : y * (x / y) = x := by field_simp
      rw [mul_sub y (x / y) 1, hyx, mul_one] at this
      exact this
    simp only [negMulLog]
    nlinarith

/-- **`negMulLog` sum with a given total.** For nonnegative `r` on a finset `s` with total `b`,
`∑ negMulLog (r i) ≤ b log #s + negMulLog b`. -/
lemma sum_negMulLog_le {ι : Type*} (s : Finset ι) (r : ι → ℝ) (hr : ∀ i ∈ s, 0 ≤ r i) :
    ∑ i ∈ s, negMulLog (r i) ≤ (∑ i ∈ s, r i) * log s.card + negMulLog (∑ i ∈ s, r i) := by
  set b := ∑ i ∈ s, r i with hb
  rcases (Finset.sum_nonneg hr).eq_or_lt with hb0 | hbpos
  · have hzero : ∀ i ∈ s, r i = 0 := (Finset.sum_eq_zero_iff_of_nonneg hr).mp hb0.symm
    have hb00 : b = 0 := by rw [hb, ← hb0]
    rw [Finset.sum_congr rfl fun i hi => by rw [hzero i hi], hb00]
    simp
  · have hne : s.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      simp [h] at hbpos
    have hcard : (0 : ℝ) < s.card := by exact_mod_cast hne.card_pos
    set x := b / s.card with hx
    have hxpos : 0 < x := div_pos hbpos hcard
    calc ∑ i ∈ s, negMulLog (r i)
        ≤ ∑ i ∈ s, (negMulLog x - (r i - x) * (log x + 1)) :=
          Finset.sum_le_sum fun i hi => negMulLog_le_tangent hxpos (hr i hi)
      _ = s.card * negMulLog x - (b - s.card * x) * (log x + 1) := by
          rw [Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib]
          simp [hb]
      _ = b * log s.card + negMulLog b := by
          rw [hx, mul_div_cancel₀ _ hcard.ne', sub_self, zero_mul, sub_zero]
          simp only [negMulLog]
          rw [Real.log_div hbpos.ne' hcard.ne']
          field_simp
          ring

section Fano

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- The measure of a set splits over the fibres of a measurable code. -/
lemma sum_measure_inter_preimage_singleton {n : ℕ} {q : α → Fin n} (hq : Measurable q)
    (S : Set α) : ∑ i, μ (S ∩ q ⁻¹' {i}) = μ S := by
  have h := sum_measure_preimage_singleton (μ := μ.restrict S) Finset.univ (f := q)
    (fun y _ => hq (measurableSet_singleton y))
  simp only [Finset.coe_univ, Set.preimage_univ, Measure.restrict_apply_univ] at h
  rw [← h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Measure.restrict_apply (hq (measurableSet_singleton i)), Set.inter_comm]

/-- Real form of `sum_measure_inter_preimage_singleton` for a finite measure. -/
lemma sum_measureReal_inter_preimage_singleton [IsFiniteMeasure μ] {n : ℕ} {q : α → Fin n}
    (hq : Measurable q) (S : Set α) : ∑ i, (μ (S ∩ q ⁻¹' {i})).toReal = (μ S).toReal := by
  rw [← ENNReal.toReal_sum fun i _ => measure_ne_top μ _, sum_measure_inter_preimage_singleton hq]

/-- **Fano-type inequality for code partitions.** If the measurable codes `q g : α → Fin n` differ
on a set of measure `δ`, then `H(q | g) ≤ δ (1 + 2 log n) + negMulLog δ`. -/
theorem condEntropyGivenPartition_codePartition_le [IsProbabilityMeasure μ] {n : ℕ}
    {q g : α → Fin n} (hq : Measurable q) (hg : Measurable g) :
    condEntropyGivenPartition μ (codePartition (μ := μ) g hg).cells
        (codePartition (μ := μ) q hq).cells ≤
      (μ {x | q x ≠ g x}).toReal * (1 + 2 * log n) + negMulLog (μ {x | q x ≠ g x}).toReal := by
  set S := {x | q x ≠ g x} with hS
  have hSm : MeasurableSet S := (measurableSet_eq_fun hq hg).compl
  set G : Fin n → ℝ := fun j => (μ (g ⁻¹' {j})).toReal with hG
  set r : Fin n → Fin n → ℝ := fun j i => (μ (g ⁻¹' {j} ∩ q ⁻¹' {i})).toReal with hr
  set b : Fin n → ℝ := fun j => (μ (S ∩ g ⁻¹' {j})).toReal with hb
  have hr0 : ∀ j i, 0 ≤ r j i := fun _ _ => ENNReal.toReal_nonneg
  have hb0 : ∀ j, 0 ≤ b j := fun _ => ENNReal.toReal_nonneg
  have hrow : ∀ j, ∑ i, r j i = G j := fun j =>
    sum_measureReal_inter_preimage_singleton hq _
  have hdiag : ∀ j, r j j + b j = G j := by
    intro j
    simp only [hr, hb, hG]
    rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    have hset : S ∩ g ⁻¹' {j} = g ⁻¹' {j} \ q ⁻¹' {j} := by
      ext x
      simp only [Set.mem_sdiff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, hS,
        Set.mem_ofPred_eq]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h2, fun h => h1 (h.trans h2.symm)⟩
      · rintro ⟨h1, h2⟩; exact ⟨fun h => h2 (h.trans h1), h1⟩
    rw [hset, measure_inter_add_sdiff _ (hq (measurableSet_singleton j))]
  have hbsum : ∑ j, b j = (μ S).toReal := sum_measureReal_inter_preimage_singleton hg S
  have hG1 : ∀ j, G j ≤ 1 := fun j => by
    simp only [hG]; exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simp [prob_le_one])
  have hlogn : ∀ m : ℕ, m ≤ n → log m ≤ log n := by
    intro m hm
    rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · simp only [Nat.cast_zero, log_zero]
      exact Real.log_natCast_nonneg n
    · exact Real.log_le_log (by exact_mod_cast hmpos) (by exact_mod_cast hm)
  -- the per-cell bound
  have hcell : ∀ j, G j * condEntropyOnCell μ (g ⁻¹' {j}) (fun i => q ⁻¹' {i}) ≤
      b j * (1 + log n) + negMulLog (b j) := by
    intro j
    have hbj1 : b j ≤ 1 := (le_of_add_le_of_nonneg_right (hdiag j).le (hr0 j j)).trans (hG1 j)
    have hRHS : 0 ≤ b j * (1 + log n) + negMulLog (b j) :=
      add_nonneg (mul_nonneg (hb0 j) (by linarith [Real.log_natCast_nonneg n]))
        (negMulLog_nonneg (hb0 j) hbj1)
    rcases (show 0 ≤ G j from ENNReal.toReal_nonneg).eq_or_lt with hG0 | hGpos
    · rw [← hG0, zero_mul]; exact hRHS
    · have hchain := sum_negMulLog_row (r j) (G j) hGpos.ne' (hrow j)
      have hcellEq : G j * condEntropyOnCell μ (g ⁻¹' {j}) (fun i => q ⁻¹' {i}) =
          ∑ i, negMulLog (r j i) - negMulLog (G j) := by
        rw [hchain]; simp only [condEntropyOnCell, hr, hG]; ring
      rw [hcellEq, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      have hoff : ∑ i ∈ Finset.univ.erase j, r j i = b j := by
        have := Finset.add_sum_erase Finset.univ (r j) (Finset.mem_univ j)
        linarith [hrow j, hdiag j]
      have h1 := negMulLog_le_tangent hGpos (hr0 j j)
      have h2 := sum_negMulLog_le (Finset.univ.erase j) (r j) fun i _ => hr0 j i
      rw [hoff] at h2
      have h3 : b j * log ((Finset.univ.erase j).card : ℕ) ≤ b j * log n :=
        mul_le_mul_of_nonneg_left (hlogn _ (by simp)) (hb0 j)
      have h4 : (r j j - G j) = - b j := by linarith [hdiag j]
      have h5 : log (G j) ≤ 0 := Real.log_nonpos hGpos.le (hG1 j)
      rw [h4] at h1
      nlinarith [hb0 j]
  calc condEntropyGivenPartition μ (codePartition (μ := μ) g hg).cells
        (codePartition (μ := μ) q hq).cells
      = ∑ j, G j * condEntropyOnCell μ (g ⁻¹' {j}) (fun i => q ⁻¹' {i}) := rfl
    _ ≤ ∑ j, (b j * (1 + log n) + negMulLog (b j)) := Finset.sum_le_sum fun j _ => hcell j
    _ = (∑ j, b j) * (1 + log n) + ∑ j, negMulLog (b j) := by
        rw [Finset.sum_add_distrib, Finset.sum_mul]
    _ ≤ (∑ j, b j) * (1 + log n) + ((∑ j, b j) * log n + negMulLog (∑ j, b j)) := by
        gcongr
        have := sum_negMulLog_le Finset.univ b fun j _ => hb0 j
        simpa using this
    _ = (μ S).toReal * (1 + 2 * log n) + negMulLog (μ S).toReal := by rw [hbsum]; ring

end Fano

end ErgodicTheory.Krieger
