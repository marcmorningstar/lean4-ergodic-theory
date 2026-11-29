/-
Copyright (c) 2026 Marcel Morgenstern. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcel Morgenstern
-/
module

public import ErgodicTheory.Krieger.Tower.Rokhlin
public import ErgodicTheory.Krieger.ZIterate

/-!
# Rokhlin towers with typical bases

Given a measurable set `G` (the "typical" points), a Rokhlin tower of height `N` can be chosen so
that its base meets `Gᶜ` in measure at most `μ(Gᶜ) / N`: the `N` levels of any Rokhlin tower are
disjoint, so their intersections with `Gᶜ` have total measure at most `μ(Gᶜ)`, and one of them is
at most the average. That level is again the base of a Rokhlin tower with the same coverage.

The tower is stated through the two-sided iterates `ziter e`: the base `B` satisfies
`ziter e d b ∉ B` for `b ∈ B` and `0 < d < N`, and the tower `{y | ∃ i < N, e⁻ⁱ y ∈ B}` covers all
but `ε`.

## Main results

* `ErgodicTheory.Krieger.ziter_ziter`: composition of two-sided iterates.
* `ErgodicTheory.Krieger.exists_typical_tower`.
-/

@[expose] public section

open MeasureTheory Function Set
open scoped ENNReal

namespace ErgodicTheory.Krieger

variable {α : Type*} [MeasurableSpace α]

lemma ziter_ziter (e : α ≃ᵐ α) (m n : ℤ) (x : α) : ziter e m (ziter e n x) = ziter e (m + n) x := by
  rw [ziter_add]; rfl

lemma ziter_eq_iff (e : α ≃ᵐ α) (n : ℤ) (x y : α) : ziter e n x = y ↔ x = ziter e (-n) y := by
  constructor
  · rintro rfl; rw [ziter_ziter, neg_add_cancel, ziter_zero]; rfl
  · rintro rfl; rw [ziter_ziter, add_neg_cancel, ziter_zero]; rfl

lemma image_iterate_eq_preimage_ziter (e : α ≃ᵐ α) (i : ℕ) (B : Set α) :
    (e : α → α)^[i] '' B = ziter e (-(i : ℤ)) ⁻¹' B := by
  ext y
  simp only [Set.mem_image, Set.mem_preimage]
  constructor
  · rintro ⟨b, hb, rfl⟩
    rw [← ziter_natCast, ziter_ziter, neg_add_cancel, ziter_zero]; exact hb
  · intro hy
    refine ⟨_, hy, ?_⟩
    rw [← ziter_natCast, ziter_ziter, add_neg_cancel, ziter_zero]; rfl

variable [StandardBorelSpace α] {μ : Measure α} [IsProbabilityMeasure μ]

/-- **Rokhlin tower with a typical base.** For an ergodic measure-preserving automorphism of a
non-atomic standard Borel probability space, a height `N ≥ 1`, `ε > 0` and a measurable set `G`,
there is a measurable base `B` whose first `N` two-sided iterates are disjoint, whose tower covers
all but `ε`, and with `N · μ(B \ G) ≤ μ(Gᶜ)`. -/
theorem exists_typical_tower [NullSingletonClass μ] (e : α ≃ᵐ α)
    (he : MeasurePreserving (e : α → α) μ μ) (herg : Ergodic (e : α → α) μ) {N : ℕ} (hN : 1 ≤ N)
    {ε : ℝ} (hε : 0 < ε) {G : Set α} (hG : MeasurableSet G) :
    ∃ B : Set α, MeasurableSet B ∧
      (∀ b ∈ B, ∀ d : ℕ, 0 < d → d < N → ziter e d b ∉ B) ∧
      1 - ENNReal.ofReal ε < μ {y | ∃ i : ℕ, i < N ∧ ziter e (-(i : ℤ)) y ∈ B} ∧
      (N : ℝ≥0∞) * μ (B \ G) ≤ μ Gᶜ := by
  obtain ⟨B, hB, hdisj, hcov⟩ := rokhlin_tower e he herg N hN ε hε
  set L : ℕ → Set α := fun i => ziter e (-(i : ℤ)) ⁻¹' B with hL
  have hLm : ∀ i, MeasurableSet (L i) := fun i => measurable_ziter e _ hB
  have hLdisj : ∀ i j : Fin N, i ≠ j → Disjoint (L i) (L j) := by
    intro i j hij
    have := hdisj hij
    simpa only [Function.onFun, image_iterate_eq_preimage_ziter] using this
  have hcovset : (⋃ i : Fin N, (e : α → α)^[i] '' B) =
      {y | ∃ i : ℕ, i < N ∧ ziter e (-(i : ℤ)) y ∈ B} := by
    ext y
    simp only [Set.mem_iUnion, image_iterate_eq_preimage_ziter, Set.mem_preimage,
      Set.mem_ofPred_eq]
    exact ⟨fun ⟨i, hi⟩ => ⟨i, i.2, hi⟩, fun ⟨i, hi, h⟩ => ⟨⟨i, hi⟩, h⟩⟩
  -- the level meeting `Gᶜ` least
  have hsum : ∑ i : Fin N, μ (L i \ G) ≤ μ Gᶜ := by
    rw [← tsum_fintype (L := .unconditional _),
      ← measure_iUnion (f := fun i : Fin N => L i \ G) ?_ (fun i => (hLm i).diff hG)]
    · exact measure_mono (Set.iUnion_subset fun i x hx => hx.2)
    · intro i j hij
      exact (hLdisj i j hij).mono Set.sdiff_subset Set.sdiff_subset
  obtain ⟨j, hj⟩ : ∃ j : Fin N, (N : ℝ≥0∞) * μ (L j \ G) ≤ μ Gᶜ := by
    have hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
    obtain ⟨j, -, hjmin⟩ := Finset.exists_min_image Finset.univ (fun i : Fin N => μ (L i \ G)) hne
    refine ⟨j, le_trans ?_ hsum⟩
    calc (N : ℝ≥0∞) * μ (L j \ G) = ∑ _i : Fin N, μ (L j \ G) := by simp
      _ ≤ ∑ i : Fin N, μ (L i \ G) := Finset.sum_le_sum fun i _ => hjmin i (Finset.mem_univ _)
  refine ⟨L j, hLm j, ?_, ?_, hj⟩
  · intro b hb d hd0 hdN hdb
    simp only [hL, Set.mem_preimage] at hb hdb
    rw [ziter_ziter] at hdb
    have hdisj' := hLdisj ⟨0, by omega⟩ ⟨d, hdN⟩ (by simp [Fin.ext_iff]; omega)
    have hmem0 : ziter e (-(j : ℤ) + d) b ∈ L 0 := by
      simp only [hL, Set.mem_preimage]; simpa using hdb
    have hmemd : ziter e (-(j : ℤ) + d) b ∈ L d := by
      simp only [hL, Set.mem_preimage]
      rw [ziter_ziter]
      convert hb using 2; ring
    exact Set.disjoint_left.mp hdisj' hmem0 hmemd
  · have hset : {y | ∃ i : ℕ, i < N ∧ ziter e (-(i : ℤ)) y ∈ L j} =
        ziter e (-(j : ℤ)) ⁻¹' {y | ∃ i : ℕ, i < N ∧ ziter e (-(i : ℤ)) y ∈ B} := by
      ext y
      simp only [hL, Set.mem_preimage, Set.mem_ofPred_eq, ziter_ziter]
      refine exists_congr fun i => and_congr_right fun _ => ?_
      rw [add_comm]
    rw [hset, (measurePreserving_ziter e he _).measure_preimage, ← hcovset]
    · exact hcov
    · rw [← hcovset]
      exact (MeasurableSet.iUnion fun i => by
        rw [image_iterate_eq_preimage_ziter]; exact measurable_ziter e _ hB).nullMeasurableSet

end ErgodicTheory.Krieger
