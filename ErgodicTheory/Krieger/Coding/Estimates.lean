/-
Copyright (c) 2026 Marcel Morgenstern. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcel Morgenstern
-/
module

public import ErgodicTheory.Krieger.Coding.Measurable
public import ErgodicTheory.Krieger.SMB.TypicalNames

/-!
# Counting and measure estimates for the coding step

* `nullSingletonClass_of_aperiodic`: an aperiodic automorphism has no atoms.
* `cnt_actWord_eq_visitCount`: the active positions of a column are the visits to `F₀`.
* `card_free_ge`: a column with `ν` active positions has at least `J - D` free slots, whenever
  every slot `j < J` lies below `ν` (`slotPos_lt_of_mul_le`).
* `measure_stageFree_ge`: the new free set has measure at least `(J - D) μ(B)`.
* `measure_tower_eq`: the tower over `B` has measure `N μ(B)`.
-/

@[expose] public section

open MeasureTheory Function Set Filter MeasurableSpace
open scoped ENNReal

namespace ErgodicTheory.Krieger

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- **Aperiodic automorphisms have no atoms.** -/
theorem nullSingletonClass_of_aperiodic [IsProbabilityMeasure μ] [MeasurableSingletonClass α]
    {e : α ≃ᵐ α} (he : MeasurePreserving (e : α → α) μ μ) (hap : Aperiodic e μ) :
    NullSingletonClass μ := by
  refine ⟨fun x => ?_⟩
  by_cases hper : ∃ i j : ℕ, i < j ∧ ziter e i x = ziter e j x
  · obtain ⟨i, j, hij, hx⟩ := hper
    have hfix : ziter e ((j : ℤ) - i) x = x := by
      have h := congrArg (ziter e (-(i : ℤ))) hx
      rw [ziter_ziter, ziter_ziter, neg_add_cancel, ziter_zero] at h
      rw [show (j : ℤ) - i = -i + j by ring]; exact h.symm
    refine le_antisymm ?_ bot_le
    calc μ {x} ≤ μ {y | ziter e ((j : ℤ) - i) y = y} :=
          measure_mono (Set.singleton_subset_iff.mpr hfix)
      _ = 0 := hap _ (by omega)
  · push Not at hper
    have hsing : ∀ j : ℕ, μ {ziter e j x} = μ {x} := by
      intro j
      have : ({ziter e j x} : Set α) = ziter e (-(j : ℤ)) ⁻¹' {x} := by
        ext y
        simp only [Set.mem_singleton_iff, Set.mem_preimage]
        rw [eq_comm, ziter_eq_iff, eq_comm]
      rw [this, (measurePreserving_ziter e he _).measure_preimage
        (measurableSet_singleton x).nullMeasurableSet]
    by_contra hpos
    obtain ⟨M, hM⟩ := ENNReal.exists_nat_mul_gt hpos (measure_ne_top μ univ)
    have hdisj : Pairwise (Disjoint on fun j : Fin M => ({ziter e j x} : Set α)) := by
      intro i j hij
      refine Set.disjoint_singleton.mpr fun h => ?_
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h' | h'
      · exact hper _ _ h' h
      · exact hper _ _ h' h.symm
    have hsum : (M : ℝ≥0∞) * μ {x} = μ (⋃ j : Fin M, ({ziter e j x} : Set α)) := by
      rw [measure_iUnion hdisj fun j => measurableSet_singleton _,
        tsum_fintype (L := .unconditional _)]
      simp only [hsing, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact absurd (hsum ▸ hM) (not_lt.mpr (measure_mono (Set.subset_univ _)))


lemma cnt_actWord_eq_visitCount (e : α ≃ᵐ α) (F₀ : Set α) (N : ℕ) (b : α) :
    cnt (actWord e F₀ b) 0 N = visitCount e F₀ N b := by
  classical
  unfold cnt visitCount
  symm
  refine Finset.card_bij (fun (i : Fin N) _ => ((i : ℕ) : ℤ)) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp only [Finset.mem_filter, Finset.mem_Ico, actWord, ziter_natCast, decide_eq_true_eq]
    exact ⟨⟨by positivity, by exact_mod_cast i.2⟩, hi⟩
  · intro i _ j _ h
    exact Fin.ext (by exact_mod_cast h)
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_Ico, actWord, decide_eq_true_eq] at hj
    refine ⟨⟨j.toNat, by omega⟩, ?_, by simp; omega⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← ziter_natCast, Int.toNat_of_nonneg hj.1.1]
    exact hj.2

/-- Slots below a bound fit into a column with `ν` active positions. -/
lemma slotPos_lt_of_mul_le {r j ν : ℕ} (hr : 2 ≤ r) (hν : r + 3 ≤ ν)
    (hj : j * r ≤ (ν - (r + 3)) * (r - 1)) : slotPos r j < ν := by
  rw [slotPos_eq r j hr]
  have h1 : (r - 1) * (j / (r - 1)) ≤ j := Nat.mul_div_le j (r - 1)
  have hr' : j * r = (r - 1) * j + j := by
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    ring
  have h2 : (r - 1) * (j + j / (r - 1)) ≤ (r - 1) * (ν - (r + 3)) := by
    rw [Nat.mul_add, Nat.mul_comm (r - 1) (ν - (r + 3))]
    omega
  have h3 := Nat.le_of_mul_le_mul_left h2 (by omega : 0 < r - 1)
  omega

lemma slotPos_injective {r : ℕ} (hr : 2 ≤ r) : Function.Injective (slotPos r) :=
  (strictMono_nat_of_lt_succ fun j => slotPos_lt_slotPos hr (Nat.lt_succ_self j)).injective

open Classical in
/-- **Free slots of a column.** If every slot `j < J` lies below the number of active positions of
the column of `b`, then at least `J - D` positions of the column are free slots. -/
lemma card_free_ge {e : α ≃ᵐ α} {F₀ : Set α} {N r D J : ℕ} (hr : 2 ≤ r) {b : α}
    (hJ : ∀ j < J, slotPos r j < cnt (actWord e F₀ b) 0 N) :
    J - D ≤ (Finset.univ.filter fun i : Fin N => (e : α → α)^[i] b ∈ F₀ ∧
      ∃ j, D ≤ j ∧ role r (cnt (actWord e F₀ b) 0 i) = .slot j).card := by
  set s := actWord e F₀ b with hs
  rcases le_or_gt J D with hJD | hJD
  · simp [Nat.sub_eq_zero_of_le hJD]
  have hex : ∀ j : Fin J, ∃ u : Fin N, s (u : ℤ) = true ∧ cnt s 0 (u : ℤ) = slotPos r j := by
    intro j
    obtain ⟨u, h1, h2, h3, h4⟩ := exists_cnt_eq (s := s) (a := 0) N (v := slotPos r j)
      (by simpa using hJ j j.2)
    refine ⟨⟨u.toNat, by omega⟩, ?_, ?_⟩
    · simpa [Int.toNat_of_nonneg h1] using h3
    · simpa [Int.toNat_of_nonneg h1] using h4
  choose g hgs hgc using hex
  have hN : 0 < N := (g ⟨D, hJD⟩).pos
  let f : ℕ → Fin N := fun j => if h : j < J then g ⟨j, h⟩ else ⟨0, hN⟩
  calc J - D = (Finset.Ico D J).card := (Nat.card_Ico D J).symm
    _ ≤ _ := by
      refine Finset.card_le_card_of_injOn f ?_ ?_
      · intro j hj
        rw [Finset.coe_Ico, Set.mem_Ico] at hj
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, f,
          dite_eq_left hj.2]
        refine ⟨?_, j, hj.1, ?_⟩
        · have := hgs ⟨j, hj.2⟩
          simp only [hs, actWord, ziter_natCast] at this
          exact of_decide_eq_true this
        · rw [hgc ⟨j, hj.2⟩]; exact role_slotPos r j hr
      · intro j₁ hj₁ j₂ hj₂ h
        rw [Finset.coe_Ico, Set.mem_Ico] at hj₁ hj₂
        simp only [f, dite_eq_left hj₁.2, dite_eq_left hj₂.2] at h
        have := (hgc ⟨j₁, hj₁.2⟩).symm.trans ((congrArg (fun u : Fin N => cnt s 0 (u : ℤ)) h).trans
          (hgc ⟨j₂, hj₂.2⟩))
        exact slotPos_injective hr this

variable {e : α ≃ᵐ α} {B F₀ : Set α} {N r D : ℕ}

lemma towerDisjoint_levels (htower : TowerDisjoint e B N) {x : α} {i i' : ℕ} (hi' : i' < N)
    (h : i < i') (hx : ziter e (-(i : ℤ)) x ∈ B) : ziter e (-(i' : ℤ)) x ∉ B := by
  intro hx'
  refine htower _ hx' (i' - i) (by omega) (by omega) ?_
  rw [ziter_ziter]
  convert hx using 2
  push_cast [Nat.cast_sub h.le]
  ring

lemma tower_eq_iUnion (B : Set α) (N : ℕ) :
    {x | ∃ i : ℕ, i < N ∧ ziter e (-(i : ℤ)) x ∈ B} = ⋃ i : Fin N, ziter e (-(i : ℤ)) ⁻¹' B := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage]
  exact ⟨fun ⟨i, hi, h⟩ => ⟨⟨i, hi⟩, h⟩, fun ⟨i, h⟩ => ⟨i, i.2, h⟩⟩

lemma pairwise_disjoint_towerLevels (htower : TowerDisjoint e B N) (C : Fin N → Set α)
    (hC : ∀ i, C i ⊆ B) :
    Pairwise (Disjoint on fun i : Fin N => ziter e (-(i : ℤ)) ⁻¹' C i) := by
  intro i j hij
  refine Set.disjoint_left.mpr fun x hxi hxj => ?_
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
  · exact towerDisjoint_levels htower j.2 h (hC i hxi) (hC j hxj)
  · exact towerDisjoint_levels htower i.2 h (hC j hxj) (hC i hxi)

/-- **The measure of the tower.** -/
lemma measure_tower_eq (he : MeasurePreserving (e : α → α) μ μ) (htower : TowerDisjoint e B N)
    (hB : MeasurableSet B) :
    μ {x | ∃ i : ℕ, i < N ∧ ziter e (-(i : ℤ)) x ∈ B} = N * μ B := by
  rw [tower_eq_iUnion, measure_iUnion (pairwise_disjoint_towerLevels htower (fun _ => B)
    fun _ => le_rfl) fun i => measurable_ziter e _ hB, tsum_fintype (L := .unconditional _)]
  simp only [(measurePreserving_ziter e he _).measure_preimage hB.nullMeasurableSet,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

open Classical in
/-- **The measure of the new free set.** -/
theorem measure_stageFree_ge (he : MeasurePreserving (e : α → α) μ μ)
    (htower : TowerDisjoint e B N) (hB : MeasurableSet B) (hF₀ : MeasurableSet F₀)
    (hr : 2 ≤ r) {J : ℕ} (hJ : ∀ b ∈ B, ∀ j < J, slotPos r j < cnt (actWord e F₀ b) 0 N) :
    ((J - D : ℕ) : ℝ≥0∞) * μ B ≤ μ (stageFree e F₀ B N r D) := by
  set A : Fin N → Set α := fun i => {b | (e : α → α)^[i] b ∈ F₀ ∧
    ∃ j, D ≤ j ∧ role r (cnt (actWord e F₀ b) 0 i) = .slot j}
  have hA : ∀ i, MeasurableSet (A i) := by
    intro i
    have : A i = (e : α → α)^[i] ⁻¹' F₀ ∩ ((fun s => cnt s 0 i) ∘ actWord e F₀) ⁻¹'
        {n : ℕ | ∃ j, D ≤ j ∧ role r n = .slot j} := rfl
    rw [this]
    exact (hF₀.preimage (e.measurable.iterate i)).inter
      ((measurable_cnt_zero i).comp (measurable_actWord e hF₀) (Set.to_countable _).measurableSet)
  have hsub : (⋃ i : Fin N, ziter e (-(i : ℤ)) ⁻¹' (B ∩ A i)) ⊆ stageFree e F₀ B N r D := by
    intro x hx
    obtain ⟨i, hb, hxF, j, hj, hrole⟩ := Set.mem_iUnion.mp hx
    have hxb : x = ziter e (i : ℕ) (ziter e (-(i : ℤ)) x) := by rw [ziter_ziter]; simp
    obtain ⟨hr1, -⟩ := roleAt_ziter (F₀ := F₀) (r := r) (x := x) htower hb (j := 0)
      (by omega) (by omega)
    simp only [ziter_zero, id_eq] at hr1
    refine ⟨?_, j, hj, ?_⟩
    · rw [hxb]; simpa using hxF
    · rw [hr1, ← hrole, cnt_actWord_ziter]
      congr 2 <;> simp
  calc ((J - D : ℕ) : ℝ≥0∞) * μ B = ∫⁻ _ in B, ((J - D : ℕ) : ℝ≥0∞) ∂μ := by
        rw [setLIntegral_const, mul_comm]
    _ ≤ ∫⁻ b in B, ∑ i, (A i).indicator 1 b ∂μ := by
        refine setLIntegral_mono' hB fun b hb => ?_
        have hcard := card_free_ge (e := e) (F₀ := F₀) (N := N) (D := D) hr (hJ b hb)
        simp only [Set.indicator_apply, Pi.one_apply]
        rw [Finset.sum_boole]
        exact_mod_cast hcard
    _ = ∑ i, μ (B ∩ A i) := by
        rw [lintegral_finsetSum _ fun i _ => measurable_one.indicator (hA i)]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [lintegral_indicator_one (hA i), Measure.restrict_apply (hA i), Set.inter_comm]
    _ = μ (⋃ i : Fin N, ziter e (-(i : ℤ)) ⁻¹' (B ∩ A i)) := by
        rw [measure_iUnion (pairwise_disjoint_towerLevels htower (fun i => B ∩ A i)
          fun _ => Set.inter_subset_left) fun i => measurable_ziter e _ (hB.inter (hA i)),
          tsum_fintype (L := .unconditional _)]
        simp only [(measurePreserving_ziter e he _).measure_preimage
          (hB.inter (hA _)).nullMeasurableSet]
    _ ≤ μ (stageFree e F₀ B N r D) := measure_mono hsub

end ErgodicTheory.Krieger
