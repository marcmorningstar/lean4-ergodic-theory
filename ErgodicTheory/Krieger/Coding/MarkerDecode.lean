/-
Copyright (c) 2026 Marcel Morgenstern. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcel Morgenstern
-/
module

public import ErgodicTheory.Krieger.Coding.MarkerLayout
public import Mathlib.Data.Finset.Max

/-!
# Window decoders for column-structured words

On top of `ErgodicTheory.Krieger.Coding.MarkerLayout`, this file defines the decoders used in the
coding step of Krieger's theorem and proves that they are correct on column-structured words and
depend only on a finite window of the word.

The data of a column is decoded by `decPair` into an *offset* (the distance from the column base
to its marker) and a *payload*. A marker `t` in `(-N, N)` is *valid* if the base it encodes
contains the origin. Then:

* `freeDec s w` holds iff the origin is a free slot of a column (`freeDec_iff`);
* `payloadDec s w` returns the base and payload of the column containing the origin, or `none`
  if there is no such column (`payloadDec_eq_some`, `payloadDec_eq_none`);
* both only depend on the word on `[-2N, 2N]` (`freeDec_congr`, `payloadDec_congr`).
-/

@[expose] public section

namespace ErgodicTheory.Krieger

variable {k : ℕ} (N r D : ℕ) (z o : Fin k) {P : Type*} (decPair : (Fin D → Fin k) → ℕ × P)

/-- The base encoded by a marker at `t`. -/
noncomputable def mkBase (s : ℤ → Bool) (w : ℤ → Fin k) (t : ℤ) : ℤ :=
  t - (decPair (digits N r D s w t)).1

/-- A marker at `t` whose encoded base contains the origin. -/
def ValidAt (s : ℤ → Bool) (w : ℤ → Fin k) (t : ℤ) : Prop :=
  IsMarker N r o s w t ∧ (decPair (digits N r D s w t)).1 < N ∧
    mkBase N r D decPair s w t ≤ 0 ∧ 0 < mkBase N r D decPair s w t + N

open Classical in
/-- The origin is a free slot of the column of a valid marker. -/
def freeDec (s : ℤ → Bool) (w : ℤ → Fin k) : Prop :=
  s 0 = true ∧ ∃ t ∈ Finset.Ioo (-(N : ℤ)) N, ValidAt N r D o decPair s w t ∧
    ∃ j, D ≤ j ∧ role r (cnt s (mkBase N r D decPair s w t) 0) = .slot j

open Classical in
/-- The base and payload of the column of the first valid marker. -/
noncomputable def payloadDec (s : ℤ → Bool) (w : ℤ → Fin k) : Option (ℤ × P) :=
  if h : ((Finset.Ioo (-(N : ℤ)) N).filter (ValidAt N r D o decPair s w)).Nonempty then
    some (mkBase N r D decPair s w (((Finset.Ioo (-(N : ℤ)) N).filter
      (ValidAt N r D o decPair s w)).min' h),
      (decPair (digits N r D s w (((Finset.Ioo (-(N : ℤ)) N).filter
      (ValidAt N r D o decPair s w)).min' h))).2)
  else none

variable {N r D z o decPair}
variable {s : ℤ → Bool} {w : ℤ → Fin k} {Bs : Set ℤ} {data : ℤ → Fin D → Fin k}

/-- The data of each column encodes the distance to its marker. -/
def OffsetData (N : ℕ) (decPair : (Fin D → Fin k) → ℕ × P) (s : ℤ → Bool) (Bs : Set ℤ)
    (data : ℤ → Fin D → Fin k) : Prop :=
  ∀ b ∈ Bs, ∀ t, b ≤ t → t < b + N → s t = true → cnt s b t = 1 →
    ((decPair (data b)).1 : ℤ) = t - b

/-- A valid marker belongs to the column containing the origin, and encodes its base. -/
lemma validAt_iff (hr : 2 ≤ r) (hoz : o ≠ z) (hW : ColumnWord N r D z o s w Bs data)
    (hoff : OffsetData N decPair s Bs data) {t : ℤ} :
    ValidAt N r D o decPair s w t ↔ ∃ b ∈ Bs, b ≤ 0 ∧ 0 < b + N ∧ b ≤ t ∧ t < b + N ∧
      s t = true ∧ cnt s b t = 1 := by
  constructor
  · rintro ⟨hm, hoffN, hb0, hbN⟩
    obtain ⟨b, hb, hbt, htb, hst, hct⟩ := exists_column_of_isMarker hr hoz hW hm
    have hdig := digits_eq hr hW hb hbt hct
    have hbase : mkBase N r D decPair s w t = b := by
      unfold mkBase; rw [hdig, hoff b hb t hbt htb hst hct]; ring
    rw [hbase] at hb0 hbN
    exact ⟨b, hb, hb0, hbN, hbt, htb, hst, hct⟩
  · rintro ⟨b, hb, hb0, hbN, hbt, htb, hst, hct⟩
    obtain ⟨t', hbt', ht'b, hst', hct', hm⟩ := isMarker_of_column hr hW hb
    have htt' : t = t' := eq_of_cnt_eq hbt hbt' hst hst' (hct.trans hct'.symm)
    subst htt'
    have hdig := digits_eq hr hW hb hbt hct
    have hoffb := hoff b hb t hbt htb hst hct
    have hbase : mkBase N r D decPair s w t = b := by
      unfold mkBase; rw [hdig, hoffb]; ring
    refine ⟨hm, ?_, by rw [hbase]; exact hb0, by rw [hbase]; exact hbN⟩
    rw [hdig]; omega

lemma mkBase_of_column (hr : 2 ≤ r) (hW : ColumnWord N r D z o s w Bs data)
    (hoff : OffsetData N decPair s Bs data) {b t : ℤ} (hb : b ∈ Bs) (hbt : b ≤ t)
    (htb : t < b + N) (hst : s t = true) (hct : cnt s b t = 1) :
    mkBase N r D decPair s w t = b ∧ digits N r D s w t = data b := by
  have hdig := digits_eq hr hW hb hbt hct
  refine ⟨?_, hdig⟩
  unfold mkBase; rw [hdig, hoff b hb t hbt htb hst hct]; ring

/-- **Correctness of the free-slot decoder.** -/
lemma freeDec_iff (hr : 2 ≤ r) (hoz : o ≠ z) (hW : ColumnWord N r D z o s w Bs data)
    (hoff : OffsetData N decPair s Bs data) :
    freeDec N r D o decPair s w ↔ s 0 = true ∧ ∃ b ∈ Bs, b ≤ 0 ∧ 0 < b + N ∧
      ∃ j, D ≤ j ∧ role r (cnt s b 0) = .slot j := by
  constructor
  · rintro ⟨hs0, t, -, hv, j, hj, hrole⟩
    obtain ⟨b, hb, hb0, hbN, hbt, htb, hst, hct⟩ := (validAt_iff hr hoz hW hoff).mp hv
    rw [(mkBase_of_column hr hW hoff hb hbt htb hst hct).1] at hrole
    exact ⟨hs0, b, hb, hb0, hbN, j, hj, hrole⟩
  · rintro ⟨hs0, b, hb, hb0, hbN, j, hj, hrole⟩
    obtain ⟨t, hbt, htb, hst, hct, -⟩ := isMarker_of_column hr hW hb
    refine ⟨hs0, t, Finset.mem_Ioo.mpr ⟨by omega, by omega⟩,
      (validAt_iff hr hoz hW hoff).mpr ⟨b, hb, hb0, hbN, hbt, htb, hst, hct⟩, j, hj, ?_⟩
    rw [(mkBase_of_column hr hW hoff hb hbt htb hst hct).1]
    exact hrole

/-- **Correctness of the payload decoder on a column.** -/
lemma payloadDec_eq_some (hr : 2 ≤ r) (hoz : o ≠ z) (hW : ColumnWord N r D z o s w Bs data)
    (hoff : OffsetData N decPair s Bs data) {b : ℤ} (hb : b ∈ Bs) (hb0 : b ≤ 0)
    (hbN : 0 < b + N) : payloadDec N r D o decPair s w = some (b, (decPair (data b)).2) := by
  classical
  obtain ⟨t, hbt, htb, hst, hct, -⟩ := isMarker_of_column hr hW hb
  have hne : ((Finset.Ioo (-(N : ℤ)) N).filter (ValidAt N r D o decPair s w)).Nonempty :=
    ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨by omega, by omega⟩,
      (validAt_iff hr hoz hW hoff).mpr ⟨b, hb, hb0, hbN, hbt, htb, hst, hct⟩⟩⟩
  unfold payloadDec
  rw [dite_eq_left hne]
  set t' := ((Finset.Ioo (-(N : ℤ)) N).filter (ValidAt N r D o decPair s w)).min' hne
  have hv : ValidAt N r D o decPair s w t' := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
  obtain ⟨b', hb', hb'0, hb'N, hb't, htb', hst', hct'⟩ := (validAt_iff hr hoz hW hoff).mp hv
  have hbb' : b' = b := by
    by_contra hne'
    rcases lt_or_gt_of_ne hne' with h | h
    · have := hW.sep b' hb' b hb h; omega
    · have := hW.sep b hb b' hb' h; omega
  subst hbb'
  obtain ⟨h1, h2⟩ := mkBase_of_column hr hW hoff hb' hb't htb' hst' hct'
  rw [h1, h2]

/-- **The payload decoder outside the columns.** -/
lemma payloadDec_eq_none (hr : 2 ≤ r) (hoz : o ≠ z) (hW : ColumnWord N r D z o s w Bs data)
    (hoff : OffsetData N decPair s Bs data) (h : ∀ b ∈ Bs, ¬ (b ≤ 0 ∧ 0 < b + N)) :
    payloadDec N r D o decPair s w = none := by
  classical
  unfold payloadDec
  rw [dite_eq_right]
  rintro ⟨t, ht⟩
  obtain ⟨b, hb, hb0, hbN, -⟩ := (validAt_iff hr hoz hW hoff).mp (Finset.mem_filter.mp ht).2
  exact h b hb ⟨hb0, hbN⟩

/-! ### Finite-window dependence -/

lemma cnt_congr {s s' : ℤ → Bool} {a c : ℤ} (h : ∀ j, a ≤ j → j < c → s j = s' j) :
    cnt s a c = cnt s' a c := by
  unfold cnt
  congr 1
  refine Finset.filter_congr fun j hj => ?_
  rw [Finset.mem_Ico] at hj
  rw [h j hj.1 hj.2]

lemma vpos_congr {s s' : ℤ → Bool} {t : ℤ} (v : ℕ)
    (h : ∀ j, t ≤ j → j < t + N → s j = s' j) : vpos N s t v = vpos N s' t v := by
  by_cases hex : ∃ u, t ≤ u ∧ u < t + N ∧ s u = true ∧ cnt s t u = v
  · obtain ⟨u, h1, h2, h3, h4⟩ := hex
    rw [vpos_spec N h1 h2 h3 h4, vpos_spec N h1 h2 (by rw [← h u h1 h2]; exact h3)
      (by rw [← cnt_congr fun j hj1 hj2 => h j hj1 (by omega)]; exact h4)]
  · have hex' : ¬ ∃ u, t ≤ u ∧ u < t + N ∧ s' u = true ∧ cnt s' t u = v := by
      rintro ⟨u, h1, h2, h3, h4⟩
      exact hex ⟨u, h1, h2, by rw [h u h1 h2]; exact h3,
        by rw [cnt_congr fun j hj1 hj2 => h j hj1 (by omega)]; exact h4⟩
    unfold vpos
    rw [dite_eq_right hex, dite_eq_right hex']

/-- Agreement of two words on an interval. -/
def AgreeOn (s s' : ℤ → Bool) (w w' : ℤ → Fin k) (a c : ℤ) : Prop :=
  ∀ j, a ≤ j → j < c → s j = s' j ∧ w j = w' j

lemma digits_congr {s s' : ℤ → Bool} {w w' : ℤ → Fin k} {t : ℤ} (hN : 0 < N)
    (h : AgreeOn s s' w w' t (t + N)) : digits N r D s w t = digits N r D s' w' t := by
  funext j
  unfold digits
  rw [vpos_congr (N := N) _ fun i hi1 hi2 => (h i hi1 hi2).1]
  by_cases hex : ∃ u, t ≤ u ∧ u < t + N ∧ s' u = true ∧ cnt s' t u = slotPos r j - 1
  · obtain ⟨u, h1, h2, h3, h4⟩ := hex
    rw [vpos_spec N h1 h2 h3 h4]
    exact (h u h1 h2).2
  · unfold vpos; rw [dite_eq_right hex]
    exact (h t le_rfl (by omega)).2

lemma isMarker_congr {s s' : ℤ → Bool} {w w' : ℤ → Fin k} {t : ℤ} (hN : 0 < N)
    (h : AgreeOn s s' w w' t (t + N)) : IsMarker N r o s w t ↔ IsMarker N r o s' w' t := by
  have hc : ∀ u, t ≤ u → u < t + N → cnt s t u = cnt s' t u := fun u _ hu =>
    cnt_congr fun j hj1 hj2 => (h j hj1 (by omega)).1
  unfold IsMarker
  rw [(h t le_rfl (by omega)).1]
  refine and_congr_right fun _ => forall₂_congr fun v _ => exists_congr fun u => ?_
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1, h2, by rw [← (h u h1 h2).1]; exact h3, by rw [← hc u h1 h2]; exact h4,
      by rw [← (h u h1 h2).2]; exact h5⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1, h2, by rw [(h u h1 h2).1]; exact h3, by rw [hc u h1 h2]; exact h4,
      by rw [(h u h1 h2).2]; exact h5⟩

lemma validAt_congr {s s' : ℤ → Bool} {w w' : ℤ → Fin k} {t : ℤ} (hN : 0 < N)
    (h : AgreeOn s s' w w' t (t + N)) :
    ValidAt N r D o decPair s w t ↔ ValidAt N r D o decPair s' w' t := by
  unfold ValidAt mkBase
  rw [isMarker_congr hN h, digits_congr hN h]

/-- **The decoders depend only on the window `[-2N, 2N)`.** -/
lemma freeDec_congr {s s' : ℤ → Bool} {w w' : ℤ → Fin k} (hN : 0 < N)
    (h : AgreeOn s s' w w' (-(2 * N : ℤ)) (2 * N)) :
    freeDec N r D o decPair s w ↔ freeDec N r D o decPair s' w' := by
  have hwin : ∀ t ∈ Finset.Ioo (-(N : ℤ)) N, AgreeOn s s' w w' t (t + N) := by
    intro t ht j hj1 hj2
    rw [Finset.mem_Ioo] at ht
    exact h j (by omega) (by omega)
  unfold freeDec
  rw [(h 0 (by omega) (by omega)).1]
  refine and_congr_right fun _ => exists_congr fun t => ?_
  constructor
  · rintro ⟨ht, hv, j, hj, hrole⟩
    refine ⟨ht, (validAt_congr hN (hwin t ht)).mp hv, j, hj, ?_⟩
    have hv' := hv
    obtain ⟨-, hoffN, -, -⟩ := hv'
    unfold mkBase at hrole ⊢
    rw [← digits_congr hN (hwin t ht)]
    rw [Finset.mem_Ioo] at ht
    rw [← cnt_congr fun i hi1 hi2 => (h i (by omega) (by omega)).1]
    exact hrole
  · rintro ⟨ht, hv, j, hj, hrole⟩
    refine ⟨ht, (validAt_congr hN (hwin t ht)).mpr hv, j, hj, ?_⟩
    have hv' := hv
    obtain ⟨-, hoffN, -, -⟩ := hv'
    unfold mkBase at hrole ⊢
    rw [digits_congr hN (hwin t ht)]
    rw [Finset.mem_Ioo] at ht
    rw [cnt_congr fun i hi1 hi2 => (h i (by omega) (by omega)).1]
    exact hrole

lemma payloadDec_congr {s s' : ℤ → Bool} {w w' : ℤ → Fin k} (hN : 0 < N)
    (h : AgreeOn s s' w w' (-(2 * N : ℤ)) (2 * N)) :
    payloadDec N r D o decPair s w = payloadDec N r D o decPair s' w' := by
  classical
  have hwin : ∀ t ∈ Finset.Ioo (-(N : ℤ)) N, AgreeOn s s' w w' t (t + N) := by
    intro t ht j hj1 hj2
    rw [Finset.mem_Ioo] at ht
    exact h j (by omega) (by omega)
  have hfil : (Finset.Ioo (-(N : ℤ)) N).filter (ValidAt N r D o decPair s w) =
      (Finset.Ioo (-(N : ℤ)) N).filter (ValidAt N r D o decPair s' w') :=
    Finset.filter_congr fun t ht => validAt_congr hN (hwin t ht)
  unfold payloadDec
  by_cases hne : ((Finset.Ioo (-(N : ℤ)) N).filter (ValidAt N r D o decPair s w)).Nonempty
  · have hne' := hne
    rw [hfil] at hne'
    rw [dite_eq_left hne, dite_eq_left hne']
    have hmin : ((Finset.Ioo (-(N : ℤ)) N).filter (ValidAt N r D o decPair s w)).min' hne =
        ((Finset.Ioo (-(N : ℤ)) N).filter (ValidAt N r D o decPair s' w')).min' hne' := by
      congr 1
    rw [hmin]
    have hmem := Finset.min'_mem _ hne'
    rw [Finset.mem_filter] at hmem
    unfold mkBase
    rw [digits_congr hN (hwin _ hmem.1)]
  · have hne' : ¬ ((Finset.Ioo (-(N : ℤ)) N).filter (ValidAt N r D o decPair s' w')).Nonempty := by
      rwa [← hfil]
    rw [dite_eq_right hne, dite_eq_right hne']

end ErgodicTheory.Krieger
