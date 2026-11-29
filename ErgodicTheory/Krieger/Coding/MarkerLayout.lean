/-
Copyright (c) 2026 Marcel Morgenstern. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcel Morgenstern
-/
module

public import Mathlib.Data.Int.Interval
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Ring

/-!
# Robust markers along a set of positions

This file contains the purely combinatorial part of the coding step of Krieger's theorem, stated
for bi-infinite words. A word consists of a set of *active* positions `s : ℤ → Bool` (the positions
of the free set of the previous stage) and symbols `w : ℤ → Fin k`. Active positions are grouped
into *columns* `[b, b + N)` with pairwise separated bases `b ∈ Bs`; inside a column the `v`-th
active position (`v = cnt s b t`) has the role `role r v`:

* `0` at `v = 0`, the marker `1` at `1 ≤ v ≤ r`, `0` at `v = r + 1`;
* afterwards, groups of `r - 1` slots separated by a forced `0`.

Slots `j < D` carry data, the remaining slots are free and may hold *anything*. Active positions
outside the columns carry `0`.

The main results are that `r` consecutive active positions carrying `1` always form a real marker
(`exists_column_of_isMarker`, using `role_run`), that every column contains its marker
(`isMarker_of_column`), and that the data of a column can be read off its marker
(`digits_eq`). These hold whatever the free slots contain.
-/

@[expose] public section

namespace ErgodicTheory.Krieger

/-! ### Roles of active positions inside a column -/

/-- The role of the `v`-th active position of a column. -/
inductive SlotRole
  | zero
  | one
  | slot (j : ℕ)
  deriving DecidableEq

/-- The role of the `v`-th active position of a column, for marker length `r`. -/
def role (r v : ℕ) : SlotRole :=
  if v = 0 then .zero else if v ≤ r then .one else if v = r + 1 then .zero else
  if (v - (r + 2)) % r = r - 1 then .zero else
  .slot ((v - (r + 2)) / r * (r - 1) + (v - (r + 2)) % r)

/-- The position of the `j`-th slot. -/
def slotPos (r j : ℕ) : ℕ := r + 2 + j / (r - 1) * r + j % (r - 1)

lemma role_one_iff {r v : ℕ} : role r v = .one ↔ 1 ≤ v ∧ v ≤ r := by
  unfold role
  split_ifs <;> simp <;> omega

lemma role_zero (r : ℕ) : role r 0 = .zero := by simp [role]

lemma slotPos_eq (r j : ℕ) (hr : 2 ≤ r) : slotPos r j = r + 2 + j + j / (r - 1) := by
  have := Nat.div_add_mod j (r - 1)
  unfold slotPos
  have hr' : j / (r - 1) * r = j / (r - 1) * (r - 1) + j / (r - 1) := by
    rw [show r = (r - 1) + 1 by omega, Nat.mul_add_one, Nat.add_sub_cancel]
  rw [hr', Nat.mul_comm (j / (r - 1)) (r - 1)]
  omega

lemma role_slotPos (r j : ℕ) (hr : 2 ≤ r) : role r (slotPos r j) = .slot j := by
  have hlt : j % (r - 1) < r - 1 := Nat.mod_lt _ (by omega)
  have hsub : slotPos r j - (r + 2) = j / (r - 1) * r + j % (r - 1) := by
    unfold slotPos; omega
  have hmod : (slotPos r j - (r + 2)) % r = j % (r - 1) := by
    rw [hsub, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have hdiv : (slotPos r j - (r + 2)) / r = j / (r - 1) := by
    rw [hsub, Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega),
      Nat.zero_add]
  have hge : r + 2 ≤ slotPos r j := by unfold slotPos; omega
  unfold role
  split_ifs with h0 h1 h2 h3
  · omega
  · omega
  · omega
  · rw [hmod] at h3; omega
  · rw [hdiv, hmod, Nat.div_add_mod']

lemma eq_slotPos_of_role_eq_slot {r v j : ℕ} (hr : 2 ≤ r) (h : role r v = .slot j) :
    v = slotPos r j := by
  unfold role at h
  split_ifs at h with h0 h1 h2 h3
  simp only [SlotRole.slot.injEq] at h
  subst h
  set q := v - (r + 2)
  have hq : q % r < r - 1 := by
    have := Nat.mod_lt q (show 0 < r by omega); omega
  have hdiv : (q / r * (r - 1) + q % r) / (r - 1) = q / r := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hq, Nat.zero_add]
  have hmod : (q / r * (r - 1) + q % r) % (r - 1) = q % r := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hq]
  unfold slotPos
  rw [hdiv, hmod]
  have := Nat.div_add_mod' q r
  omega

/-- **No zero-free run except the marker.** If the roles of `r` consecutive positions starting at
`v` are all nonzero, then `v = 1`. -/
lemma role_run {r v : ℕ} (hr : 2 ≤ r) (h : ∀ i < r, role r (v + i) ≠ .zero) : v = 1 := by
  by_contra hv
  by_cases h0 : v = 0
  · exact h 0 (by omega) (by simp [h0, role])
  by_cases h1 : v ≤ r + 1
  · exact h (r + 1 - v) (by omega) (by
      rw [show v + (r + 1 - v) = r + 1 by omega]; simp [role])
  · set q := v - (r + 2)
    have hlt : q % r < r := Nat.mod_lt _ (by omega)
    refine h (r - 1 - q % r) (by omega) ?_
    have hq : v + (r - 1 - q % r) - (r + 2) = r * (q / r) + (r - 1) := by
      have := Nat.div_add_mod q r; omega
    have hmod : (v + (r - 1 - q % r) - (r + 2)) % r = r - 1 := by
      rw [hq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    unfold role
    split_ifs <;> first | rfl | omega

/-! ### Counting active positions -/

/-- The number of active positions in `[a, t)`. -/
def cnt (s : ℤ → Bool) (a t : ℤ) : ℕ := ((Finset.Ico a t).filter fun j => s j = true).card

lemma cnt_self (s : ℤ → Bool) (a : ℤ) : cnt s a a = 0 := by simp [cnt]

lemma cnt_add {s : ℤ → Bool} {a b c : ℤ} (hab : a ≤ b) (hbc : b ≤ c) :
    cnt s a c = cnt s a b + cnt s b c := by
  unfold cnt
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter
    (Finset.Ico_disjoint_Ico_consecutive a b c)), ← Finset.filter_union,
    Finset.Ico_union_Ico_eq_Ico hab hbc]

lemma cnt_succ (s : ℤ → Bool) {a t : ℤ} (hat : a ≤ t) :
    cnt s a (t + 1) = cnt s a t + if s t = true then 1 else 0 := by
  rw [cnt_add hat (by omega)]
  congr 1
  unfold cnt
  have : Finset.Ico t (t + 1) = {t} := by ext x; simp; omega
  rw [this]
  by_cases h : s t = true <;> simp [Finset.filter_singleton, h]

lemma cnt_pos_of_active {s : ℤ → Bool} {a t : ℤ} (ha : s a = true) (hat : a < t) :
    0 < cnt s a t := by
  unfold cnt
  exact Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, hat⟩, ha⟩⟩

lemma cnt_lt_of_active {s : ℤ → Bool} {a u u' : ℤ} (hau : a ≤ u) (hu : s u = true)
    (huu' : u < u') : cnt s a u < cnt s a u' := by
  rw [cnt_add hau huu'.le]
  have := cnt_pos_of_active (s := s) hu huu'
  omega

/-- Two active positions with the same count from `a` coincide. -/
lemma eq_of_cnt_eq {s : ℤ → Bool} {a u u' : ℤ} (hau : a ≤ u) (hau' : a ≤ u') (hu : s u = true)
    (hu' : s u' = true) (h : cnt s a u = cnt s a u') : u = u' := by
  rcases lt_trichotomy u u' with h1 | h1 | h1
  · exact absurd h (cnt_lt_of_active hau hu h1).ne
  · exact h1
  · exact absurd h.symm (cnt_lt_of_active hau' hu' h1).ne

/-- The `v`-th active position of `[a, c)` exists when `v < cnt s a c`. -/
lemma exists_cnt_eq {s : ℤ → Bool} {a : ℤ} :
    ∀ (n : ℕ) {v : ℕ}, v < cnt s a (a + n) →
      ∃ u, a ≤ u ∧ u < a + n ∧ s u = true ∧ cnt s a u = v := by
  intro n
  induction n with
  | zero => intro v hv; simp [cnt_self] at hv
  | succ n ih =>
    intro v hv
    have hsucc := cnt_succ s (show a ≤ a + n by omega)
    rw [show a + ((n + 1 : ℕ) : ℤ) = a + n + 1 by push_cast; omega] at hv
    rw [hsucc] at hv
    by_cases hlt : v < cnt s a (a + n)
    · obtain ⟨u, h1, h2, h3, h4⟩ := ih hlt
      exact ⟨u, h1, by push_cast; omega, h3, h4⟩
    · split_ifs at hv with hs
      · exact ⟨a + n, by omega, by push_cast; omega, hs, by omega⟩
      · omega

/-! ### Words with a column structure -/

variable {k : ℕ} (N r D : ℕ) (z o : Fin k)

/-- A word `(s, w)` is column-structured with bases `Bs` and column data `data`. -/
structure ColumnWord (s : ℤ → Bool) (w : ℤ → Fin k) (Bs : Set ℤ) (data : ℤ → Fin D → Fin k) :
    Prop where
  sep : ∀ b ∈ Bs, ∀ b' ∈ Bs, b < b' → b + N ≤ b'
  room : ∀ b ∈ Bs, slotPos r D ≤ cnt s b (b + N)
  out : ∀ t, s t = true → (∀ b ∈ Bs, ¬ (b ≤ t ∧ t < b + N)) → w t = z
  role_zero : ∀ b ∈ Bs, ∀ t, b ≤ t → t < b + N → s t = true → role r (cnt s b t) = .zero →
    w t = z
  role_one : ∀ b ∈ Bs, ∀ t, b ≤ t → t < b + N → s t = true → role r (cnt s b t) = .one →
    w t = o
  role_data : ∀ b ∈ Bs, ∀ t, b ≤ t → t < b + N → s t = true → ∀ j : Fin D,
    role r (cnt s b t) = .slot j → w t = data b j

/-- `t` starts a run of `r` active positions carrying `o`, all within `[t, t + N)`. -/
def IsMarker (s : ℤ → Bool) (w : ℤ → Fin k) (t : ℤ) : Prop :=
  s t = true ∧ ∀ v < r, ∃ u, t ≤ u ∧ u < t + N ∧ s u = true ∧ cnt s t u = v ∧ w u = o

open Classical in
/-- The `v`-th active position from `t` within `[t, t + N)` (or `t` if there is none). -/
noncomputable def vpos (s : ℤ → Bool) (t : ℤ) (v : ℕ) : ℤ :=
  if h : ∃ u, t ≤ u ∧ u < t + N ∧ s u = true ∧ cnt s t u = v then h.choose else t

lemma vpos_spec {s : ℤ → Bool} {t : ℤ} {v : ℕ} {u : ℤ} (htu : t ≤ u) (hu : u < t + N)
    (hs : s u = true) (hc : cnt s t u = v) : vpos N s t v = u := by
  unfold vpos
  split_ifs with h
  · obtain ⟨h1, -, h3, h4⟩ := h.choose_spec
    exact eq_of_cnt_eq h1 htu h3 hs (h4.trans hc.symm)
  · exact absurd ⟨u, htu, hu, hs, hc⟩ h

/-- The data digits read off a marker starting at `t`. -/
noncomputable def digits (s : ℤ → Bool) (w : ℤ → Fin k) (t : ℤ) : Fin D → Fin k :=
  fun j => w (vpos N s t (slotPos r j - 1))

variable {N r D z o}
variable {s : ℤ → Bool} {w : ℤ → Fin k} {Bs : Set ℤ} {data : ℤ → Fin D → Fin k}

lemma slotPos_ge (hr : 2 ≤ r) (j : ℕ) : r + 2 ≤ slotPos r j := by
  rw [slotPos_eq r j hr]; exact Nat.le_add_right_of_le (Nat.le_add_right _ _)

lemma slotPos_lt_slotPos (hr : 2 ≤ r) {i j : ℕ} (h : i < j) : slotPos r i < slotPos r j := by
  rw [slotPos_eq r i hr, slotPos_eq r j hr]
  have h2 : i / (r - 1) ≤ j / (r - 1) := Nat.div_le_div_right h.le
  omega

/-- The `v`-th active position of a column, for `v` below the number of active positions. -/
lemma exists_column_pos {b : ℤ} {v : ℕ} (hv : v < cnt s b (b + N)) :
    ∃ u, b ≤ u ∧ u < b + N ∧ s u = true ∧ cnt s b u = v :=
  exists_cnt_eq N hv

/-- **Every column contains its marker**, at its first active position after the leading `0`. -/
lemma isMarker_of_column (hr : 2 ≤ r) (hW : ColumnWord N r D z o s w Bs data) {b : ℤ}
    (hb : b ∈ Bs) : ∃ t, b ≤ t ∧ t < b + N ∧ s t = true ∧ cnt s b t = 1 ∧
      IsMarker N r o s w t := by
  have hroom := hW.room b hb
  have hge := slotPos_ge hr D
  obtain ⟨t, hbt, htN, hst, hct⟩ := exists_column_pos (N := N) (s := s) (b := b) (v := 1) (by omega)
  refine ⟨t, hbt, htN, hst, hct, hst, fun v hv => ?_⟩
  obtain ⟨u, hbu, huN, hsu, hcu⟩ :=
    exists_column_pos (N := N) (s := s) (b := b) (v := 1 + v) (by omega)
  have htu : t < u ∨ t = u := by
    rcases lt_trichotomy t u with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd (cnt_lt_of_active hbu hsu h) (by omega)
  have htu' : t ≤ u := by rcases htu with h | h <;> omega
  refine ⟨u, htu', by omega, hsu, ?_, ?_⟩
  · have := cnt_add (s := s) hbt htu'; omega
  · exact hW.role_one b hb u hbu huN hsu (role_one_iff.mpr ⟨by omega, by omega⟩)

/-- **No fake markers.** A run of `r` active positions carrying `o` is the marker of a column. -/
lemma exists_column_of_isMarker (hr : 2 ≤ r) (hoz : o ≠ z)
    (hW : ColumnWord N r D z o s w Bs data) {t : ℤ} (ht : IsMarker N r o s w t) :
    ∃ b ∈ Bs, b ≤ t ∧ t < b + N ∧ s t = true ∧ cnt s b t = 1 := by
  obtain ⟨hst, hrun⟩ := ht
  choose u htu huN hsu hcu hwu using hrun
  have hr0 : 0 < r := by omega
  have hu0 : u 0 hr0 = t :=
    eq_of_cnt_eq (htu 0 hr0) le_rfl (hsu 0 hr0) hst (by rw [hcu, cnt_self])
  have hwt : w t = o := hu0 ▸ hwu 0 hr0
  obtain ⟨b, hb, hbt, htb⟩ : ∃ b ∈ Bs, b ≤ t ∧ t < b + N := by
    by_contra hcon
    push Not at hcon
    exact hoz (hwt.symm.trans (hW.out t hst fun b hb h => absurd h.2 (not_lt.mpr (hcon b hb h.1))))
  have hstep : ∀ v (hv : v < r), u v hv < b + N ∧ cnt s b (u v hv) = cnt s b t + v := by
    intro v
    induction v with
    | zero => intro hv; rw [hu0]; exact ⟨htb, rfl⟩
    | succ v ih =>
      intro hv
      obtain ⟨ih1, ih2⟩ := ih (by omega)
      set a := u v (by omega)
      set a' := u (v + 1) hv
      have hta : t ≤ a := htu v _
      have hta' : t ≤ a' := htu (v + 1) hv
      have haa' : a < a' := by
        by_contra hle
        push Not at hle
        have := cnt_add (s := s) hta' hle
        have h1 : cnt s t a = v := hcu v _
        have h2 : cnt s t a' = v + 1 := hcu (v + 1) hv
        omega
      have hcaa' : cnt s a a' = 1 := by
        have := cnt_add (s := s) hta haa'.le
        have h1 : cnt s t a = v := hcu v _
        have h2 : cnt s t a' = v + 1 := hcu (v + 1) hv
        omega
      have hba : b ≤ a := hbt.trans hta
      have ha'N : a' < b + N := by
        by_contra hge
        push Not at hge
        have hwa' : w a' = o := hwu (v + 1) hv
        obtain ⟨b', hb', hb'a', ha'b'⟩ : ∃ b' ∈ Bs, b' ≤ a' ∧ a' < b' + N := by
          by_contra hcon
          push Not at hcon
          exact hoz (hwa'.symm.trans (hW.out a' (hsu _ _) fun b' hb' h =>
            absurd h.2 (not_lt.mpr (hcon b' hb' h.1))))
        have hbb' : b + N ≤ b' := by
          rcases lt_trichotomy b b' with h | h | h
          · exact hW.sep b hb b' hb' h
          · subst h; omega
          · have := hW.sep b' hb' b hb h; omega
        have hsplit := cnt_add (s := s) (show a ≤ b' by omega) hb'a'
        have hpos : 0 < cnt s a b' := cnt_pos_of_active (hsu v _) (show a < b' by omega)
        have hzero : cnt s b' a' = 0 := by omega
        have := hW.role_zero b' hb' a' hb'a' ha'b' (hsu _ _) (by rw [hzero]; exact role_zero r)
        exact hoz (hwa'.symm.trans this)
      refine ⟨ha'N, ?_⟩
      have := cnt_add (s := s) hba haa'.le
      omega
  refine ⟨b, hb, hbt, htb, hst, role_run hr fun v hv hrole => ?_⟩
  obtain ⟨h1, h2⟩ := hstep v hv
  have := hW.role_zero b hb (u v hv) (hbt.trans (htu v hv)) h1 (hsu v hv) (by rw [h2]; exact hrole)
  exact hoz ((hwu v hv).symm.trans this)

/-- **Reading the data off a marker.** The digits read from the marker of a column are the
column's data. -/
lemma digits_eq (hr : 2 ≤ r) (hW : ColumnWord N r D z o s w Bs data) {b t : ℤ} (hb : b ∈ Bs)
    (hbt : b ≤ t) (hct : cnt s b t = 1) : digits N r D s w t = data b := by
  funext j
  have hroom := hW.room b hb
  have hjD := slotPos_lt_slotPos hr j.2
  have hge := slotPos_ge hr j
  obtain ⟨u, hbu, huN, hsu, hcu⟩ := exists_column_pos (N := N) (s := s) (b := b) (v := slotPos r j)
    (by omega)
  have htu : t ≤ u := by
    by_contra hlt
    push Not at hlt
    have := cnt_add (s := s) hbu hlt.le
    omega
  have hctu : cnt s t u = slotPos r j - 1 := by
    have := cnt_add (s := s) hbt htu; omega
  unfold digits
  rw [vpos_spec N htu (by omega) hsu hctu]
  exact hW.role_data b hb u hbu huN hsu j (by rw [hcu]; exact role_slotPos r j hr)

end ErgodicTheory.Krieger
