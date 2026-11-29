/-
Copyright (c) 2026 Marcel Morgenstern. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcel Morgenstern
-/
module

public import ErgodicTheory.Krieger.Coding.MarkerDecode
public import ErgodicTheory.Krieger.Tower.TypicalBase
public import ErgodicTheory.Krieger.StageLemma

/-!
# The stage code of Krieger's coding step

Given a measurable set `F₀` of free positions, a code `c₀`, a tower base `B` of height `N` (whose
first `N` iterates are disjoint) and column data `data`, the stage code `stageCode` keeps `c₀`
off `F₀` and, at the `v`-th position of `F₀` in a column, writes the symbol prescribed by
`role r v`: `z`, the marker symbol `o`, or a data digit. Positions of `F₀` outside the tower carry
`z`. The new free set `stageFree` consists of the free slots (`role = slot j` with `j ≥ D`).

The main result `columnWord_of_agree` states that for *every* code `c'` agreeing with the stage
code off the new free set, the word `(actWord x, symWord c' x)` seen from any point `x` is
column-structured (`ErgodicTheory.Krieger.ColumnWord`), with the columns given by the visits of the
orbit of `x` to `B`.

Measurability is handled by `measurable_of_pieces` (functions that agree on each piece of a
countable measurable cover with measurable functions) and by
`measurable_of_window` (functions of bi-infinite words that only depend on a finite window).
-/

@[expose] public section

open MeasureTheory Function Set Filter MeasurableSpace
open scoped ENNReal

namespace ErgodicTheory.Krieger

/-! ### Measurability helpers -/

section Helpers

variable {α : Type*} [MeasurableSpace α]

lemma measurable_of_pieces {γ : Type*} [MeasurableSpace γ] [Countable γ]
    [MeasurableSingletonClass γ] {f : α → γ} {A : ℕ → Set α} (hA : ∀ i, MeasurableSet (A i))
    (hcov : ∀ x, ∃ i, x ∈ A i) {g : ℕ → α → γ} (hg : ∀ i, Measurable (g i))
    (hfg : ∀ i, ∀ x ∈ A i, f x = g i x) : Measurable f := by
  refine measurable_to_countable' fun v => ?_
  have : f ⁻¹' {v} = ⋃ i, A i ∩ g i ⁻¹' {v} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := hcov x
      exact ⟨i, hi, (hfg i x hi).symm.trans hx⟩
    · rintro ⟨i, hi, hx⟩
      exact (hfg i x hi).trans hx
  rw [this]
  exact MeasurableSet.iUnion fun i => (hA i).inter (hg i (measurableSet_singleton v))

/-- The restriction of a bi-infinite word to `[-L, L)`. -/
def window {β : Type*} (L : ℕ) (ω : ℤ → β) : Fin (2 * L) → β :=
  fun i => ω ((i : ℤ) - L)

/-- **Finite-window dependence implies measurability.** -/
lemma measurable_of_window {β γ : Type*} [MeasurableSpace β] [Finite β] [Nonempty β]
    [MeasurableSingletonClass β] [MeasurableSpace γ]
    (L : ℕ) {f : (ℤ → β) → γ}
    (hf : ∀ ω ω', (∀ j, -(L : ℤ) ≤ j → j < L → ω j = ω' j) → f ω = f ω') :
    Measurable f := by
  classical
  obtain ⟨b₀⟩ := ‹Nonempty β›
  let ext : (Fin (2 * L) → β) → (ℤ → β) := fun ρ j =>
    if h : -(L : ℤ) ≤ j ∧ j < L then ρ ⟨(j + L).toNat, by omega⟩ else b₀
  have hfe : f = (f ∘ ext) ∘ window L := by
    funext ω
    refine hf _ _ fun j hj1 hj2 => ?_
    simp only [ext, window, dite_eq_left (And.intro hj1 hj2)]
    congr 1
    omega
  rw [hfe]
  exact (measurable_of_countable _).comp (measurable_pi_iff.mpr fun i => measurable_pi_apply _)

end Helpers


/-! ### The stage code -/

section Stage

variable {α : Type*} [MeasurableSpace α] {k : ℕ} (e : α ≃ᵐ α) (F₀ B : Set α) (c₀ : α → Fin k)
  (N r D : ℕ) (z o : Fin k) (data : α → Fin D → Fin k)

open Classical in
/-- The positions of the orbit of `x` lying in `F₀`. -/
noncomputable def actWord (x : α) : ℤ → Bool := fun j => decide (ziter e j x ∈ F₀)

/-- The symbols of the code `c` along the orbit of `x`. -/
noncomputable def symWord (c : α → Fin k) (x : α) : ℤ → Fin k := fun j => c (ziter e j x)

/-- `x` lies in the tower of height `N` over `B`. -/
def InTower (x : α) : Prop := ∃ i : ℕ, i < N ∧ ziter e (-(i : ℤ)) x ∈ B

open Classical in
/-- The height of `x` in the tower: the least `i < N` with `e⁻ⁱ x ∈ B`, and `0` (a default
value) if `x` is not in the tower. -/
noncomputable def colHeight (x : α) : ℕ := if h : InTower e B N x then Nat.find h else 0

/-- The base of the column of `x`. -/
noncomputable def colBase (x : α) : α := ziter e (-(colHeight e B N x : ℤ)) x

open Classical in
/-- The role of `x` in its column (`zero` outside the tower). -/
noncomputable def roleAt (x : α) : SlotRole :=
  if InTower e B N x then
    role r (cnt (actWord e F₀ (colBase e B N x)) 0 (colHeight e B N x))
  else .zero

/-- The symbol written for a given role. -/
def roleSym (z o : Fin k) {D : ℕ} (d : Fin D → Fin k) : SlotRole → Fin k
  | .zero => z
  | .one => o
  | .slot j => if hj : j < D then d ⟨j, hj⟩ else z

open Classical in
/-- **The stage code.** -/
noncomputable def stageCode (x : α) : Fin k :=
  if x ∈ F₀ then roleSym z o (data (colBase e B N x)) (roleAt e F₀ B N r x) else c₀ x

/-- **The new free set**: the free slots. -/
def stageFree : Set α := {x | x ∈ F₀ ∧ ∃ j, D ≤ j ∧ roleAt e F₀ B N r x = .slot j}

variable {e F₀ B N r D z o data}

lemma actWord_ziter (x : α) (t j : ℤ) :
    actWord e F₀ (ziter e t x) j = actWord e F₀ x (j + t) := by
  unfold actWord; rw [ziter_ziter]

lemma cnt_shift (s : ℤ → Bool) (t a c : ℤ) :
    cnt (fun j => s (j + t)) a c = cnt s (a + t) (c + t) := by
  unfold cnt
  rw [← Finset.map_add_right_Ico, Finset.filter_map, Finset.card_map]
  rfl

lemma cnt_actWord_ziter (x : α) (t a c : ℤ) :
    cnt (actWord e F₀ (ziter e t x)) a c = cnt (actWord e F₀ x) (a + t) (c + t) := by
  rw [← cnt_shift]
  exact congrArg (fun s => cnt s a c) (funext fun j => actWord_ziter x t j)

/-- Tower bases do not return to the base before time `N`. -/
def TowerDisjoint (e : α ≃ᵐ α) (B : Set α) (N : ℕ) : Prop :=
  ∀ b ∈ B, ∀ d : ℕ, 0 < d → d < N → ziter e d b ∉ B

lemma colHeight_eq (htower : TowerDisjoint e B N) {x : α} {i : ℕ} (hi : i < N)
    (hx : ziter e (-(i : ℤ)) x ∈ B) :
    InTower e B N x ∧ colHeight e B N x = i ∧ colBase e B N x = ziter e (-(i : ℤ)) x := by
  classical
  have hT : InTower e B N x := ⟨i, hi, hx⟩
  have hfind : Nat.find hT = i := by
    refine le_antisymm (Nat.find_min' hT ⟨hi, hx⟩) ?_
    by_contra hlt
    push Not at hlt
    obtain ⟨hi', hx'⟩ := Nat.find_spec hT
    refine htower _ hx (i - Nat.find hT) (by omega) (by omega) ?_
    rw [ziter_ziter]
    convert hx' using 2
    push_cast [Nat.cast_sub hlt.le]
    ring
  refine ⟨hT, ?_, ?_⟩
  · simp only [colHeight, dite_eq_left hT, hfind]
  · simp only [colBase, colHeight, dite_eq_left hT, hfind]

lemma not_inTower {x : α} (h : ¬ InTower e B N x) : roleAt e F₀ B N r x = .zero := by
  simp [roleAt, h]

/-- The role of a position of a column, read in the word of any point of the orbit. -/
lemma roleAt_ziter (htower : TowerDisjoint e B N) {x : α} {t j : ℤ} (ht : ziter e t x ∈ B)
    (htj : t ≤ j) (hjt : j < t + N) :
    roleAt e F₀ B N r (ziter e j x) = role r (cnt (actWord e F₀ x) t j) ∧
      colBase e B N (ziter e j x) = ziter e t x := by
  have hi : (j - t).toNat < N := by omega
  have hx : ziter e (-(((j - t).toNat : ℕ) : ℤ)) (ziter e j x) ∈ B := by
    rw [ziter_ziter]; convert ht using 2; omega
  obtain ⟨hT, hh, hb⟩ := colHeight_eq htower hi hx
  have hb' : colBase e B N (ziter e j x) = ziter e t x := by
    rw [hb, ziter_ziter]; congr 1; omega
  refine ⟨?_, hb'⟩
  simp only [roleAt, ite_eq_left hT, hh, hb', cnt_actWord_ziter]
  congr 2 <;> omega

/-- **Column structure of every orbit word.** For every code `c'` agreeing with the stage code off
the new free set, the word seen from any point is column-structured. -/
theorem columnWord_of_agree (htower : TowerDisjoint e B N)
    (hroom : ∀ b ∈ B, slotPos r D ≤ cnt (actWord e F₀ b) 0 N) {c' : α → Fin k}
    (hc' : ∀ y ∉ stageFree e F₀ B N r D, c' y = stageCode e F₀ B c₀ N r D z o data y) (x : α) :
    ColumnWord N r D z o (actWord e F₀ x) (symWord e c' x) {t | ziter e t x ∈ B}
      (fun t => data (ziter e t x)) := by
  classical
  have hF₀ : ∀ j, actWord e F₀ x j = true → ziter e j x ∈ F₀ := fun j h => by
    simpa [actWord] using h
  -- the symbol at an active position with a known role
  have hsym : ∀ j, actWord e F₀ x j = true →
      ∀ ρ, roleAt e F₀ B N r (ziter e j x) = ρ → (∀ i, D ≤ i → ρ ≠ .slot i) →
      symWord e c' x j = roleSym z o (data (colBase e B N (ziter e j x))) ρ := by
    intro j hj ρ hρ hnf
    have hnot : ziter e j x ∉ stageFree e F₀ B N r D := by
      rintro ⟨-, i, hi, hrole⟩
      exact hnf i hi (hρ ▸ hrole)
    simp only [symWord, hc' _ hnot, stageCode, ite_eq_left (hF₀ j hj), hρ]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro b hb b' hb' hbb'
    by_contra hlt
    push Not at hlt
    obtain ⟨d, rfl⟩ : ∃ d : ℕ, b' = b + d := ⟨(b' - b).toNat, by omega⟩
    refine htower _ hb d (by omega) (by omega) ?_
    rw [ziter_ziter, add_comm]; exact hb'
  · intro b hb
    have := hroom _ hb
    rw [cnt_actWord_ziter, zero_add, add_comm] at this
    exact this
  · intro t ht hout
    have hrole : roleAt e F₀ B N r (ziter e t x) = .zero := by
      refine not_inTower fun ⟨i, hi, hx⟩ => hout (t - i) ?_ ⟨by omega, by omega⟩
      simp only [Set.mem_ofPred_eq]
      rw [ziter_ziter] at hx; convert hx using 2; ring
    rw [hsym t ht _ hrole (by intro i _ h; cases h)]
    rfl
  · intro b hb t hbt htb ht hz
    obtain ⟨hr1, -⟩ := roleAt_ziter (F₀ := F₀) (r := r) htower hb hbt htb
    rw [hsym t ht _ (hr1.trans hz) (by intro i _ h; cases h)]
    rfl
  · intro b hb t hbt htb ht ho
    obtain ⟨hr1, -⟩ := roleAt_ziter (F₀ := F₀) (r := r) htower hb hbt htb
    rw [hsym t ht _ (hr1.trans ho) (by intro i _ h; cases h)]
    rfl
  · intro b hb t hbt htb ht j hj
    obtain ⟨hr1, hr2⟩ := roleAt_ziter (F₀ := F₀) (r := r) htower hb hbt htb
    rw [hsym t ht _ (hr1.trans hj) (by
      intro i hi h
      simp only [SlotRole.slot.injEq] at h
      omega), hr2]
    simp [roleSym, j.2]

end Stage

end ErgodicTheory.Krieger
