/-
Copyright (c) 2026 Marcel Morgenstern. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcel Morgenstern
-/
import ErgodicTheory.Krieger.CodingEstimates
import ErgodicTheory.Krieger.CodingStep

/-!
# The coding step: the construction

Fix a stage `(c₀, F₀)`, a code `q : α → Fin n`, the pair code `p = (q, m₀)` with the marked code
`m₀ = markedCode c₀ F₀`, and a **coding setup** (`CodingSetup`): a tower base `B` of height `N`
whose points have `p`-cylinders of measure at least `a`, a bound `K` on the number of such names
with a given `m₀`-name, an injective encoding `enc` of (offset, name index) pairs into `D` digits,
and a slot bound `J > D` with every slot `j < J` inside every column.

The column data of a base `b` is the encoding of the offset of its marker and of the index of its
`p`-name among the names of measure at least `a` with the same `m₀`-name. The stage code of
`ErgodicTheory.Krieger.CodingConstruction` with these data gives (`codingSetup_spec`):

* a measurable code `c = c₀` off `F₀` and a measurable free set `F ⊆ F₀`, robustly decodable;
* `μ(F) ≥ (J - D) μ(B)`;
* for every code agreeing with `c` off `F`, a function measurable for its two-sided itinerary that
  equals `q` on the tower over `B`, up to a null set.
-/

open MeasureTheory Function Set Filter MeasurableSpace
open scoped ENNReal

namespace ErgodicTheory.Krieger

open ErgodicTheory.Entropy

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {k n : ℕ}

/-- The `m₀`-component of a name of the pair code. -/
def mOf {N : ℕ} (w : Fin N → Fin (n * (k + 1))) : Fin N → Fin (k + 1) :=
  fun i => (finProdFinEquiv.symm (w i)).2

/-- A **coding setup** for the stage `(c₀, F₀)` and the code `q`. -/
structure CodingSetup (μ : Measure α) (e : α ≃ᵐ α) (k : ℕ) (c₀ : α → Fin k) (F₀ : Set α)
    (q : α → Fin n) where
  N : ℕ
  r : ℕ
  D : ℕ
  K : ℕ
  J : ℕ
  a : ℝ
  B : Set α
  hk : 2 ≤ k
  hn : 0 < n
  hN : 0 < N
  hK : 0 < K
  hr : 2 ≤ r
  hB : MeasurableSet B
  htower : TowerDisjoint e B N
  enc : Fin N × Fin K ↪ (Fin D → Fin k)
  htyp : ∀ b ∈ B,
    a ≤ (μ {y | blockName e (pairCode q (markedCode c₀ F₀)) N y =
    blockName e (pairCode q (markedCode c₀ F₀)) N b}).toReal
  hcard : ∀ b ∈ B, ((Finset.univ.filter fun w : Fin N → Fin (n * (k + 1)) =>
    a ≤ (μ {y | blockName e (pairCode q (markedCode c₀ F₀)) N y = w}).toReal ∧
    mOf w = mOf (blockName e (pairCode q (markedCode c₀ F₀)) N b)).card ≤ K)
  hJ : ∀ b ∈ B, ∀ j < J, slotPos r j < cnt (actWord e F₀ b) 0 N
  hDJ : D < J

namespace CodingSetup

variable {e : α ≃ᵐ α} {c₀ : α → Fin k} {F₀ : Set α} {q : α → Fin n}
  (S : CodingSetup μ e k c₀ F₀ q)

/-- The pair code. -/
noncomputable def p (_S : CodingSetup μ e k c₀ F₀ q) : α → Fin (n * (k + 1)) :=
  pairCode q (markedCode c₀ F₀)

/-- The symbol `0`. -/
def z : Fin k := ⟨0, by have := S.hk; omega⟩

/-- The marker symbol `1`. -/
def o : Fin k := ⟨1, by have := S.hk; omega⟩

lemma o_ne_z : S.o ≠ S.z := by simp [o, z, Fin.ext_iff]

open Classical in
/-- The names of measure at least `a` with a given `m₀`-name. -/
noncomputable def W (m : Fin S.N → Fin (k + 1)) : Finset (Fin S.N → Fin (n * (k + 1))) :=
  Finset.univ.filter fun w => S.a ≤ (μ {y | blockName e S.p S.N y = w}).toReal ∧ mOf w = m

/-- The `p`-name of `b`. -/
noncomputable def pName (b : α) : Fin S.N → Fin (n * (k + 1)) := blockName e S.p S.N b

open Classical in
/-- The index of the `p`-name of `b` among the names with its `m₀`-name. -/
noncomputable def idxOf (b : α) : ℕ :=
  if h : S.pName b ∈ S.W (mOf (S.pName b)) then
    ((S.W (mOf (S.pName b))).equivFin ⟨_, h⟩ : ℕ) else 0

open Classical in
/-- Decoding a name from its `m₀`-name and its index. -/
noncomputable def nameDec (m : Fin S.N → Fin (k + 1)) (j : ℕ) : Fin S.N → Fin (n * (k + 1)) :=
  if h : j < (S.W m).card then ((S.W m).equivFin.symm ⟨j, h⟩ : Fin S.N → Fin (n * (k + 1)))
  else fun _ => ⟨0, Nat.mul_pos S.hn (Nat.succ_pos k)⟩

/-- The offset of the marker of the column over `b`. -/
noncomputable def offsetOf (b : α) : ℕ := (vpos S.N (actWord e F₀ b) 0 1).toNat

open Classical in
/-- The column data. -/
noncomputable def dataOf (b : α) : Fin S.D → Fin k :=
  if h : S.offsetOf b < S.N ∧ S.idxOf b < S.K then S.enc (⟨S.offsetOf b, h.1⟩, ⟨S.idxOf b, h.2⟩)
  else fun _ => S.z

/-- Decoding the column data. -/
noncomputable def decPair (d : Fin S.D → Fin k) : ℕ × ℕ :=
  haveI : Nonempty (Fin S.N × Fin S.K) := ⟨(⟨0, S.hN⟩, ⟨0, S.hK⟩)⟩
  ((Function.invFun S.enc d).1, (Function.invFun S.enc d).2)

/-- The stage code. -/
noncomputable def code : α → Fin k := stageCode e F₀ S.B c₀ S.N S.r S.D S.z S.o S.dataOf

/-- The new free set. -/
def free : Set α := stageFree e F₀ S.B S.N S.r S.D

lemma nameDec_idxOf {b : α} (hb : b ∈ S.B) :
    S.nameDec (mOf (S.pName b)) (S.idxOf b) = S.pName b := by
  classical
  have hmem : S.pName b ∈ S.W (mOf (S.pName b)) := by
    simp only [W, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨S.htyp b hb, trivial⟩
  unfold nameDec idxOf
  rw [dite_eq_left hmem, dite_eq_left (Fin.is_lt _)]
  simp

lemma idxOf_lt {b : α} (hb : b ∈ S.B) : S.idxOf b < S.K := by
  classical
  have hmem : S.pName b ∈ S.W (mOf (S.pName b)) := by
    simp only [W, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨S.htyp b hb, trivial⟩
  unfold idxOf
  rw [dite_eq_left hmem]
  exact lt_of_lt_of_le (Fin.is_lt _) (S.hcard b hb)

lemma marker_exists {b : α} (hb : b ∈ S.B) :
    ∃ u : ℤ, 0 ≤ u ∧ u < S.N ∧ actWord e F₀ b u = true ∧ cnt (actWord e F₀ b) 0 u = 1 := by
  have h := S.hJ b hb 0 (by have := S.hDJ; omega)
  have h2 := slotPos_ge S.hr 0
  obtain ⟨u, h1, h3, h4, h5⟩ := exists_cnt_eq (s := actWord e F₀ b) (a := 0) S.N (v := 1)
    (by simp only [zero_add]; omega)
  exact ⟨u, h1, by simpa using h3, h4, h5⟩

lemma offsetOf_eq {b : α} {u : ℤ} (hu0 : 0 ≤ u) (huN : u < S.N) (hs : actWord e F₀ b u = true)
    (hc : cnt (actWord e F₀ b) 0 u = 1) : (S.offsetOf b : ℤ) = u := by
  unfold offsetOf
  rw [vpos_spec S.N hu0 (by simpa using huN) hs hc, Int.toNat_of_nonneg hu0]

lemma decPair_dataOf {b : α} (hb : b ∈ S.B) :
    S.decPair (S.dataOf b) = (S.offsetOf b, S.idxOf b) := by
  classical
  obtain ⟨u, hu0, huN, hs, hc⟩ := S.marker_exists hb
  have hoff : S.offsetOf b < S.N := by have := S.offsetOf_eq hu0 huN hs hc; omega
  have h : S.offsetOf b < S.N ∧ S.idxOf b < S.K := ⟨hoff, S.idxOf_lt hb⟩
  have : Nonempty (Fin S.N × Fin S.K) := ⟨(⟨0, S.hN⟩, ⟨0, S.hK⟩)⟩
  unfold decPair dataOf
  rw [dite_eq_left h, Function.leftInverse_invFun S.enc.injective]


lemma hroom : ∀ b ∈ S.B, slotPos S.r S.D ≤ cnt (actWord e F₀ b) 0 S.N :=
  fun b hb => (S.hJ b hb S.D S.hDJ).le

lemma offsetData (x : α) :
    OffsetData S.N S.decPair (actWord e F₀ x) {t | ziter e t x ∈ S.B}
      (fun t => S.dataOf (ziter e t x)) := by
  intro t ht u htu huN hs hc
  rw [Set.mem_ofPred_eq] at ht
  rw [S.decPair_dataOf ht]
  refine S.offsetOf_eq (by omega) (by omega) ?_ ?_
  · rw [actWord_ziter]; simpa using hs
  · rw [cnt_actWord_ziter]; simpa using hc

lemma columnWord {c' : α → Fin k} (hc' : ∀ y ∉ S.free, c' y = S.code y) (x : α) :
    ColumnWord S.N S.r S.D S.z S.o (actWord e F₀ x) (symWord e c' x) {t | ziter e t x ∈ S.B}
      (fun t => S.dataOf (ziter e t x)) :=
  columnWord_of_agree (c₀ := c₀) S.htower S.hroom hc' x

lemma code_of_not_mem {y : α} (hy : y ∉ F₀) : S.code y = c₀ y := by
  simp [code, stageCode, hy]

lemma free_subset : S.free ⊆ F₀ := fun _ hy => hy.1

/-- **The free set is decoded exactly.** -/
lemma mem_free_iff {c' : α → Fin k} (hc' : ∀ y ∉ S.free, c' y = S.code y) (x : α) :
    x ∈ S.free ↔ freeDec S.N S.r S.D S.o S.decPair (actWord e F₀ x) (symWord e c' x) := by
  classical
  rw [freeDec_iff S.hr S.o_ne_z (S.columnWord hc' x) (S.offsetData x)]
  have hs0 : actWord e F₀ x 0 = true ↔ x ∈ F₀ := by simp [actWord]
  constructor
  · rintro ⟨hxF, j, hj, hrole⟩
    have hT : InTower e S.B S.N x := by
      by_contra hT
      rw [not_inTower hT] at hrole
      cases hrole
    obtain ⟨i, hi, hxi⟩ := hT
    obtain ⟨hr1, -⟩ := roleAt_ziter (F₀ := F₀) (r := S.r) (x := x) S.htower hxi (j := 0)
      (by omega) (by omega)
    simp only [ziter_zero, id_eq] at hr1
    refine ⟨hs0.mpr hxF, -(i : ℤ), hxi, by omega, by omega, j, hj, ?_⟩
    rw [← hr1]; exact hrole
  · rintro ⟨hs, t, ht, ht0, htN, j, hj, hrole⟩
    obtain ⟨hr1, -⟩ := roleAt_ziter (F₀ := F₀) (r := S.r) (x := x) S.htower ht (j := 0) ht0 htN
    simp only [ziter_zero, id_eq] at hr1
    exact ⟨hs0.mp hs, j, hj, hr1.trans hrole⟩

/-- The `m₀`-name read off a word from position `b`. -/
def mWord (s : ℤ → Bool) (w : ℤ → Fin k) (b : ℤ) : Fin S.N → Fin (k + 1) :=
  fun i => if s (b + i) = true then Fin.last k else (w (b + i)).castSucc

/-- **The decoder of `q`** on words. -/
noncomputable def qWordDec (s : ℤ → Bool) (w : ℤ → Fin k) : Fin n :=
  match payloadDec S.N S.r S.D S.o S.decPair s w with
  | some (b, j) => if h : 0 ≤ -b ∧ -b < S.N then
      (finProdFinEquiv.symm (S.nameDec (S.mWord s w b) j ⟨(-b).toNat, by omega⟩)).1
    else ⟨0, S.hn⟩
  | none => ⟨0, S.hn⟩

lemma qWordDec_congr {s s' : ℤ → Bool} {w w' : ℤ → Fin k}
    (h : AgreeOn s s' w w' (-(2 * S.N : ℤ)) (2 * S.N)) : S.qWordDec s w = S.qWordDec s' w' := by
  unfold qWordDec
  rw [payloadDec_congr S.hN h]
  rcases payloadDec S.N S.r S.D S.o S.decPair s' w' with _ | ⟨b, j⟩
  · rfl
  · simp only
    split_ifs with hb
    · have : S.mWord s w b = S.mWord s' w' b := by
        funext i
        have := h (b + i) (by omega) (by omega)
        simp only [mWord, this.1, this.2]
      rw [this]
    · rfl

/-- **The decoder recovers `q` on the tower.** -/
lemma qWordDec_eq {c' : α → Fin k} (hc' : ∀ y ∉ S.free, c' y = S.code y) {x : α} {i : ℕ}
    (hi : i < S.N) (hxi : ziter e (-(i : ℤ)) x ∈ S.B) :
    S.qWordDec (actWord e F₀ x) (symWord e c' x) = q x := by
  classical
  set β := ziter e (-(i : ℤ)) x with hβ
  have hpay := payloadDec_eq_some S.hr S.o_ne_z (S.columnWord hc' x) (S.offsetData x)
    (b := -(i : ℤ)) hxi (by omega) (by omega)
  rw [S.decPair_dataOf hxi] at hpay
  have hiter : ∀ l : ℕ, ziter e (-(i : ℤ) + l) x = (e : α → α)^[l] β := by
    intro l
    rw [hβ, ← ziter_natCast, ziter_ziter, add_comm]
  have hm : S.mWord (actWord e F₀ x) (symWord e c' x) (-(i : ℤ)) = mOf (S.pName β) := by
    funext l
    simp only [mWord, mOf, pName, blockName, p, pairCode, Equiv.symm_apply_apply, actWord,
      symWord, hiter]
    by_cases hF : (e : α → α)^[l] β ∈ F₀
    · simp [hF, markedCode]
    · have hnf : (e : α → α)^[l] β ∉ S.free := fun h => hF (S.free_subset h)
      simp [hF, markedCode, hc' _ hnf, S.code_of_not_mem hF]
  unfold qWordDec
  rw [hpay]
  simp only
  rw [dite_eq_left (show 0 ≤ -(-(i : ℤ)) ∧ -(-(i : ℤ)) < S.N by omega), hm,
    S.nameDec_idxOf hxi]
  simp only [pName, blockName, p, pairCode, Equiv.symm_apply_apply]
  congr 2
  rw [← ziter_natCast, hβ, ziter_ziter]
  simp

lemma measurable_p (hF₀ : MeasurableSet F₀) (hc₀ : Measurable c₀) (hq : Measurable q) :
    Measurable S.p :=
  measurable_pairCode hq (measurable_markedCode hc₀ hF₀)

lemma measurable_offsetOf (hF₀ : MeasurableSet F₀) : Measurable S.offsetOf := by
  have hw : Measurable fun s : ℤ → Bool => (vpos S.N s 0 1).toNat :=
    measurable_of_window S.N fun s s' h => by
      rw [vpos_congr (N := S.N) 1 fun j hj1 hj2 => h j (by omega) (by omega)]
  exact hw.comp (measurable_actWord e hF₀)

open Classical in
lemma measurable_dataOf (hF₀ : MeasurableSet F₀) (hc₀ : Measurable c₀) (hq : Measurable q) :
    Measurable S.dataOf := by
  let idx' : (Fin S.N → Fin (n * (k + 1))) → ℕ := fun w =>
    if h : w ∈ S.W (mOf w) then ((S.W (mOf w)).equivFin ⟨w, h⟩ : ℕ) else 0
  let ψ : ℕ × (Fin S.N → Fin (n * (k + 1))) → (Fin S.D → Fin k) := fun pr =>
    if h : pr.1 < S.N ∧ idx' pr.2 < S.K then S.enc (⟨pr.1, h.1⟩, ⟨idx' pr.2, h.2⟩)
    else fun _ => S.z
  have : S.dataOf = ψ ∘ fun b => (S.offsetOf b, S.pName b) := rfl
  rw [this]
  exact (measurable_of_countable ψ).comp ((S.measurable_offsetOf hF₀).prodMk
    (measurable_blockName e (S.measurable_p hF₀ hc₀ hq) S.N))

lemma agree_off_F₀ {c' : α → Fin k} (hc' : ∀ y ∉ S.free, c' y = S.code y) :
    ∀ y ∉ F₀, c' y = c₀ y := fun y hy =>
  (hc' y fun h => hy (S.free_subset h)).trans (S.code_of_not_mem hy)

/-- **The coding setup does its job.** -/
theorem spec (he : MeasurePreserving (e : α → α) μ μ) (hF₀ : MeasurableSet F₀)
    (hc₀ : Measurable c₀) (hq : Measurable q) (hdec : RobustlyDecodes e μ c₀ F₀) :
    Measurable S.code ∧ MeasurableSet S.free ∧ RobustlyDecodes e μ S.code S.free ∧
    ∀ (c' : α → Fin k) (hc' : Measurable c'), (∀ x ∉ S.free, c' x = S.code x) →
      ∃ q' : α → Fin n, Measurable[twoSidedSat e (codePartition (μ := μ) c' hc')] q' ∧
        μ {x | q' x ≠ q x} ≤ μ {x | ∃ i : ℕ, i < S.N ∧ ziter e (-(i : ℤ)) x ∈ S.B}ᶜ := by
  classical
  have : NeZero k := ⟨by have := S.hk; omega⟩
  have hwin : ∀ ω ω' : ℤ → Bool × Fin k,
      (∀ j, -((2 * S.N : ℕ) : ℤ) ≤ j → j < ((2 * S.N : ℕ) : ℤ) → ω j = ω' j) →
      AgreeOn (fun j => (ω j).1) (fun j => (ω' j).1) (fun j => (ω j).2) (fun j => (ω' j).2)
        (-(2 * S.N : ℤ)) (2 * S.N) := by
    intro ω ω' h j hj1 hj2
    have := h j (by push_cast; omega) (by push_cast; omega)
    exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
  refine ⟨measurable_stageCode hF₀ S.hB hc₀ (S.measurable_dataOf hF₀ hc₀ hq),
    measurableSet_stageFree hF₀ S.hB, ?_, ?_⟩
  · intro c' hc' hag
    have hmeas := measurable_completion_of_window (μ := μ) he hdec hc' (S.agree_off_F₀ hag)
      (2 * S.N) (f := fun ω => decide (freeDec S.N S.r S.D S.o S.decPair (fun j => (ω j).1)
        (fun j => (ω j).2)))
      (fun ω ω' h => by rw [freeDec_congr S.hN (hwin ω ω' h)])
    convert hmeas (measurableSet_singleton true) using 1
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, decide_eq_true_eq]
    exact S.mem_free_iff hag x
  · intro c' hc' hag
    have hmeas := measurable_completion_of_window (μ := μ) he hdec hc' (S.agree_off_F₀ hag)
      (2 * S.N) (f := fun ω => S.qWordDec (fun j => (ω j).1) (fun j => (ω j).2))
      (fun ω ω' h => S.qWordDec_congr (hwin ω ω' h))
    obtain ⟨q', hq', hae⟩ := exists_measurable_ae_eq_of_completion ⟨0, S.hn⟩ hmeas
    refine ⟨q', hq', measure_mono_ae ?_⟩
    filter_upwards [hae] with x hx hxq
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq]
    rintro ⟨i, hi, hxi⟩
    exact hxq (hx.trans (S.qWordDec_eq hag hi hxi))

end CodingSetup

end ErgodicTheory.Krieger
