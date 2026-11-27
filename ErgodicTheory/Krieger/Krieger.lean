/-
Copyright (c) 2026 Marcel Morgenstern. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcel Morgenstern
-/
import ErgodicTheory.Krieger.CodeMap
import ErgodicTheory.Krieger.SmallSet
import ErgodicTheory.Entropy.KSEntropySystem
import Mathlib.Dynamics.Ergodic.Ergodic
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated

/-!
# Krieger's finite generator theorem

Let `e : α ≃ᵐ α` be an ergodic, aperiodic, measure-preserving automorphism of a standard Borel
probability space `(α, μ)` whose Kolmogorov–Sinai entropy satisfies `h(e) < log k`. Krieger's
theorem asserts that `e` has a two-sided generator with `k` cells (mod 0).

This file proves the theorem from **one** precisely stated stage lemma, `KriegerStageLemma`, which
is the combinatorial core of every classical proof (Rokhlin towers, Shannon–McMillan–Breiman name
counting and marker coding). Everything else — the inductive construction, its limit, the closure
argument and the reduction to a countable generating family — is proved here unconditionally.

## The proof route

The construction is the classical *inductive coding with reserved positions*. A stage state is a
measurable code `c : α → Fin k` together with a measurable set `F` of **free positions**:

* `RobustlyDecodes e μ c F` — `F` itself is recovered (mod 0) from the two-sided itinerary of
  *every* code `c'` that agrees with `c` off `F`; later stages may rewrite `F` arbitrarily;
* `StageCapacity he c hc F hF` — the information still to be coded fits into the free positions:
  `h(e) < h(markedCode c F) + μ(F) · log k`, where `markedCode c F` is the `Fin (k + 1)`-valued code
  that shows `c` off `F` and a blank symbol on `F`.

`KriegerStageLemma` says that any such state can be refined — rewriting only free positions and
shrinking `F` — so that a prescribed measurable set `A` is `ε`-approximated by the two-sided
itinerary of every code agreeing with the new one off the new free set, while keeping both
invariants. Starting from a constant code with `F = univ` (possible exactly because
`h(e) < log k`), we enumerate all pairs (generating set, tolerance) of a countable generating family
of the standard Borel σ-algebra and apply the stage lemma once per pair. A position that is not free
at stage `n` is never rewritten again, so the codes stabilise; the limit code agrees with the
stage-`n` code off the stage-`n` free set and therefore inherits every approximation
(`exists_measurable_limit_code`). A set that is approximable to arbitrary precision is measurable
mod 0 (`measurableSet_eventuallyMeasurableSpace_of_approx`, a Borel–Cantelli argument), which gives
mod-0 two-sided generation (`isGeneratingTwoSidedMod0_of_approx`).

Requiring robustness against *arbitrary* rewrites of the free positions is what makes the limit
argument a one-liner: perturbing a code on a small set may destroy a finite-window decoder whose
window is long, so a construction that only controls the measure of the perturbation runs into a
circular choice of parameters. Reserving positions removes this difficulty.

## The remaining stage lemma

`KriegerStageLemma` is the classical single coding step. Inside the free positions of the columns
of a Rokhlin tower (`rokhlin_tower`) of large height `n`, write a marker pattern that stays
recognisable whatever is later written into the new free positions, and the index of the column's
name of a fine partition among the `≈ exp(n · (h(e) - h(markedCode c₀ F₀)))` typical names
conditioned on the marked code (`exists_cover_names_card_le`, `upperSMBInMeasure_of_ergodic`); the
capacity `μ(F₀) · log k` per unit time is what makes these indices fit. Coding a partition of
entropy close to `h(e)` with small error restores the capacity inequality for the new state. The
lemma is stated universally (for every standard Borel ergodic aperiodic system); it is not
derivable from the conclusion of the theorem.

## Main results

* `ErgodicTheory.Krieger.aperiodic_of_ergodic`: an ergodic automorphism of a non-atomic standard
  Borel probability space is aperiodic.
* `ErgodicTheory.Krieger.exists_measurable_limit_code`: limits of stabilising codes.
* `ErgodicTheory.Krieger.isGeneratingTwoSidedMod0_of_approx`: generation from approximation of a
  countable generating family.
* `ErgodicTheory.Krieger.krieger_finite_generator`: Krieger's finite generator theorem, from
  `KriegerStageLemma`.

## References

* Wolfgang Krieger, *On entropy and generators of measure-preserving transformations*,
  Trans. Amer. Math. Soc. **149** (1970), 453–464.
* Michael S. Keane and Jacek Serafin, *On the countable generator theorem*, Fund. Math. **157**
  (1998), 255–259.
* Tomasz Downarowicz, *Entropy in Dynamical Systems*, Cambridge (2011), §4.2.
* Daniel J. Rudolph, *Fundamentals of Measurable Dynamics*, Oxford (1990), Ch. 6.
-/

open MeasureTheory Function MeasurableSpace Filter Set
open scoped ENNReal symmDiff

namespace ErgodicTheory.Krieger

universe u

open ErgodicTheory.Entropy

/-! ### Aperiodicity -/

section Aperiodic

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- **A.e.-aperiodicity of the automorphism `e`.** For every nonzero integer `n`, the set of
`n`-periodic points `{x | eⁿ x = x}` is `μ`-null. For an ergodic automorphism of a non-atomic
probability space this is automatic (`aperiodic_of_ergodic`). -/
def Aperiodic (e : α ≃ᵐ α) (μ : Measure α) : Prop :=
  ∀ n : ℤ, n ≠ 0 → μ {x | ziter e n x = x} = 0

omit [MeasurableSpace α] in
/-- A fixed point of `eⁿ` is a fixed point of every `e^{n q}`. -/
lemma ziter_mul_eq_of_ziter_eq [MeasurableSpace α] (e : α ≃ᵐ α) {n : ℤ} {x : α}
    (hx : ziter e n x = x) (q : ℤ) : ziter e (n * q) x = x := by
  have hneg : ziter e (-n) x = x := by
    have h := congrFun (ziter_neg_comp_ziter e n) x
    rwa [Function.comp_apply, hx, id] at h
  induction q using Int.induction_on with
  | zero => simp [ziter_zero]
  | succ q ih => rw [mul_add, mul_one, ziter_add, Function.comp_apply, hx, ih]
  | pred q ih =>
    rw [mul_sub, mul_one, sub_eq_add_neg, ziter_add, Function.comp_apply, hneg, ih]

/-- The orbit saturation `⋃ⱼ e^{-j} S` of a set is `e`-invariant. -/
lemma preimage_iUnion_ziter_preimage (e : α ≃ᵐ α) (S : Set α) :
    (e : α → α) ⁻¹' (⋃ j : ℤ, ziter e j ⁻¹' S) = ⋃ j : ℤ, ziter e j ⁻¹' S := by
  ext x
  simp only [Set.mem_preimage, Set.mem_iUnion]
  constructor
  · rintro ⟨j, hj⟩
    refine ⟨j + 1, ?_⟩
    have h := congrFun (ziter_add e j 1) x
    rw [ziter_one, Function.comp_apply] at h
    rwa [h]
  · rintro ⟨j, hj⟩
    refine ⟨j - 1, ?_⟩
    have h := congrFun (ziter_add e (j - 1) 1) x
    rw [ziter_one, Function.comp_apply, sub_add_cancel] at h
    rwa [← h]

/-- **Ergodic automorphisms of non-atomic spaces are aperiodic.** Fix `n ≠ 0` and a measurable set
`S` of small positive measure `δ`. Its orbit saturation `E` is invariant with positive measure,
hence conull by ergodicity. A point of `E` fixed by `eⁿ` visits `S` at a time in `[0, |n|)`, so the
`n`-periodic points are covered by `|n|` preimages of `S` up to the null set `Eᶜ`; their measure is
at most `|n| · δ` for every `δ > 0`. -/
theorem aperiodic_of_ergodic [StandardBorelSpace α] [IsProbabilityMeasure μ]
    [NullSingletonClass μ] {e : α ≃ᵐ α} (he : MeasurePreserving (e : α → α) μ μ)
    (herg : Ergodic (e : α → α) μ) : Aperiodic e μ := by
  intro n hn
  set m := n.natAbs with hm_def
  have hm : (m : ℝ≥0∞) ≠ 0 := by simpa [hm_def] using hn
  have key : ∀ δ : ℝ≥0∞, 0 < δ → μ {x | ziter e n x = x} ≤ m * δ := by
    intro δ hδ
    obtain ⟨S, hS, hSpos, hSlt⟩ := exists_small_pos_measurableSet (μ := μ) hδ
    set E := ⋃ j : ℤ, ziter e j ⁻¹' S with hE_def
    have hE : MeasurableSet E := MeasurableSet.iUnion fun j => measurable_ziter e j hS
    have hSE : S ⊆ E := by
      intro x hx
      exact Set.mem_iUnion.mpr ⟨0, by rw [ziter_zero]; exact hx⟩
    have hEc : μ Eᶜ = 0 :=
      (herg.toPreErgodic.measure_self_or_compl_eq_zero hE.nullMeasurableSet
        (by rw [hE_def, preimage_iUnion_ziter_preimage])).resolve_left
        (lt_of_lt_of_le hSpos (measure_mono hSE)).ne'
    have hsub : {x | ziter e n x = x} ⊆ (⋃ i : Fin m, ziter e (i : ℤ) ⁻¹' S) ∪ Eᶜ := by
      intro x hx
      by_cases hxE : x ∈ E
      · left
        obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hxE
        have h0 := Int.emod_nonneg j hn
        have h1 := Int.emod_lt j hn
        have hr : ziter e j x = ziter e (j % n) x := by
          have h := congrFun (ziter_add e (j % n) (n * (j / n))) x
          rw [Int.emod_add_mul_ediv, Function.comp_apply, ziter_mul_eq_of_ziter_eq e hx] at h
          exact h
        refine Set.mem_iUnion.mpr ⟨⟨(j % n).toNat, ?_⟩, ?_⟩
        · omega
        · simp only [Set.mem_preimage]
          rw [Int.toNat_of_nonneg h0, ← hr]
          exact hj
      · exact Or.inr hxE
    calc μ {x | ziter e n x = x}
        ≤ μ (⋃ i : Fin m, ziter e (i : ℤ) ⁻¹' S) + μ Eᶜ :=
          (measure_mono hsub).trans (measure_union_le _ _)
      _ ≤ ∑ i : Fin m, μ (ziter e (i : ℤ) ⁻¹' S) + 0 := by
          rw [hEc]; gcongr; exact measure_iUnion_fintype_le _ _
      _ = m * μ S := by
          have hpre : ∀ i : Fin m, μ (ziter e (i : ℤ) ⁻¹' S) = μ S := fun i =>
            (measurePreserving_ziter e he _).measure_preimage hS.nullMeasurableSet
          simp only [hpre, add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
      _ ≤ m * δ := by gcongr
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) bot_le
  have hεm : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) / m :=
    ENNReal.div_pos (by exact_mod_cast hε.ne') (ENNReal.natCast_ne_top m)
  calc μ {x | ziter e n x = x} ≤ m * ((ε : ℝ≥0∞) / m) := key _ hεm
    _ = 0 + ε := by rw [zero_add, ENNReal.mul_div_cancel hm (ENNReal.natCast_ne_top m)]

end Aperiodic

/-! ### Stage states: codes with robustly decodable free positions -/

section Stage

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {k : ℕ}

open Classical in
/-- **The marked code** of a code `c : α → Fin k` with free set `F`: it shows `c` off `F` and the
blank symbol `Fin.last k` on `F`. Its two-sided itinerary is exactly the information that every
code agreeing with `c` off `F` is guaranteed to carry (once `F` is robustly decodable). -/
noncomputable def markedCode (c : α → Fin k) (F : Set α) (x : α) : Fin (k + 1) :=
  if x ∈ F then Fin.last k else (c x).castSucc

/-- The marked code of a measurable code with a measurable free set is measurable. -/
theorem measurable_markedCode {c : α → Fin k} (hc : Measurable c) {F : Set α}
    (hF : MeasurableSet F) : Measurable (markedCode c F) := by
  classical
  exact Measurable.ite hF measurable_const ((measurable_of_countable _).comp hc)

/-- **Robust decodability of the free set.** For every measurable code `c'` that agrees with `c`
off `F`, the set `F` is measurable mod 0 for the two-sided `c'`-itinerary. Later stages rewrite the
free positions arbitrarily; this property guarantees that they can still be located. -/
def RobustlyDecodes (e : α ≃ᵐ α) (μ : Measure α) (c : α → Fin k) (F : Set α) : Prop :=
  ∀ c' : α → Fin k, ∀ hc' : Measurable c', (∀ x ∉ F, c' x = c x) →
    MeasurableSet[eventuallyMeasurableSpace (twoSidedSat e (codePartition (μ := μ) c' hc'))
      (ae μ)] F

/-- **Robust approximation.** For every measurable code `c'` that agrees with `c` off the free set
`F`, the set `A` is `ε`-approximated (in symmetric-difference measure) by a set that is measurable
for the two-sided `c'`-itinerary. -/
def RobustlyApproximates (e : α ≃ᵐ α) (μ : Measure α) (c : α → Fin k) (F A : Set α)
    (ε : ℝ≥0∞) : Prop :=
  ∀ c' : α → Fin k, ∀ hc' : Measurable c', (∀ x ∉ F, c' x = c x) →
    ∃ B, MeasurableSet[twoSidedSat e (codePartition (μ := μ) c' hc')] B ∧ μ (A ∆ B) < ε

/-- **Remaining capacity.** The entropy not yet carried by the marked code fits into the free
positions: `h(e) < h(markedCode c F) + μ(F) · log k`. -/
def StageCapacity [IsProbabilityMeasure μ] {e : α ≃ᵐ α}
    (he : MeasurePreserving (e : α → α) μ μ) (c : α → Fin k) (hc : Measurable c) (F : Set α)
    (hF : MeasurableSet F) : Prop :=
  ksEntropy he < ((ksEntropyPartition he
      (codePartition (μ := μ) (markedCode c F) (measurable_markedCode hc hF)) +
    (μ F).toReal * Real.log k : ℝ) : EReal)

/-- A **stage state** of the inductive construction: a measurable code with a measurable,
robustly decodable free set and remaining capacity. -/
structure StageState [IsProbabilityMeasure μ] {e : α ≃ᵐ α}
    (he : MeasurePreserving (e : α → α) μ μ) (k : ℕ) where
  /-- The current code. -/
  c : α → Fin k
  /-- The current code is measurable. -/
  hc : Measurable c
  /-- The free positions, which later stages may rewrite. -/
  F : Set α
  /-- The free set is measurable. -/
  hF : MeasurableSet F
  /-- The free set is recovered by every code agreeing with `c` off `F`. -/
  dec : RobustlyDecodes e μ c F
  /-- The remaining entropy fits into the free positions. -/
  cap : StageCapacity he c hc F hF

end Stage

/-! ### The stage lemma -/

/-- **Krieger's stage lemma.** Let `e` be an ergodic, aperiodic, measure-preserving automorphism of
a standard Borel probability space, and let `(c₀, F₀)` be a measurable code with a measurable,
robustly decodable free set and remaining capacity. Then for every measurable set `A` and every
`ε > 0` there is a new measurable code `c`, equal to `c₀` off `F₀`, with a measurable free set
`F ⊆ F₀` which is again robustly decodable and has remaining capacity, such that `A` is robustly
`ε`-approximated by the two-sided itinerary of every code agreeing with `c` off `F`.

This is the single coding step of Krieger's construction (Rokhlin tower + Shannon–McMillan–Breiman
name counting + markers written in the free positions). -/
def KriegerStageLemma : Prop :=
  ∀ {α : Type u} [MeasurableSpace α] [StandardBorelSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (e : α ≃ᵐ α) (he : MeasurePreserving (e : α → α) μ μ),
    Ergodic (e : α → α) μ → Aperiodic e μ →
    ∀ (k : ℕ) (c₀ : α → Fin k) (hc₀ : Measurable c₀) (F₀ : Set α) (hF₀ : MeasurableSet F₀),
      RobustlyDecodes e μ c₀ F₀ → StageCapacity he c₀ hc₀ F₀ hF₀ →
      ∀ A : Set α, MeasurableSet A → ∀ ε : ℝ≥0∞, 0 < ε →
      ∃ (c : α → Fin k) (hc : Measurable c) (F : Set α) (hF : MeasurableSet F),
        F ⊆ F₀ ∧ (∀ x ∉ F₀, c x = c₀ x) ∧ RobustlyDecodes e μ c F ∧
          StageCapacity he c hc F hF ∧ RobustlyApproximates e μ c F A ε

/-! ### Limits, closure and generation -/

section Reduction

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {k : ℕ}

/-- **Limit of a stabilising sequence of codes.** If `c (n + 1)` agrees with `c n` off a decreasing
sequence of measurable free sets `F n`, there is a measurable code agreeing with every `c n` off
`F n`: at a point that eventually leaves the free sets, take the first code at which it is no
longer free. -/
theorem exists_measurable_limit_code {c : ℕ → α → Fin k} (hc : ∀ n, Measurable (c n))
    {F : ℕ → Set α} (hF : ∀ n, MeasurableSet (F n)) (hanti : ∀ n, F (n + 1) ⊆ F n)
    (hagree : ∀ n, ∀ x ∉ F n, c (n + 1) x = c n x) :
    ∃ c' : α → Fin k, Measurable c' ∧ ∀ n, ∀ x ∉ F n, c' x = c n x := by
  classical
  have hFanti : Antitone F := antitone_nat_of_succ_le hanti
  have hstab : ∀ n x, x ∉ F n → ∀ m, n ≤ m → c m x = c n x := by
    intro n x hx m hm
    induction m, hm using Nat.le_induction with
    | base => rfl
    | succ m hnm ih => rw [hagree m x (fun h => hx (hFanti hnm h)), ih]
  let c' : α → Fin k := fun x => if h : ∃ n, x ∉ F n then c (Nat.find h) x else c 0 x
  have hspec : ∀ n, ∀ x ∉ F n, c' x = c n x := by
    intro n x hx
    have h : ∃ n, x ∉ F n := ⟨n, hx⟩
    rw [show c' x = c (Nat.find h) x by simp [c', h]]
    exact (hstab _ x (Nat.find_spec h) n (Nat.find_min' h hx)).symm
  refine ⟨c', measurable_to_countable' fun j => ?_, hspec⟩
  have hpre : c' ⁻¹' {j} = (⋃ n, (F n)ᶜ ∩ c n ⁻¹' {j}) ∪ ((⋂ n, F n) ∩ c 0 ⁻¹' {j}) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_iUnion,
      Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_iInter]
    by_cases h : ∃ n, x ∉ F n
    · obtain ⟨n, hn⟩ := h
      constructor
      · intro hx
        exact Or.inl ⟨n, hn, (hspec n x hn) ▸ hx⟩
      · rintro (⟨m, hm, hx⟩ | ⟨hall, _⟩)
        · rw [hspec m x hm]; exact hx
        · exact absurd (hall n) hn
    · have h0 : c' x = c 0 x := by simp [c', h]
      simp only [not_exists, not_not] at h
      constructor
      · intro hx
        exact Or.inr ⟨h, h0 ▸ hx⟩
      · rintro (⟨m, hm, _⟩ | ⟨_, hx⟩)
        · exact absurd (h m) hm
        · rw [h0]; exact hx
  rw [hpre]
  exact (MeasurableSet.iUnion fun n => (hF n).compl.inter (hc n (measurableSet_singleton j))).union
    ((MeasurableSet.iInter hF).inter (hc 0 (measurableSet_singleton j)))

/-- **Approximable sets are measurable mod 0.** If a set `A` is approximated to every precision, in
symmetric-difference measure, by `m₀`-measurable sets, then `A` lies in the `μ`-completion of
`m₀`. Choosing approximants `Bₙ` with `μ(A ∆ Bₙ) < 2⁻ⁿ`, the set `limsup Bₙ` is `m₀`-measurable and,
by Borel–Cantelli, almost every point lies in only finitely many `A ∆ Bₙ`, hence
`A =ᵐ limsup Bₙ`. -/
theorem measurableSet_eventuallyMeasurableSpace_of_approx {m₀ : MeasurableSpace α} {A : Set α}
    (h : ∀ ε : ℝ≥0∞, 0 < ε → ∃ B, MeasurableSet[m₀] B ∧ μ (A ∆ B) < ε) :
    MeasurableSet[eventuallyMeasurableSpace m₀ (ae μ)] A := by
  choose B hB hAB using fun n : ℕ => h ((2⁻¹ : ℝ≥0∞) ^ n) (ENNReal.pow_pos (by norm_num) n)
  refine ⟨⋂ N, ⋃ n ≥ N, B n, ?_, ?_⟩
  · exact MeasurableSet.iInter fun N => MeasurableSet.biUnion (Set.to_countable _) fun n _ => hB n
  · have hsum : ∑' n, μ (A ∆ B n) ≠ ∞ := by
      refine ne_top_of_le_ne_top ?_ (tsum_le_tsum fun n => (hAB n).le)
      rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
      exact ENNReal.ofNat_ne_top
    filter_upwards [ae_eventually_notMem hsum] with x hx
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hx
    have hiff : ∀ n ≥ N₀, (x ∈ A ↔ x ∈ B n) := by
      intro n hn
      have := hN₀ n hn
      rw [Set.mem_symmDiff] at this
      tauto
    refine ⟨fun hxA => ?_, fun hxB => ?_⟩
    · refine Set.mem_iInter.mpr fun N => Set.mem_iUnion₂.mpr ⟨max N N₀, le_max_left _ _, ?_⟩
      exact (hiff _ (le_max_right _ _)).mp hxA
    · obtain ⟨n, hn, hxn⟩ := Set.mem_iUnion₂.mp (Set.mem_iInter.mp hxB N₀)
      exact (hiff n hn).mpr hxn

/-- **Mod-0 two-sided generation from approximation.** On a standard Borel space, if every set of
the countable generating family `natGeneratingSequence α` is approximated to every precision by
sets measurable for the two-sided `P`-itinerary, then `P` two-sidedly generates mod 0. -/
theorem isGeneratingTwoSidedMod0_of_approx [StandardBorelSpace α] {ι : Type*} [Fintype ι]
    {e : α ≃ᵐ α} {P : MeasurePartition μ ι}
    (h : ∀ j : ℕ, ∀ ε : ℝ≥0∞, 0 < ε →
      ∃ B, MeasurableSet[twoSidedSat e P] B ∧ μ (natGeneratingSequence α j ∆ B) < ε) :
    IsGeneratingTwoSidedMod0 e P := by
  refine (generateFrom_natGeneratingSequence α).ge.trans (generateFrom_le ?_)
  rintro _ ⟨j, rfl⟩
  exact measurableSet_eventuallyMeasurableSpace_of_approx (h j)

/-- The entropy of the code partition of a constant code vanishes. -/
lemma entropy_codePartition_const [IsProbabilityMeasure μ] {c : α → Fin k} (hc : Measurable c)
    {j₀ : Fin k} (hconst : ∀ x, c x = j₀) :
    entropy μ (codePartition (μ := μ) c hc).cells = 0 := by
  rw [entropy_def]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [codePartition_cells]
  by_cases hj : j = j₀
  · have : c ⁻¹' {j} = Set.univ := by ext x; simp [hconst, hj]
    simp [this]
  · have : c ⁻¹' {j} = ∅ := by ext x; simp [hconst, Ne.symm hj]
    simp [this]

/-- **The initial stage state.** When `h(e) < log k`, the constant code `0` with free set `univ` is
a stage state: `univ` is trivially decodable, and the marked code is constant, so the capacity
condition is exactly `h(e) < log k`. -/
noncomputable def initialStageState [IsProbabilityMeasure μ] {e : α ≃ᵐ α}
    (he : MeasurePreserving (e : α → α) μ μ) (hk0 : 0 < k)
    (hk : ksEntropy he < ((Real.log k : ℝ) : EReal)) : StageState he k where
  c := fun _ => ⟨0, hk0⟩
  hc := measurable_const
  F := Set.univ
  hF := MeasurableSet.univ
  dec := fun _ _ _ => @MeasurableSet.univ α _
  cap := by
    have hmark : ∀ x, markedCode (fun _ : α => (⟨0, hk0⟩ : Fin k)) Set.univ x = Fin.last k :=
      fun x => by simp [markedCode]
    have hzero : ksEntropyPartition he (codePartition (μ := μ)
        (markedCode (fun _ : α => (⟨0, hk0⟩ : Fin k)) Set.univ)
        (measurable_markedCode measurable_const MeasurableSet.univ)) = 0 :=
      le_antisymm ((ksEntropyPartition_le_entropy he _).trans_eq
          (entropy_codePartition_const _ hmark))
        (ksEntropyPartition_nonneg he _)
    unfold StageCapacity
    rw [hzero, measure_univ, ENNReal.toReal_one, zero_add, one_mul]
    exact hk

end Reduction

/-! ### Krieger's theorem -/

/-- **Krieger's finite generator theorem**, from the stage lemma.

Let `e : α ≃ᵐ α` be an ergodic, aperiodic, measure-preserving automorphism of a standard Borel
probability space `(α, μ)` with Kolmogorov–Sinai entropy `h(e) < log k` (an inequality in `EReal`,
so infinite entropy is excluded). Then `e` has a two-sided generator with `k` cells, mod 0.

The proof runs the stage lemma along an enumeration `n ↦ (j, m) = Nat.unpair n` of all pairs of a
generating set `natGeneratingSequence α j` and a tolerance `1 / (m + 1)`, starting from
`initialStageState`; the limit code (`exists_measurable_limit_code`) approximates every generating
set to every precision, so it generates mod 0 (`isGeneratingTwoSidedMod0_of_approx`). -/
theorem krieger_finite_generator (hstage : KriegerStageLemma.{u}) {α : Type u}
    [MeasurableSpace α] [StandardBorelSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {e : α ≃ᵐ α} (he : MeasurePreserving (e : α → α) μ μ) (herg : Ergodic (e : α → α) μ)
    (hap : Aperiodic e μ) {k : ℕ} (hk : ksEntropy he < ((Real.log k : ℝ) : EReal)) :
    ∃ P : MeasurePartition μ (Fin k), IsGeneratingTwoSidedMod0 e P := by
  have hk0 : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | h
    · rw [Nat.cast_zero, Real.log_zero, EReal.coe_zero] at hk
      exact absurd hk (not_lt.mpr (ksEntropy_nonneg he))
    · exact h
  let A : ℕ → Set α := fun n => natGeneratingSequence α n.unpair.1
  let ε : ℕ → ℝ≥0∞ := fun n => ((n.unpair.2 : ℝ≥0∞) + 1)⁻¹
  have hnext : ∀ (s : StageState he k) (n : ℕ), ∃ s' : StageState he k, s'.F ⊆ s.F ∧
      (∀ x ∉ s.F, s'.c x = s.c x) ∧ RobustlyApproximates e μ s'.c s'.F (A n) (ε n) := by
    intro s n
    obtain ⟨c, hc, F, hF, hsub, hagree, hdec, hcap, happrox⟩ :=
      hstage μ e he herg hap k s.c s.hc s.F s.hF s.dec s.cap (A n)
        (measurableSet_natGeneratingSequence _) (ε n)
        (ENNReal.inv_pos.mpr
          (ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top _, ENNReal.one_ne_top⟩))
    exact ⟨⟨c, hc, F, hF, hdec, hcap⟩, hsub, hagree, happrox⟩
  choose next hnextF hnextc hnextA using hnext
  let S : ℕ → StageState he k := fun n => Nat.rec (initialStageState he hk0 hk)
    (fun n s => next s n) n
  obtain ⟨c, hc, hspec⟩ := exists_measurable_limit_code (c := fun n => (S n).c)
    (fun n => (S n).hc) (F := fun n => (S n).F) (fun n => (S n).hF)
    (fun n => hnextF (S n) n) (fun n => hnextc (S n) n)
  refine ⟨codePartition c hc, isGeneratingTwoSidedMod0_of_approx fun j δ hδ => ?_⟩
  obtain ⟨m, hm⟩ := ENNReal.exists_inv_nat_lt hδ.ne'
  obtain ⟨B, hB, hAB⟩ := hnextA (S (Nat.pair j m)) (Nat.pair j m) c hc (hspec (Nat.pair j m + 1))
  simp only [A, ε, Nat.unpair_pair] at hAB
  refine ⟨B, hB, lt_of_lt_of_le hAB ?_⟩
  exact (ENNReal.inv_le_inv.mpr le_self_add).trans hm.le

/-- **Krieger's finite generator theorem on a non-atomic space**, from the stage lemma: on a
non-atomic standard Borel probability space, aperiodicity follows from ergodicity
(`aperiodic_of_ergodic`). -/
theorem krieger_finite_generator_of_nullSingleton (hstage : KriegerStageLemma.{u}) {α : Type u}
    [MeasurableSpace α] [StandardBorelSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] {e : α ≃ᵐ α} (he : MeasurePreserving (e : α → α) μ μ)
    (herg : Ergodic (e : α → α) μ) {k : ℕ} (hk : ksEntropy he < ((Real.log k : ℝ) : EReal)) :
    ∃ P : MeasurePartition μ (Fin k), IsGeneratingTwoSidedMod0 e P :=
  krieger_finite_generator hstage he herg (aperiodic_of_ergodic he herg) hk

end ErgodicTheory.Krieger
