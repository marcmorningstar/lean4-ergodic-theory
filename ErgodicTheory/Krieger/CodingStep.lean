/-
Copyright (c) 2026 Marcel Morgenstern. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcel Morgenstern
-/
import ErgodicTheory.Krieger.Krieger
import ErgodicTheory.Krieger.Fano
import ErgodicTheory.Krieger.CountableEntropy
import ErgodicTheory.Entropy.GeneratorTheoremTwoSided
import ErgodicTheory.Entropy.CondGivenPartitionBridge
import ErgodicTheory.Entropy.KSEntropyPow

/-!
# The coding step of Krieger's theorem and the entropy bookkeeping

`ErgodicTheory.Krieger.Krieger` reduces Krieger's finite generator theorem to the stage lemma
`KriegerStageLemma`. This file reduces the stage lemma further, to the purely *coding* statement
`KriegerCodingStep`, by proving the entropy bookkeeping:

* `KriegerCodingStep` takes a stage state `(c₀, F₀)` (robustly decodable free set) and a finite
  measurable code `q : α → Fin n` whose information conditional on the marked code `m₀` fits into
  the free positions, `h(q ∨ m₀) < h(m₀) + μ(F₀) log k`, and produces a new code and free set,
  spending at most `h(q ∨ m₀) - h(m₀) + ε` of the capacity, such that every code agreeing with the
  new one off the new free set recovers `q` up to measure `ε`.
* `kriegerStageLemma_of_codingStep` derives the stage lemma: choose a finite partition `R` with
  `h(R)` within a quarter of the capacity margin of `h(e)`, code `q = (R, 1_A)`, and restore the
  strict capacity inequality through `h(q) ≤ h(m) + H(q | ⋁ₙ e⁻ⁿ σ(m))`
  (`ksEntropyPartition_le_add_condEntropy_twoSided`) and the Fano-type bound
  (`condEntropyGivenPartition_codePartition_le`).

## Main results

* `ErgodicTheory.Krieger.kriegerStageLemma_of_codingStep`.
* `ErgodicTheory.Krieger.krieger_finite_generator`: Krieger's finite generator theorem, from
  `KriegerCodingStep`.
-/

open MeasureTheory Function MeasurableSpace Filter Set Topology
open scoped ENNReal

namespace ErgodicTheory.Krieger

universe u

open ErgodicTheory.Entropy

section Codes

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {k n : ℕ}

/-- The **pair code** `x ↦ (q x, m x)`, packed into `Fin (n * k)`. -/
def pairCode (q : α → Fin n) (m : α → Fin k) (x : α) : Fin (n * k) :=
  finProdFinEquiv (q x, m x)

theorem measurable_pairCode {q : α → Fin n} {m : α → Fin k} (hq : Measurable q)
    (hm : Measurable m) : Measurable (pairCode q m) :=
  (measurable_of_countable _).comp (hq.prodMk hm)

/-- A code that is measurable for `σ(codePartition m)` generates a smaller σ-algebra. -/
lemma generatedSigmaAlgebra_codePartition_le {m : α → Fin k} (hm : Measurable m)
    {d : α → Fin n} (hd : Measurable d)
    (hdm : Measurable[generatedSigmaAlgebra μ (codePartition (μ := μ) m hm)] d) :
    generatedSigmaAlgebra μ (codePartition (μ := μ) d hd) ≤
      generatedSigmaAlgebra μ (codePartition (μ := μ) m hm) := by
  refine generateFrom_le ?_
  rintro _ ⟨i, rfl⟩
  exact hdm (measurableSet_singleton i)

/-- Monotonicity of the two-sided saturation in the static σ-algebra. -/
lemma twoSidedSat_codePartition_le {e : α ≃ᵐ α} {m : α → Fin k} (hm : Measurable m)
    {d : α → Fin n} (hd : Measurable d)
    (hdm : Measurable[generatedSigmaAlgebra μ (codePartition (μ := μ) m hm)] d) :
    twoSidedSat e (codePartition (μ := μ) d hd) ≤ twoSidedSat e (codePartition (μ := μ) m hm) :=
  iSup_mono fun _ => comap_mono (generatedSigmaAlgebra_codePartition_le hm hd hdm)

/-- A measurable code is measurable for the σ-algebra of its own code partition. -/
lemma measurable_generatedSigmaAlgebra_codePartition {m : α → Fin k} (hm : Measurable m) :
    Measurable[generatedSigmaAlgebra μ (codePartition (μ := μ) m hm)] m :=
  @measurable_to_countable' (Fin k) α _ _ (generatedSigmaAlgebra μ (codePartition (μ := μ) m hm))
    m fun i => measurableSet_generateFrom ⟨i, rfl⟩

/-- The two-sided saturation of a code partition is a sub-σ-algebra of the ambient one. -/
lemma twoSidedSat_le (e : α ≃ᵐ α) {ι : Type*} [Fintype ι] (P : MeasurePartition μ ι) :
    twoSidedSat e P ≤ ‹MeasurableSpace α› :=
  iSup_le fun j => (comap_mono (generatedSigmaAlgebra_le P)).trans (measurable_ziter e j).comap_le

/-- **A labelling code for a finite partition**: a measurable `r` with `x ∈ R.cells (r x)`. -/
lemma exists_code_of_partition (R : MeasurePartition μ (Fin n)) :
    ∃ r : α → Fin n, Measurable r ∧ ∀ x, x ∈ R.cells (r x) := by
  classical
  have hex : ∀ x, ∃ i : ℕ, ∃ hi : i < n, x ∈ R.cells ⟨i, hi⟩ := by
    intro x
    have hx : x ∈ ⋃ i, R.cells i := by rw [R.cover]; trivial
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    exact ⟨i, i.2, hi⟩
  have hmeas : ∀ i : ℕ, MeasurableSet {x | ∃ hi : i < n, x ∈ R.cells ⟨i, hi⟩} := by
    intro i
    by_cases hi : i < n
    · convert R.measurable ⟨i, hi⟩ using 1
      ext x; simp [hi]
    · convert MeasurableSet.empty (α := α) using 1
      ext x; simp [hi]
  let r : α → Fin n := fun x => ⟨Nat.find (hex x), (Nat.find_spec (hex x)).1⟩
  refine ⟨r, ?_, fun x => (Nat.find_spec (hex x)).2⟩
  have hf : Measurable fun x => Nat.find (hex x) := measurable_find hex hmeas
  refine measurable_to_countable' fun i => ?_
  have : r ⁻¹' {i} = (fun x => Nat.find (hex x)) ⁻¹' {(i : ℕ)} := by
    ext x; simp [r, Fin.ext_iff]
  rw [this]
  exact hf (measurableSet_singleton _)

end Codes

/-! ### The coding step -/

/-- **Krieger's coding step.** Let `e` be an ergodic, aperiodic, measure-preserving automorphism of
a standard Borel probability space, `(c₀, F₀)` a measurable code with a measurable, robustly
decodable free set, and `q : α → Fin n` a measurable code whose entropy conditional on the marked
code `m₀ = markedCode c₀ F₀` fits into the free positions:
`h(q ∨ m₀) < h(m₀) + μ(F₀) log k`. Then for every `ε > 0` there is a measurable code `c`, equal to
`c₀` off `F₀`, with a measurable, robustly decodable free set `F ⊆ F₀` such that

* the capacity used is at most `h(q ∨ m₀) - h(m₀) + ε`:
  `μ(F₀) log k - (h(q ∨ m₀) - h(m₀)) - ε < μ(F) log k`, and
* every measurable code `c'` agreeing with `c` off `F` recovers `q` up to measure `ε` by a function
  measurable for its two-sided itinerary.

Proof sketch (not yet formalized): take a Rokhlin tower of large height `N` whose base points have
typical `N`-names for `q ∨ m₀` and `m₀` and typical visit frequency to `F₀` (shift the base of a
`rokhlin_tower` by the best of its `N` levels). Along the free positions of each good column,
read in their order of visit, write `0 1ʳ 0` as a marker, then the offset of the column base and
the index of the column's `q ∨ m₀`-name among the `≤ exp(N (h(q ∨ m₀) - h(m₀) + 2η))` typical names
with the given `m₀`-name, in groups of `r - 1` symbols separated by `0`; the remaining free
positions are left free in groups of `r - 1` separated by `0`, and every other position of `F₀` is
set to `0`. No run of `r` ones can occur along the free positions except at a marker, whatever is
later written into the new free set, so the markers, the columns, the new free set and the names
are decoded from every code agreeing with `c` off the new free set. -/
def KriegerCodingStep : Prop :=
  ∀ {α : Type u} [MeasurableSpace α] [StandardBorelSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (e : α ≃ᵐ α) (he : MeasurePreserving (e : α → α) μ μ),
    Ergodic (e : α → α) μ → Aperiodic e μ →
    ∀ (k : ℕ) (c₀ : α → Fin k) (hc₀ : Measurable c₀) (F₀ : Set α) (hF₀ : MeasurableSet F₀),
      RobustlyDecodes e μ c₀ F₀ →
      ∀ (n : ℕ) (q : α → Fin n) (hq : Measurable q),
      ksEntropyPartition he (codePartition (μ := μ) (pairCode q (markedCode c₀ F₀))
          (measurable_pairCode hq (measurable_markedCode hc₀ hF₀))) <
        ksEntropyPartition he (codePartition (μ := μ) (markedCode c₀ F₀)
          (measurable_markedCode hc₀ hF₀)) + (μ F₀).toReal * Real.log k →
      ∀ ε : ℝ, 0 < ε →
      ∃ (c : α → Fin k) (_ : Measurable c) (F : Set α) (_ : MeasurableSet F),
        F ⊆ F₀ ∧ (∀ x ∉ F₀, c x = c₀ x) ∧ RobustlyDecodes e μ c F ∧
        (μ F₀).toReal * Real.log k -
            (ksEntropyPartition he (codePartition (μ := μ) (pairCode q (markedCode c₀ F₀))
              (measurable_pairCode hq (measurable_markedCode hc₀ hF₀))) -
            ksEntropyPartition he (codePartition (μ := μ) (markedCode c₀ F₀)
              (measurable_markedCode hc₀ hF₀))) - ε < (μ F).toReal * Real.log k ∧
        ∀ (c' : α → Fin k) (hc' : Measurable c'), (∀ x ∉ F, c' x = c x) →
          ∃ q' : α → Fin n, Measurable[twoSidedSat e (codePartition (μ := μ) c' hc')] q' ∧
            μ {x | q' x ≠ q x} < ENNReal.ofReal ε

/-! ### Entropy bookkeeping -/

section Bookkeeping

variable {α : Type*} [MeasurableSpace α] [StandardBorelSpace α] {μ : Measure α}
  [IsProbabilityMeasure μ] {e : α ≃ᵐ α} {k n : ℕ}

open Classical in
/-- **Entropy restoration.** If a code `q` is recovered up to measure `δ ≤ e⁻¹` by a function `q'`
measurable for the two-sided itinerary of the blanked code `c''` (equal to `c` off `F` and to a
fixed symbol on `F`), then `h(q) ≤ h(markedCode c F) + δ (1 + 2 log n) + negMulLog δ`. -/
theorem ksEntropyPartition_le_markedCode_add (he : MeasurePreserving (e : α → α) μ μ)
    {c : α → Fin k} (hc : Measurable c) {F : Set α} (hF : MeasurableSet F) (hk0 : 0 < k)
    {q : α → Fin n} (hq : Measurable q) {q' : α → Fin n}
    (hq' : Measurable[twoSidedSat e (codePartition (μ := μ)
      (fun x => if x ∈ F then (⟨0, hk0⟩ : Fin k) else c x)
      (Measurable.ite hF measurable_const hc))] q') :
    ksEntropyPartition he (codePartition (μ := μ) q hq) ≤
      ksEntropyPartition he (codePartition (μ := μ) (markedCode c F)
        (measurable_markedCode hc hF)) +
      ((μ {x | q x ≠ q' x}).toReal * (1 + 2 * Real.log n) +
        Real.negMulLog (μ {x | q x ≠ q' x}).toReal) := by
  classical
  set m := markedCode c F with hm_def
  have hm : Measurable m := measurable_markedCode hc hF
  set c'' : α → Fin k := fun x => if x ∈ F then (⟨0, hk0⟩ : Fin k) else c x with hc''_def
  have hc'' : Measurable c'' := Measurable.ite hF measurable_const hc
  -- `c''` is a function of the marked code.
  let g : Fin (k + 1) → Fin k := fun v => if h : v = Fin.last k then ⟨0, hk0⟩ else v.castPred h
  have hgm : c'' = g ∘ m := by
    funext x
    by_cases hx : x ∈ F
    · simp [c'', g, m, markedCode, hx]
    · simp [c'', g, m, markedCode, hx, Fin.castSucc_ne_last]
  have hc''m : Measurable[generatedSigmaAlgebra μ (codePartition (μ := μ) m hm)] c'' := by
    rw [hgm]
    exact (measurable_of_countable g).comp (measurable_generatedSigmaAlgebra_codePartition hm)
  have hsat : twoSidedSat e (codePartition (μ := μ) c'' hc'') ≤
      twoSidedSat e (codePartition (μ := μ) m hm) :=
    twoSidedSat_codePartition_le hm hc'' hc''m
  have hq'amb : Measurable q' := hq'.mono (twoSidedSat_le e _) le_rfl
  set G := codePartition (μ := μ) q' hq'amb
  have hGle : generatedSigmaAlgebra μ G ≤ twoSidedSat e (codePartition (μ := μ) m hm) := by
    refine generateFrom_le ?_
    rintro _ ⟨i, rfl⟩
    exact hsat _ (hq' (measurableSet_singleton i))
  have h1 := ksEntropyPartition_le_add_condEntropy_twoSided e he
    (codePartition (μ := μ) m hm) (codePartition (μ := μ) q hq)
  have h2 : condEntropy μ (twoSidedSat e (codePartition (μ := μ) m hm))
      (codePartition (μ := μ) q hq).cells ≤
      condEntropy μ (generatedSigmaAlgebra μ G) (codePartition (μ := μ) q hq).cells :=
    condEntropy_mono_of_le hGle (twoSidedSat_le e _) _
  have h3 : condEntropy μ (generatedSigmaAlgebra μ G) (codePartition (μ := μ) q hq).cells =
      condEntropyGivenPartition μ G.cells (codePartition (μ := μ) q hq).cells :=
    (condEntropyGivenPartition_eq_condEntropy_generated G _
      (codePartition (μ := μ) q hq).measurable).symm
  have h4 := condEntropyGivenPartition_codePartition_le (μ := μ) hq hq'amb
  refine h1.trans ?_
  gcongr
  exact h2.trans (h3.le.trans h4)

end Bookkeeping

/-- **The stage lemma from the coding step.** -/
theorem kriegerStageLemma_of_codingStep (hcode : KriegerCodingStep.{u}) :
    KriegerStageLemma.{u} := by
  intro α _ _ μ _ e he herg hap k c₀ hc₀ F₀ hF₀ hdec hcap A hA εA hεA
  classical
  have : Nonempty α := nonempty_of_isProbabilityMeasure μ
  have hk0 : 0 < k := (c₀ (Classical.arbitrary α)).pos
  set m₀ := markedCode c₀ F₀ with hm₀_def
  have hm₀ : Measurable m₀ := measurable_markedCode hc₀ hF₀
  set H₂ := ksEntropyPartition he (codePartition (μ := μ) m₀ hm₀) with hH₂
  -- the entropy of the system is a real number
  have hnt : ksEntropy he ≠ ⊤ := ne_top_of_lt hcap
  have hnb : ksEntropy he ≠ ⊥ := ne_bot_of_le_ne_bot (by simp) (ksEntropy_nonneg he)
  set H := (ksEntropy he).toReal with hH
  have hHe : ksEntropy he = (H : EReal) := (EReal.coe_toReal hnt hnb).symm
  have hcap' : H < H₂ + (μ F₀).toReal * Real.log k := by
    have := hcap
    unfold StageCapacity at this
    rw [hHe] at this
    exact_mod_cast this
  set δ₀ := H₂ + (μ F₀).toReal * Real.log k - H with hδ₀
  have hδ₀pos : 0 < δ₀ := by linarith
  -- a finite partition with entropy close to `h(e)`
  obtain ⟨N, R, hR⟩ : ∃ (N : ℕ) (R : MeasurePartition μ (Fin N)),
      H - δ₀ / 4 < ksEntropyPartition he R := by
    have hlt : ((H - δ₀ / 4 : ℝ) : EReal) < ksEntropy he := by
      rw [hHe]; exact_mod_cast (by linarith : H - δ₀ / 4 < H)
    rw [ksEntropy, lt_iSup_iff] at hlt
    obtain ⟨N, hN⟩ := hlt
    rw [lt_iSup_iff] at hN
    obtain ⟨R, hR⟩ := hN
    exact ⟨N, R, by exact_mod_cast hR⟩
  obtain ⟨r, hr, hrR⟩ := exists_code_of_partition R
  -- the code to be transmitted: the `R`-label and the indicator of `A`
  set q : α → Fin (N * 2) := fun x => finProdFinEquiv (r x, if x ∈ A then 1 else 0) with hq_def
  have hq : Measurable q :=
    (measurable_of_countable _).comp (hr.prodMk (Measurable.ite hA measurable_const
      measurable_const))
  have hqA : ∀ x, (finProdFinEquiv.symm (q x)).2 = 1 ↔ x ∈ A := by
    intro x; by_cases hx : x ∈ A <;> simp [q, hx]
  have hRr : ksEntropyPartition he R ≤ ksEntropyPartition he (codePartition (μ := μ) r hr) :=
    ksEntropyPartition_le_of_refines he R _ id fun i =>
      Eventually.of_forall fun x hx => by
        simp only [codePartition_cells, Set.mem_preimage, Set.mem_singleton_iff] at hx
        exact hx ▸ hrR x
  have hrq : ksEntropyPartition he (codePartition (μ := μ) r hr) ≤
      ksEntropyPartition he (codePartition (μ := μ) q hq) :=
    ksEntropyPartition_le_of_refines he _ _ (fun p => (finProdFinEquiv.symm p).1) fun p =>
      Eventually.of_forall fun x hx => by
        simp only [codePartition_cells, Set.mem_preimage, Set.mem_singleton_iff] at hx ⊢
        rw [← hx]; simp [q]
  -- the conditional capacity hypothesis of the coding step
  set H₁ := ksEntropyPartition he (codePartition (μ := μ) (pairCode q m₀)
    (measurable_pairCode hq hm₀)) with hH₁
  have hH₁H : H₁ ≤ H := by
    have := ksEntropyPartition_coe_le_ksEntropy he
      (codePartition (μ := μ) (pairCode q m₀) (measurable_pairCode hq hm₀))
    rw [hHe] at this
    exact_mod_cast this
  -- choice of the tolerance
  set f : ℝ → ℝ := fun t => t * (1 + 2 * Real.log ((N * 2 : ℕ) : ℝ)) + Real.negMulLog t + t
    with hf
  have hfcont : ContinuousAt f 0 := by
    simp only [hf]; fun_prop
  have hf0 : f 0 = 0 := by simp [hf]
  obtain ⟨η, hηpos, hη⟩ := Metric.continuousAt_iff.mp hfcont (δ₀ / 2) (by linarith)
  obtain ⟨ρ, -, hρpos, hρlt⟩ := ENNReal.lt_iff_exists_real_btwn.mp hεA
  have hρpos' : 0 < ρ := ENNReal.ofReal_pos.mp hρpos
  set ε := min (η / 2) (min (Real.exp (-1)) ρ) with hε
  have hεpos : 0 < ε := lt_min (by linarith) (lt_min (Real.exp_pos _) hρpos')
  have hεexp : ε ≤ Real.exp (-1) := (min_le_right _ _).trans (min_le_left _ _)
  have hερ : ε ≤ ρ := (min_le_right _ _).trans (min_le_right _ _)
  have hfε : f ε < δ₀ / 2 := by
    have hεη : ε ≤ η / 2 := min_le_left _ _
    have := hη (x := ε) (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hεpos]; linarith)
    rw [hf0, Real.dist_eq, sub_zero] at this
    exact (le_abs_self _).trans_lt this
  obtain ⟨c, hc, F, hF, hsub, hagree, hdecF, hcapF, happ⟩ :=
    hcode μ e he herg hap k c₀ hc₀ F₀ hF₀ hdec (N * 2) q hq (by linarith) ε hεpos
  refine ⟨c, hc, F, hF, hsub, hagree, hdecF, ?_, ?_⟩
  · -- restore the capacity
    set c'' : α → Fin k := fun x => if x ∈ F then (⟨0, hk0⟩ : Fin k) else c x
    have hc'' : Measurable c'' := Measurable.ite hF measurable_const hc
    obtain ⟨q', hq', hlt⟩ := happ c'' hc'' fun x hx => by simp [c'', hx]
    have hrest := ksEntropyPartition_le_markedCode_add he hc hF hk0 hq hq'
    set δ := (μ {x | q x ≠ q' x}).toReal with hδ
    have hδε : δ ≤ ε := by
      have hset : {x | q x ≠ q' x} = {x | q' x ≠ q x} := by ext x; simp [ne_comm]
      rw [hδ, hset]
      exact ENNReal.toReal_le_of_le_ofReal hεpos.le hlt.le
    have hδ0 : 0 ≤ δ := ENNReal.toReal_nonneg
    have hlogn : 0 ≤ Real.log ((N * 2 : ℕ) : ℝ) := Real.log_natCast_nonneg _
    have hneg : Real.negMulLog δ ≤ Real.negMulLog ε := negMulLog_le_of_le hδ0 hδε hεexp
    have hfe : δ * (1 + 2 * Real.log ((N * 2 : ℕ) : ℝ)) + Real.negMulLog δ + ε ≤ f ε := by
      simp only [hf]
      nlinarith
    unfold StageCapacity
    rw [hHe]
    have : H < ksEntropyPartition he (codePartition (μ := μ) (markedCode c F)
        (measurable_markedCode hc hF)) + (μ F).toReal * Real.log k := by
      linarith
    exact_mod_cast this
  · -- approximate `A`
    intro c' hc' hag
    obtain ⟨q', hq', hlt⟩ := happ c' hc' hag
    refine ⟨{x | (finProdFinEquiv.symm (q' x)).2 = 1}, ?_, ?_⟩
    · exact hq' ((measurable_of_countable fun p : Fin (N * 2) =>
        (finProdFinEquiv.symm p).2) (measurableSet_singleton 1))
    · refine lt_of_le_of_lt (measure_mono ?_) (hlt.trans_le ((ENNReal.ofReal_le_ofReal hερ).trans
        hρlt.le))
      intro x hx
      simp only [Set.mem_ofPred_eq]
      intro hxe
      have hiff := hqA x
      rw [← hxe] at hiff
      rw [Set.mem_symmDiff] at hx
      simp only [Set.mem_ofPred_eq] at hx
      tauto

/-- **Krieger's finite generator theorem**, from the coding step.

Let `e : α ≃ᵐ α` be an ergodic, aperiodic, measure-preserving automorphism of a standard Borel
probability space `(α, μ)` with Kolmogorov–Sinai entropy `h(e) < log k` (an inequality in `EReal`,
so infinite entropy is excluded). Then `e` has a two-sided generator with `k` cells, mod 0. -/
theorem krieger_finite_generator (hcode : KriegerCodingStep.{u}) {α : Type u}
    [MeasurableSpace α] [StandardBorelSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {e : α ≃ᵐ α} (he : MeasurePreserving (e : α → α) μ μ) (herg : Ergodic (e : α → α) μ)
    (hap : Aperiodic e μ) {k : ℕ} (hk : ksEntropy he < ((Real.log k : ℝ) : EReal)) :
    ∃ P : MeasurePartition μ (Fin k), IsGeneratingTwoSidedMod0 e P :=
  krieger_finite_generator_of_stageLemma (kriegerStageLemma_of_codingStep hcode) he herg hap hk

/-- **Krieger's finite generator theorem on a non-atomic space**, from the coding step: on a
non-atomic standard Borel probability space, aperiodicity follows from ergodicity
(`aperiodic_of_ergodic`). -/
theorem krieger_finite_generator_of_nullSingleton (hcode : KriegerCodingStep.{u}) {α : Type u}
    [MeasurableSpace α] [StandardBorelSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] {e : α ≃ᵐ α} (he : MeasurePreserving (e : α → α) μ μ)
    (herg : Ergodic (e : α → α) μ) {k : ℕ} (hk : ksEntropy he < ((Real.log k : ℝ) : EReal)) :
    ∃ P : MeasurePartition μ (Fin k), IsGeneratingTwoSidedMod0 e P :=
  krieger_finite_generator hcode he herg (aperiodic_of_ergodic he herg) hk

end ErgodicTheory.Krieger
