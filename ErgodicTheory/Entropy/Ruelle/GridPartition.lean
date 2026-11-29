/-
Copyright (c) 2026 Marcel Morgenstern. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcel Morgenstern
-/
module

public import ErgodicTheory.Entropy.KolmogorovSinai.CondBound
public import ErgodicTheory.Entropy.Conditional.RefiningLimit
public import ErgodicTheory.Entropy.GeneratorTheorem
public import ErgodicTheory.Entropy.KolmogorovSinai.Pow
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Function.Floor

/-!
# Dyadic grid partitions of `EuclideanSpace ℝ (Fin d)`

For `k : ℕ` the dyadic grid partition `gridPartition μ k` of `EuclideanSpace ℝ (Fin d)` cuts
the box `[-2ᵏ, 2ᵏ)ᵈ` into the `(2 · 4ᵏ)ᵈ` half-open dyadic cubes of side `2⁻ᵏ` and adds one
further cell, the complement of the box. The cells are pairwise disjoint (they are the fibres of
the code map `gridCode k`), each cube has diameter at most `d · 2⁻ᵏ` and contains a ball of
radius `2⁻ᵏ / 2`, the partitions refine each other as `k` grows, and together they generate the
Borel σ-algebra.

The point of this file is the entropy consequence `ksEntropy_le_of_gridPartition`: to bound the
Kolmogorov–Sinai entropy `h(S)` of a measure-preserving map of `EuclideanSpace ℝ (Fin d)` it is
enough to bound `h(S, gridPartition μ k)` for all large `k`. This is the "partitions of small
diameter compute the entropy" step of the classical proof of Ruelle's inequality, obtained here
from Le Maître's inequality `h(Q, S) ≤ h(P, S) + H(Q | σ(P))`
(`ksEntropyPartition_le_add_condEntropy`) and the Lévy-upward vanishing of `H(Q | σ(grid k))`
(`tendsto_condEntropy_genJoin_seq_zero`).

## Main definitions

* `ErgodicTheory.gridCode`: the cell code of a point at scale `2⁻ᵏ`.
* `ErgodicTheory.gridPartition`: the dyadic grid partition.

## Main results

* `ErgodicTheory.dist_le_of_mem_gridCell`: cubes have diameter at most `d · 2⁻ᵏ`.
* `ErgodicTheory.exists_ball_subset_gridCell`: each cube contains a ball of radius `2⁻ᵏ / 2`.
* `ErgodicTheory.iSup_generatedSigmaAlgebra_gridPartition`: the grids generate the Borel σ-algebra.
* `ErgodicTheory.ksEntropy_le_of_gridPartition`: `h(S) ≤ c` as soon as `h(S, grid k) ≤ c` for all
  large `k`.
-/

@[expose] public section

open MeasureTheory Filter Topology Metric

namespace ErgodicTheory

variable {d : ℕ}

/-! ## Grid coordinates and the code map -/

/-- The integer grid coordinates of `x` at scale `2⁻ᵏ`: `i ↦ ⌊2ᵏ xᵢ⌋`. -/
noncomputable def gridFloor (k : ℕ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) : ℤ :=
  ⌊(2 : ℝ) ^ k * x i⌋

/-- Membership in the half-open box `[-2ᵏ, 2ᵏ)ᵈ`. -/
def InGridBox (k : ℕ) (x : EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ i, -(2 : ℝ) ^ k ≤ x i ∧ x i < 2 ^ k

lemma two_pow_mul_two_pow (k : ℕ) : (2 : ℝ) ^ k * 2 ^ k = ((4 ^ k : ℕ) : ℝ) := by
  push_cast; rw [← mul_pow]; norm_num

/-- Box membership is read off the integer grid coordinates. -/
lemma inGridBox_iff (k : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    InGridBox k x ↔ ∀ i, -((4 ^ k : ℕ) : ℤ) ≤ gridFloor k x i ∧ gridFloor k x i < (4 ^ k : ℕ) := by
  have h2 : (0 : ℝ) < 2 ^ k := by positivity
  refine forall_congr' fun i => ?_
  rw [gridFloor, Int.le_floor, Int.floor_lt]
  have h4 : (((4 ^ k : ℕ) : ℤ) : ℝ) = 2 ^ k * 2 ^ k := by
    rw [Int.cast_natCast, two_pow_mul_two_pow]
  rw [Int.cast_neg, h4]
  constructor
  · rintro ⟨h1, h3⟩
    constructor
    · nlinarith
    · nlinarith
  · rintro ⟨h1, h3⟩
    constructor
    · by_contra hc; push Not at hc; nlinarith
    · by_contra hc; push Not at hc; nlinarith

/-- Encoding of an in-box integer vector into `Fin d → Fin (2 · 4ᵏ)`. -/
def gridEnc (k : ℕ) (z : Fin d → ℤ)
    (hz : ∀ i, -((4 ^ k : ℕ) : ℤ) ≤ z i ∧ z i < (4 ^ k : ℕ)) : Fin d → Fin (2 * 4 ^ k) :=
  fun i => ⟨(z i + (4 ^ k : ℕ)).toNat, by have := hz i; omega⟩

open Classical in
/-- The grid code of `x` at scale `2⁻ᵏ`: `some` of the encoded integer coordinates if `x` lies
in the box `[-2ᵏ, 2ᵏ)ᵈ`, and `none` otherwise. -/
noncomputable def gridCode (k : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    Option (Fin d → Fin (2 * 4 ^ k)) :=
  if h : InGridBox k x then some (gridEnc k (gridFloor k x) ((inGridBox_iff k x).1 h)) else none

/-- The cell of the grid partition with code `c`. -/
def gridCell (k : ℕ) (c : Option (Fin d → Fin (2 * 4 ^ k))) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | gridCode k x = c}

lemma gridCode_some_iff {k : ℕ} {x : EuclideanSpace ℝ (Fin d)} {v : Fin d → Fin (2 * 4 ^ k)} :
    gridCode k x = some v ↔ InGridBox k x ∧ ∀ i, gridFloor k x i = (v i : ℤ) - (4 ^ k : ℕ) := by
  classical
  unfold gridCode
  split_ifs with h
  · simp only [Option.some.injEq, true_and, h]
    constructor
    · rintro rfl i
      have := ((inGridBox_iff k x).1 h) i
      simp only [gridEnc]
      omega
    · intro hv
      funext i
      ext
      have := ((inGridBox_iff k x).1 h) i
      simp only [gridEnc, hv i]
      omega
  · simp [h]

lemma gridCode_none_iff {k : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    gridCode k x = none ↔ ¬ InGridBox k x := by
  classical
  unfold gridCode
  split_ifs with h <;> simp [h]

lemma measurable_euclidean_apply (i : Fin d) :
    Measurable fun x : EuclideanSpace ℝ (Fin d) => x i :=
  (measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 _)

lemma measurableSet_inGridBox (k : ℕ) :
    MeasurableSet {x : EuclideanSpace ℝ (Fin d) | InGridBox k x} := by
  simp only [InGridBox, Set.ofPred_forall]
  refine MeasurableSet.iInter fun i => ?_
  exact (measurableSet_le measurable_const (measurable_euclidean_apply i)).inter
    (measurableSet_lt (measurable_euclidean_apply i) measurable_const)

lemma measurableSet_gridCell (k : ℕ) (c : Option (Fin d → Fin (2 * 4 ^ k))) :
    MeasurableSet (gridCell k c) := by
  cases c with
  | none =>
    simp only [gridCell, gridCode_none_iff]
    exact (measurableSet_inGridBox k).compl
  | some v =>
    simp only [gridCell, gridCode_some_iff, Set.ofPred_and, Set.ofPred_forall]
    refine (measurableSet_inGridBox k).inter (MeasurableSet.iInter fun i => ?_)
    have hm : Measurable fun x : EuclideanSpace ℝ (Fin d) => gridFloor k x i :=
      Measurable.comp Int.measurable_floor
        ((measurable_euclidean_apply i).const_mul _)
    exact hm (measurableSet_singleton _)

/-- The dyadic grid partition at scale `2⁻ᵏ` (for any measure `μ`; its cells are pairwise
disjoint, not only almost everywhere). -/
noncomputable def gridPartition (μ : Measure (EuclideanSpace ℝ (Fin d))) (k : ℕ) :
    Entropy.MeasurePartition μ (Option (Fin d → Fin (2 * 4 ^ k))) where
  cells := gridCell k
  measurable := measurableSet_gridCell k
  aedisjoint := by
    intro c c' hcc'
    refine Disjoint.aedisjoint (Set.disjoint_left.2 fun x hx hx' => hcc' ?_)
    exact hx.symm.trans hx'
  cover := Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 ⟨gridCode k x, rfl⟩

@[simp]
lemma gridPartition_cells (μ : Measure (EuclideanSpace ℝ (Fin d))) (k : ℕ) :
    (gridPartition μ k).cells = gridCell k := rfl

/-! ## Geometry of the cubes -/

/-- Cubes have diameter at most `d · 2⁻ᵏ`. -/
lemma dist_le_of_mem_gridCell {k : ℕ} {v : Fin d → Fin (2 * 4 ^ k)}
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ gridCell k (some v))
    (hy : y ∈ gridCell k (some v)) : dist x y ≤ d * ((2 : ℝ) ^ k)⁻¹ := by
  have hx' := (gridCode_some_iff.1 hx).2
  have hy' := (gridCode_some_iff.1 hy).2
  have h2 : (0 : ℝ) < 2 ^ k := by positivity
  set r : ℝ := ((2 : ℝ) ^ k)⁻¹ with hr
  have hr0 : 0 < r := by positivity
  have hcoord : ∀ i, dist (x i) (y i) ≤ r := by
    intro i
    have hfl : gridFloor k x i = gridFloor k y i := by rw [hx' i, hy' i]
    simp only [gridFloor] at hfl
    have h1 := Int.floor_le ((2 : ℝ) ^ k * x i)
    have h3 := Int.lt_floor_add_one ((2 : ℝ) ^ k * x i)
    have h4 := Int.floor_le ((2 : ℝ) ^ k * y i)
    have h5 := Int.lt_floor_add_one ((2 : ℝ) ^ k * y i)
    rw [hfl] at h1 h3
    rw [Real.dist_eq, abs_le, hr]
    have hinv : (2 : ℝ) ^ k * ((2 : ℝ) ^ k)⁻¹ = 1 := mul_inv_cancel₀ h2.ne'
    constructor <;> nlinarith
  rw [EuclideanSpace.dist_eq]
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd; simp
  have hsum : ∑ i, dist (x i) (y i) ^ 2 ≤ (d * r) ^ 2 := by
    calc ∑ i, dist (x i) (y i) ^ 2 ≤ ∑ _i : Fin d, r ^ 2 :=
          Finset.sum_le_sum fun i _ => pow_le_pow_left₀ dist_nonneg (hcoord i) 2
      _ = d * r ^ 2 := by simp
      _ ≤ (d * r) ^ 2 := by
          have : (1 : ℝ) ≤ d := by exact_mod_cast hd
          nlinarith [sq_nonneg r]
  calc Real.sqrt (∑ i, dist (x i) (y i) ^ 2) ≤ Real.sqrt ((d * r) ^ 2) := Real.sqrt_le_sqrt hsum
    _ = d * r := Real.sqrt_sq (by positivity)

/-- Each cube contains a ball of radius `2⁻ᵏ / 2`. -/
lemma exists_ball_subset_gridCell (k : ℕ) (v : Fin d → Fin (2 * 4 ^ k)) :
    ∃ c : EuclideanSpace ℝ (Fin d), ball c (((2 : ℝ) ^ k)⁻¹ / 2) ⊆ gridCell k (some v) := by
  set z : Fin d → ℤ := fun i => (v i : ℤ) - (4 ^ k : ℕ) with hz
  have h2 : (0 : ℝ) < 2 ^ k := by positivity
  refine ⟨WithLp.toLp 2 (fun i => ((z i : ℝ) + 1 / 2) * ((2 : ℝ) ^ k)⁻¹), fun y hy => ?_⟩
  have hcoord : ∀ i, |y i - ((z i : ℝ) + 1 / 2) * ((2 : ℝ) ^ k)⁻¹| < ((2 : ℝ) ^ k)⁻¹ / 2 := by
    intro i
    have := (PiLp.norm_apply_le (y - WithLp.toLp 2
      (fun i => ((z i : ℝ) + 1 / 2) * ((2 : ℝ) ^ k)⁻¹)) i)
    rw [mem_ball, dist_eq_norm] at hy
    simp only [PiLp.sub_apply, Real.norm_eq_abs] at this
    exact this.trans_lt hy
  have hfloor : ∀ i, gridFloor k y i = z i := by
    intro i
    have hi := hcoord i
    rw [abs_lt] at hi
    have hinv : (2 : ℝ) ^ k * ((2 : ℝ) ^ k)⁻¹ = 1 := mul_inv_cancel₀ h2.ne'
    have e1 : (2 : ℝ) ^ k * (y i - ((z i : ℝ) + 1 / 2) * ((2 : ℝ) ^ k)⁻¹)
        = (2 : ℝ) ^ k * y i - ((z i : ℝ) + 1 / 2) := by
      rw [mul_sub, ← mul_assoc, mul_comm ((2 : ℝ) ^ k) ((z i : ℝ) + 1 / 2), mul_assoc, hinv,
        mul_one]
    have e2 : (2 : ℝ) ^ k * (((2 : ℝ) ^ k)⁻¹ / 2) = 1 / 2 := by rw [mul_div_assoc', hinv]
    have l1 := mul_lt_mul_of_pos_left hi.1 h2
    have l2 := mul_lt_mul_of_pos_left hi.2 h2
    rw [e1, mul_neg, e2] at l1
    rw [e1, e2] at l2
    rw [gridFloor, Int.floor_eq_iff]
    constructor <;> linarith
  have hbox : InGridBox k y := by
    rw [inGridBox_iff]
    intro i
    rw [hfloor i]
    simp only [hz]
    have := (v i).isLt
    constructor <;> omega
  exact gridCode_some_iff.2 ⟨hbox, fun i => by rw [hfloor i]⟩

/-- A bounded set eventually lies inside the grid box. -/
lemma eventually_inGridBox_of_isBounded {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : Bornology.IsBounded K) : ∀ᶠ k : ℕ in atTop, ∀ x ∈ K, InGridBox k x := by
  obtain ⟨R, hR⟩ := hK.subset_closedBall 0
  obtain ⟨k0, hk0⟩ := pow_unbounded_of_one_lt R (by norm_num : (1 : ℝ) < 2)
  filter_upwards [eventually_ge_atTop k0] with k hk x hx i
  have hxR : ‖x‖ ≤ R := by simpa using hR hx
  have hxi : |x i| ≤ ‖x‖ := by simpa using PiLp.norm_apply_le x i
  have hpow : (2 : ℝ) ^ k0 ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
  rw [abs_le] at hxi
  constructor <;> linarith

/-! ## Refinement and generation -/

/-- Halving the scale: equal grid coordinates at scale `2⁻⁽ᵏ⁺¹⁾` give equal coordinates at
scale `2⁻ᵏ`. -/
lemma floor_eq_of_floor_two_mul_eq {k : ℕ} {s t : ℝ}
    (h : ⌊(2 : ℝ) ^ (k + 1) * s⌋ = ⌊(2 : ℝ) ^ (k + 1) * t⌋) :
    ⌊(2 : ℝ) ^ k * s⌋ = ⌊(2 : ℝ) ^ k * t⌋ := by
  have key : ∀ u : ℝ, 2 * ⌊(2 : ℝ) ^ k * u⌋ ≤ ⌊(2 : ℝ) ^ (k + 1) * u⌋ ∧
      ⌊(2 : ℝ) ^ (k + 1) * u⌋ ≤ 2 * ⌊(2 : ℝ) ^ k * u⌋ + 1 := by
    intro u
    have h1 := Int.floor_le ((2 : ℝ) ^ k * u)
    have h2 := Int.lt_floor_add_one ((2 : ℝ) ^ k * u)
    have hp : (2 : ℝ) ^ (k + 1) * u = 2 * ((2 : ℝ) ^ k * u) := by ring
    constructor
    · rw [Int.le_floor, hp]; push_cast; linarith
    · have : ⌊(2 : ℝ) ^ (k + 1) * u⌋ < 2 * ⌊(2 : ℝ) ^ k * u⌋ + 2 := by
        rw [Int.floor_lt, hp]; push_cast; linarith
      omega
  have hs := key s
  have ht := key t
  omega

lemma gridFloor_eq_of_succ {k : ℕ} {x y : EuclideanSpace ℝ (Fin d)}
    (h : gridFloor (k + 1) x = gridFloor (k + 1) y) : gridFloor k x = gridFloor k y := by
  funext i
  exact floor_eq_of_floor_two_mul_eq (congrFun h i)

lemma inGridBox_mono {k : ℕ} {x : EuclideanSpace ℝ (Fin d)} (h : InGridBox k x) :
    InGridBox (k + 1) x := by
  intro i
  have hp : (2 : ℝ) ^ k ≤ 2 ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ k)
  obtain ⟨h1, h2⟩ := h i
  constructor <;> linarith

/-- The code at scale `2⁻ᵏ` is determined by the code at scale `2⁻⁽ᵏ⁺¹⁾`. -/
lemma gridCode_eq_of_succ {k : ℕ} {x y : EuclideanSpace ℝ (Fin d)}
    (h : gridCode (k + 1) x = gridCode (k + 1) y) : gridCode k x = gridCode k y := by
  by_cases hx : InGridBox (k + 1) x
  · -- Both points are in the big box with the same coordinates.
    obtain ⟨v, hv⟩ : ∃ v, gridCode (k + 1) x = some v := by
      cases hc : gridCode (k + 1) x with
      | none => exact absurd (gridCode_none_iff.1 hc) (not_not.2 hx)
      | some v => exact ⟨v, rfl⟩
    have hv' := hv
    rw [h] at hv'
    obtain ⟨_, hxv⟩ := gridCode_some_iff.1 hv
    obtain ⟨_, hyv⟩ := gridCode_some_iff.1 hv'
    have hfl : gridFloor k x = gridFloor k y :=
      gridFloor_eq_of_succ (funext fun i => by rw [hxv i, hyv i])
    have hbox : InGridBox k x ↔ InGridBox k y := by rw [inGridBox_iff, inGridBox_iff, hfl]
    by_cases hkx : InGridBox k x
    · have hky := hbox.1 hkx
      have hcx : gridCode k x = some (gridEnc k (gridFloor k x) ((inGridBox_iff k x).1 hkx)) :=
        dite_eq_left hkx
      rw [hcx, eq_comm, gridCode_some_iff]
      refine ⟨hky, fun i => ?_⟩
      have := ((inGridBox_iff k x).1 hkx) i
      simp only [gridEnc, ← hfl]
      omega
    · rw [gridCode_none_iff.2 hkx, gridCode_none_iff.2 (fun hy => hkx (hbox.2 hy))]
  · have hy : ¬ InGridBox (k + 1) y := by
      rw [← gridCode_none_iff, ← h, gridCode_none_iff]; exact hx
    rw [gridCode_none_iff.2 (fun h' => hx (inGridBox_mono h')),
      gridCode_none_iff.2 (fun h' => hy (inGridBox_mono h'))]

/-- A function of the grid code is measurable for the σ-algebra generated by the grid. -/
lemma measurable_comp_gridCode {β : Type*} [MeasurableSpace β]
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (k : ℕ) (g : Option (Fin d → Fin (2 * 4 ^ k)) → β) :
    Measurable[Entropy.generatedSigmaAlgebra μ (gridPartition μ k)]
      (fun x => g (gridCode k x)) := by
  intro B _
  have : (fun x => g (gridCode k x)) ⁻¹' B = ⋃ c ∈ {c | g c ∈ B}, gridCell k c := by
    ext x; simp [gridCell]
  rw [this]
  refine MeasurableSet.biUnion (Set.to_countable _) fun c _ => ?_
  exact MeasurableSpace.measurableSet_generateFrom ⟨c, rfl⟩

/-- The grid σ-algebras increase with `k`. -/
lemma monotone_generatedSigmaAlgebra_gridPartition (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    Monotone fun k => Entropy.generatedSigmaAlgebra μ (gridPartition μ k) := by
  refine monotone_nat_of_le_succ fun k => MeasurableSpace.generateFrom_le ?_
  rintro _ ⟨c, rfl⟩
  -- `gridCell k c` is a union of cells of the finer grid.
  have hunion : gridCell k c
      = ⋃ c' ∈ {c' | ∃ x, gridCode (k + 1) x = c' ∧ gridCode k x = c}, gridCell (k + 1) c' := by
    ext y
    simp only [gridCell, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
    constructor
    · intro hy; exact ⟨_, ⟨y, rfl, hy⟩, rfl⟩
    · rintro ⟨c', ⟨x, hx, hxc⟩, hy⟩
      rw [← hxc]; exact gridCode_eq_of_succ (hy.trans hx.symm)
  simp only [gridPartition_cells]
  rw [hunion]
  refine MeasurableSet.biUnion (Set.to_countable _) fun c' _ => ?_
  exact MeasurableSpace.measurableSet_generateFrom ⟨c', rfl⟩

/-- Each coordinate is measurable for the σ-algebra generated by all the grids: it is the pointwise
limit of the grid-measurable truncations `x ↦ ⌊2ᵏ xᵢ⌋ 2⁻ᵏ`. -/
lemma measurable_apply_iSup_gridPartition (μ : Measure (EuclideanSpace ℝ (Fin d))) (i : Fin d) :
    @Measurable _ ℝ (⨆ k, Entropy.generatedSigmaAlgebra μ (gridPartition μ k)) _
      fun x : EuclideanSpace ℝ (Fin d) => x i := by
  set g : ∀ k, Option (Fin d → Fin (2 * 4 ^ k)) → ℝ := fun k c =>
    Option.elim c 0 fun v => (((v i : ℤ) - (4 ^ k : ℕ) : ℤ) : ℝ) * ((2 : ℝ) ^ k)⁻¹ with hg
  set f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun k x => g k (gridCode k x) with hf
  have hmeas : ∀ k, @Measurable _ ℝ
      (⨆ k, Entropy.generatedSigmaAlgebra μ (gridPartition μ k)) _ (f k) := fun k =>
    (measurable_comp_gridCode μ k (g k)).mono (le_iSup (fun k =>
      Entropy.generatedSigmaAlgebra μ (gridPartition μ k)) k) le_rfl
  refine @measurable_of_tendsto_metrizable _ ℝ
    (⨆ k, Entropy.generatedSigmaAlgebra μ (gridPartition μ k)) _ _ _ _ f _ hmeas ?_
  · refine tendsto_pi_nhds.2 fun x => ?_
    have hbd : Bornology.IsBounded ({x} : Set (EuclideanSpace ℝ (Fin d))) :=
      Bornology.isBounded_singleton
    have hev := eventually_inGridBox_of_isBounded hbd
    -- `|f k x - x i| ≤ 2⁻ᵏ` eventually.
    have hclose : ∀ᶠ k : ℕ in atTop, dist (f k x) (x i) ≤ ((2 : ℝ) ^ k)⁻¹ := by
      filter_upwards [hev] with k hk
      have hbox := hk x rfl
      have h2 : (0 : ℝ) < 2 ^ k := by positivity
      classical
      have hcode : gridCode k x
          = some (gridEnc k (gridFloor k x) ((inGridBox_iff k x).1 hbox)) := dite_eq_left hbox
      have hval : f k x = (gridFloor k x i : ℝ) * ((2 : ℝ) ^ k)⁻¹ := by
        simp only [hf, hg, hcode, Option.elim_some]
        have := ((inGridBox_iff k x).1 hbox) i
        have he : ((gridEnc k (gridFloor k x) ((inGridBox_iff k x).1 hbox) i : ℕ) : ℤ)
            - ((4 ^ k : ℕ) : ℤ) = gridFloor k x i := by
          simp only [gridEnc]; omega
        rw [he]
      rw [hval, Real.dist_eq, gridFloor]
      have h1 := Int.floor_le ((2 : ℝ) ^ k * x i)
      have h3 := Int.lt_floor_add_one ((2 : ℝ) ^ k * x i)
      have hinv : (2 : ℝ) ^ k * ((2 : ℝ) ^ k)⁻¹ = 1 := mul_inv_cancel₀ h2.ne'
      have hr : 0 < ((2 : ℝ) ^ k)⁻¹ := inv_pos.2 h2
      have key : (⌊(2 : ℝ) ^ k * x i⌋ : ℝ) * ((2 : ℝ) ^ k)⁻¹ - x i
          = ((⌊(2 : ℝ) ^ k * x i⌋ : ℝ) - (2 : ℝ) ^ k * x i) * ((2 : ℝ) ^ k)⁻¹ := by
        rw [sub_mul, mul_comm ((2 : ℝ) ^ k) (x i), mul_assoc, hinv, mul_one]
      rw [key, abs_le]
      constructor
      · have := mul_nonneg (by linarith : (0 : ℝ) ≤ (⌊(2 : ℝ) ^ k * x i⌋ : ℝ)
          - (2 : ℝ) ^ k * x i + 1) hr.le
        linarith
      · have := mul_nonneg (by linarith : (0 : ℝ) ≤ (2 : ℝ) ^ k * x i
          - (⌊(2 : ℝ) ^ k * x i⌋ : ℝ)) hr.le
        nlinarith
    have hlim : Tendsto (fun k : ℕ => ((2 : ℝ) ^ k)⁻¹) atTop (𝓝 0) := by
      exact tendsto_inv_atTop_zero.comp
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
    exact tendsto_iff_dist_tendsto_zero.2
      (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) hclose hlim)

/-- **The dyadic grids generate the Borel σ-algebra.** -/
theorem iSup_generatedSigmaAlgebra_gridPartition (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    (⨆ k, Entropy.generatedSigmaAlgebra μ (gridPartition μ k))
      = (inferInstance : MeasurableSpace (EuclideanSpace ℝ (Fin d))) := by
  refine le_antisymm (iSup_le fun k => MeasurableSpace.generateFrom_le ?_) ?_
  · rintro _ ⟨c, rfl⟩; exact measurableSet_gridCell k c
  change MeasurableSpace.comap WithLp.ofLp
    (⨆ i : Fin d, MeasurableSpace.comap (fun f : Fin d → ℝ => f i) inferInstance) ≤ _
  rw [MeasurableSpace.comap_iSup]
  refine iSup_le fun i => ?_
  rw [MeasurableSpace.comap_comp]
  exact (measurable_apply_iSup_gridPartition μ i).comap_le

/-! ## Entropy is computed by fine grids -/

/-- **Fine grid partitions compute the entropy.** If `h(S, gridPartition μ k) ≤ c` for all large
`k`, then `h(S) ≤ c`. -/
theorem ksEntropy_le_of_gridPartition {μ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μ] {S : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hS : MeasurePreserving S μ μ) {c : ℝ}
    (h : ∀ᶠ k : ℕ in atTop, Entropy.ksEntropyPartition hS (gridPartition μ k) ≤ c) :
    Entropy.ksEntropy hS ≤ (c : EReal) := by
  refine iSup_le fun m => iSup_le fun Q => ?_
  have : Nonempty (Fin m) := Entropy.MeasurePartition.index_nonempty Q
  -- The grids, reindexed by `Fin`.
  set B : ℕ → Σ n, Entropy.MeasurePartition μ (Fin n) := fun k =>
    ⟨Fintype.card (Option (Fin d → Fin (2 * 4 ^ k))),
      (gridPartition μ k).reindex (Fintype.equivFin _).symm⟩ with hB
  have hgen : ∀ k, Entropy.generatedSigmaAlgebra μ (B k).2
      = Entropy.generatedSigmaAlgebra μ (gridPartition μ k) := fun k =>
    Entropy.generatedSigmaAlgebra_reindex _ _
  have hmono : Monotone fun k => Entropy.generatedSigmaAlgebra μ (B k).2 := by
    simp only [hgen]; exact monotone_generatedSigmaAlgebra_gridPartition μ
  have hsat : (⨆ k, Entropy.generatedSigmaAlgebra μ (B k).2)
      = (inferInstance : MeasurableSpace (EuclideanSpace ℝ (Fin d))) := by
    simp only [hgen]; exact iSup_generatedSigmaAlgebra_gridPartition μ
  have hzero := Entropy.tendsto_condEntropy_genJoin_seq_zero Q B hmono hsat
  simp only [hgen] at hzero
  -- `h(Q) ≤ h(grid k) + H(Q | grid k) ≤ c + H(Q | grid k) → c`.
  have hle : ∀ᶠ k : ℕ in atTop, Entropy.ksEntropyPartition hS Q
      ≤ c + Entropy.condEntropy μ
        (Entropy.generatedSigmaAlgebra μ (gridPartition μ k)) Q.cells := by
    filter_upwards [h] with k hk
    have := Entropy.ksEntropyPartition_le_add_condEntropy hS Q (gridPartition μ k)
    linarith
  have hreal : Entropy.ksEntropyPartition hS Q ≤ c := by
    have hlim := (tendsto_const_nhds (x := c)).add hzero
    rw [add_zero] at hlim
    exact ge_of_tendsto hlim hle
  exact EReal.coe_le_coe hreal

end ErgodicTheory
