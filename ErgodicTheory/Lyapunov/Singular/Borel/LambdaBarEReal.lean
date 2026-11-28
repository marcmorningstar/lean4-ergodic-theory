/-
Copyright (c) 2026 Marcel Morgenstern. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcel Morgenstern
-/
import ErgodicTheory.Lyapunov.Singular.Borel.JointMeasurableLambdaBar
import ErgodicTheory.Lyapunov.Ultrametric
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp

/-!
# The extended-real upper Lyapunov growth function

For an arbitrary (possibly singular) matrix cocycle `A` over `T`, the per-vector growth rate

`lambdaBarE A T x v = limsup_n (1/n) · log ‖A⁽ⁿ⁾(x) · v‖ ∈ [-∞, ∞]`

is taken in `EReal` with the convention `log 0 = -∞` (`ENNReal.log`). Unlike the real-valued
`ErgodicTheory.lambdaBar` (where Lean's `Real.log 0 = 0` is a junk value, and where the
non-Archimedean inequality needs the defining sequence to be bounded), this function is an
**ultrametric growth function at every point, for every cocycle**
(`isUltrametricGrowth_lambdaBarE`): no invertibility, integrability, or measurability is needed.
Vectors killed by some `A⁽ⁿ⁾(x)` get the value `-∞`.

The sublevel sets `lambdaSublevelE A T x t = {v | v = 0 ∨ lambdaBarE A T x v ≤ t}` are therefore
subspaces for every `x`, with no junk branch, and their graph over `X` is measurable whenever `A`
and `T` are (`measurableSet_graph_lambdaSublevelE`).

## Main results

* `ErgodicTheory.lambdaBarE_smul` — invariance under nonzero scaling;
* `ErgodicTheory.lambdaBarE_add_le` — the non-Archimedean inequality;
* `ErgodicTheory.isUltrametricGrowth_lambdaBarE` — the packaged ultrametric property;
* `ErgodicTheory.lambdaBarE_zero` — `lambdaBarE A T x 0 = ⊥`;
* `ErgodicTheory.jointMeasurable_lambdaBarE`, `ErgodicTheory.measurableSet_graph_lambdaSublevelE`.
-/

open MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator

namespace ErgodicTheory

/-! ### A comparison principle for `EReal` limsups -/

/-- If `u n ≤ v n + ε` eventually for every real `ε > 0`, then `limsup u ≤ limsup v`. -/
theorem limsup_le_limsup_of_le_add {u v : ℕ → EReal}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, u n ≤ v n + ε) :
    limsup u atTop ≤ limsup v atTop := by
  rw [Filter.limsup_le_iff]
  intro y hy
  obtain ⟨z, hz1, hz2⟩ := exists_between hy
  obtain ⟨w, hw1, hw2⟩ := exists_between hz2
  have hzt : z ≠ ⊤ := ne_top_of_lt hz2
  have hzb : z ≠ ⊥ := ne_bot_of_gt hz1
  have hwt : w ≠ ⊤ := ne_top_of_lt hw2
  have hwb : w ≠ ⊥ := ne_bot_of_gt hw1
  lift z to ℝ using ⟨hzt, hzb⟩
  lift w to ℝ using ⟨hwt, hwb⟩
  have hε : 0 < w - z := sub_pos.2 (EReal.coe_lt_coe_iff.1 hw1)
  filter_upwards [h _ hε, eventually_lt_of_limsup_lt hz1] with n hn hvn
  calc u n ≤ v n + ((w - z : ℝ) : EReal) := hn
    _ ≤ (z : EReal) + ((w - z : ℝ) : EReal) := add_le_add_left hvn.le _
    _ = (w : EReal) := by rw [← EReal.coe_add]; ring_nf
    _ < y := hw2

/-- If `u n = v n + r n` with real perturbations `r n → 0`, then `limsup u = limsup v`. -/
theorem limsup_add_tendsto_zero {u v : ℕ → EReal} {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0))
    (huv : ∀ n, u n = v n + r n) : limsup u atTop = limsup v atTop := by
  refine le_antisymm (limsup_le_limsup_of_le_add fun ε hε => ?_)
    (limsup_le_limsup_of_le_add fun ε hε => ?_)
  · filter_upwards [(tendsto_order.1 hr).2 ε hε] with n hn
    rw [huv n]
    exact add_le_add_right (EReal.coe_le_coe_iff.2 hn.le) _
  · filter_upwards [(tendsto_order.1 hr).1 (-ε) (neg_lt_zero.2 hε)] with n hn
    rw [huv n, add_assoc, ← EReal.coe_add]
    exact le_add_of_nonneg_right (EReal.coe_nonneg.2 (by linarith))

variable {X : Type*} {d : ℕ}

/-! ### The growth function -/

/-- The `n`-th term `(1/n) · log ‖A⁽ⁿ⁾(x) · v‖ ∈ [-∞, ∞)` of the extended growth sequence. -/
noncomputable def growthTermE (A : X → Matrix (Fin d) (Fin d) ℝ) (T : X → X) (x : X)
    (v : EuclideanSpace ℝ (Fin d)) (n : ℕ) : EReal :=
  (((n : ℝ)⁻¹ : ℝ) : EReal) *
    ENNReal.log (ENNReal.ofReal ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (cocycle A T n x) v‖)

/-- The **extended upper Lyapunov growth function**
`lambdaBarE A T x v = limsup_n (1/n) log ‖A⁽ⁿ⁾(x) v‖ ∈ [-∞, ∞]`, with `log 0 = -∞`. -/
noncomputable def lambdaBarE (A : X → Matrix (Fin d) (Fin d) ℝ) (T : X → X) (x : X)
    (v : EuclideanSpace ℝ (Fin d)) : EReal :=
  limsup (growthTermE A T x v) atTop

private lemma inv_natCast_nonneg_ereal (n : ℕ) : (0 : EReal) ≤ (((n : ℝ)⁻¹ : ℝ) : EReal) :=
  EReal.coe_nonneg.2 (by positivity)

private lemma tendsto_inv_mul_const (c : ℝ) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * c) atTop (𝓝 0) := by
  simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const c

/-- Scaling the vector by `c ≠ 0` shifts each term by the real number `(1/n) log |c|`. -/
lemma growthTermE_smul (A : X → Matrix (Fin d) (Fin d) ℝ) (T : X → X) (x : X)
    (v : EuclideanSpace ℝ (Fin d)) {c : ℝ} (hc : c ≠ 0) (n : ℕ) :
    growthTermE A T x (c • v) n
      = growthTermE A T x v n + (((n : ℝ)⁻¹ * Real.log |c| : ℝ) : EReal) := by
  simp only [growthTermE, map_smul, norm_smul, Real.norm_eq_abs]
  rw [ENNReal.ofReal_mul (abs_nonneg c), ENNReal.log_mul_add,
    ENNReal.log_ofReal_of_pos (abs_pos.2 hc),
    EReal.left_distrib_of_nonneg_of_ne_top (inv_natCast_nonneg_ereal n) (EReal.coe_ne_top _),
    add_comm, EReal.coe_mul]

/-- **Scaling invariance**: `lambdaBarE A T x (c • v) = lambdaBarE A T x v` for `c ≠ 0`. -/
theorem lambdaBarE_smul (A : X → Matrix (Fin d) (Fin d) ℝ) (T : X → X) (x : X)
    (v : EuclideanSpace ℝ (Fin d)) {c : ℝ} (hc : c ≠ 0) :
    lambdaBarE A T x (c • v) = lambdaBarE A T x v :=
  limsup_add_tendsto_zero (tendsto_inv_mul_const _) (growthTermE_smul A T x v hc)

/-- The term of a sum is at most `(1/n) log 2` plus the larger of the two terms. -/
lemma growthTermE_add_le (A : X → Matrix (Fin d) (Fin d) ℝ) (T : X → X) (x : X)
    (v w : EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    growthTermE A T x (v + w) n
      ≤ max (growthTermE A T x v n) (growthTermE A T x w n)
        + (((n : ℝ)⁻¹ * Real.log 2 : ℝ) : EReal) := by
  set M := Matrix.toEuclideanCLM (𝕜 := ℝ) (cocycle A T n x)
  have hmono : Monotone fun r : ℝ => ENNReal.log (ENNReal.ofReal r) :=
    ENNReal.log_monotone.comp ENNReal.ofReal_mono
  have hnorm : ‖M (v + w)‖ ≤ 2 * max ‖M v‖ ‖M w‖ := by
    rw [map_add]
    refine (norm_add_le _ _).trans ?_
    linarith [le_max_left ‖M v‖ ‖M w‖, le_max_right ‖M v‖ ‖M w‖]
  have hlog : ENNReal.log (ENNReal.ofReal ‖M (v + w)‖)
      ≤ max (ENNReal.log (ENNReal.ofReal ‖M v‖)) (ENNReal.log (ENNReal.ofReal ‖M w‖))
        + (Real.log 2 : EReal) := by
    refine (hmono hnorm).trans_eq ?_
    change ENNReal.log (ENNReal.ofReal (2 * max ‖M v‖ ‖M w‖)) = _
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.log_mul_add,
      ENNReal.log_ofReal_of_pos (by norm_num), hmono.map_max, add_comm]
  have hc0 := inv_natCast_nonneg_ereal n
  calc growthTermE A T x (v + w) n
      ≤ (((n : ℝ)⁻¹ : ℝ) : EReal) * (max (ENNReal.log (ENNReal.ofReal ‖M v‖))
          (ENNReal.log (ENNReal.ofReal ‖M w‖)) + (Real.log 2 : EReal)) :=
        mul_le_mul_of_nonneg_left hlog hc0
    _ = _ := by
        rw [EReal.left_distrib_of_nonneg_of_ne_top hc0 (EReal.coe_ne_top _),
          (monotone_mul_left_of_nonneg hc0).map_max, EReal.coe_mul]
        rfl

/-- **The non-Archimedean inequality** `lambdaBarE (v + w) ≤ max (lambdaBarE v) (lambdaBarE w)`,
for every cocycle and every point. -/
theorem lambdaBarE_add_le (A : X → Matrix (Fin d) (Fin d) ℝ) (T : X → X) (x : X)
    (v w : EuclideanSpace ℝ (Fin d)) :
    lambdaBarE A T x (v + w) ≤ max (lambdaBarE A T x v) (lambdaBarE A T x w) := by
  rw [lambdaBarE, lambdaBarE, lambdaBarE, ← limsup_max]
  refine limsup_le_limsup_of_le_add fun ε hε => ?_
  filter_upwards [(tendsto_order.1 (tendsto_inv_mul_const (Real.log 2))).2 ε hε] with n hn
  exact (growthTermE_add_le A T x v w n).trans
    (add_le_add_right (EReal.coe_le_coe_iff.2 hn.le) _)

/-- **`lambdaBarE A T x` is an ultrametric growth function, for every cocycle and every `x`.** -/
theorem isUltrametricGrowth_lambdaBarE (A : X → Matrix (Fin d) (Fin d) ℝ) (T : X → X) (x : X) :
    IsUltrametricGrowth (lambdaBarE A T x) where
  scaling _ v hc := lambdaBarE_smul A T x v hc
  ultra v w _ _ _ := lambdaBarE_add_le A T x v w

/-- The zero vector has growth `-∞`. -/
theorem lambdaBarE_zero (A : X → Matrix (Fin d) (Fin d) ℝ) (T : X → X) (x : X) :
    lambdaBarE A T x 0 = ⊥ := by
  have h : ∀ n : ℕ, 1 ≤ n → growthTermE A T x 0 n = ⊥ := fun n hn => by
    have hpos : (0 : ℝ) < (n : ℝ)⁻¹ := inv_pos.2 (by exact_mod_cast hn)
    simp [growthTermE, EReal.mul_bot_of_pos (EReal.coe_pos.2 hpos)]
  rw [lambdaBarE, limsup_congr (eventually_atTop.2 ⟨1, h⟩), limsup_const]

/-! ### The sublevel subspaces and their measurability -/

/-- The **sublevel subspace** `{v | v = 0 ∨ lambdaBarE A T x v ≤ t}` of the extended growth
function at threshold `t ∈ [-∞, ∞]`, defined for every `x` (no junk branch). -/
noncomputable def lambdaSublevelE (A : X → Matrix (Fin d) (Fin d) ℝ) (T : X → X) (x : X)
    (t : EReal) : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
  (isUltrametricGrowth_lambdaBarE A T x).sublevel t

theorem mem_lambdaSublevelE (A : X → Matrix (Fin d) (Fin d) ℝ) (T : X → X) (x : X) (t : EReal)
    (v : EuclideanSpace ℝ (Fin d)) :
    v ∈ lambdaSublevelE A T x t ↔ lambdaBarE A T x v ≤ t := by
  rw [lambdaSublevelE, IsUltrametricGrowth.mem_sublevel]
  refine ⟨?_, Or.inr⟩
  rintro (rfl | h)
  · rw [lambdaBarE_zero]; exact bot_le
  · exact h

variable [MeasurableSpace X]

/-- **Joint measurability of the extended growth function** in `(x, v)`. -/
theorem jointMeasurable_lambdaBarE {A : X → Matrix (Fin d) (Fin d) ℝ} (hA : Measurable A)
    {T : X → X} (hT : Measurable T) :
    Measurable (fun p : X × EuclideanSpace ℝ (Fin d) => lambdaBarE A T p.1 p.2) := by
  refine Measurable.limsup fun n => ?_
  exact measurable_const.mul
    (ENNReal.measurable_log.comp (ENNReal.measurable_ofReal.comp
      (measurable_norm_toEuclideanCLM_cocycle hA hT n)))

/-- **The graph of each sublevel subspace is measurable**, for any measurable cocycle over a
measurable map. -/
theorem measurableSet_graph_lambdaSublevelE {A : X → Matrix (Fin d) (Fin d) ℝ}
    (hA : Measurable A) {T : X → X} (hT : Measurable T) (t : EReal) :
    MeasurableSet {p : X × EuclideanSpace ℝ (Fin d) | p.2 ∈ lambdaSublevelE A T p.1 t} := by
  simp only [mem_lambdaSublevelE]
  exact measurableSet_le (jointMeasurable_lambdaBarE hA hT) measurable_const

end ErgodicTheory
