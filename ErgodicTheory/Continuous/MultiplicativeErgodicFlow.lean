/-
Copyright (c) 2026 Marcel Morgenstern. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcel Morgenstern
-/
module

public import ErgodicTheory.Continuous.Flow
public import ErgodicTheory.Continuous.Reduction
public import ErgodicTheory.Continuous.BetweenTimes
public import ErgodicTheory.Continuous.Equivariance
public import ErgodicTheory.Continuous.StrictEquivariance
public import ErgodicTheory.Continuous.ErgodicFlow
public import ErgodicTheory.Lyapunov.Extensions.Corollaries

/-!
# The continuous-flow Oseledets multiplicative ergodic theorem

This file contains the continuous-flow Oseledets multiplicative ergodic theorem (MET):
`ErgodicTheory.oseledets_flow`. It is the continuous-time analogue of the discrete-time target
`ErgodicTheory.oseledets_filtration`, stated over a measure-preserving one-parameter flow `φ`
(`ErgodicTheory.MeasurePreservingFlow`) and a continuous-time linear cocycle `A`
(`ErgodicTheory.FlowCocycle`).

The proof combines the following continuous-flow ingredients:

* Reduction (`ErgodicTheory.exists_isOseledetsFiltration_timeOne`): the discrete MET applied to
  the generator `A 1` over the ergodic time-`1` dynamics `φ 1` produces an Oseledets filtration
  for the time-`1` cocycle map. This yields the dimension `k`, the exponents `lam`, the
  measurable subspace family `V`, the strictly decreasing flag, and the integer-time growth
  rates.
* Per-time equivariance (`ErgodicTheory.ae_flow_equivariant`): for every fixed time `t₀`, the
  time-`t₀` cocycle map sends each level of the filtration at `x` onto the corresponding level at
  `φ t₀ x`, almost everywhere.
* Error sublinearity (`ErgodicTheory.ae_tendsto_flowError_zero`) and the between-times
  limit (`ErgodicTheory.tendsto_log_norm_atTop_of_discrete`): the integer-time growth rate of a
  vector forces the continuous-time growth rate `t⁻¹ log ‖A t x v‖` to the same limit as
  `t → ∞`.
* Rescaling (`ErgodicTheory.oseledets_flow_of_ergodic_time`): any ergodic positive time `t₀`
  can replace the time `1`.
* Strict regularisation (`ErgodicTheory.FlowCocycle.regularize`, in
  `ErgodicTheory.Continuous.StrictEquivariance`): under joint measurability, the filtration is
  modified on a null set so that it becomes equivariant at every point and every time.
* Pugh–Shub (`ErgodicTheory.MeasurePreservingFlow.IsErgodic.exists_ergodic_time`, in
  `ErgodicTheory.Continuous.ErgodicFlow`): an ergodic jointly measurable flow on a countably
  generated probability space has an ergodic positive time.

## Main statements

* `ErgodicTheory.oseledets_flow`: the continuous-flow Oseledets MET for an ergodic flow
  (`MeasurePreservingFlow.IsErgodic`) on a countably generated probability space, with the flow and
  the cocycle jointly measurable and integrable `[0,1]`-dominations of `log⁺ ‖A s‖`,
  `log⁺ ‖(A s)⁻¹‖`. The filtration is measurable, equivariant at every point and every time, and
  realises the exponents as continuous-time growth rates (`t → ∞`) almost everywhere.
* `ErgodicTheory.oseledets_flow_of_ergodic_time_everywhere`: the same conclusion assuming instead
  that some time-`t₀` map, `t₀ > 0`, is ergodic (countable generation not needed).
* `ErgodicTheory.oseledets_flow_of_ergodic_time` and `ErgodicTheory.oseledets_flow_timeOne`: the
  versions without joint measurability, assuming an ergodic positive time (resp. an ergodic time
  `1`); there flow-equivariance is delivered in the weaker quantifier order `∀ t, ∀ᵐ x`.

## References

* V. I. Oseledets, *A multiplicative ergodic theorem. Lyapunov characteristic numbers for
  dynamical systems*, Trans. Moscow Math. Soc. **19** (1968), 197–231.
* L. Arnold, *Random Dynamical Systems*, Springer Monographs in Mathematics, 1998.
* C. Pugh, M. Shub, *Ergodic elements of ergodic actions*, Compositio Math. **23** (1971),
  115–122.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator

namespace ErgodicTheory

variable {X : Type*} [MeasurableSpace X] {d : ℕ} {μ : Measure X}

/-- **The continuous-flow Oseledets multiplicative ergodic theorem, ergodic at time `1`.**

Let `μ` be a probability measure on `X`, let `φ` be a measure-preserving one-parameter flow
whose time-`1` map is `μ`-ergodic, and let `A` be a continuous-time linear cocycle over `φ`
valued in invertible `d × d` real matrices. Assume the one-step log-norms are controlled
uniformly on `[0,1]` by integrable functions: `log⁺ ‖A s x‖ ≤ g x` and
`log⁺ ‖(A s x)⁻¹‖ ≤ g' x` for all `s ∈ [0,1]` and `x`, with `g, g' ∈ L¹(μ)`.

Then there is a finite Oseledets spectrum: a number `k` of distinct Lyapunov exponents
`lam : Fin k → ℝ` (strictly decreasing) and a measurable family of nested subspaces
`V : Fin (k+1) → X → Submodule ℝ (EuclideanSpace ℝ (Fin d))` such that:

* the exponents are strictly decreasing;
* each level `V i` is a measurable family of subspaces;
* (per-time flow equivariance) for every time `t`, almost every `x` has each level mapped by
  the time-`t` cocycle onto the level at the flowed point: `A t x · V i x = V i (φ t x)` (the
  null set may depend on `t`; see `oseledets_flow` for equivariance at every point and time);
* almost every `x` carries the strictly decreasing flag `⊤ = V 0 x ⊋ ⋯ ⊋ V k x = ⊥`, and on
  each stratum `V i \ V (i+1)` the continuous-time growth rate is exactly `lam i`:
  `t⁻¹ log ‖A t x v‖ → lam i` as `t → ∞`. -/
theorem oseledets_flow_timeOne [IsProbabilityMeasure μ]
    (φ : MeasurePreservingFlow μ) (herg : Ergodic (φ 1) μ)
    (A : FlowCocycle φ d)
    (g g' : X → ℝ) (hg : Integrable g μ) (hg' : Integrable g' μ)
    (hgb : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x, Real.posLog ‖A s x‖ ≤ g x)
    (hg'b : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x, Real.posLog ‖(A s x)⁻¹‖ ≤ g' x) :
    ∃ (k : ℕ) (lam : Fin k → ℝ)
      (V : Fin (k + 1) → X → Submodule ℝ (EuclideanSpace ℝ (Fin d))),
      StrictAnti lam ∧
      (∀ i, MeasurableSubspace fun x => V i x) ∧
      (∀ t : ℝ, ∀ᵐ x ∂μ, ∀ i : Fin (k + 1),
        Submodule.map (Matrix.toEuclideanCLM (𝕜 := ℝ) (A t x)).toLinearMap (V i x) = V i (φ t x)) ∧
      ∀ᵐ x ∂μ,
        V 0 x = ⊤ ∧ V (Fin.last k) x = ⊥ ∧
        (∀ i : Fin k, V i.succ x < V i.castSucc x) ∧
        (∀ i : Fin k, ∀ v ∈ (V i.castSucc x : Set (EuclideanSpace ℝ (Fin d))),
          v ∉ V i.succ x →
          Tendsto (fun t : ℝ => t⁻¹ *
            Real.log ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A t x) v‖) atTop (𝓝 (lam i))) := by
  obtain ⟨k, lam, V, hV⟩ :=
    exists_isOseledetsFiltration_timeOne φ herg A hg hg' hgb hg'b
  refine ⟨k, lam, V, hV.1, hV.2.1,
    fun t => ae_flow_equivariant φ A hg hg' hgb hg'b hV t, ?_⟩
  filter_upwards [hV.2.2, ae_tendsto_flowError_zero φ hg hg'] with x hx herr
  obtain ⟨htop, hbot, hstrict, _hequiv, hgrow⟩ := hx
  refine ⟨htop, hbot, hstrict, fun i v hvmem hvnot => ?_⟩
  have hv : v ≠ 0 := fun h => hvnot (h ▸ Submodule.zero_mem _)
  have hdisc : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ *
      Real.log ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A (n : ℝ) x) v‖) atTop (𝓝 (lam i)) := by
    simp_rw [A.toCocycle_eq]
    exact hgrow i v hvmem hvnot
  exact tendsto_log_norm_atTop_of_discrete φ A hgb hg'b hv herr hdisc

/-! ## Ergodicity of an arbitrary positive time -/

/-- **Integer-length windows of a one-step bound.** If `h s x` is controlled on `[0,1]` by a
nonnegative `g`, and `h` is subadditive along the flow, `h (s + 1) x ≤ h s (φ 1 x) + h 1 x`,
then on `[0, n + 1]` it is controlled by the orbit sum `∑_{j ≤ n} g (φ j x)`. -/
private theorem le_orbitSum_of_step {μ : Measure X} (φ : MeasurePreservingFlow μ)
    {h : ℝ → X → ℝ} {g : X → ℝ} (hg0 : ∀ x, 0 ≤ g x)
    (hb : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x, h s x ≤ g x)
    (hstep : ∀ s x, h (s + 1) x ≤ h s (φ 1 x) + h 1 x) (n : ℕ) :
    ∀ s ∈ Set.Icc (0 : ℝ) (n + 1), ∀ x,
      h s x ≤ ∑ j ∈ Finset.range (n + 1), g (φ (j : ℝ) x) := by
  induction n with
  | zero =>
    intro s hs x
    simpa using hb s (by simpa using hs) x
  | succ n ih =>
    intro s hs x
    by_cases hsn : s ≤ (n : ℝ) + 1
    · calc h s x ≤ ∑ j ∈ Finset.range (n + 1), g (φ (j : ℝ) x) := ih s ⟨hs.1, hsn⟩ x
        _ ≤ ∑ j ∈ Finset.range (n + 1 + 1), g (φ (j : ℝ) x) := by
          rw [Finset.sum_range_succ _ (n + 1)]
          exact le_add_of_nonneg_right (hg0 _)
    · push Not at hsn
      have hs1 : s - 1 ∈ Set.Icc (0 : ℝ) (n + 1) := by
        constructor
        · have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          linarith
        · have := hs.2; push_cast at this; linarith
      have hrec := ih (s - 1) hs1 (φ 1 x)
      have hsplit := hstep (s - 1) x
      rw [sub_add_cancel] at hsplit
      calc h s x ≤ h (s - 1) (φ 1 x) + h 1 x := hsplit
        _ ≤ ∑ j ∈ Finset.range (n + 1), g (φ (j : ℝ) (φ 1 x)) + g x :=
          add_le_add hrec (hb 1 (by norm_num [Set.mem_Icc]) x)
        _ = ∑ j ∈ Finset.range (n + 1 + 1), g (φ (j : ℝ) x) := by
          rw [Finset.sum_range_succ' _ (n + 1)]
          congr 1
          · refine Finset.sum_congr rfl fun j _ => ?_
            rw [← φ.apply_add]
            push_cast
            rfl
          · simp

/-- **The continuous-flow Oseledets multiplicative ergodic theorem, ergodic at a positive time.**

The same conclusion as `ErgodicTheory.oseledets_flow_timeOne`, assuming only that the time-`t₀`
map `φ t₀` is ergodic for some `t₀ > 0` (rather than the time-`1` map). The integrability
hypotheses are unchanged: integrable dominations of the one-step log-norms on `[0,1]`.

The proof runs `ErgodicTheory.oseledets_flow_timeOne` for the time-rescaled flow
`t ↦ φ (t₀ * t)` and cocycle `t ↦ A (t₀ * t)` (whose time-`1` map is `φ t₀`); the `[0,1]`
dominations of the rescaled cocycle are the orbit sums `∑_{j ≤ ⌈t₀⌉₊} g (φ j x)`, obtained
from the cocycle identity. The exponents of the rescaled cocycle are `t₀` times the exponents of
`A`. -/
theorem oseledets_flow_of_ergodic_time [IsProbabilityMeasure μ]
    (φ : MeasurePreservingFlow μ) {t₀ : ℝ} (ht₀ : 0 < t₀) (herg : Ergodic (φ t₀) μ)
    (A : FlowCocycle φ d)
    (g g' : X → ℝ) (hg : Integrable g μ) (hg' : Integrable g' μ)
    (hgb : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x, Real.posLog ‖A s x‖ ≤ g x)
    (hg'b : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x, Real.posLog ‖(A s x)⁻¹‖ ≤ g' x) :
    ∃ (k : ℕ) (lam : Fin k → ℝ)
      (V : Fin (k + 1) → X → Submodule ℝ (EuclideanSpace ℝ (Fin d))),
      StrictAnti lam ∧
      (∀ i, MeasurableSubspace fun x => V i x) ∧
      (∀ t : ℝ, ∀ᵐ x ∂μ, ∀ i : Fin (k + 1),
        Submodule.map (Matrix.toEuclideanCLM (𝕜 := ℝ) (A t x)).toLinearMap (V i x) = V i (φ t x)) ∧
      ∀ᵐ x ∂μ,
        V 0 x = ⊤ ∧ V (Fin.last k) x = ⊥ ∧
        (∀ i : Fin k, V i.succ x < V i.castSucc x) ∧
        (∀ i : Fin k, ∀ v ∈ (V i.castSucc x : Set (EuclideanSpace ℝ (Fin d))),
          v ∉ V i.succ x →
          Tendsto (fun t : ℝ => t⁻¹ *
            Real.log ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A t x) v‖) atTop (𝓝 (lam i))) := by
  -- Nonnegativity of the dominating functions.
  have hg0 : ∀ x, 0 ≤ g x := fun x =>
    Real.posLog_nonneg.trans (hgb 0 (by norm_num [Set.mem_Icc]) x)
  have hg'0 : ∀ x, 0 ≤ g' x := fun x =>
    Real.posLog_nonneg.trans (hg'b 0 (by norm_num [Set.mem_Icc]) x)
  -- Orbit-sum dominations on `[0, N + 1]`, `N = ⌈t₀⌉₊`.
  set N : ℕ := ⌈t₀⌉₊ with hN
  set G : X → ℝ := fun x => ∑ j ∈ Finset.range (N + 1), g (φ (j : ℝ) x) with hG
  set G' : X → ℝ := fun x => ∑ j ∈ Finset.range (N + 1), g' (φ (j : ℝ) x) with hG'
  have hGi : Integrable G μ := integrable_finsetSum _ fun j _ =>
    (φ.measurePreserving (j : ℝ)).integrable_comp_of_integrable hg
  have hG'i : Integrable G' μ := integrable_finsetSum _ fun j _ =>
    (φ.measurePreserving (j : ℝ)).integrable_comp_of_integrable hg'
  have hwin : ∀ u ∈ Set.Icc (0 : ℝ) 1, t₀ * u ∈ Set.Icc (0 : ℝ) (N + 1) := by
    intro u hu
    refine ⟨mul_nonneg ht₀.le hu.1, ?_⟩
    have h1 : t₀ * u ≤ t₀ := mul_le_of_le_one_right ht₀.le hu.2
    have h2 : t₀ ≤ N := Nat.le_ceil t₀
    linarith
  have hGb : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ x, Real.posLog ‖A.rescale t₀ u x‖ ≤ G x := by
    intro u hu x
    refine le_orbitSum_of_step φ (h := fun s x => Real.posLog ‖A s x‖) hg0 hgb
      (fun s x => ?_) N (t₀ * u) (hwin u hu) x
    rw [A.cocycle_apply 1 s x]
    exact (Real.posLog_le_posLog (by linarith [norm_nonneg (A s (φ 1 x) * A 1 x)])
      (norm_mul_le _ _)).trans Real.posLog_mul
  have hG'b : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ x, Real.posLog ‖(A.rescale t₀ u x)⁻¹‖ ≤ G' x := by
    intro u hu x
    refine le_orbitSum_of_step φ (h := fun s x => Real.posLog ‖(A s x)⁻¹‖) hg'0 hg'b
      (fun s x => ?_) N (t₀ * u) (hwin u hu) x
    rw [A.cocycle_apply 1 s x, Matrix.mul_inv_rev, add_comm]
    exact (Real.posLog_le_posLog
      (by linarith [norm_nonneg ((A 1 x)⁻¹ * (A s (φ 1 x))⁻¹)])
      (norm_mul_le _ _)).trans Real.posLog_mul
  -- The time-`1` map of the rescaled flow is `φ t₀`.
  have herg' : Ergodic (φ.rescale t₀ 1) μ := by
    rw [MeasurePreservingFlow.rescale_apply, mul_one]; exact herg
  obtain ⟨k, lam, V, hlam, hV, heq, hae⟩ :=
    oseledets_flow_timeOne (φ.rescale t₀) herg' (A.rescale t₀) G G' hGi hG'i hGb hG'b
  have hcancel : ∀ t : ℝ, t₀ * (t / t₀) = t := fun t => mul_div_cancel₀ t ht₀.ne'
  refine ⟨k, fun i => lam i / t₀, V, fun i j hij => div_lt_div_of_pos_right (hlam hij) ht₀,
    hV, fun t => ?_, ?_⟩
  · filter_upwards [heq (t / t₀)] with x hx i
    have := hx i
    rw [FlowCocycle.rescale_apply, MeasurePreservingFlow.rescale_apply, hcancel] at this
    exact this
  · filter_upwards [hae] with x hx
    obtain ⟨htop, hbot, hstrict, hgrow⟩ := hx
    refine ⟨htop, hbot, hstrict, fun i v hv hv' => ?_⟩
    have h1 := ((hgrow i v hv hv').comp (tendsto_id.atTop_div_const ht₀)).div_const t₀
    refine h1.congr' (Eventually.of_forall fun t => ?_)
    simp only [Function.comp_apply, id, FlowCocycle.rescale_apply, hcancel]
    rw [inv_div]
    field_simp

/-! ## Equivariance at every point and every time -/

/-- **The continuous-flow Oseledets multiplicative ergodic theorem, with equivariance at every
point and every time.**

The hypotheses of `ErgodicTheory.oseledets_flow_of_ergodic_time` (some time-`t₀` map, `t₀ > 0`,
ergodic; integrable `[0,1]`-dominations of `log⁺ ‖A s‖` and `log⁺ ‖(A s)⁻¹‖`), together with the
standard joint measurability of the flow `(t, x) ↦ φ t x` and of the cocycle
`(t, x) ↦ A t x`, give a measurable Oseledets filtration that is equivariant under the flow at
every point and every time, `A t x · V i x = V i (φ t x)` for all `x` and `t` (in
particular `∀ᵐ x, ∀ t`), with the continuous-time growth rates `t⁻¹ log ‖A t x v‖ → lam i` as
`t → ∞` on the strata.

The filtration is the strict regularisation (`ErgodicTheory.FlowCocycle.regularize`) of the
filtration of `oseledets_flow_of_ergodic_time`: at a point `x` of the (strictly flow-invariant,
measurable, conull) coherence set it is the subspace of vectors carried into the original filtration
at Lebesgue-almost every time, `⊥` elsewhere. It agrees almost everywhere with the original
filtration (Fubini, `ae_regularize_eq`), so it inherits the flag and the growth rates. -/
theorem oseledets_flow_of_ergodic_time_everywhere [IsProbabilityMeasure μ]
    (φ : MeasurePreservingFlow μ) (hφ : Measurable fun p : ℝ × X => φ p.1 p.2)
    {t₀ : ℝ} (ht₀ : 0 < t₀) (herg : Ergodic (φ t₀) μ)
    (A : FlowCocycle φ d) (hA : Measurable fun p : ℝ × X => A p.1 p.2)
    (g g' : X → ℝ) (hg : Integrable g μ) (hg' : Integrable g' μ)
    (hgb : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x, Real.posLog ‖A s x‖ ≤ g x)
    (hg'b : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x, Real.posLog ‖(A s x)⁻¹‖ ≤ g' x) :
    ∃ (k : ℕ) (lam : Fin k → ℝ)
      (V : Fin (k + 1) → X → Submodule ℝ (EuclideanSpace ℝ (Fin d))),
      StrictAnti lam ∧
      (∀ i, MeasurableSubspace fun x => V i x) ∧
      (∀ x : X, ∀ t : ℝ, ∀ i : Fin (k + 1),
        Submodule.map (Matrix.toEuclideanCLM (𝕜 := ℝ) (A t x)).toLinearMap (V i x) = V i (φ t x)) ∧
      ∀ᵐ x ∂μ,
        V 0 x = ⊤ ∧ V (Fin.last k) x = ⊥ ∧
        (∀ i : Fin k, V i.succ x < V i.castSucc x) ∧
        (∀ i : Fin k, ∀ v ∈ (V i.castSucc x : Set (EuclideanSpace ℝ (Fin d))),
          v ∉ V i.succ x →
          Tendsto (fun t : ℝ => t⁻¹ *
            Real.log ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A t x) v‖) atTop (𝓝 (lam i))) := by
  obtain ⟨k, lam, V, hlam, hV, heq, hae⟩ :=
    oseledets_flow_of_ergodic_time φ ht₀ herg A g g' hg hg' hgb hg'b
  have heqi : ∀ i : Fin (k + 1), ∀ t : ℝ, ∀ᵐ x ∂μ,
      (V i x).map (Matrix.toEuclideanCLM (𝕜 := ℝ) (A t x)).toLinearMap = V i (φ t x) :=
    fun i t => (heq t).mono fun x hx => hx i
  have hreg : ∀ᵐ x ∂μ, ∀ i : Fin (k + 1), A.regularize (V i) x = V i x :=
    ae_all_iff.mpr fun i => FlowCocycle.ae_regularize_eq hφ hA (hV i) (heqi i)
  refine ⟨k, lam, fun i => A.regularize (V i), hlam,
    fun i => FlowCocycle.measurableSubspace_regularize hφ hA (hV i),
    fun x t i => A.map_regularize (V i) x t, ?_⟩
  filter_upwards [hae, hreg] with x hx hrx
  simp only [hrx]
  exact hx

/-! ## Ergodicity of the flow -/

/-- **The continuous-flow Oseledets multiplicative ergodic theorem.**

Let `μ` be a probability measure on a countably generated measurable space `X`, let `φ` be a
measure-preserving flow that is ergodic (`MeasurePreservingFlow.IsErgodic`: every measurable
set invariant under all time-`t` maps is null or conull) and jointly measurable in `(t, x)`,
and let `A` be a jointly measurable continuous-time linear cocycle over `φ` valued in invertible
`d × d` real matrices whose log-norms are dominated on `[0, 1]` by integrable functions:
`log⁺ ‖A s x‖ ≤ g x` and `log⁺ ‖(A s x)⁻¹‖ ≤ g' x` for `s ∈ [0, 1]`, `g, g' ∈ L¹(μ)`.

Then there are `k` strictly decreasing Lyapunov exponents `lam : Fin k → ℝ` and a measurable
filtration `V : Fin (k + 1) → X → Submodule ℝ (EuclideanSpace ℝ (Fin d))` such that

* `A t x · V i x = V i (φ t x)` for every `x` and every `t` (in particular
  `∀ᵐ x, ∀ t`);
* almost every `x` carries the strictly decreasing flag `⊤ = V 0 x ⊋ ⋯ ⊋ V k x = ⊥`, and every
  `v ∈ V i x \ V (i+1) x` has continuous-time growth rate `t⁻¹ log ‖A t x v‖ → lam i` as
  `t → ∞`.

No ergodicity of any individual time-`t` map is assumed: by the Pugh–Shub argument
(`MeasurePreservingFlow.IsErgodic.exists_ergodic_time`), all but countably many time-`t` maps of an
ergodic jointly measurable flow on a countably generated space are ergodic, and the theorem
follows from `oseledets_flow_of_ergodic_time_everywhere`. The countable generation cannot simply be
dropped from that step: the translation flow on the Bohr compactification of `ℝ` is ergodic while
no time-`t` map is. -/
theorem oseledets_flow [IsProbabilityMeasure μ] [MeasurableSpace.CountablyGenerated X]
    (φ : MeasurePreservingFlow μ) (hφ : Measurable fun p : ℝ × X => φ p.1 p.2)
    (herg : φ.IsErgodic)
    (A : FlowCocycle φ d) (hA : Measurable fun p : ℝ × X => A p.1 p.2)
    (g g' : X → ℝ) (hg : Integrable g μ) (hg' : Integrable g' μ)
    (hgb : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x, Real.posLog ‖A s x‖ ≤ g x)
    (hg'b : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x, Real.posLog ‖(A s x)⁻¹‖ ≤ g' x) :
    ∃ (k : ℕ) (lam : Fin k → ℝ)
      (V : Fin (k + 1) → X → Submodule ℝ (EuclideanSpace ℝ (Fin d))),
      StrictAnti lam ∧
      (∀ i, MeasurableSubspace fun x => V i x) ∧
      (∀ x : X, ∀ t : ℝ, ∀ i : Fin (k + 1),
        Submodule.map (Matrix.toEuclideanCLM (𝕜 := ℝ) (A t x)).toLinearMap (V i x) = V i (φ t x)) ∧
      ∀ᵐ x ∂μ,
        V 0 x = ⊤ ∧ V (Fin.last k) x = ⊥ ∧
        (∀ i : Fin k, V i.succ x < V i.castSucc x) ∧
        (∀ i : Fin k, ∀ v ∈ (V i.castSucc x : Set (EuclideanSpace ℝ (Fin d))),
          v ∉ V i.succ x →
          Tendsto (fun t : ℝ => t⁻¹ *
            Real.log ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A t x) v‖) atTop (𝓝 (lam i))) := by
  obtain ⟨t₀, ht₀, herg₀⟩ := herg.exists_ergodic_time hφ
  exact oseledets_flow_of_ergodic_time_everywhere φ hφ ht₀ herg₀ A hA g g' hg hg' hgb hg'b

end ErgodicTheory
