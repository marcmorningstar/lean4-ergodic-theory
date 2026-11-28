/-
Copyright (c) 2026 Marcel Morgenstern. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcel Morgenstern
-/
import ErgodicTheory.Lyapunov.OseledetsLimit.Limit
import ErgodicTheory.Cocycle.FurstenbergKestenLimit
import ErgodicTheory.Ergodic.Kingman.Convergence

/-!
# Singular (one-sided) cocycles: top-exponent upper bounds without invertibility

This module develops the one-sided Lyapunov data available for a possibly singular matrix
cocycle, i.e. a generator `A : X → Matrix (Fin d) (Fin d) ℝ` that is not assumed everywhere
invertible and for which only the forward integrability `IntegrableLogNorm A μ`
(`log⁺‖A‖ ∈ L¹`) is assumed.

Submultiplicativity of the operator norm holds without invertibility (`Matrix.l2_opNorm_mul`),
and the positive part `log⁺ = Real.posLog` of a product is subadditive (`Real.posLog_mul`).
Hence the non-negative cocycle `gₙ x = log⁺‖A⁽ⁿ⁾(x)‖` is a subadditive cocycle (Kingman index
convention) bounded below by `0`, so its normalized integrals are bounded below without any
assumption on `log⁺‖A⁻¹‖`. Applying `tendsto_kingman_ergodic` produces an a.e.-constant forward
top value `λ₁⁺ := lim (1/n) log⁺‖A⁽ⁿ⁾(x)‖`, and since `log t ≤ log⁺ t` this yields the upper bound

`∀ᵐ x, limsup (fun n => (1/n) log‖A⁽ⁿ⁾(x)‖) ≤ λ₁⁺`.

The same `log⁺`-of-a-non-negative-subadditive-quantity argument applies to the top-`k`
singular-value product `sprod` (whose submultiplicativity `sprod_submul` also needs no
invertibility), giving an a.e.-constant top-`k` volume value `Γ_k⁺` with the matching
upper bound `limsup (1/n) log sprod_k ≤ Γ_k⁺`.

## Main results

* `ErgodicTheory.isSubadditiveCocycle_posLogNorm` — `log⁺‖A⁽ⁿ⁾‖` is a subadditive cocycle.
* `ErgodicTheory.integrable_posLogNorm_cocycle`, `ErgodicTheory.bddBelow_posLogNorm` — the Kingman
  hypotheses, from `IntegrableLogNorm A μ` alone.
* `ErgodicTheory.tendsto_top_posLogNorm` — the a.e.-constant forward top value `λ₁⁺`.
* `ErgodicTheory.limsup_logNorm_le_top` — the upper bound
  `limsup (1/n) log‖A⁽ⁿ⁾‖ ≤ λ₁⁺`.
* `ErgodicTheory.isSubadditiveCocycle_posLogSprod`, `ErgodicTheory.integrable_posLogSprod`,
  `ErgodicTheory.tendsto_top_posLogSprod`, `ErgodicTheory.limsup_logSprod_le_top` — the analogous
  top-`k` volume statements via `sprod_submul`.

## Implementation notes

* These are one-sided upper bounds. A singular generator can collapse directions, so
  `(1/n) log‖A⁽ⁿ⁾‖` need not converge, and its limit points lie in `[-∞, ∞)`. The `limsup` is
  bounded above by the forward top value `λ₁⁺`, which is the `log⁺` (not `log`)
  Furstenberg–Kesten constant.
* `λ₁⁺` and `Γ_k⁺` are the limits of the positive parts `log⁺‖A⁽ⁿ⁾‖`, `log⁺ sprod_k`. They
  coincide with the usual exponents whenever the latter are `≥ 0`; when the cocycle is
  asymptotically contracting they are pinned at `0` and the bound `limsup log-growth ≤ λ₁⁺`
  remains correct (the true growth is then `≤ 0`).
* Ergodicity (via `tendsto_kingman_ergodic`) makes `λ₁⁺`, `Γ_k⁺` a.e. constant; a non-ergodic
  variant replaces these by invariant measurable functions (`tendsto_kingman`).

## References

* H. Furstenberg and H. Kesten, *Products of random matrices*,
  Ann. Math. Statist. **31** (1960), 457–469.
* M. Viana, *Lectures on Lyapunov Exponents*, Cambridge Studies in Adv. Math. **145** (2014).
-/

open MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator

namespace ErgodicTheory

variable {X : Type*} [MeasurableSpace X] {T : X → X} {d : ℕ}

/-! ### Real-analysis helpers: `log ≤ log⁺`, measurability of `log⁺` -/

/-- `Real.log t ≤ Real.posLog t` (the positive part dominates the logarithm). -/
private theorem log_le_posLog (t : ℝ) : Real.log t ≤ Real.posLog t := by
  rw [Real.posLog_def]; exact le_max_right _ _

/-- `Real.posLog = fun x => max 0 (log x)` is measurable. -/
private theorem measurable_posLog : Measurable Real.posLog :=
  measurable_const.max Real.measurable_log

/-- If a dominating real sequence `b` converges to `lam` and `a n ≤ b n` for all `n`, then the
`EReal`-coerced `limsup` of `a` is `≤ ↑lam`. Working in `EReal` (a complete linear order) makes
the `limsup` total, so no boundedness side conditions are needed, even when `a` tends to `−∞`. -/
private theorem ereal_limsup_le_of_tendsto_dom {a b : ℕ → ℝ} {lam : ℝ}
    (hb : Tendsto b atTop (𝓝 lam)) (hab : ∀ n, a n ≤ b n) :
    Filter.limsup (fun n => ((a n : EReal))) atTop ≤ (lam : EReal) := by
  have hbe : Tendsto (fun n => ((b n : EReal))) atTop (𝓝 (lam : EReal)) :=
    (continuous_coe_real_ereal.tendsto _).comp hb
  calc Filter.limsup (fun n => ((a n : EReal))) atTop
      ≤ Filter.limsup (fun n => ((b n : EReal))) atTop :=
        Filter.limsup_le_limsup
          (Filter.Eventually.of_forall fun n => EReal.coe_le_coe_iff.2 (hab n))
    _ = (lam : EReal) := hbe.limsup_eq

/-! ### The non-negative subadditive cocycle `log⁺‖A⁽ⁿ⁾‖` (no invertibility) -/

omit [MeasurableSpace X] in
/-- The forward `log⁺`-norm cocycle `gₙ = log⁺‖A⁽ⁿ⁾‖` is subadditive:
`g (m+n) x ≤ g m x + g n (T^[m] x)`. This uses only submultiplicativity of the L2 operator norm
(`Matrix.l2_opNorm_mul`) and subadditivity of `log⁺` (`Real.posLog_mul`); `A` need not be
invertible. -/
theorem isSubadditiveCocycle_posLogNorm (A : X → Matrix (Fin d) (Fin d) ℝ) :
    IsSubadditiveCocycle T (fun n x => Real.posLog ‖cocycle A T n x‖) := by
  refine ⟨fun m n x => ?_⟩
  -- symmetric split `cocycle (m+n) x = cocycle n (T^[m] x) * cocycle m x`.
  have hcoc : cocycle A T (m + n) x = cocycle A T n (T^[m] x) * cocycle A T m x := by
    rw [show m + n = n + m by ring, cocycle_add]
  have hmono : Real.posLog ‖cocycle A T (m + n) x‖
      ≤ Real.posLog (‖cocycle A T n (T^[m] x)‖ * ‖cocycle A T m x‖) := by
    apply Real.posLog_le_posLog (neg_one_lt_zero.le.trans (norm_nonneg _))
    rw [hcoc]; exact Matrix.l2_opNorm_mul _ _
  calc Real.posLog ‖cocycle A T (m + n) x‖
      ≤ Real.posLog (‖cocycle A T n (T^[m] x)‖ * ‖cocycle A T m x‖) := hmono
    _ ≤ Real.posLog ‖cocycle A T n (T^[m] x)‖ + Real.posLog ‖cocycle A T m x‖ :=
        Real.posLog_mul
    _ = Real.posLog ‖cocycle A T m x‖ + Real.posLog ‖cocycle A T n (T^[m] x)‖ := by ring

variable {μ : Measure X}

/-- Each level `gₙ = log⁺‖A⁽ⁿ⁾‖` is integrable: `0 ≤ gₙ ≤ birkhoffSum (log⁺‖A‖) n`, and the
upper bound is integrable since `log⁺‖A‖ ∈ L¹`. -/
theorem integrable_posLogNorm_cocycle (hT : MeasurePreserving T μ μ)
    {A : X → Matrix (Fin d) (Fin d) ℝ} (hAmeas : Measurable A) (hTmeas : Measurable T)
    (hint : IntegrableLogNorm A μ) (n : ℕ) :
    Integrable (fun x => Real.posLog ‖cocycle A T n x‖) μ := by
  have hB_int : Integrable (fun x => birkhoffSum T (fun y => Real.posLog ‖A y‖) n x) μ :=
    integrable_birkhoffSum (n := n) hT hint
  have hmeas : AEStronglyMeasurable (fun x => Real.posLog ‖cocycle A T n x‖) μ :=
    ((measurable_posLog.comp
      (measurable_l2_opNorm.comp (measurable_cocycle hAmeas hTmeas n)))).aestronglyMeasurable
  refine Integrable.mono' hB_int hmeas (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg Real.posLog_nonneg]
  exact posLogNorm_cocycle_le_birkhoffSum A n x

/-- Since `gₙ = log⁺‖A⁽ⁿ⁾‖ ≥ 0`, its normalized integrals are bounded below by `0`; unlike
`ErgodicTheory.furstenbergKesten_norm`, no assumption on `log⁺‖A⁻¹‖` is needed. -/
theorem bddBelow_posLogNorm (A : X → Matrix (Fin d) (Fin d) ℝ) :
    BddBelow (Set.range fun n : ℕ =>
      (∫ x, Real.posLog ‖cocycle A T (n + 1) x‖ ∂μ) / (n + 1)) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨n, rfl⟩
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  apply div_nonneg _ hpos.le
  exact integral_nonneg fun x => Real.posLog_nonneg

/-! ### The a.e.-constant forward top value `λ₁⁺` and the upper bound -/

/-- The forward top value `λ₁⁺` (Furstenberg–Kesten with `log⁺`). For an ergodic
measure-preserving `T` and a possibly singular measurable generator with `log⁺‖A‖ ∈ L¹`, the
normalized positive-part log-norms `(1/n) log⁺‖A⁽ⁿ⁾(x)‖` converge `μ`-a.e. to a constant `λ₁⁺`. -/
theorem tendsto_top_posLogNorm [IsProbabilityMeasure μ] (hT : Ergodic T μ)
    {A : X → Matrix (Fin d) (Fin d) ℝ} (hAmeas : Measurable A) (hint : IntegrableLogNorm A μ) :
    ∃ lam : ℝ, ∀ᵐ x ∂μ,
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * Real.posLog ‖cocycle A T n x‖) atTop (𝓝 lam) := by
  have hmp : MeasurePreserving T μ μ := hT.toMeasurePreserving
  have hTmeas : Measurable T := hmp.measurable
  exact tendsto_kingman_ergodic hT (isSubadditiveCocycle_posLogNorm A)
    (fun n => integrable_posLogNorm_cocycle hmp hAmeas hTmeas hint n)
    (bddBelow_posLogNorm A)

/-- Upper bound on the top exponent of a singular cocycle. For an ergodic measure-preserving `T`
and a possibly singular measurable generator with `log⁺‖A‖ ∈ L¹`, there is a constant `λ₁⁺` such
that for `μ`-a.e. `x`

`limsup (fun n => ((1/n) log‖A⁽ⁿ⁾(x)‖ : EReal)) ≤ λ₁⁺`.

Here `λ₁⁺` is the a.e. limit of `(1/n) log⁺‖A⁽ⁿ⁾‖` (`tendsto_top_posLogNorm`). The proof bounds
each term using `log ≤ log⁺` and passes to the `EReal` `limsup` (the `log⁺` sequence converges,
so its `limsup` equals `λ₁⁺`). The `limsup` is taken in `EReal` so that the statement covers the
case where the growth rate tends to `−∞`. The `liminf` is not bounded below in general (a
singular cocycle may collapse directions). -/
theorem limsup_logNorm_le_top [IsProbabilityMeasure μ] (hT : Ergodic T μ)
    {A : X → Matrix (Fin d) (Fin d) ℝ} (hAmeas : Measurable A) (hint : IntegrableLogNorm A μ) :
    ∃ lam : ℝ, ∀ᵐ x ∂μ,
      Filter.limsup
        (fun n : ℕ => (((n : ℝ)⁻¹ * Real.log ‖cocycle A T n x‖ : ℝ) : EReal)) atTop
        ≤ (lam : EReal) := by
  obtain ⟨lam, hlam⟩ := tendsto_top_posLogNorm hT hAmeas hint
  refine ⟨lam, ?_⟩
  filter_upwards [hlam] with x hx
  -- Termwise domination `(1/n) log ≤ (1/n) log⁺`, then `EReal`-limsup transfer.
  refine ereal_limsup_le_of_tendsto_dom hx (fun n => ?_)
  rcases Nat.eq_zero_or_pos n with hn | hn
  · simp [hn]
  · exact mul_le_mul_of_nonneg_left (log_le_posLog _) (by positivity)

/-! ### Top-`k` volume upper bound via `sprod`

`sprod A T k n x = ∏_{i<k} σᵢ(A⁽ⁿ⁾)` is the top-`k` singular-value product (the `k`-volume
growth). Its submultiplicativity `sprod_submul` holds without invertibility, and
`sprod ≥ 0` always, so the same `log⁺`-of-a-non-negative-subadditive-quantity construction
gives an a.e.-constant forward top-`k` volume value `Γ_k⁺` and the matching upper bound. -/

omit [MeasurableSpace X] in
/-- `0 ≤ sprod A T k n x` (a product of non-negative singular values). -/
theorem sprod_nonneg (A : X → Matrix (Fin d) (Fin d) ℝ) (k n : ℕ) (x : X) :
    0 ≤ sprod A T k n x :=
  Finset.prod_nonneg fun _ _ =>
    (Matrix.toEuclideanLin (cocycle A T n x)).singularValues_nonneg _

omit [MeasurableSpace X] in
/-- `log⁺ sprod_k` is a subadditive cocycle, by `sprod_submul` (submultiplicativity of the
top-`k` singular-value product) and `Real.posLog_mul`. -/
theorem isSubadditiveCocycle_posLogSprod (A : X → Matrix (Fin d) (Fin d) ℝ) (k : ℕ) :
    IsSubadditiveCocycle T (fun n x => Real.posLog (sprod A T k n x)) := by
  refine ⟨fun m n x => ?_⟩
  -- symmetric submultiplicative split `sprod (m+n) x ≤ sprod n (T^[m] x) * sprod m x`.
  have hsub : sprod A T k (m + n) x ≤ sprod A T k n (T^[m] x) * sprod A T k m x := by
    have := sprod_submul A T k n m x
    rwa [show n + m = m + n by ring] at this
  have hmono : Real.posLog (sprod A T k (m + n) x)
      ≤ Real.posLog (sprod A T k n (T^[m] x) * sprod A T k m x) :=
    Real.posLog_le_posLog (neg_one_lt_zero.le.trans (sprod_nonneg A k (m + n) x)) hsub
  calc Real.posLog (sprod A T k (m + n) x)
      ≤ Real.posLog (sprod A T k n (T^[m] x) * sprod A T k m x) := hmono
    _ ≤ Real.posLog (sprod A T k n (T^[m] x)) + Real.posLog (sprod A T k m x) := Real.posLog_mul
    _ = Real.posLog (sprod A T k m x) + Real.posLog (sprod A T k n (T^[m] x)) := by ring

omit [MeasurableSpace X] in
/-- Birkhoff-sum upper bound for `log⁺ sprod_k`: `log⁺ sprod_k(n) ≤ k · birkhoffSum (log⁺‖A‖) n`.
Each singular value is `≤ ‖A⁽ⁿ⁾‖`, so `sprod_k ≤ ‖A⁽ⁿ⁾‖^k`, and `log⁺` is monotone with
`log⁺ (t^k) = k · log⁺ t`. -/
theorem posLogSprod_le_birkhoffSum (A : X → Matrix (Fin d) (Fin d) ℝ) (k n : ℕ) (x : X) :
    Real.posLog (sprod A T k n x)
      ≤ (k : ℝ) * birkhoffSum T (fun y => Real.posLog ‖A y‖) n x := by
  -- `sprod_k ≤ ‖A⁽ⁿ⁾‖^k`.
  have hle : sprod A T k n x ≤ ‖cocycle A T n x‖ ^ k := by
    rw [sprod]
    calc ∏ i ∈ Finset.range k,
          (Matrix.toEuclideanLin (cocycle A T n x)).singularValues i
        ≤ ∏ _i ∈ Finset.range k, ‖cocycle A T n x‖ :=
          Finset.prod_le_prod₀
            (fun i _ => (Matrix.toEuclideanLin (cocycle A T n x)).singularValues_nonneg i)
            (fun i _ => sigma_le_opNorm _ i)
      _ = ‖cocycle A T n x‖ ^ k := by rw [Finset.prod_const, Finset.card_range]
  -- `log⁺ sprod_k ≤ log⁺ (‖A⁽ⁿ⁾‖^k) = k · log⁺‖A⁽ⁿ⁾‖`.
  calc Real.posLog (sprod A T k n x)
      ≤ Real.posLog (‖cocycle A T n x‖ ^ k) :=
        Real.posLog_le_posLog (neg_one_lt_zero.le.trans (sprod_nonneg A k n x)) hle
    _ = (k : ℝ) * Real.posLog ‖cocycle A T n x‖ := Real.posLog_pow k _
    _ ≤ (k : ℝ) * birkhoffSum T (fun y => Real.posLog ‖A y‖) n x :=
        mul_le_mul_of_nonneg_left (posLogNorm_cocycle_le_birkhoffSum A n x) (Nat.cast_nonneg k)

/-- Each level `log⁺ sprod_k` is integrable: `0 ≤ log⁺ sprod_k ≤ k · birkhoffSum (log⁺‖A‖) n`. -/
theorem integrable_posLogSprod (hT : MeasurePreserving T μ μ)
    {A : X → Matrix (Fin d) (Fin d) ℝ} (hAmeas : Measurable A) (hTmeas : Measurable T)
    (hint : IntegrableLogNorm A μ) (k n : ℕ) :
    Integrable (fun x => Real.posLog (sprod A T k n x)) μ := by
  have hB_int : Integrable
      (fun x => (k : ℝ) * birkhoffSum T (fun y => Real.posLog ‖A y‖) n x) μ :=
    (integrable_birkhoffSum (n := n) hT hint).const_mul _
  have hmeas : AEStronglyMeasurable (fun x => Real.posLog (sprod A T k n x)) μ :=
    (measurable_posLog.comp (measurable_sprod hAmeas hTmeas k n)).aestronglyMeasurable
  refine Integrable.mono' hB_int hmeas (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg Real.posLog_nonneg]
  exact posLogSprod_le_birkhoffSum A k n x

/-- The normalized integrals of `log⁺ sprod_k ≥ 0` are bounded below. -/
theorem bddBelow_posLogSprod (A : X → Matrix (Fin d) (Fin d) ℝ) (k : ℕ) :
    BddBelow (Set.range fun n : ℕ =>
      (∫ x, Real.posLog (sprod A T k (n + 1) x) ∂μ) / (n + 1)) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨n, rfl⟩
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  exact div_nonneg (integral_nonneg fun x => Real.posLog_nonneg) hpos.le

/-- The forward top-`k` volume value `Γ_k⁺`. For an ergodic measure-preserving `T` and a
possibly singular measurable generator with `log⁺‖A‖ ∈ L¹`, the normalized positive-part log
volumes `(1/n) log⁺ sprod_k(x)` converge `μ`-a.e. to a constant `Γ_k⁺`. -/
theorem tendsto_top_posLogSprod [IsProbabilityMeasure μ] (hT : Ergodic T μ)
    {A : X → Matrix (Fin d) (Fin d) ℝ} (hAmeas : Measurable A) (hint : IntegrableLogNorm A μ)
    (k : ℕ) :
    ∃ gam : ℝ, ∀ᵐ x ∂μ,
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * Real.posLog (sprod A T k n x)) atTop (𝓝 gam) := by
  have hmp : MeasurePreserving T μ μ := hT.toMeasurePreserving
  have hTmeas : Measurable T := hmp.measurable
  exact tendsto_kingman_ergodic hT (isSubadditiveCocycle_posLogSprod A k)
    (fun n => integrable_posLogSprod hmp hAmeas hTmeas hint k n)
    (bddBelow_posLogSprod A k)

/-- Top-`k` volume upper bound for a singular cocycle. For an ergodic measure-preserving `T` and
a possibly singular measurable generator with `log⁺‖A‖ ∈ L¹`, there is a constant `Γ_k⁺` such
that for `μ`-a.e. `x`

`limsup (fun n => ((1/n) log sprod_k(x) : EReal)) ≤ Γ_k⁺`,

i.e. the top-`k` volume growth rate is bounded above by the forward top-`k` value. The `limsup`
is taken in `EReal` so that the statement covers the case where the volume collapses
(`sprod_k → 0`, growth `→ −∞`). -/
theorem limsup_logSprod_le_top [IsProbabilityMeasure μ] (hT : Ergodic T μ)
    {A : X → Matrix (Fin d) (Fin d) ℝ} (hAmeas : Measurable A) (hint : IntegrableLogNorm A μ)
    (k : ℕ) :
    ∃ gam : ℝ, ∀ᵐ x ∂μ,
      Filter.limsup
        (fun n : ℕ => (((n : ℝ)⁻¹ * Real.log (sprod A T k n x) : ℝ) : EReal)) atTop
        ≤ (gam : EReal) := by
  obtain ⟨gam, hgam⟩ := tendsto_top_posLogSprod hT hAmeas hint k
  refine ⟨gam, ?_⟩
  filter_upwards [hgam] with x hx
  refine ereal_limsup_le_of_tendsto_dom hx (fun n => ?_)
  rcases Nat.eq_zero_or_pos n with hn | hn
  · simp [hn]
  · exact mul_le_mul_of_nonneg_left (log_le_posLog _) (by positivity)

/-! ### `EReal`-limit packaging and the exact `limsup` of the log-norm

The results above bound `limsup (1/n) log‖A⁽ⁿ⁾‖ ≤ λ₁⁺` in `EReal`. The `log⁺` sequence has an
`ℝ`-limit (`tendsto_top_posLogNorm`), so its `EReal`-coercion also converges
(`tendsto_top_posLogNorm_ereal`), and its `EReal`-`limsup` and `liminf` both equal `λ₁⁺`
(`limsup_eq_liminf_posLogNorm`). The sharper statement `limsup_logNorm_eq_top_of_pos` shows that,
when the forward top value `λ₁⁺` is strictly positive, the `limsup` of `(1/n) log‖A⁽ⁿ⁾‖`
(not `log⁺`) is exactly `λ₁⁺`. For a singular cocycle `(1/n) log‖A⁽ⁿ⁾‖` need not converge (the
liminf may be strictly below the limsup, even `−∞`), and in the contracting case `λ₁⁺ = 0` the
equality of the `limsup` with `λ₁⁺` can fail. -/

/-- When `log t` is already non-negative, its positive part is itself:
`log⁺ t = log t`. From `Real.posLog_apply` and `max_eq_right`. -/
private theorem posLog_eq_log_of_log_nonneg {t : ℝ} (h : 0 ≤ Real.log t) :
    Real.posLog t = Real.log t := by
  rw [Real.posLog_apply, max_eq_right h]

/-- `EReal`-valued limit of the normalized `log⁺`-norms. Lifts the `ℝ`-limit
`tendsto_top_posLogNorm` through the embedding `ℝ ↪ EReal` (`continuous_coe_real_ereal`): the
`EReal`-coerced sequence `((1/n) log⁺‖A⁽ⁿ⁾‖ : EReal)` converges `μ`-a.e. to `(λ₁⁺ : EReal)`. -/
theorem tendsto_top_posLogNorm_ereal [IsProbabilityMeasure μ] (hT : Ergodic T μ)
    {A : X → Matrix (Fin d) (Fin d) ℝ} (hAmeas : Measurable A) (hint : IntegrableLogNorm A μ) :
    ∃ lam : ℝ, ∀ᵐ x ∂μ,
      Tendsto (fun n : ℕ => (((n : ℝ)⁻¹ * Real.posLog ‖cocycle A T n x‖ : ℝ) : EReal)) atTop
        (𝓝 (lam : EReal)) := by
  obtain ⟨lam, hlam⟩ := tendsto_top_posLogNorm hT hAmeas hint
  refine ⟨lam, ?_⟩
  filter_upwards [hlam] with x hx
  exact (continuous_coe_real_ereal.tendsto _).comp hx

/-- The `limsup` and `liminf` of the `EReal`-valued sequence `(1/n) log⁺‖A⁽ⁿ⁾‖` both equal `λ₁⁺`,
since the sequence converges (`tendsto_top_posLogNorm_ereal`). -/
theorem limsup_eq_liminf_posLogNorm [IsProbabilityMeasure μ] (hT : Ergodic T μ)
    {A : X → Matrix (Fin d) (Fin d) ℝ} (hAmeas : Measurable A) (hint : IntegrableLogNorm A μ) :
    ∃ lam : ℝ, ∀ᵐ x ∂μ,
      Filter.limsup
          (fun n : ℕ => (((n : ℝ)⁻¹ * Real.posLog ‖cocycle A T n x‖ : ℝ) : EReal)) atTop
          = (lam : EReal)
      ∧ Filter.liminf
          (fun n : ℕ => (((n : ℝ)⁻¹ * Real.posLog ‖cocycle A T n x‖ : ℝ) : EReal)) atTop
          = (lam : EReal) := by
  obtain ⟨lam, hlam⟩ := tendsto_top_posLogNorm_ereal hT hAmeas hint
  refine ⟨lam, ?_⟩
  filter_upwards [hlam] with x hx
  exact ⟨hx.limsup_eq, hx.liminf_eq⟩

/-- The forward top value `λ₁⁺` and the exact `limsup` of the log-norm growth when it is
positive. For an ergodic measure-preserving `T` and a possibly singular measurable generator
with `log⁺‖A‖ ∈ L¹`, there is a constant `λ₁⁺` that is the `μ`-a.e. limit of the normalized
positive-part log-norms `(1/n) log⁺‖A⁽ⁿ⁾‖`, and such that, whenever `λ₁⁺ > 0`, for `μ`-a.e. `x`

`limsup (fun n => ((1/n) log‖A⁽ⁿ⁾(x)‖ : EReal)) = λ₁⁺`.

This sharpens `limsup_logNorm_le_top` from `≤` to `=`. The `≤` half is as in
`limsup_logNorm_le_top` (`ereal_limsup_le_of_tendsto_dom`). For the `≥` half: on the a.e. set
where `(1/n) log⁺‖A⁽ⁿ⁾‖ → λ₁⁺ > 0`, the sequence is eventually positive, forcing
`log⁺‖A⁽ⁿ⁾‖ > 0`, hence `log‖A⁽ⁿ⁾‖ > 0` and so `log⁺‖A⁽ⁿ⁾‖ = log‖A⁽ⁿ⁾‖`
(`posLog_eq_log_of_log_nonneg`); the two `EReal` sequences are thus eventually equal, so their
`limsup`s agree (`Filter.limsup_congr`), and the latter equals `λ₁⁺` (`limsup_eq_liminf_posLogNorm`
/ `tendsto_top_posLogNorm_ereal`). The positivity hypothesis is needed: in the contracting
case `λ₁⁺ = 0` the `log`-growth may tend to `−∞`, so its `limsup` can be strictly below `λ₁⁺`. -/
theorem limsup_logNorm_eq_top_of_pos [IsProbabilityMeasure μ] (hT : Ergodic T μ)
    {A : X → Matrix (Fin d) (Fin d) ℝ} (hAmeas : Measurable A) (hint : IntegrableLogNorm A μ) :
    ∃ lam : ℝ,
      (∀ᵐ x ∂μ, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * Real.posLog ‖cocycle A T n x‖) atTop (𝓝 lam)) ∧
      (0 < lam → ∀ᵐ x ∂μ,
        Filter.limsup
          (fun n : ℕ => (((n : ℝ)⁻¹ * Real.log ‖cocycle A T n x‖ : ℝ) : EReal)) atTop
          = (lam : EReal)) := by
  obtain ⟨lam, hlam⟩ := tendsto_top_posLogNorm hT hAmeas hint
  refine ⟨lam, hlam, fun hpos => ?_⟩
  filter_upwards [hlam] with x hx
  -- the `EReal`-coerced `log⁺` sequence; its `limsup` is `(lam : EReal)`.
  have hxE : Tendsto (fun n : ℕ => (((n : ℝ)⁻¹ * Real.posLog ‖cocycle A T n x‖ : ℝ) : EReal))
      atTop (𝓝 (lam : EReal)) := (continuous_coe_real_ereal.tendsto _).comp hx
  have hlamLimsup :
      Filter.limsup
        (fun n : ℕ => (((n : ℝ)⁻¹ * Real.posLog ‖cocycle A T n x‖ : ℝ) : EReal)) atTop
        = (lam : EReal) := hxE.limsup_eq
  refine le_antisymm ?_ ?_
  · -- `≤`: `limsup (log) ≤ limsup (log⁺) = lam` (body of `limsup_logNorm_le_top`).
    rw [← hlamLimsup]
    refine Filter.limsup_le_limsup (Filter.Eventually.of_forall fun n => ?_)
    refine EReal.coe_le_coe_iff.2 ?_
    rcases Nat.eq_zero_or_pos n with hn | hn
    · simp [hn]
    · exact mul_le_mul_of_nonneg_left (log_le_posLog _) (by positivity)
  · -- `≥`: the two `EReal` sequences are eventually equal, so their `limsup`s agree `= lam`.
    -- Step 1: eventually `(1/n) log⁺‖A⁽ⁿ⁾‖ > 0`, since the real limit `lam > 0`.
    have hev_pos : ∀ᶠ n : ℕ in atTop,
        0 < (n : ℝ)⁻¹ * Real.posLog ‖cocycle A T n x‖ :=
      hx.eventually (eventually_gt_nhds hpos)
    -- Step 2: from positivity of the normalized term, deduce `log⁺‖A⁽ⁿ⁾‖ = log‖A⁽ⁿ⁾‖`.
    have hev_eq : ∀ᶠ n : ℕ in atTop,
        (((n : ℝ)⁻¹ * Real.log ‖cocycle A T n x‖ : ℝ) : EReal)
          = (((n : ℝ)⁻¹ * Real.posLog ‖cocycle A T n x‖ : ℝ) : EReal) := by
      filter_upwards [hev_pos, eventually_gt_atTop 0] with n hn hn0
      have hninv : (0 : ℝ) < (n : ℝ)⁻¹ := by positivity
      -- `0 < (1/n) log⁺‖A⁽ⁿ⁾‖` and `0 < 1/n` give `0 < log⁺‖A⁽ⁿ⁾‖`.
      have hposLog_pos : 0 < Real.posLog ‖cocycle A T n x‖ :=
        (mul_pos_iff_of_pos_left hninv).1 hn
      -- `0 < max 0 (log ‖…‖)` forces `0 < log ‖…‖` (else the max is `0`).
      have hlog_pos : 0 < Real.log ‖cocycle A T n x‖ := by
        rw [Real.posLog_apply] at hposLog_pos
        rcases max_cases (0 : ℝ) (Real.log ‖cocycle A T n x‖) with ⟨he, _⟩ | ⟨he, _⟩
        · rw [he] at hposLog_pos; exact absurd hposLog_pos (lt_irrefl 0)
        · rwa [he] at hposLog_pos
      rw [posLog_eq_log_of_log_nonneg hlog_pos.le]
    -- Step 3: equal eventually ⟹ equal `limsup`; the `log⁺`-limsup is `lam`.
    refine le_of_eq ?_
    calc (lam : EReal)
        = Filter.limsup
            (fun n : ℕ => (((n : ℝ)⁻¹ * Real.posLog ‖cocycle A T n x‖ : ℝ) : EReal)) atTop :=
          hlamLimsup.symm
      _ = Filter.limsup
            (fun n : ℕ => (((n : ℝ)⁻¹ * Real.log ‖cocycle A T n x‖ : ℝ) : EReal)) atTop :=
          (Filter.limsup_congr hev_eq).symm

/-! ### Top-`k` analogues: `EReal`-limit packaging and exact `limsup` of `log sprod_k` -/

/-- `EReal`-valued limit of the normalized `log⁺ sprod_k`. Top-`k` analogue of
`tendsto_top_posLogNorm_ereal`: lifts the `ℝ`-limit `tendsto_top_posLogSprod` through
`continuous_coe_real_ereal`, so `((1/n) log⁺ sprod_k(x) : EReal)` converges `μ`-a.e. to
`(Γ_k⁺ : EReal)`. -/
theorem tendsto_top_posLogSprod_ereal [IsProbabilityMeasure μ] (hT : Ergodic T μ)
    {A : X → Matrix (Fin d) (Fin d) ℝ} (hAmeas : Measurable A) (hint : IntegrableLogNorm A μ)
    (k : ℕ) :
    ∃ gam : ℝ, ∀ᵐ x ∂μ,
      Tendsto (fun n : ℕ => (((n : ℝ)⁻¹ * Real.posLog (sprod A T k n x) : ℝ) : EReal)) atTop
        (𝓝 (gam : EReal)) := by
  obtain ⟨gam, hgam⟩ := tendsto_top_posLogSprod hT hAmeas hint k
  refine ⟨gam, ?_⟩
  filter_upwards [hgam] with x hx
  exact (continuous_coe_real_ereal.tendsto _).comp hx

/-- The forward top-`k` value `Γ_k⁺` and the exact `limsup` of the top-`k` log-volume growth
when it is positive. Top-`k` analogue of `limsup_logNorm_eq_top_of_pos`. For an ergodic
measure-preserving `T` and a possibly singular measurable generator with `log⁺‖A‖ ∈ L¹`, there
is a constant `Γ_k⁺` that is the `μ`-a.e. limit of the normalized positive-part log-volumes
`(1/n) log⁺ sprod_k`, and such that, whenever `Γ_k⁺ > 0`, for `μ`-a.e. `x`

`limsup (fun n => ((1/n) log sprod_k(x) : EReal)) = Γ_k⁺`.

This sharpens `limsup_logSprod_le_top` from `≤` to `=`. The `≤` half is as in
`limsup_logSprod_le_top`; the `≥` half uses that on the a.e. set where `(1/n) log⁺ sprod_k →
Γ_k⁺ > 0`, the sequence is eventually positive, forcing `log⁺ sprod_k > 0`, hence `log sprod_k > 0`
and `log⁺ sprod_k = log sprod_k` (`posLog_eq_log_of_log_nonneg`); the two `EReal` sequences are
eventually equal so their `limsup`s agree (`Filter.limsup_congr`). The positivity hypothesis is
needed: the equality can fail in the contracting case `Γ_k⁺ = 0`. -/
theorem limsup_logSprod_eq_top_of_pos [IsProbabilityMeasure μ] (hT : Ergodic T μ)
    {A : X → Matrix (Fin d) (Fin d) ℝ} (hAmeas : Measurable A) (hint : IntegrableLogNorm A μ)
    (k : ℕ) :
    ∃ gam : ℝ,
      (∀ᵐ x ∂μ, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * Real.posLog (sprod A T k n x)) atTop
        (𝓝 gam)) ∧
      (0 < gam → ∀ᵐ x ∂μ,
        Filter.limsup
          (fun n : ℕ => (((n : ℝ)⁻¹ * Real.log (sprod A T k n x) : ℝ) : EReal)) atTop
          = (gam : EReal)) := by
  obtain ⟨gam, hgam⟩ := tendsto_top_posLogSprod hT hAmeas hint k
  refine ⟨gam, hgam, fun hpos => ?_⟩
  filter_upwards [hgam] with x hx
  have hxE : Tendsto (fun n : ℕ => (((n : ℝ)⁻¹ * Real.posLog (sprod A T k n x) : ℝ) : EReal))
      atTop (𝓝 (gam : EReal)) := (continuous_coe_real_ereal.tendsto _).comp hx
  have hgamLimsup :
      Filter.limsup
        (fun n : ℕ => (((n : ℝ)⁻¹ * Real.posLog (sprod A T k n x) : ℝ) : EReal)) atTop
        = (gam : EReal) := hxE.limsup_eq
  refine le_antisymm ?_ ?_
  · -- `≤`: `limsup (log) ≤ limsup (log⁺) = gam` (body of `limsup_logSprod_le_top`).
    rw [← hgamLimsup]
    refine Filter.limsup_le_limsup (Filter.Eventually.of_forall fun n => ?_)
    refine EReal.coe_le_coe_iff.2 ?_
    rcases Nat.eq_zero_or_pos n with hn | hn
    · simp [hn]
    · exact mul_le_mul_of_nonneg_left (log_le_posLog _) (by positivity)
  · -- `≥`: the two `EReal` sequences are eventually equal, so their `limsup`s agree `= gam`.
    have hev_pos : ∀ᶠ n : ℕ in atTop,
        0 < (n : ℝ)⁻¹ * Real.posLog (sprod A T k n x) :=
      hx.eventually (eventually_gt_nhds hpos)
    have hev_eq : ∀ᶠ n : ℕ in atTop,
        (((n : ℝ)⁻¹ * Real.log (sprod A T k n x) : ℝ) : EReal)
          = (((n : ℝ)⁻¹ * Real.posLog (sprod A T k n x) : ℝ) : EReal) := by
      filter_upwards [hev_pos, eventually_gt_atTop 0] with n hn _
      have hninv : (0 : ℝ) < (n : ℝ)⁻¹ := by positivity
      have hposLog_pos : 0 < Real.posLog (sprod A T k n x) :=
        (mul_pos_iff_of_pos_left hninv).1 hn
      have hlog_pos : 0 < Real.log (sprod A T k n x) := by
        rw [Real.posLog_apply] at hposLog_pos
        rcases max_cases (0 : ℝ) (Real.log (sprod A T k n x)) with ⟨he, _⟩ | ⟨he, _⟩
        · rw [he] at hposLog_pos; exact absurd hposLog_pos (lt_irrefl 0)
        · rwa [he] at hposLog_pos
      rw [posLog_eq_log_of_log_nonneg hlog_pos.le]
    refine le_of_eq ?_
    calc (gam : EReal)
        = Filter.limsup
            (fun n : ℕ => (((n : ℝ)⁻¹ * Real.posLog (sprod A T k n x) : ℝ) : EReal)) atTop :=
          hgamLimsup.symm
      _ = Filter.limsup
            (fun n : ℕ => (((n : ℝ)⁻¹ * Real.log (sprod A T k n x) : ℝ) : EReal)) atTop :=
          (Filter.limsup_congr hev_eq).symm

end ErgodicTheory
