/-
Copyright (c) 2026 Marcel Morgenstern. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcel Morgenstern
-/
module

public import ErgodicTheory.Smooth.DerivativeCocycle
public import ErgodicTheory.Lyapunov.Extensions.DetIdentity

/-!
# Expanding maps and the Rokhlin/Pesin right-hand-side identity

For a differentiable self-map `T : E → E` of `E := EuclideanSpace ℝ (Fin d)` we call `T`
*uniformly expanding* when there is an expansion constant `K > 1` with
`K · ‖v‖ ≤ ‖Dₓ T v‖` for every base point `x` and every tangent vector `v`. By the chain rule
this expansion compounds along the orbit: the derivative of the `n`-th iterate satisfies
`Kⁿ · ‖v‖ ≤ ‖D(T^[n]) v‖`, and every singular value of the cocycle iterate is at least `Kⁿ`.

The exponent results are stated for an arbitrary measurable matrix cocycle `A` over an ergodic
system that expands every vector by `K > 1` at `μ`-almost every point. This covers piecewise
differentiable maps, for which `A` is a matrix field agreeing with the derivative off a null set.
Every Lyapunov exponent of such a cocycle is at least `log K > 0`. When all Lyapunov exponents are
positive, the sum of the positive exponents `∑λ⁺` (the right-hand side of the Pesin and
Margulis–Ruelle formulas) coincides with the sum of all exponents, which by the trace–determinant
identity equals `∫ log|det A| dμ` (the right-hand side of Rokhlin's formula, the integrated volume
distortion, when `A` is the derivative). This identity needs no stable or unstable foliation.

## Main results

* `ErgodicTheory.cocycle_expanding_bound` — the compounded bound `Kⁿ‖v‖ ≤ ‖D(T^[n]) v‖`.
* `ErgodicTheory.expanding_pow_le_singularValues` — `Kⁿ ≤ σᵢ(A⁽ⁿ⁾)` for every `i < d`.
* `ErgodicTheory.cocycle_expanding_bound_of_forall_iterate` — the compounded bound for a matrix
  cocycle expanding along an orbit.
* `ErgodicTheory.log_le_exponents_of_expanding` — every Lyapunov exponent is `≥ log K`.
* `ErgodicTheory.exponents_pos_of_expanding` — every Lyapunov exponent is strictly positive.
* `ErgodicTheory.sumPosExp_eq_sumAllExp_of_expanding` — for an expanding cocycle `∑λ⁺ = ∑λ`.
* `ErgodicTheory.sumPosExp_eq_integral_log_abs_det_of_expanding` — `∑λ⁺ = ∫ log|det A| dμ`.

## References

* D. Ruelle, *Ergodic theory of differentiable dynamical systems*,
  Publ. Math. IHÉS **50** (1979), 27–58.
* M. Viana, *Lectures on Lyapunov Exponents*, Cambridge Studies in Adv. Math. **145** (2014).
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator

namespace ErgodicTheory

variable {d : ℕ} [NeZero d]

omit [NeZero d] in
/-- **The compounded expansion bound.** For a differentiable uniformly expanding map with
expansion constant `K`, the derivative of the `n`-th iterate stretches every vector by at least
`Kⁿ`: `Kⁿ · ‖v‖ ≤ ‖D(T^[n]) v‖`. Proved by induction on `n`, using the chain rule
`D(T^[n+1]) x = D(T^[n]) (T x) ∘ Dₓ T` to peel off one expanding factor at each step. -/
theorem cocycle_expanding_bound
    {T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hdiff : Differentiable ℝ T)
    {K : ℝ} (hK : 1 < K) (hexp : ∀ x v, K * ‖v‖ ≤ ‖fderiv ℝ T x v‖)
    (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) (v : EuclideanSpace ℝ (Fin d)) :
    K ^ n * ‖v‖ ≤ ‖fderiv ℝ (T^[n]) x v‖ := by
  have hKnn : (0 : ℝ) ≤ K := le_of_lt (lt_trans one_pos hK)
  induction n generalizing x v with
  | zero =>
    simp only [pow_zero, one_mul, Function.iterate_zero, fderiv_id]
    rw [ContinuousLinearMap.id_apply]
  | succ n ih =>
    -- `T^[n+1] = T^[n] ∘ T`, so `D(T^[n+1]) x = D(T^[n]) (T x) ∘ Dₓ T`.
    rw [Function.iterate_succ, fderiv_comp x (hdiff.iterate n (T x)) (hdiff x),
      ContinuousLinearMap.comp_apply]
    -- `Kⁿ⁺¹ ‖v‖ = Kⁿ · (K‖v‖) ≤ Kⁿ · ‖Dₓ T v‖ ≤ ‖D(T^[n]) (T x) (Dₓ T v)‖`.
    calc K ^ (n + 1) * ‖v‖
        = K ^ n * (K * ‖v‖) := by ring
      _ ≤ K ^ n * ‖fderiv ℝ T x v‖ := by
          gcongr
          exact hexp x v
      _ ≤ ‖fderiv ℝ (T^[n]) (T x) (fderiv ℝ T x v)‖ := ih (T x) (fderiv ℝ T x v)

omit [NeZero d] in
/-- **Compounded expansion in cocycle form.** The matrix cocycle iterate
`toEuclideanCLM (cocycle (derivativeCocycle T) T n x)` stretches every vector by at least `Kⁿ`.
This is `cocycle_expanding_bound` transported through the chain-rule cocycle identity
`chainRule_cocycle`. -/
theorem cocycle_expanding_bound_clm
    {T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hdiff : Differentiable ℝ T)
    {K : ℝ} (hK : 1 < K) (hexp : ∀ x v, K * ‖v‖ ≤ ‖fderiv ℝ T x v‖)
    (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) (v : EuclideanSpace ℝ (Fin d)) :
    K ^ n * ‖v‖
      ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (cocycle (derivativeCocycle T) T n x) v‖ := by
  rw [chainRule_cocycle hdiff n x]
  exact cocycle_expanding_bound hdiff hK hexp n x v

/-! ## A uniform lower bound on the norm implies a lower bound on all singular values -/

omit [NeZero d] in
/-- A uniform lower bound on the stretching of a linear endomorphism of `EuclideanSpace ℝ (Fin d)`
forces every one of its `d` singular values to be at least that bound: if `c · ‖v‖ ≤ ‖f v‖` for
every `v`, then `c ≤ σᵢ(f)` for each `i < d`. The proof evaluates `f` on the (unit-norm) right
singular vector `uᵢ`, where `σᵢ(f) = ‖f uᵢ‖ ≥ c · ‖uᵢ‖ = c`. -/
theorem le_singularValues_of_forall_le
    {f : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)} {c : ℝ}
    (hf : ∀ v, c * ‖v‖ ≤ ‖f v‖) {i : ℕ} (hi : i < d) :
    c ≤ f.singularValues i := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  set u := f.isSymmetric_adjoint_comp_self.eigenvectorBasis hfin with hu
  -- `σᵢ(f) = ‖f uᵢ‖`, for the orthonormal eigenvector `uᵢ` of `adjoint f ∘ₗ f`.
  have hσ : f.singularValues i = ‖f (u ⟨i, hi⟩)‖ := by
    have h := f.norm_apply_eigenvectorBasis_eq_singularValues hfin ⟨i, hi⟩
    rw [← hu] at h
    exact h.symm
  have hu1 : ‖u ⟨i, hi⟩‖ = 1 := u.orthonormal.1 _
  have hle := hf (u ⟨i, hi⟩)
  rw [hu1, mul_one] at hle
  rw [hσ]; exact hle

omit [NeZero d] in
/-- **Every singular value is at least `Kⁿ`.** For a differentiable uniformly expanding map with
constant `K`, every singular value of the cocycle iterate `A⁽ⁿ⁾ = cocycle (derivativeCocycle T) T n`
is at least `Kⁿ` (for `i < d`). Combines `cocycle_expanding_bound_clm` (the uniform stretching
bound) with `le_singularValues_of_forall_le`, identifying `toEuclideanCLM` with `toEuclideanLin`. -/
theorem expanding_pow_le_singularValues
    {T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hdiff : Differentiable ℝ T)
    {K : ℝ} (hK : 1 < K) (hexp : ∀ x v, K * ‖v‖ ≤ ‖fderiv ℝ T x v‖)
    (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) {i : ℕ} (hi : i < d) :
    K ^ n ≤ (Matrix.toEuclideanLin (cocycle (derivativeCocycle T) T n x)).singularValues i := by
  refine le_singularValues_of_forall_le (f := Matrix.toEuclideanLin
    (cocycle (derivativeCocycle T) T n x)) (c := K ^ n) (fun v => ?_) hi
  -- `toEuclideanLin M v = toEuclideanCLM M v`, so the compounded bound applies.
  have hcoe : (Matrix.toEuclideanLin (cocycle (derivativeCocycle T) T n x)) v
      = Matrix.toEuclideanCLM (𝕜 := ℝ) (cocycle (derivativeCocycle T) T n x) v := by
    rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]; rfl
  rw [hcoe]
  exact cocycle_expanding_bound_clm hdiff hK hexp n x v

/-! ## Every Lyapunov exponent is at least `log K`, hence positive

The results of this section hold for an arbitrary measurable matrix cocycle `A` over an ergodic
system `(X, T, μ)` that expands every vector by a factor `K > 1` at `μ`-almost every point. No
differentiability is assumed: for a self-map of `EuclideanSpace ℝ (Fin d)`, `A` may be any matrix
field agreeing with the derivative on a set of full measure, so that `T` may be only piecewise
differentiable (the derivative matrix itself is `derivativeCocycle T`). -/

section Exponents

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {T : X → X}
    {A : X → Matrix (Fin d) (Fin d) ℝ}

omit [NeZero d] [MeasurableSpace X] in
/-- **Compounded expansion along an orbit.** If the matrices `A (T^[k] x)` all stretch every vector
by at least `K ≥ 0`, then the cocycle iterate `A⁽ⁿ⁾(x) = A(T^[n-1] x) ⋯ A(x)` stretches every vector
by at least `Kⁿ`. -/
theorem cocycle_expanding_bound_of_forall_iterate {K : ℝ} (hK : 0 ≤ K) {x : X}
    (hx : ∀ k v, K * ‖v‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A (T^[k] x)) v‖)
    (n : ℕ) (v : EuclideanSpace ℝ (Fin d)) :
    K ^ n * ‖v‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (cocycle A T n x) v‖ := by
  induction n generalizing x v with
  | zero => simp
  | succ n ih =>
    rw [cocycle_succ, map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    have h0 : K * ‖v‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A x) v‖ := by
      simpa using hx 0 v
    have hshift : ∀ k w, K * ‖w‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A (T^[k] (T x))) w‖ :=
      fun k w => by simpa only [Function.iterate_succ_apply] using hx (k + 1) w
    calc K ^ (n + 1) * ‖v‖
        = K ^ n * (K * ‖v‖) := by ring
      _ ≤ K ^ n * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A x) v‖ := by gcongr
      _ ≤ _ := ih hshift _

omit [NeZero d] in
/-- A property holding `μ`-almost everywhere holds along the whole forward orbit of `μ`-almost
every point, for a measure-preserving `T`. -/
theorem ae_forall_iterate_of_ae (hT : MeasurePreserving T μ μ) {p : X → Prop}
    (h : ∀ᵐ x ∂μ, p x) : ∀ᵐ x ∂μ, ∀ k, p (T^[k] x) :=
  ae_all_iff.2 fun k => (hT.iterate k).quasiMeasurePreserving.ae h

variable [IsProbabilityMeasure μ] (hT : Ergodic T μ) (hA : ∀ x, (A x).det ≠ 0)
    (hAm : Measurable A) (hint : IntegrableLogNorm A μ)
    (hint' : IntegrableLogNorm (fun x => (A x)⁻¹) μ)

include hA hint hint' in
/-- **Every Lyapunov exponent is at least `log K`.** Let `A` be a measurable, log-integrable,
invertible matrix cocycle over an ergodic system such that, at `μ`-almost every point, `A x`
stretches every vector by at least `K > 1`. Then each Lyapunov exponent of `A` is at least `log K`.
The per-index σ-limit `(1/n) log σᵢ(A⁽ⁿ⁾) → exponents i` holds `μ`-a.e.
(`exponents_tendsto_log_singularValue`); at a point whose whole orbit is expanding, the pre-limit
terms are `≥ (1/n) log Kⁿ = log K` (`cocycle_expanding_bound_of_forall_iterate`,
`le_singularValues_of_forall_le`), so the limit inherits the bound. -/
theorem log_le_exponents_of_expanding {K : ℝ} (hK : 1 < K)
    (hexp : ∀ᵐ x ∂μ, ∀ v, K * ‖v‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A x) v‖) (i : Fin d) :
    Real.log K ≤ exponents hT hA hAm hint hint' i := by
  have hKpos : (0 : ℝ) < K := lt_trans one_pos hK
  obtain ⟨x, hx, hxexp⟩ := ((exponents_tendsto_log_singularValue hT hA hAm hint hint' i).and
    (ae_forall_iterate_of_ae hT.toMeasurePreserving hexp)).exists
  refine ge_of_tendsto hx ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hn
  have hbound : K ^ n
      ≤ (Matrix.toEuclideanLin (cocycle A T n x)).singularValues i := by
    refine le_singularValues_of_forall_le (f := Matrix.toEuclideanLin (cocycle A T n x))
      (c := K ^ n) (fun v => ?_) i.isLt
    have hcoe : (Matrix.toEuclideanLin (cocycle A T n x)) v
        = Matrix.toEuclideanCLM (𝕜 := ℝ) (cocycle A T n x) v := by
      rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]; rfl
    rw [hcoe]
    exact cocycle_expanding_bound_of_forall_iterate hKpos.le hxexp n v
  have hlog : Real.log (K ^ n)
      ≤ Real.log ((Matrix.toEuclideanLin (cocycle A T n x)).singularValues i) :=
    Real.log_le_log (by positivity) hbound
  rw [Real.log_pow] at hlog
  rw [inv_mul_eq_div, le_div_iff₀ hnpos]
  linarith

include hA hint hint' in
/-- **Every Lyapunov exponent of an expanding cocycle is strictly positive.** Since each exponent
is at least `log K` and `K > 1` gives `log K > 0`, every exponent is positive. -/
theorem exponents_pos_of_expanding {K : ℝ} (hK : 1 < K)
    (hexp : ∀ᵐ x ∂μ, ∀ v, K * ‖v‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A x) v‖) (i : Fin d) :
    0 < exponents hT hA hAm hint hint' i :=
  lt_of_lt_of_le (Real.log_pos hK) (log_le_exponents_of_expanding hT hA hAm hint hint' hK hexp i)

include hA hint hint' in
/-- **For an expanding cocycle, the positive-exponent sum is the full exponent sum.** Every
Lyapunov exponent is strictly positive (`exponents_pos_of_expanding`), so this is the
specialization of `sumPosExp_eq_sumAllExp_of_nonneg`. -/
theorem sumPosExp_eq_sumAllExp_of_expanding {K : ℝ} (hK : 1 < K)
    (hexp : ∀ᵐ x ∂μ, ∀ v, K * ‖v‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A x) v‖) :
    sumPosExp hT hA hAm hint hint' = sumAllExp hT hA hAm hint hint' :=
  sumPosExp_eq_sumAllExp_of_nonneg hT hA hAm hint hint'
    (fun i => (exponents_pos_of_expanding hT hA hAm hint hint' hK hexp i).le)

include hA hint hint' in
/-- **Pesin and Rokhlin right-hand sides agree for an expanding cocycle.** For a measurable,
log-integrable, invertible matrix cocycle `A` over an ergodic system that expands every vector by
`K > 1` at `μ`-almost every point, the sum of the positive Lyapunov exponents equals the integrated
log-determinant: `∑λ⁺ = ∫ log|det A| dμ`. For the derivative cocycle of a (piecewise)
differentiable map this is `∫ log|det Dₓ T| dμ`.

Since all exponents are positive, `∑λ⁺ = ∑λ` (`sumPosExp_eq_sumAllExp_of_expanding`), and the
trace–determinant identity `sumAllExp_eq_integral_log_abs_det` rewrites `∑λ` as `∫ log|det A|`. -/
theorem sumPosExp_eq_integral_log_abs_det_of_expanding {K : ℝ} (hK : 1 < K)
    (hexp : ∀ᵐ x ∂μ, ∀ v, K * ‖v‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A x) v‖) :
    sumPosExp hT hA hAm hint hint' = ∫ x, Real.log |(A x).det| ∂μ := by
  rw [sumPosExp_eq_sumAllExp_of_expanding hT hA hAm hint hint' hK hexp,
    sumAllExp_eq_integral_log_abs_det hT hA hAm hint hint']

end Exponents

end ErgodicTheory
