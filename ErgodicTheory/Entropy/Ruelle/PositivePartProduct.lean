/-
Copyright (c) 2026 Marcel Morgenstern. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcel Morgenstern
-/
module

public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog

/-!
# The positive-part singular-value product

The right-hand side `∑ λᵢ⁺` of the Margulis–Ruelle inequality is, at finite time `n`, the
logarithm of the positive-part singular-value product `∏ᵢ max(1, σᵢ)` of the cocycle iterate:
the local volume-expansion factor counting only the expanding directions. This file proves the
identity

```
∑ i, Real.posLog (σ i) = Real.log (∏ i, max 1 (σ i))
```

for the singular values of a linear map, in the abstract `LinearMap` form and in the
`Matrix.toEuclideanLin` form used for cocycles. It is used for the orbit growth rate
`ErgodicTheory.tendsto_log_matVolProd_cocycle` in the proof of the Margulis–Ruelle inequality
(`ErgodicTheory.Entropy.Ruelle.MargulisRuelleSharp`).

The key Mathlib input is `Real.posLog_eq_log_max_one : 0 ≤ x → log⁺ x = log (max 1 x)`, valid
because singular values are nonnegative (`LinearMap.singularValues_nonneg`), combined with
`Real.log_prod` (each factor `max 1 (σ i) ≥ 1 > 0`).

## Main results

* `ErgodicTheory.Entropy.sum_posLog_singularValues_eq_log_prod_max_one` — the abstract positive-part
  singular-value product identity for `LinearMap.singularValues`.
* `ErgodicTheory.Entropy.sum_posLog_singularValues_toEuclideanLin_eq` — its `Matrix.toEuclideanLin`
  specialization.

## References

* D. Ruelle, *An inequality for the entropy of differentiable maps*, Bol. Soc. Bras. Mat. **9**
  (1978) 83–87.
* M. Viana, *Lectures on Lyapunov Exponents*, Cambridge Studies in Adv. Math. **145** (2014).
-/

@[expose] public section

open Module

namespace ErgodicTheory.Entropy

/-! ## The positive-part singular-value product -/

section PosPart

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- **The positive-part singular-value product (abstract form).** For a linear map `f` between
finite-dimensional real inner product spaces and any finite index set of singular-value indices,
the sum of the positive-part logarithms `∑ i, log⁺ σᵢ(f)` equals the logarithm of the
*positive-part singular-value product* `∏ i, max 1 σᵢ(f)`.

This is the finite-`n` version of the right-hand side `Σ λᵢ⁺` of the Margulis–Ruelle
inequality: `∏ᵢ max(1, σᵢ)` is the local volume-expansion factor counting only the expanding
directions, and its log is the positive-part exponent sum. The proof rewrites each
`log⁺ σᵢ = log (max 1 σᵢ)` (valid since `σᵢ ≥ 0`, `Real.posLog_eq_log_max_one`) and pulls the sum
of logs through the product of the positive factors `max 1 σᵢ ≥ 1` (`Real.log_prod`). -/
theorem sum_posLog_singularValues_eq_log_prod_max_one (f : E →ₗ[ℝ] F) (s : Finset ℕ) :
    ∑ i ∈ s, Real.posLog (f.singularValues i)
      = Real.log (∏ i ∈ s, max 1 (f.singularValues i)) := by
  rw [Real.log_prod (fun i _ => by positivity)]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  exact Real.posLog_eq_log_max_one (f.singularValues_nonneg i)

end PosPart

/-- **The positive-part singular-value product (matrix / `toEuclideanLin` form).** The
specialization of `sum_posLog_singularValues_eq_log_prod_max_one` to the singular values of
`Matrix.toEuclideanLin M`, which is how the derivative cocycle accesses singular values
(`ErgodicTheory.sprod`, `ErgodicTheory/Lyapunov/OseledetsLimit/SingularValues.lean`). The sum of the
positive-part logarithms of the singular values of `M` equals the log of the positive-part
singular-value product `∏ i, max 1 σᵢ(M)`. -/
theorem sum_posLog_singularValues_toEuclideanLin_eq {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (s : Finset ℕ) :
    ∑ i ∈ s, Real.posLog ((Matrix.toEuclideanLin M).singularValues i)
      = Real.log (∏ i ∈ s, max 1 ((Matrix.toEuclideanLin M).singularValues i)) :=
  sum_posLog_singularValues_eq_log_prod_max_one (Matrix.toEuclideanLin M) s

end ErgodicTheory.Entropy
