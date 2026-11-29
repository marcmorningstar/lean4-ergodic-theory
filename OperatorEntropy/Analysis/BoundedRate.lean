/-
Copyright (c) 2026 Marcel Morgenstern. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcel Morgenstern
-/
module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Order.Filter.AtTopBot.Archimedean

/-!
# Bounded sequences have rate zero

If a nonnegative sequence `a : ℕ → ℝ` is bounded above by a fixed constant `C`, then the rate
`a n / n` tends to `0`. This is used for the vanishing of a dynamical-entropy rate in a
finite-dimensional system: the entropy of the `n`-th correlation matrix never exceeds a fixed
bound, so its rate tends to `0`.

It is applied in `OperatorEntropy.AlickiFannes.FiniteDimZero`, with `a n = S(corrMatrix Φ ρ X n)`
and `C = log(d²)`. The lemma itself does not mention operators.

The quantum dynamical-entropy context is that of R. Alicki, M. Fannes, *Defining quantum dynamical
entropy*, Lett. Math. Phys. **32** (1994) 75–82.
-/

@[expose] public section

open Filter

namespace OperatorEntropy

/-- If `a : ℕ → ℝ` is nonnegative and bounded above by `C`, then `a n / n → 0`.  A special case
of Mathlib's `tendsto_bdd_div_atTop_nhds_zero`. -/
theorem tendsto_div_natCast_atTop_zero_of_bounded {a : ℕ → ℝ} {C : ℝ}
    (hnn : ∀ n, 0 ≤ a n) (hb : ∀ n, a n ≤ C) :
    Filter.Tendsto (fun n => a n / (n : ℝ)) Filter.atTop (nhds 0) :=
  tendsto_bdd_div_atTop_nhds_zero (Filter.Eventually.of_forall hnn)
    (Filter.Eventually.of_forall hb) tendsto_natCast_atTop_atTop

end OperatorEntropy
