/-
Copyright (c) 2026 Marcel Morgenstern. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcel Morgenstern
-/
module

public import ErgodicTheory.Krieger.SMB.AlgoetCover
public import ErgodicTheory.Krieger.SMB.InfoFunction
public import ErgodicTheory.Ergodic.Birkhoff
public import ErgodicTheory.Entropy.Conditional.Continuity

/-!
# The Shannon–McMillan–Breiman theorem: the crude upper bound

For a measure-preserving `T` on a probability space `(α, μ)` and a finite measurable partition `P`,
the pointwise Shannon–McMillan–Breiman (SMB) theorem states that the information functions
`iₙ(x) = -log μ(atomₙ(x))` (defined in `ErgodicTheory.Krieger.SMB.InfoFunction`) satisfy
`(1/n)·iₙ(x) → h(P,T) = ksEntropyPartition` for `μ`-a.e. `x`, when `T` is ergodic. It is proved as
`ErgodicTheory.Krieger.ae_tendsto_div_infoFun` in `ErgodicTheory.Krieger.SMB.BreimanTelescoping`.

This file proves the crude upper bound `limsup (1/n)·iₙ(x) ≤ log (card ι)` a.e., which needs
neither ergodicity nor the ergodic theorem.

## Main results

* `ErgodicTheory.Krieger.ae_limsup_div_infoFun_le_log_card`: the crude name-count upper bound
  `limsup (1/n)·iₙ(x) ≤ log (card ι)` a.e. This is the Algoet–Cover lemma
  (`ae_forall_eventually_div_infoFun_le`) applied to the uniform competing measure
  `qₙ ≡ (card ι)⁻ⁿ`, whose partition-function bound `∫⁻ exp(iₙ − n·log N) ≤ 1` is
  `lintegral_exp_infoFun_sub_log_card_le_one`.

## The sharp theorem

The proof of the sharp theorem follows Breiman (Einsiedler–Lindenstrauss–Ward, *Entropy in Ergodic
Theory*, Ch. 2; Bruin, *Ergodic Theory I*, Lecture 15; Breiman 1957/Chung 1961). Write the
conditional information function `I_{P|𝒜}(x) = -log (μ⟦P(x) | 𝒜⟧)(x)` and
`gₖ(x) = I_{P | ⋁_{j=1}^{k-1} T⁻ʲP}(x)` (with `g₁ = I_P`). The chain rule
`I_{P∨Q} = I_Q + I_{P|Q}` telescopes to the identity

> `iₙ(x) = ∑_{j=0}^{n-1} g_{n-j}(Tʲ x)`.     [Bruin Lec. 15; ELW Ch. 2]

Let `g = lim_k gₖ` (a.e. and in `L¹`, by Lévy's upward theorem). Then
`(1/n)·iₙ(x) = (1/n)∑_{j<n} g(Tʲx) + (1/n)∑_{j<n} (g_{n-j} − g)(Tʲx)`.
* The first term tends to `∫ g dμ = H(P | ⋁_{j≥1} T⁻ʲP) = h(P,T)` by the Birkhoff ergodic theorem
  (`tendsto_birkhoffAverage_ae_integral`) and the conditional-entropy formula for `h`
  (`ErgodicTheory.Krieger.SMB.Sharp`, `ErgodicTheory.Krieger.SMB.Pointwise`).
* The second (Cesàro tail) tends to `0` by Chung's bound `g* := supₙ gₙ ∈ L¹` and Maker's
  dominated-Cesàro lemma (`ErgodicTheory.Krieger.SMB.ChungMaker`).

## References

* P. Algoet, T. Cover, *A sandwich proof of the Shannon–McMillan–Breiman theorem*,
  Ann. Probab. **16** (1988), 899–909.
* M. Einsiedler, E. Lindenstrauss, T. Ward, *Entropy in Ergodic Theory and Topological Dynamics*,
  Ch. 2 (SMB).
* H. Bruin, *Ergodic Theory I* (Univ. Wien), Lecture 15 (the telescoping/Breiman proof).
* L. Breiman, *The individual ergodic theorem of information theory*, Ann. Math. Statist.
  **28** (1957), 809–811; correction **31** (1960), 809–810.
* K. L. Chung, *A note on the ergodic theorem of information theory*, Ann. Math. Statist.
  **32** (1961), 612–614.  (The `L¹` maximal domination.)
-/

@[expose] public section

open MeasureTheory Filter Topology Real
open scoped ENNReal

namespace ErgodicTheory.Krieger

open ErgodicTheory.Entropy

variable {α : Type*} {ι : Type*} [mα : MeasurableSpace α] [Fintype ι]
  {μ : Measure α} [IsProbabilityMeasure μ] {T : α → α}

section CrudeUpperBound

variable (hT : MeasurePreserving T μ μ) (P : MeasurePartition μ ι) (n : ℕ)

/-- **The uniform partition-function bound.** Applying the Algoet–Cover lemma to the uniform
competing measure `qₙ ≡ (card ι)⁻ⁿ` amounts to checking
`∫⁻ x, ofReal (exp (iₙ x − n·log N)) ∂μ ≤ 1`, where `N = card ι`.

The integrand is constant on each itinerary fiber `Fₘ = {itinerary = g}`
(`infoFun_eq_sum_indicator`): there `iₙ = -log μ(cell g)`, so the value is
`(μ cell g)⁻¹ · N⁻ⁿ`, and `μ(Fₘ) = μ(cell g)` (`measure_itinerary_fiber`).  Hence the integral is
`∑_g [μ(cell g) > 0] · N⁻ⁿ ≤ Nⁿ · N⁻ⁿ = 1` because the join has at most `Nⁿ` non-null cells. -/
theorem lintegral_exp_infoFun_sub_log_card_le_one :
    ∫⁻ x, ENNReal.ofReal (Real.exp (infoFun hT P n x - n * Real.log (Fintype.card ι))) ∂μ ≤ 1 := by
  classical
  have := P.index_nonempty
  -- Per-fiber bound. On the fiber `Fₘ = {itinerary = g}` the integrand is the constant
  -- `ofReal (exp (infoWeight g − n·log N))`; multiplied by `μ(Fₘ) = μ(cell g)` it is `≤ N⁻ⁿ`.
  have perfiber : ∀ g : Fin n → ι,
      ENNReal.ofReal (Real.exp (infoWeight hT P n g - n * Real.log (Fintype.card ι)))
          * μ {x | itinerary hT P n x = g}
        ≤ ENNReal.ofReal (Real.exp (-(n * Real.log (Fintype.card ι)))) := by
    intro g
    rw [measure_itinerary_fiber]
    set p : ℝ := (μ ((ksJoin hT P n).cells g)).toReal with hp
    have hp0 : 0 ≤ p := ENNReal.toReal_nonneg
    rcases eq_or_lt_of_le hp0 with hpz | hppos
    · -- `μ(cell g) = 0`: the second factor vanishes.
      have hmz : μ ((ksJoin hT P n).cells g) = 0 := by
        have ht0 : (μ ((ksJoin hT P n).cells g)).toReal = 0 := by rw [← hp, ← hpz]
        rcases (ENNReal.toReal_eq_zero_iff _).mp ht0 with h | h
        · exact h
        · exact absurd h (measure_ne_top μ _)
      rw [hmz, mul_zero]; positivity
    · -- `μ(cell g) > 0`: `exp (infoWeight g) = p⁻¹`, so the product collapses to `exp(−n·log N)`.
      have hexp : Real.exp (infoWeight hT P n g) = p⁻¹ := by
        rw [infoWeight, ← hp, Real.exp_neg, Real.exp_log hppos]
      have hmu : μ ((ksJoin hT P n).cells g) = ENNReal.ofReal p := by
        rw [hp, ENNReal.ofReal_toReal]; exact measure_ne_top μ _
      rw [show infoWeight hT P n g - n * Real.log (Fintype.card ι)
            = infoWeight hT P n g + (-(n * Real.log (Fintype.card ι))) by ring,
        Real.exp_add, hexp, hmu, ← ENNReal.ofReal_mul (by positivity)]
      apply le_of_eq
      congr 1
      rw [mul_right_comm, inv_mul_cancel₀ (ne_of_gt hppos), one_mul]
  -- Integrand as a fiber-indexed sum of constant indicators (one summand survives per `x`).
  have hint_eq : (fun x => ENNReal.ofReal
        (Real.exp (infoFun hT P n x - n * Real.log (Fintype.card ι))))
      = fun x => ∑ g : Fin n → ι, Set.indicator {x | itinerary hT P n x = g}
          (fun _ => ENNReal.ofReal
            (Real.exp (infoWeight hT P n g - n * Real.log (Fintype.card ι)))) x := by
    funext x
    rw [Finset.sum_eq_single (itinerary hT P n x)]
    · rw [Set.indicator_of_mem (by rw [Set.mem_ofPred_eq]), infoFun_eq_infoWeight_itinerary]
    · intro g _ hg
      exact Set.indicator_of_notMem (by rw [Set.mem_ofPred_eq]; exact fun h => hg h.symm) _
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hint_eq, lintegral_finsetSum _
    (fun g _ => (measurable_const).indicator (measurableSet_itinerary_eq hT P n g))]
  -- Sum the per-fiber bounds, then `Nⁿ · N⁻ⁿ = 1`.
  have hbd : ∀ g : Fin n → ι, (∫⁻ a, Set.indicator {x | itinerary hT P n x = g}
        (fun _ => ENNReal.ofReal
          (Real.exp (infoWeight hT P n g - n * Real.log (Fintype.card ι)))) a ∂μ)
        ≤ ENNReal.ofReal (Real.exp (-(n * Real.log (Fintype.card ι)))) := by
    intro g
    rw [lintegral_indicator (measurableSet_itinerary_eq hT P n g), setLIntegral_const]
    exact perfiber g
  refine le_trans (Finset.sum_le_sum (fun g _ => hbd g)) ?_
  · rw [Finset.sum_const, Finset.card_univ]
    have hcard : Fintype.card (Fin n → ι) = (Fintype.card ι) ^ n := by simp
    have hNpos : (0 : ℝ) < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
    rw [hcard, nsmul_eq_mul]
    have hexp : Real.exp (-(n * Real.log (Fintype.card ι))) = ((Fintype.card ι : ℝ) ^ n)⁻¹ := by
      rw [Real.exp_neg, ← Real.log_pow, Real.exp_log (by positivity)]
    rw [hexp, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow hNpos.le,
      ENNReal.ofReal_natCast, Nat.cast_pow]
    apply le_of_eq
    refine ENNReal.mul_inv_cancel ?_ ?_
    · exact pow_ne_zero n (Nat.cast_ne_zero.mpr (Fintype.card_pos).ne')
    · exact ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)

/-- **Crude name-count upper bound.**
For `μ`-almost every `x`, `limsup_{n} (1/n)·iₙ(x) ≤ log (card ι)`.

This is `ae_forall_eventually_div_infoFun_le` applied to the partition's information functions at
rate `R = log (card ι)`, with the uniform partition-function bound
`lintegral_exp_infoFun_sub_log_card_le_one`.  It does not use the ergodic theorem. -/
theorem ae_limsup_div_infoFun_le_log_card :
    ∀ᵐ x ∂μ, Filter.limsup (fun n : ℕ => (1 / (n : ℝ)) * infoFun hT P n x) atTop
      ≤ Real.log (Fintype.card ι) := by
  -- The Algoet–Cover lemma, at rate `R = log (card ι)`, in the `eventually` form.
  have hbound := ae_forall_eventually_div_infoFun_le
    (f := fun n => infoFun hT P n) (μ := μ)
    (fun n => measurable_infoFun hT P n)
    (R := Real.log (Fintype.card ι))
    (fun n => lintegral_exp_infoFun_sub_log_card_le_one hT P n)
  filter_upwards [hbound] with x hx
  -- Bounded below by `0` (`infoFun_nonneg`), eventually `≤ R + ε` for every `ε`; so `limsup ≤ R`.
  have hlb : ∀ n : ℕ, (0 : ℝ) ≤ (1 / (n : ℝ)) * infoFun hT P n x := fun n => by
    have := infoFun_nonneg hT P n x; positivity
  refine le_of_forall_pos_le_add (fun ε hε => ?_)
  have hbd : IsBoundedUnder (· ≥ ·) atTop (fun n : ℕ => (1 / (n : ℝ)) * infoFun hT P n x) :=
    ⟨0, by rw [eventually_map]; exact Eventually.of_forall hlb⟩
  exact Filter.limsup_le_of_le hbd.isCoboundedUnder_le
    (by filter_upwards [hx ε hε] with n hn; linarith)

end CrudeUpperBound

/-! ### Ergodicity

The crude bound above uses neither ergodicity nor the ergodic theorem. The pointwise theorem
`(1/n)·iₙ → h(P,T)` (`ErgodicTheory.Krieger.ae_tendsto_div_infoFun`) assumes `Ergodic T μ`; without
ergodicity the Birkhoff term converges to the conditional expectation `μ[g | invariants T]` (the
relative entropy rate), which gives the non-ergodic form of Algoet–Cover, Theorem 3:
`∀ᵐ x, iₙ x / n → (μ[g | invariants T]) x`. -/

end ErgodicTheory.Krieger
