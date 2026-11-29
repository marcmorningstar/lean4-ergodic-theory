/-
Copyright (c) 2026 Marcel Morgenstern. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcel Morgenstern
-/
module

public import ErgodicTheory.Continuous.Suspension.Exponent.SpaceLevel
public import ErgodicTheory.Lyapunov.Extensions.ExteriorCocycle

/-!
# Full-spectrum scaling of the special-flow Lyapunov exponents

The theorem `ErgodicTheory.ae_suspensionMeasure_hasFlowExponent_of_measurable`
(`ErgodicTheory.Continuous.Suspension.Exponent.SpaceLevel`) holds for an arbitrary generator
`A : X → Matrix (Fin d) (Fin d) ℝ` and base growth rate `lam` (the a.e. limit of
`(1/n) log ‖cocycle A T n x‖`), and gives the flow growth rate `lam / ∫τ`. This module applies it to
the exterior (compound) cocycle generator `extGen k A`
(`ErgodicTheory.Lyapunov.Extensions.ExteriorCocycle`), whose growth rate is the partial sum
`Γ_k = ∑_{i<k} exponents i` of the top `k` base exponents
(`ErgodicTheory.tendsto_log_opNorm_compound_cocycle`). This gives the partial-sum scaling

`Γ_k^flow = Γ_k^base / ∫τ`     (`ae_suspensionMeasure_hasFlowExponent_extGen`),

stated as `HasFlowExponent (extGen k A) … q (Γ_k / ∫τ)` for `μ̂ = suspensionMeasure`-a.e. orbit
class `q`. Taking differences of consecutive partial sums gives the scaling of each exponent: for
every sorted index `i : Fin d`,

`λ_i^flow = λ_i^base / ∫τ`     (`suspension_perExponent_scaling`),

where `λ_i^flow` is understood as `Γ_{i+1}^flow − Γ_i^flow`. The proof divides the identity
`Γ_{i+1}^base − Γ_i^base = exponents i` (`gammaK_succ_sub_gammaK`) by `∫τ`.

`HasFlowExponent` is existential over representatives: for `μ̂`-a.e. class *some* representative
realises each partial-sum value.

## Main results

* `ErgodicTheory.measurable_extGen`: the exterior (compound) cocycle generator `x ↦ C_k(A x)` is
  measurable whenever `A` is.
* `ErgodicTheory.ae_suspensionMeasure_hasFlowExponent_extGen`: under the hypotheses of the
  multiplicative ergodic theorem and the bounded-roof and Birkhoff hypotheses, for `μ̂`-a.e. orbit
  class `q`, `HasFlowExponent (extGen k A) … q (Γ_k / ∫τ)`. For `k = 1` this is the top exponent;
  for `k = d` it is the growth of the determinant.
* `ErgodicTheory.suspension_gammaK_flow_scaling`: the partial-sum scaling stated as a value
  identity.
* `ErgodicTheory.gammaK_succ_sub_gammaK`: `Γ_{i+1}^base − Γ_i^base = exponents i`.
* `ErgodicTheory.suspension_perExponent_scaling`: for `μ̂`-a.e. orbit class `q`, both
  `HasFlowExponent (extGen (i+1) A) … q (Γ_{i+1}^base / ∫τ)` and
  `HasFlowExponent (extGen i A) … q (Γ_i^base / ∫τ)` hold, and the difference of the two values is
  `exponents i / ∫τ`.

## References

* L. M. Abramov, *On the entropy of a flow*, Dokl. Akad. Nauk SSSR **128** (1959) 873–875.
* I. P. Cornfeld, S. V. Fomin, Ya. G. Sinai, *Ergodic Theory*, Springer 1982, Ch. 11
  (special / suspension flows; Ambrose–Kakutani).
* M. Bessa, P. Varandas, *Positive Lyapunov exponents for Hamiltonian linear differential systems*,
  arXiv:1304.3794 (2014) (Lyapunov exponents of cocycles over a suspension flow with bounded roof).
* M. Viana, *Lectures on Lyapunov Exponents*, Cambridge Studies in Adv. Math. **145** (2014)
  (the exterior-power characterization of the partial sums).
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal Matrix.Norms.L2Operator

namespace ErgodicTheory

variable {X : Type*} [MeasurableSpace X] {d : ℕ}

/-! ## Measurability of the exterior (compound) cocycle generator -/

section MeasurableExtGen

omit [MeasurableSpace X] in
/-- The compound matrix `ExteriorNorm.compoundMatrix k M` is a measurable function of `M`: each
entry is the determinant of a `k × k` submatrix of `M`, a polynomial in the entries of `M`. -/
theorem measurable_compoundMatrix (k : ℕ) :
    Measurable
      (fun M : Matrix (Fin d) (Fin d) ℝ => ExteriorNorm.compoundMatrix k M) := by
  refine measurable_pi_iff.2 fun t => measurable_pi_iff.2 fun s => ?_
  -- The `(t, s)` entry is `(M.submatrix rowsel colsel).det`, a `k × k` determinant.
  simp only [ExteriorNorm.compoundMatrix, Matrix.of_apply]
  -- Unfold the determinant as a polynomial in the submatrix entries, which are entries of `M`.
  simp only [Matrix.det_apply]
  refine Finset.measurable_sum _ fun σ _ => ?_
  refine Measurable.const_smul ?_ _
  refine Finset.measurable_prod _ fun i _ => ?_
  -- The factor is `M.submatrix _ _ (σ i) i = M (rowsel (σ i)) (colsel i)`, a single entry of `M`.
  simp only [Matrix.submatrix_apply]
  exact (measurable_pi_apply _).comp (measurable_pi_apply _)

variable {A : X → Matrix (Fin d) (Fin d) ℝ}

/-- The exterior (compound) cocycle generator `extGen k A x = C_k(A x)` is measurable whenever
`A` is. -/
theorem measurable_extGen (k : ℕ) (hAmeas : Measurable A) :
    Measurable (extGen k A) :=
  (measurable_compoundMatrix k).comp hAmeas

end MeasurableExtGen

/-! ## The exterior cocycle's base growth rate is `Γ_k` -/

section ExtGrowth

variable {μ : Measure X} {T : X ≃ᵐ X} [IsProbabilityMeasure μ] [NeZero d]
    {A : X → Matrix (Fin d) (Fin d) ℝ} (hT : Ergodic (⇑T) μ) (hA : ∀ x, (A x).det ≠ 0)
    (hAmeas : Measurable A) (hint : IntegrableLogNorm A μ)
    (hint' : IntegrableLogNorm (fun x => (A x)⁻¹) μ)

include hT hA hint hint' in
/-- For `μ`-a.e. base point `x`, `(1/n) log ‖cocycle (extGen k A) T n x‖ → Γ_k`. This is
`tendsto_log_opNorm_compound_cocycle` rewritten by
`cocycle (extGen k A) T n x = C_k(cocycle A T n x)` (`cocycle_extGen_eq_compound`). -/
theorem tendsto_log_opNorm_cocycle_extGen {k : ℕ} (hk : k ≤ d) :
    ∀ᵐ x ∂μ, Tendsto
      (fun n : ℕ => (n : ℝ)⁻¹ * Real.log ‖cocycle (extGen k A) (⇑T) n x‖) atTop
      (𝓝 (gammaK hT hA hAmeas hint hint' hk)) := by
  filter_upwards [tendsto_log_opNorm_compound_cocycle hT hA hAmeas hint hint' hk] with x hx
  refine hx.congr (fun n => ?_)
  rw [cocycle_extGen_eq_compound]

end ExtGrowth

/-! ## The partial-sum (exterior-power) flow scaling -/

section PartialSumScaling

variable {μ : Measure X} {T : X ≃ᵐ X} {τ : X → ℝ} {c C : ℝ}
    [IsProbabilityMeasure μ] [NeZero d]
    {A : X → Matrix (Fin d) (Fin d) ℝ} (hT : Ergodic (⇑T) μ) (hA : ∀ x, (A x).det ≠ 0)
    (hAmeas : Measurable A) (hint : IntegrableLogNorm A μ)
    (hint' : IntegrableLogNorm (fun x => (A x)⁻¹) μ) (hτ : Measurable τ)

include hT hA hint hint' hτ in
/-- **Partial-sum special-flow Lyapunov scaling.** For `μ̂ = suspensionMeasure`-a.e. orbit class
`q`,

`HasFlowExponent (extGen k A) … q (Γ_k / ∫τ)`,

i.e. the top exponent of the `k`-fold exterior suspension flow (the sum of the top `k` flow
exponents) is `Γ_k^base / ∫τ`. This is `ae_suspensionMeasure_hasFlowExponent_of_measurable`
applied to `extGen k A` with growth rate `Γ_k` (`tendsto_log_opNorm_cocycle_extGen`,
`measurable_extGen`). -/
theorem ae_suspensionMeasure_hasFlowExponent_extGen {k : ℕ} (hk : k ≤ d)
    (hc : ∀ x, c ≤ τ x) (hcpos : 0 < c) (hC : ∀ x, τ x ≤ C)
    (hroof : ∀ᵐ x ∂μ,
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * roofSum T hτ (n : ℤ) x) atTop (𝓝 (∫ y, τ y ∂μ)))
    (hτ_pos : 0 < ∫ y, τ y ∂μ) :
    ∀ᵐ q ∂suspensionMeasure T hτ μ,
      HasFlowExponent (extGen k A) T hτ hc hcpos q (gammaK hT hA hAmeas hint hint' hk
        / ∫ y, τ y ∂μ) :=
  ae_suspensionMeasure_hasFlowExponent_of_measurable (extGen k A) T hτ
    (measurable_extGen k hAmeas) hc hcpos hC
    (tendsto_log_opNorm_cocycle_extGen hT hA hAmeas hint hint' hk) hroof hτ_pos

include hT hA hint hint' hτ in
/-- The flow growth rate of the `k`-fold exterior suspension flow at `μ̂`-a.e. class `q` is
`Γ_k^base / ∫τ`; a restatement of `ae_suspensionMeasure_hasFlowExponent_extGen`. -/
theorem suspension_gammaK_flow_scaling {k : ℕ} (hk : k ≤ d)
    (hc : ∀ x, c ≤ τ x) (hcpos : 0 < c) (hC : ∀ x, τ x ≤ C)
    (hroof : ∀ᵐ x ∂μ,
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * roofSum T hτ (n : ℤ) x) atTop (𝓝 (∫ y, τ y ∂μ)))
    (hτ_pos : 0 < ∫ y, τ y ∂μ) :
    ∀ᵐ q ∂suspensionMeasure T hτ μ, ∃ L : ℝ,
      HasFlowExponent (extGen k A) T hτ hc hcpos q L ∧
        L = gammaK hT hA hAmeas hint hint' hk / ∫ y, τ y ∂μ := by
  filter_upwards [ae_suspensionMeasure_hasFlowExponent_extGen hT hA hAmeas hint hint' hτ hk
    hc hcpos hC hroof hτ_pos] with q hq
  exact ⟨_, hq, rfl⟩

end PartialSumScaling

/-! ## The per-exponent / full-spectrum scaling -/

section PerExponentScaling

variable {μ : Measure X} {T : X ≃ᵐ X} {τ : X → ℝ} {c C : ℝ}
    [IsProbabilityMeasure μ] [NeZero d]
    {A : X → Matrix (Fin d) (Fin d) ℝ} (hT : Ergodic (⇑T) μ) (hA : ∀ x, (A x).det ≠ 0)
    (hAmeas : Measurable A) (hint : IntegrableLogNorm A μ)
    (hint' : IntegrableLogNorm (fun x => (A x)⁻¹) μ) (hτ : Measurable τ)

include hT hA hAmeas hint hint' in
/-- Consecutive partial sums of the base spectrum differ by one exponent: for every sorted index
`i : Fin d`, `Γ_{i+1}^base − Γ_i^base = exponents i`. This follows from
`Γ_k = ∑_{j<k} exponents j` (`gammaK_eq_sum_top_exponents`). -/
theorem gammaK_succ_sub_gammaK (i : Fin d) :
    gammaK hT hA hAmeas hint hint' (Nat.succ_le_of_lt i.isLt)
        - gammaK hT hA hAmeas hint hint' (le_of_lt i.isLt)
      = exponents hT hA hAmeas hint hint' i := by
  -- Telescope the partial sums: `Γ_{i+1} − Γ_i = exponents i`.
  have hsucc := gammaK_eq_sum_top_exponents hT hA hAmeas hint hint' (Nat.succ_le_of_lt i.isLt)
  have hi := gammaK_eq_sum_top_exponents hT hA hAmeas hint hint' (le_of_lt i.isLt)
  rw [hsucc, hi]
  -- `∑_{j < i+1} exponents (castLE j) − ∑_{j < i} exponents (castLE j) = exponents i`.
  rw [Fin.sum_univ_castSucc]
  have hcong : ∀ j : Fin (i : ℕ),
      exponents hT hA hAmeas hint hint'
          (Fin.castLE (Nat.succ_le_of_lt i.isLt) (Fin.castSucc j))
        = exponents hT hA hAmeas hint hint' (Fin.castLE (le_of_lt i.isLt) j) := by
    intro j; exact congrArg _ (Fin.ext rfl)
  rw [Finset.sum_congr rfl (fun j _ => hcong j)]
  have hlast : (Fin.castLE (Nat.succ_le_of_lt i.isLt) (Fin.last (i : ℕ))) = i := Fin.ext rfl
  rw [hlast]
  ring

include hT hA hAmeas hint hint' hτ in
/-- **Per-exponent special-flow scaling.** For every sorted index `i : Fin d`, the `i`-th flow
exponent is the `i`-th base exponent divided by the mean roof:

`λ_i^flow = exponents i / ∫τ`,

where `λ_i^flow = Γ_{i+1}^flow − Γ_i^flow`. Precisely, for `μ̂ = suspensionMeasure T hτ μ`-almost
every orbit class `q`,

`HasFlowExponent (extGen (i+1) A) … q (Γ_{i+1}^base / ∫τ)`  and
`HasFlowExponent (extGen i A) … q (Γ_i^base / ∫τ)`,

and `(Γ_{i+1}^base / ∫τ) − (Γ_i^base / ∫τ) = exponents i / ∫τ`. `HasFlowExponent` is existential
over representatives. The proof combines `ae_suspensionMeasure_hasFlowExponent_extGen` with
`gammaK_succ_sub_gammaK`. -/
theorem suspension_perExponent_scaling (i : Fin d)
    (hc : ∀ x, c ≤ τ x) (hcpos : 0 < c) (hC : ∀ x, τ x ≤ C)
    (hroof : ∀ᵐ x ∂μ,
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * roofSum T hτ (n : ℤ) x) atTop (𝓝 (∫ y, τ y ∂μ)))
    (hτ_pos : 0 < ∫ y, τ y ∂μ) :
    ∀ᵐ q ∂suspensionMeasure T hτ μ,
      HasFlowExponent (extGen ((i : ℕ) + 1) A) T hτ hc hcpos q
          (gammaK hT hA hAmeas hint hint' (Nat.succ_le_of_lt i.isLt) / ∫ y, τ y ∂μ) ∧
        HasFlowExponent (extGen (i : ℕ) A) T hτ hc hcpos q
          (gammaK hT hA hAmeas hint hint' (le_of_lt i.isLt) / ∫ y, τ y ∂μ) ∧
        (gammaK hT hA hAmeas hint hint' (Nat.succ_le_of_lt i.isLt) / ∫ y, τ y ∂μ)
            - gammaK hT hA hAmeas hint hint' (le_of_lt i.isLt) / ∫ y, τ y ∂μ
          = exponents hT hA hAmeas hint hint' i / ∫ y, τ y ∂μ := by
  -- The two consecutive partial-sum flow exponents, realized a.e. on the suspension.
  have hsucc := ae_suspensionMeasure_hasFlowExponent_extGen hT hA hAmeas hint hint' hτ
    (Nat.succ_le_of_lt i.isLt) hc hcpos hC hroof hτ_pos
  have hi := ae_suspensionMeasure_hasFlowExponent_extGen hT hA hAmeas hint hint' hτ
    (le_of_lt i.isLt) hc hcpos hC hroof hτ_pos
  -- The increment identity is the base telescoping divided by `∫τ`.
  have hincr :
      (gammaK hT hA hAmeas hint hint' (Nat.succ_le_of_lt i.isLt) / ∫ y, τ y ∂μ)
          - gammaK hT hA hAmeas hint hint' (le_of_lt i.isLt) / ∫ y, τ y ∂μ
        = exponents hT hA hAmeas hint hint' i / ∫ y, τ y ∂μ := by
    rw [div_sub_div_same, gammaK_succ_sub_gammaK hT hA hAmeas hint hint' i]
  filter_upwards [hsucc, hi] with q hq_succ hq_i
  exact ⟨hq_succ, hq_i, hincr⟩

end PerExponentScaling

end ErgodicTheory
