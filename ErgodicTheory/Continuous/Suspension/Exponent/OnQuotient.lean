/-
Copyright (c) 2026 Marcel Morgenstern. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcel Morgenstern
-/
module

public import ErgodicTheory.Continuous.Suspension.Exponent.QuotientDescent
public import ErgodicTheory.Continuous.Suspension.Space

/-!
# The flow Lyapunov exponent on the suspension quotient

This module defines the flow Lyapunov exponent of a point of the orbit quotient
`SuspensionSpace T hτ` (the mapping torus of `T` under the roof `τ`), and shows that across a
forward orbit step the growth rate `lim (1/t) log ‖coverCocycle p t‖` of the cover cocycle does not
depend on the representative.

The cover cocycle `coverCocycle (x, s) t` of `ErgodicTheory.Continuous.Suspension.Cocycle.CoverFlow`
lives on `X × ℝ`. It does not descend to the quotient: by
`ErgodicTheory.Continuous.Suspension.Exponent.GrowthDescent`, one orbit step post-multiplies it by
the fixed factor `cocycle A T n x`. Its growth rate does descend, by the limit transfer
`coverCocycle_suspensionAct_tendsto_exponent`
(`ErgodicTheory.Continuous.Suspension.Exponent.QuotientDescent`).

See Cornfeld–Fomin–Sinai, *Ergodic Theory* (Springer 1982), Ch. 11, for special flows, and
Bessa–Varandas for Lyapunov exponents of suspension flows. The entropy analogue is Abramov's formula
`h(flow) = h(base)/∫τ` (L. M. Abramov, *On the entropy of a flow*, Dokl. Akad. Nauk SSSR **128**
(1959) 873–875).

## Main definitions

* `ErgodicTheory.HasFlowExponent`: `HasFlowExponent q L` for `q : SuspensionSpace T hτ` asserts that
  some representative `(x, s)` of `q` carries the cover-cocycle growth rate `L`, i.e.
  `suspensionMk (x, s) = q` and `Tendsto (fun t ↦ log ‖coverCocycle (x, s) t‖ / t) atTop (𝓝 L)`.

## Main results

* `ErgodicTheory.tendsto_exponent_iff_of_suspensionAct`: if
  `suspensionAct (n : ℤ) (x, s) = (x₂, s₂)` for a natural `n`, the base cocycle is invertible and
  both cover-cocycle norms are eventually positive, then the growth rates at `(x, s)` and at
  `(x₂, s₂)` converge to the same limits.
* `ErgodicTheory.hasFlowExponent_of_suspensionAct`: if `suspensionAct (n : ℤ) (x, s) = (x₂, s₂)`
  and the growth rate at `(x, s)` tends to `L`, then `HasFlowExponent (suspensionMk (x₂, s₂)) L`.

The case of a backward orbit step, and the resulting function `flowExponentAt` on the quotient,
are in `ErgodicTheory.Continuous.Suspension.Exponent.QuotientFunction`.
-/

@[expose] public section

open Filter Topology
open scoped Matrix.Norms.L2Operator

namespace ErgodicTheory

section SpaceExponent

variable {X : Type*} [MeasurableSpace X] {d : ℕ} (A : X → Matrix (Fin d) (Fin d) ℝ)
  (T : X ≃ᵐ X) {τ : X → ℝ} (hτ : Measurable τ) {c : ℝ}

/-- The flow Lyapunov exponent of a point of the suspension quotient: `HasFlowExponent q L` holds
when some representative `(x, s)` of the orbit class `q : SuspensionSpace T hτ` carries the
cover-cocycle growth rate `L`:
`suspensionMk (x, s) = q ∧ Tendsto (fun t ↦ log ‖coverCocycle (x, s) t‖ / t) atTop (𝓝 L)`.

Under invertibility of the base cocycle the growth rate is the same for every representative
(`tendsto_exponent_iff_of_suspensionAct`, `tendsto_exponent_iff_of_orbitRel`). -/
def HasFlowExponent (hc : ∀ x, c ≤ τ x) (hcpos : 0 < c) (q : SuspensionSpace T hτ) (L : ℝ) :
    Prop :=
  ∃ x : X, ∃ s : ℝ, suspensionMk T hτ (x, s) = q ∧
    Tendsto (fun t : ℝ => Real.log ‖coverCocycle A T hτ hc hcpos (x, s) t‖ / t) atTop (𝓝 L)

/-- If `(x₂, s₂) = suspensionAct (n : ℤ) (x, s)` for a natural `n`, the base cocycle is
invertible, and both cover-cocycle norms are eventually positive, then
`Tendsto (fun t ↦ log ‖coverCocycle (x, s) t‖ / t) atTop (𝓝 L)`
  `↔ Tendsto (fun t ↦ log ‖coverCocycle (x₂, s₂) t‖ / t) atTop (𝓝 L)`.

The `→` direction is `coverCocycle_suspensionAct_tendsto_exponent`. The `←` direction uses that the
bound `coverCocycle_suspensionAct_log_discrepancy` is symmetric in the two points. -/
theorem tendsto_exponent_iff_of_suspensionAct [NeZero d] (hc : ∀ x, c ≤ τ x) (hcpos : 0 < c)
    (n : ℕ) (x : X) (s : ℝ) (hU : IsUnit (cocycle A (⇑T) n x).det)
    (hret : ∀ᶠ t : ℝ in atTop, returnTime T hτ n x ≤ s + t)
    (hp : ∀ᶠ t : ℝ in atTop, 0 < ‖coverCocycle A T hτ hc hcpos (x, s) t‖)
    (hq : ∀ᶠ t : ℝ in atTop,
        0 < ‖coverCocycle A T hτ hc hcpos (suspensionAct T hτ (n : ℤ) (x, s)) t‖)
    {L : ℝ} :
    Tendsto (fun t : ℝ => Real.log ‖coverCocycle A T hτ hc hcpos (x, s) t‖ / t) atTop (𝓝 L)
      ↔ Tendsto (fun t : ℝ =>
          Real.log ‖coverCocycle A T hτ hc hcpos (suspensionAct T hτ (n : ℤ) (x, s)) t‖ / t)
        atTop (𝓝 L) := by
  set C : ℝ := |Real.log ‖cocycle A (⇑T) n x‖| + |Real.log ‖(cocycle A (⇑T) n x)⁻¹‖| with hCdef
  set P : ℝ → ℝ := fun t => Real.log ‖coverCocycle A T hτ hc hcpos (x, s) t‖ with hPdef
  set Q : ℝ → ℝ := fun t =>
    Real.log ‖coverCocycle A T hτ hc hcpos (suspensionAct T hτ (n : ℤ) (x, s)) t‖ with hQdef
  constructor
  · -- Forward: this is the limit transfer `coverCocycle_suspensionAct_tendsto_exponent`.
    intro hL
    exact coverCocycle_suspensionAct_tendsto_exponent A T hτ hc hcpos n x s hU hret hp hq hL
  · -- Backward: the mirror squeeze, using the symmetry of the additive `log`-discrepancy bound.
    intro hL
    have hConst : Tendsto (fun t : ℝ => C / t) atTop (𝓝 0) :=
      Tendsto.div_atTop tendsto_const_nhds tendsto_id
    have hLo : Tendsto (fun t : ℝ => Q t / t - C / t) atTop (𝓝 L) := by
      have := hL.sub hConst; simpa using this
    have hUp : Tendsto (fun t : ℝ => Q t / t + C / t) atTop (𝓝 L) := by
      have := hL.add hConst; simpa using this
    have hsand : ∀ᶠ t : ℝ in atTop,
        Q t / t - C / t ≤ P t / t ∧ P t / t ≤ Q t / t + C / t := by
      filter_upwards [hret, hp, hq, eventually_gt_atTop (0 : ℝ)]
        with t htret htp htq htpos
      have hdisc := coverCocycle_suspensionAct_log_discrepancy
        A T hτ hc hcpos n x s t htret hU htp htq
      rw [abs_le] at hdisc
      obtain ⟨hd1, hd2⟩ := hdisc
      -- `hd1 : -C ≤ Q t - P t`, `hd2 : Q t - P t ≤ C`.
      have hinv : 0 < t⁻¹ := inv_pos.2 htpos
      refine ⟨?_, ?_⟩
      · have : (Q t - C) * t⁻¹ ≤ P t * t⁻¹ :=
          mul_le_mul_of_nonneg_right (by linarith [hd2]) (le_of_lt hinv)
        rw [sub_mul] at this
        simpa only [div_eq_mul_inv] using this
      · have : P t * t⁻¹ ≤ (Q t + C) * t⁻¹ :=
          mul_le_mul_of_nonneg_right (by linarith [hd1]) (le_of_lt hinv)
        rw [add_mul] at this
        simpa only [div_eq_mul_inv] using this
    have hlow : ∀ᶠ t : ℝ in atTop, Q t / t - C / t ≤ P t / t := hsand.mono fun _ h => h.1
    have hupp : ∀ᶠ t : ℝ in atTop, P t / t ≤ Q t / t + C / t := hsand.mono fun _ h => h.2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hLo hUp hlow hupp

/-- If `suspensionAct (n : ℤ) (x, s) = (x₂, s₂)` and the growth rate at `(x, s)` tends to `L`, then
`HasFlowExponent (suspensionMk (x₂, s₂)) L`, with `(x, s)` as the witnessing representative. No
invertibility is needed here. -/
theorem hasFlowExponent_of_suspensionAct (hc : ∀ x, c ≤ τ x) (hcpos : 0 < c)
    (n : ℕ) (x : X) (s : ℝ) {x₂ : X} {s₂ : ℝ}
    (hxs : suspensionAct T hτ (n : ℤ) (x, s) = (x₂, s₂))
    {L : ℝ}
    (hL : Tendsto (fun t : ℝ => Real.log ‖coverCocycle A T hτ hc hcpos (x, s) t‖ / t)
        atTop (𝓝 L)) :
    HasFlowExponent A T hτ hc hcpos (suspensionMk T hτ (x₂, s₂)) L := by
  -- The two orbit classes coincide: `(x, s)` and `(x₂, s₂) = suspensionAct n (x, s)` are
  -- orbit-equivalent, so `suspensionMk` sends them to the same point of `SuspensionSpace`.
  have hmk : suspensionMk T hτ (x, s) = suspensionMk T hτ (x₂, s₂) := by
    let := suspensionAddAction T hτ
    apply Quotient.sound
    -- `(x, s) ≈ (x₂, s₂)` for `orbitRel` means `(x, s) ∈ orbit ℤ (x₂, s₂)`, witnessed by `-n`.
    change (x, s) ∈ AddAction.orbit ℤ (x₂, s₂)
    rw [AddAction.mem_orbit_iff]
    refine ⟨-(n : ℤ), ?_⟩
    change suspensionAct T hτ (-(n : ℤ)) (x₂, s₂) = (x, s)
    rw [← hxs, ← suspensionAct_add, neg_add_cancel, suspensionAct_zero]
  -- The witness representative is `(x, s)`; its growth rate is `L` by the forward limit transfer.
  refine ⟨x, s, hmk, ?_⟩
  exact hL

end SpaceExponent

end ErgodicTheory
