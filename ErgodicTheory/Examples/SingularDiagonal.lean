/-
Copyright (c) 2026 Marcel Morgenstern. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcel Morgenstern
-/
module

public import ErgodicTheory.Lyapunov.Singular.Oseledets
public import ErgodicTheory.Lyapunov.Extensions.ConstantCocycle

/-!
# A singular example: the constant cocycle `diag(1/2, 0)`

The generator `A ≡ diag(1/2, 0)` is singular, so the invertible Oseledets theorem does not apply.
Its iterates are `diag(2⁻ⁿ, 0)`: a vector `v` with `v₀ ≠ 0` grows at rate `−log 2`, while `e₁` is
annihilated after one step and has exponent `−∞`. Accordingly, every filtration with the
properties of `ErgodicTheory.oseledets_filtration_singular` for this cocycle has exactly the two
exponents `−log 2` and `−∞` (`ErgodicTheory.range_exponents_halfProjection`), and such a
filtration exists (`ErgodicTheory.oseledets_filtration_halfProjection`).

## Main results

* `ErgodicTheory.tendsto_growth_halfProjection` — the exact growth of every vector.
* `ErgodicTheory.range_exponents_halfProjection` — the exponents of any Oseledets filtration.
* `ErgodicTheory.oseledets_filtration_halfProjection` — the singular Oseledets filtration of the
  example, with exponents `{−log 2, −∞}`.
-/

@[expose] public section

open MeasureTheory Filter Topology Matrix
open scoped Matrix.Norms.L2Operator

namespace ErgodicTheory

variable {X : Type*} [MeasurableSpace X] {T : X → X}

/-- The singular generator `diag(1/2, 0)`. -/
noncomputable def halfProjection : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1 / 2, 0]

omit [MeasurableSpace X] in
theorem norm_cocycle_halfProjection_apply {n : ℕ} (hn : 1 ≤ n) (x : X)
    (v : EuclideanSpace ℝ (Fin 2)) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (cocycle (fun _ => halfProjection) T n x) v‖
      = (1 / 2 : ℝ) ^ n * |v 0| := by
  rw [cocycle_const]
  change ‖Matrix.toEuclideanLin _ v‖ = _
  rw [halfProjection, Matrix.diagonal_pow, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  have h0 : (0 : ℝ) ^ n = 0 := zero_pow (by omega)
  simp only [Fin.isValue, one_div, Matrix.toLpLin_apply, Matrix.mulVec_diagonal, Pi.pow_apply,
    Matrix.cons_val_zero, inv_pow, norm_mul, norm_inv, norm_pow, Real.norm_ofNat,
    Real.norm_eq_abs, Matrix.cons_val_one, Matrix.cons_val_fin_one, h0, zero_mul, norm_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
  rw [Real.sqrt_sq_eq_abs, abs_mul, abs_of_pos (by positivity), abs_abs]

omit [MeasurableSpace X] in
/-- **Growth in the example.** `(1/n) log‖A⁽ⁿ⁾ v‖ → −log 2` if `v₀ ≠ 0`, and `→ −∞` otherwise. -/
theorem tendsto_growth_halfProjection (x : X) (v : EuclideanSpace ℝ (Fin 2)) :
    Tendsto (fun n : ℕ => (((n : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (ENNReal.ofReal
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (cocycle (fun _ => halfProjection) T n x) v‖)) atTop
      (𝓝 (if v 0 = 0 then ⊥ else ((-Real.log 2 : ℝ) : EReal))) := by
  split_ifs with hv
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnpos : (0 : ℝ) < (n : ℝ)⁻¹ := inv_pos.2 (by exact_mod_cast hn)
    rw [norm_cocycle_halfProjection_apply hn, hv, abs_zero, mul_zero, ENNReal.ofReal_zero,
      ENNReal.log_zero, EReal.mul_bot_of_pos (EReal.coe_pos.2 hnpos)]
  · have hv0 : 0 < |v 0| := abs_pos.2 hv
    have hreal : Tendsto (fun n : ℕ => -Real.log 2 + (n : ℝ)⁻¹ * Real.log |v 0|) atTop
        (𝓝 (-Real.log 2)) := by
      simpa using tendsto_const_nhds.add
        ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const (Real.log |v 0|))
    refine (EReal.tendsto_coe.2 hreal).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    rw [norm_cocycle_halfProjection_apply hn, ENNReal.log_ofReal_of_pos (by positivity),
      ← EReal.coe_mul, EReal.coe_eq_coe_iff, Real.log_mul (by positivity) hv0.ne', Real.log_pow,
      one_div, Real.log_inv]
    field_simp

/-- In a flag from `⊤` to `⊥`, every nonzero vector lies in some stratum `Wᵢ \ Wᵢ₊₁`. -/
theorem exists_stratum_of_flag {E : Type*} [AddCommGroup E] [Module ℝ E] {k : ℕ}
    {W : Fin (k + 1) → Submodule ℝ E} (h0 : W 0 = ⊤) (hl : W (Fin.last k) = ⊥) {v : E}
    (hv : v ≠ 0) : ∃ i : Fin k, v ∈ W i.castSucc ∧ v ∉ W i.succ := by
  classical
  have hex : ∃ m, ∃ h : m ≤ k, v ∉ W ⟨m, by omega⟩ :=
    ⟨k, le_rfl, by
      have : (⟨k, by omega⟩ : Fin (k + 1)) = Fin.last k := rfl
      rw [this, hl, Submodule.mem_bot]; exact hv⟩
  obtain ⟨hmk, hm⟩ := Nat.find_spec hex
  have hm0 : Nat.find hex ≠ 0 := by
    intro h0'
    have : (⟨Nat.find hex, by omega⟩ : Fin (k + 1)) = 0 := Fin.ext h0'
    rw [this, h0] at hm
    exact hm Submodule.mem_top
  refine ⟨⟨Nat.find hex - 1, by omega⟩, ?_, ?_⟩
  · have hmin := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
    push Not at hmin
    exact hmin (by omega)
  · have : (Fin.succ ⟨Nat.find hex - 1, by omega⟩ : Fin (k + 1)) = ⟨Nat.find hex, by omega⟩ :=
      Fin.ext (by simp; omega)
    rw [this]
    exact hm

/-- **The exponents of the example.** Any family `λ, V` with the almost-everywhere properties of
`ErgodicTheory.oseledets_filtration_singular` for the cocycle `diag(1/2, 0)` has exponents exactly
`−log 2` and `−∞`. -/
theorem range_exponents_halfProjection {μ : Measure X} [IsProbabilityMeasure μ] {k : ℕ}
    {lam : Fin k → EReal} {V : Fin (k + 1) → X → Submodule ℝ (EuclideanSpace ℝ (Fin 2))}
    (hV : ∀ᵐ x ∂μ, V 0 x = ⊤ ∧ V (Fin.last k) x = ⊥ ∧
        (∀ i : Fin k, V i.succ x < V i.castSucc x) ∧
        (∀ i : Fin k, ∀ v ∈ V i.castSucc x, v ∉ V i.succ x →
          Tendsto (fun n : ℕ => (((n : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (ENNReal.ofReal
              ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (cocycle (fun _ => halfProjection) T n x) v‖))
            atTop (𝓝 (lam i)))) :
    Set.range lam = {((-Real.log 2 : ℝ) : EReal), ⊥} := by
  obtain ⟨x, h0, hl, hlt, hgr⟩ := hV.exists
  have hval : ∀ i : Fin k, ∀ v ∈ V i.castSucc x, v ∉ V i.succ x →
      lam i = if v 0 = 0 then ⊥ else ((-Real.log 2 : ℝ) : EReal) :=
    fun i v hv hv' => tendsto_nhds_unique (hgr i v hv hv') (tendsto_growth_halfProjection x v)
  ext y
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, rfl⟩
    obtain ⟨v, hv, hv'⟩ := IsConcreteLE.exists_of_lt (hlt i)
    rw [hval i v hv hv']
    split_ifs <;> simp
  · have hstr : ∀ v : EuclideanSpace ℝ (Fin 2), v ≠ 0 →
        ∃ i, lam i = if v 0 = 0 then ⊥ else ((-Real.log 2 : ℝ) : EReal) := by
      intro v hv
      obtain ⟨i, hi, hi'⟩ := exists_stratum_of_flag (W := fun i => V i x) h0 hl hv
      exact ⟨i, hval i v hi hi'⟩
    rintro (rfl | rfl)
    · obtain ⟨i, hi⟩ := hstr (EuclideanSpace.single 0 1) (by simp)
      exact ⟨i, by simpa using hi⟩
    · obtain ⟨i, hi⟩ := hstr (EuclideanSpace.single 1 1) (by simp)
      exact ⟨i, by simpa using hi⟩

/-- **The singular Oseledets filtration of `diag(1/2, 0)`.** Over any ergodic system, the constant
singular cocycle `diag(1/2, 0)` has an Oseledets filtration (as in
`ErgodicTheory.oseledets_filtration_singular`) whose exponents are exactly `−log 2` and `−∞`. -/
theorem oseledets_filtration_halfProjection {μ : Measure X} [IsProbabilityMeasure μ]
    (hT : Ergodic T μ) :
    ∃ (k : ℕ) (lam : Fin k → EReal)
      (V : Fin (k + 1) → X → Submodule ℝ (EuclideanSpace ℝ (Fin 2))),
      StrictAnti lam ∧ Set.range lam = {((-Real.log 2 : ℝ) : EReal), ⊥} ∧
      (∀ i, MeasurableSubspace fun x => V i x) ∧
      ∀ᵐ x ∂μ,
        V 0 x = ⊤ ∧ V (Fin.last k) x = ⊥ ∧
        (∀ i : Fin k, V i.succ x < V i.castSucc x) ∧
        (∀ i : Fin (k + 1),
          Submodule.map (Matrix.toEuclideanCLM (𝕜 := ℝ) halfProjection).toLinearMap (V i x)
            ≤ V i (T x)) ∧
        (∀ i : Fin k, ∀ v ∈ V i.castSucc x, v ∉ V i.succ x →
          Tendsto (fun n : ℕ => (((n : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (ENNReal.ofReal
              ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (cocycle (fun _ => halfProjection) T n x) v‖))
            atTop (𝓝 (lam i))) := by
  have hint : IntegrableLogNorm (fun _ : X => halfProjection) μ :=
    integrable_const (μ := μ) _
  obtain ⟨k, lam, V, hs, -, hm, hae⟩ :=
    oseledets_filtration_singular hT (A := fun _ => halfProjection) measurable_const hint
  refine ⟨k, lam, V, hs, range_exponents_halfProjection (μ := μ) (T := T) (V := V) ?_, hm, hae⟩
  filter_upwards [hae] with x hx
  exact ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.2⟩

end ErgodicTheory
