/-
Copyright (c) 2026 Marcel Morgenstern. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcel Morgenstern
-/
module

public import ErgodicTheory.Lyapunov.OseledetsLimit.Limit
public import ErgodicTheory.Lyapunov.Extensions.Corollaries

/-!
# The Lyapunov spectrum

This module packages the deterministic Lyapunov spectrum produced by
`ErgodicTheory.exists_lam_tendsto_singularValue` as the sorted exponent vector, with
multiplicity,

`exponents A T hT hA hAmeas hint hint' : Fin d → ℝ`.

For an ergodic, invertible, log-integrable matrix cocycle (the standing hypotheses
`hT : Ergodic T μ`, `hA : ∀ x, (A x).det ≠ 0`, `hAmeas : Measurable A`,
`hint : IntegrableLogNorm A μ`, `hint' : IntegrableLogNorm (fun x => (A x)⁻¹) μ`,
together with `[IsProbabilityMeasure μ]`), `exponents` is the antitone `Fin d → ℝ` whose
`i`-th entry is the deterministic limit of `(1/n) log σᵢ(A⁽ⁿ⁾)`. Exponent sums, the
determinant identity and the exterior characterization are stated in terms of it.

## Main definitions

* `ErgodicTheory.exponents` — the sorted, with-multiplicity Lyapunov spectrum, as a total
  `Fin d → ℝ`, obtained by `Classical.choose`-ing the `lam : ℕ → ℝ` of
  `exists_lam_tendsto_singularValue` and restricting it to `Fin d`.
* `ErgodicTheory.topExponent` — the largest exponent `exponents … 0`.

## Main results

* `ErgodicTheory.exponents_antitone` — the spectrum is antitone (largest first).
* `ErgodicTheory.exponents_tendsto_log_singularValue` — for each `i`, a.e. `x`, the normalized
  log of the `i`-th singular value of `A⁽ⁿ⁾` converges to `exponents … i`.
* `ErgodicTheory.exp_exponents_eq_eigenvalues₀_oseledetsLimit` — exponents and eigenvalues:
  a.e. `x`, for every sorted index `i`, `exp (exponents … i)` is the `i`-th sorted
  eigenvalue of the Oseledets limit `Λ x`.

## References

* M. Viana, *Lectures on Lyapunov Exponents*, Cambridge Studies in Adv. Math. **145** (2014).
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace ErgodicTheory

variable {X : Type*} [MeasurableSpace X] {d : ℕ} [NeZero d]
variable {μ : Measure X} {T : X → X}

section Spectrum

variable [IsProbabilityMeasure μ] (hT : Ergodic T μ)
    {A : X → Matrix (Fin d) (Fin d) ℝ} (hA : ∀ x, (A x).det ≠ 0) (hAmeas : Measurable A)
    (hint : IntegrableLogNorm A μ) (hint' : IntegrableLogNorm (fun x => (A x)⁻¹) μ)

/-- The chosen deterministic exponent sequence `lam : ℕ → ℝ` underlying the spectrum: a sequence
as in `exists_lam_tendsto_singularValue` if one exists, and `0` otherwise. Under the hypotheses of
the Oseledets theorem it is antitone on
`[0, d)` and gives the a.e. σ-limits; both properties are recorded as `chosenLam_antitone`
and `chosenLam_tendsto`. The main definition is `exponents`, its `Fin d → ℝ`
restriction. -/
noncomputable def chosenLam (μ : Measure X) (T : X → X)
    {d : ℕ} (A : X → Matrix (Fin d) (Fin d) ℝ) : ℕ → ℝ :=
  open Classical in
  if h : ∃ lam : ℕ → ℝ, (∀ a b : ℕ, a ≤ b → b < d → lam b ≤ lam a) ∧
      ∀ i : ℕ, i < d → ∀ᵐ x ∂μ, Tendsto
        (fun n : ℕ => (n : ℝ)⁻¹ *
          Real.log ((Matrix.toEuclideanLin (cocycle A T n x)).singularValues i))
        atTop (𝓝 (lam i))
  then Classical.choose h else 0

include hT hA hAmeas hint hint' in
/-- The defining specification of `chosenLam`: antitonicity on `[0, d)` and the a.e.
per-singular-value σ-limit. -/
theorem chosenLam_spec :
    (∀ a b : ℕ, a ≤ b → b < d → chosenLam μ T A b
        ≤ chosenLam μ T A a) ∧
      ∀ i : ℕ, i < d → ∀ᵐ x ∂μ, Tendsto
        (fun n : ℕ => (n : ℝ)⁻¹ *
          Real.log ((Matrix.toEuclideanLin (cocycle A T n x)).singularValues i))
        atTop (𝓝 (chosenLam μ T A i)) := by
  have h := exists_lam_tendsto_singularValue hT hA hAmeas hint hint'
  simp only [chosenLam, h, ↓reduceDIte]
  exact Classical.choose_spec h

/-- **The full sorted Lyapunov spectrum, with multiplicity, as a total `Fin d → ℝ`.**
Its `i`-th entry is the deterministic limit of `(1/n) log σᵢ(A⁽ⁿ⁾)`; the entries are
sorted in non-increasing order (largest exponent first) and each distinct exponent is
repeated according to its multiplicity. -/
noncomputable def exponents (μ : Measure X) (T : X → X)
    {d : ℕ} (A : X → Matrix (Fin d) (Fin d) ℝ) : Fin d → ℝ :=
  fun i => chosenLam μ T A (i : ℕ)

include hT hA hAmeas hint hint' in
/-- **The spectrum is antitone**: `exponents` lists the Lyapunov exponents in
non-increasing order (largest first), counted with multiplicity. -/
theorem exponents_antitone : Antitone (exponents μ T A) := by
  intro i j hij
  exact (chosenLam_spec hT hA hAmeas hint hint').1 (i : ℕ) (j : ℕ)
    (by exact_mod_cast hij) j.isLt

include hT hA hAmeas hint hint' in
/-- **The defining σ-limit of the spectrum.** For each sorted index `i` and `μ`-a.e. `x`,
the normalized log of the `i`-th singular value of the cocycle iterate `A⁽ⁿ⁾` converges to
`exponents … i`. -/
theorem exponents_tendsto_log_singularValue (i : Fin d) :
    ∀ᵐ x ∂μ, Tendsto
      (fun n : ℕ => (n : ℝ)⁻¹ *
        Real.log ((Matrix.toEuclideanLin (cocycle A T n x)).singularValues (i : ℕ)))
      atTop (𝓝 (exponents μ T A i)) :=
  (chosenLam_spec hT hA hAmeas hint hint').2 (i : ℕ) i.isLt

include hT hA hAmeas hint hint' in
/-- **`chosenLam` is determined on `[0, d)` by its defining limit.** If for `μ`-a.e. `x` the
normalized log of the `i`-th singular value of `A⁽ⁿ⁾` converges to `c` (with `i < d`), then
`chosenLam … i = c`; so the value does not depend on the choice made in the definition. -/
theorem chosenLam_eq_of_ae_tendsto {i : ℕ} (hi : i < d) {c : ℝ}
    (h : ∀ᵐ x ∂μ, Tendsto
      (fun n : ℕ => (n : ℝ)⁻¹ *
        Real.log ((Matrix.toEuclideanLin (cocycle A T n x)).singularValues i))
      atTop (𝓝 c)) :
    chosenLam μ T A i = c := by
  obtain ⟨x, hx, hcx⟩ := (((chosenLam_spec hT hA hAmeas hint hint').2 i hi).and h).exists
  exact tendsto_nhds_unique hx hcx

include hT hA hAmeas hint hint' in
/-- **`exponents` is determined by its defining limit.** If for `μ`-a.e. `x` the normalized log
of the `i`-th singular value of `A⁽ⁿ⁾` converges to `c`, then `exponents … i = c`. -/
theorem exponents_eq_of_ae_tendsto {i : Fin d} {c : ℝ}
    (h : ∀ᵐ x ∂μ, Tendsto
      (fun n : ℕ => (n : ℝ)⁻¹ *
        Real.log ((Matrix.toEuclideanLin (cocycle A T n x)).singularValues (i : ℕ)))
      atTop (𝓝 c)) :
    exponents μ T A i = c :=
  chosenLam_eq_of_ae_tendsto hT hA hAmeas hint hint' i.isLt h

include hT hA hAmeas hint hint' in
/-- **Characterization of the spectrum.** `exponents … i = c` if and only if, for `μ`-a.e. `x`,
the normalized log of the `i`-th singular value of `A⁽ⁿ⁾` converges to `c`. -/
theorem exponents_eq_iff {i : Fin d} {c : ℝ} :
    exponents μ T A i = c ↔ ∀ᵐ x ∂μ, Tendsto
      (fun n : ℕ => (n : ℝ)⁻¹ *
        Real.log ((Matrix.toEuclideanLin (cocycle A T n x)).singularValues (i : ℕ)))
      atTop (𝓝 c) :=
  ⟨fun h => h ▸ exponents_tendsto_log_singularValue hT hA hAmeas hint hint' i,
    exponents_eq_of_ae_tendsto hT hA hAmeas hint hint'⟩

/-- The top (largest) Lyapunov exponent, `exponents … 0`. Requires `d ≠ 0` (the index `0`
is `⟨0, _⟩ : Fin d`), which is available from `[NeZero d]`. -/
noncomputable def topExponent (μ : Measure X) (T : X → X)
    (A : X → Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  exponents μ T A ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩

include hT hA hAmeas hint hint' in
/-- **Exponents and eigenvalues of the Oseledets limit.** For `μ`-a.e. `x` and every sorted
index `i`, the exponential
of the `i`-th Lyapunov exponent is the `i`-th sorted eigenvalue of the Oseledets limit
matrix `Λ x`: `exp (exponents … i) = eigenvalues₀ (Λ x) i`.

Proof: combine `oseledetsLimit_eigenvalues₀_eq` (eigenvalues of `Λ` are `e^{lamSing}`)
with the identification `lamSing A T x i = exponents … i` valid a.e. -/
theorem exp_exponents_eq_eigenvalues₀_oseledetsLimit :
    ∀ᵐ x ∂μ, ∀ (hH : (oseledetsLimit A T x).IsHermitian) (i : Fin (Fintype.card (Fin d))),
      Real.exp (exponents μ T A
          ⟨(i : ℕ), lt_of_lt_of_eq i.isLt (Fintype.card_fin d)⟩)
        = hH.eigenvalues₀ i := by
  have hlam : ∀ᵐ x ∂μ, ∀ i : Fin d,
      lamSing A T x (i : ℕ) = exponents μ T A i := by
    rw [ae_all_iff]
    intro i
    filter_upwards [exponents_tendsto_log_singularValue hT hA hAmeas hint hint' i] with x hx
    exact lamSing_eq_of_tendsto hx
  filter_upwards [oseledetsLimit_eigenvalues₀_eq hT hA hAmeas hint hint', hlam]
    with x hx hlamx
  intro hH i
  have hid : (i : ℕ) < d := lt_of_lt_of_eq i.isLt (Fintype.card_fin d)
  rw [← hlamx ⟨(i : ℕ), hid⟩, ← hx hH i]

end Spectrum

end ErgodicTheory
