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

/-- The chosen deterministic exponent sequence `lam : ℕ → ℝ` underlying the spectrum,
extracted from `exists_lam_tendsto_singularValue` via `Classical.choose`. It is antitone on
`[0, d)` and gives the a.e. σ-limits; both properties are recorded as `chosenLam_antitone`
and `chosenLam_tendsto`. The main definition is `exponents`, its `Fin d → ℝ`
restriction. -/
noncomputable def chosenLam : ℕ → ℝ :=
  Classical.choose (exists_lam_tendsto_singularValue hT hA hAmeas hint hint')

/-- The defining specification of `chosenLam`: antitonicity on `[0, d)` and the a.e.
per-singular-value σ-limit. -/
theorem chosenLam_spec :
    (∀ a b : ℕ, a ≤ b → b < d → chosenLam hT hA hAmeas hint hint' b
        ≤ chosenLam hT hA hAmeas hint hint' a) ∧
      ∀ i : ℕ, i < d → ∀ᵐ x ∂μ, Tendsto
        (fun n : ℕ => (n : ℝ)⁻¹ *
          Real.log ((Matrix.toEuclideanLin (cocycle A T n x)).singularValues i))
        atTop (𝓝 (chosenLam hT hA hAmeas hint hint' i)) :=
  Classical.choose_spec (exists_lam_tendsto_singularValue hT hA hAmeas hint hint')

/-- **The full sorted Lyapunov spectrum, with multiplicity, as a total `Fin d → ℝ`.**
Its `i`-th entry is the deterministic limit of `(1/n) log σᵢ(A⁽ⁿ⁾)`; the entries are
sorted in non-increasing order (largest exponent first) and each distinct exponent is
repeated according to its multiplicity. -/
noncomputable def exponents : Fin d → ℝ :=
  fun i => chosenLam hT hA hAmeas hint hint' (i : ℕ)

/-- **The spectrum is antitone**: `exponents` lists the Lyapunov exponents in
non-increasing order (largest first), counted with multiplicity. -/
theorem exponents_antitone : Antitone (exponents hT hA hAmeas hint hint') := by
  intro i j hij
  exact (chosenLam_spec hT hA hAmeas hint hint').1 (i : ℕ) (j : ℕ)
    (by exact_mod_cast hij) j.isLt

/-- **The defining σ-limit of the spectrum.** For each sorted index `i` and `μ`-a.e. `x`,
the normalized log of the `i`-th singular value of the cocycle iterate `A⁽ⁿ⁾` converges to
`exponents … i`. -/
theorem exponents_tendsto_log_singularValue (i : Fin d) :
    ∀ᵐ x ∂μ, Tendsto
      (fun n : ℕ => (n : ℝ)⁻¹ *
        Real.log ((Matrix.toEuclideanLin (cocycle A T n x)).singularValues (i : ℕ)))
      atTop (𝓝 (exponents hT hA hAmeas hint hint' i)) :=
  (chosenLam_spec hT hA hAmeas hint hint').2 (i : ℕ) i.isLt

/-- **`chosenLam` is determined on `[0, d)` by its defining limit.** If for `μ`-a.e. `x` the
normalized log of the `i`-th singular value of `A⁽ⁿ⁾` converges to `c` (with `i < d`), then
`chosenLam … i = c`; so the value does not depend on the choice made in the definition. -/
theorem chosenLam_eq_of_ae_tendsto {i : ℕ} (hi : i < d) {c : ℝ}
    (h : ∀ᵐ x ∂μ, Tendsto
      (fun n : ℕ => (n : ℝ)⁻¹ *
        Real.log ((Matrix.toEuclideanLin (cocycle A T n x)).singularValues i))
      atTop (𝓝 c)) :
    chosenLam hT hA hAmeas hint hint' i = c := by
  obtain ⟨x, hx, hcx⟩ := (((chosenLam_spec hT hA hAmeas hint hint').2 i hi).and h).exists
  exact tendsto_nhds_unique hx hcx

/-- **`exponents` is determined by its defining limit.** If for `μ`-a.e. `x` the normalized log
of the `i`-th singular value of `A⁽ⁿ⁾` converges to `c`, then `exponents … i = c`. -/
theorem exponents_eq_of_ae_tendsto {i : Fin d} {c : ℝ}
    (h : ∀ᵐ x ∂μ, Tendsto
      (fun n : ℕ => (n : ℝ)⁻¹ *
        Real.log ((Matrix.toEuclideanLin (cocycle A T n x)).singularValues (i : ℕ)))
      atTop (𝓝 c)) :
    exponents hT hA hAmeas hint hint' i = c :=
  chosenLam_eq_of_ae_tendsto hT hA hAmeas hint hint' i.isLt h

/-- **Characterization of the spectrum.** `exponents … i = c` if and only if, for `μ`-a.e. `x`,
the normalized log of the `i`-th singular value of `A⁽ⁿ⁾` converges to `c`. -/
theorem exponents_eq_iff {i : Fin d} {c : ℝ} :
    exponents hT hA hAmeas hint hint' i = c ↔ ∀ᵐ x ∂μ, Tendsto
      (fun n : ℕ => (n : ℝ)⁻¹ *
        Real.log ((Matrix.toEuclideanLin (cocycle A T n x)).singularValues (i : ℕ)))
      atTop (𝓝 c) :=
  ⟨fun h => h ▸ exponents_tendsto_log_singularValue hT hA hAmeas hint hint' i,
    exponents_eq_of_ae_tendsto hT hA hAmeas hint hint'⟩

/-- The top (largest) Lyapunov exponent, `exponents … 0`. Requires `d ≠ 0` (the index `0`
is `⟨0, _⟩ : Fin d`), which is available from `[NeZero d]`. -/
noncomputable def topExponent : ℝ :=
  exponents hT hA hAmeas hint hint' ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩

/-- **Exponents and eigenvalues of the Oseledets limit.** For `μ`-a.e. `x` and every sorted
index `i`, the exponential
of the `i`-th Lyapunov exponent is the `i`-th sorted eigenvalue of the Oseledets limit
matrix `Λ x`: `exp (exponents … i) = eigenvalues₀ (Λ x) i`.

Proof: combine `oseledetsLimit_eigenvalues₀_eq` (eigenvalues of `Λ` are `e^{lamSing}`)
with the identification `lamSing A T x i = exponents … i` valid a.e. -/
theorem exp_exponents_eq_eigenvalues₀_oseledetsLimit :
    ∀ᵐ x ∂μ, ∀ (hH : (oseledetsLimit A T x).IsHermitian) (i : Fin (Fintype.card (Fin d))),
      Real.exp (exponents hT hA hAmeas hint hint'
          ⟨(i : ℕ), lt_of_lt_of_eq i.isLt (Fintype.card_fin d)⟩)
        = hH.eigenvalues₀ i := by
  -- a.e., the σ-limit holds at every index, so `lamSing A T x i = exponents … i`
  have hlam : ∀ᵐ x ∂μ, ∀ i : Fin d,
      lamSing A T x (i : ℕ) = exponents hT hA hAmeas hint hint' i := by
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
