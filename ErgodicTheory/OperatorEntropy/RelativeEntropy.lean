/-
Copyright (c) 2026 Marcel Morgenstern. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcel Morgenstern
-/
import ErgodicTheory.OperatorEntropy.Basic
import ErgodicTheory.OperatorEntropy.Klein
import ErgodicTheory.OperatorEntropy.Additivity
import ErgodicTheory.OperatorEntropy.KroneckerSpectrum

/-!
# Umegaki relative entropy: definition, support condition, Klein's inequality

The **Umegaki relative entropy** of two finite-dimensional states is
`D(ρ‖σ) = Tr ρ (log ρ − log σ)` when `supp ρ ⊆ supp σ`, and `D(ρ‖σ) = +∞` otherwise.

This module provides

* `relEntropyReal ρ σ : ℝ` — the spectral/overlap formula
  `∑ₖ pₖ log pₖ − ∑ₖ,ₘ |⟨eₖ|fₘ⟩|² pₖ log qₘ` (with Mathlib's `log 0 = 0`).  It is the Umegaki
  relative entropy **only under the support condition** `ρ.SupportLE σ`; off that condition the
  formula is a meaningless real number (it can even be negative), so every theorem about
  `relEntropyReal` that is meant as a statement about relative entropy carries a support
  (or faithfulness) hypothesis.
* `DensityMatrix.SupportLE ρ σ` — the support condition `ker σ ⊆ ker ρ` (equivalently
  `supp ρ ⊆ supp σ`).
* `relEntropy ρ σ : EReal` — the relative entropy: `relEntropyReal ρ σ` under the support
  condition, `⊤` otherwise.

## Main results

* `relEntropyReal_nonneg` — Klein/Gibbs: `0 ≤ relEntropyReal ρ σ` under the support condition
  (a direct application of the scalar Klein inequality `klein_scalar`).
* `relEntropy_nonneg` — `0 ≤ relEntropy ρ σ` **unconditionally** for all states.
* `relEntropy_self_eq_zero`, `relEntropy_conj_invariant` — `D(ρ‖ρ) = 0` and unitary invariance.
* `relEntropy_eq_traceLog` — the trace form `Tr ρ (log ρ − log σ)` under the support condition.
* `supportLE_of_kraus`, `supportLE_isometry_iff` — the support condition is preserved by any
  Kraus map, and is invariant under isometric embeddings.

The data-processing inequality for general CPTP maps (Kraus form, `n → m`) is
`KrausChannel.relEntropy_le` in `OperatorEntropy/DataProcessing/Kraus.lean`.
-/

open Matrix Real
open scoped ComplexOrder Kronecker

noncomputable section

namespace ErgodicTheory.OperatorEntropy

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ## Spectral data abbreviations -/

/-- Sorted real eigenvalues of a density matrix. -/
def DensityMatrix.eig (ρ : DensityMatrix n) : n → ℝ := ρ.posSemidef.1.eigenvalues

/-- The eigenvector unitary (its columns are the eigenvectors), as a plain matrix. -/
def DensityMatrix.eigVec (ρ : DensityMatrix n) : Matrix n n ℂ :=
  (ρ.posSemidef.1.eigenvectorUnitary : Matrix n n ℂ)

/-- The eigenbasis-overlap matrix `D k m = |⟨e_k(ρ) | f_m(σ)⟩|²`, where `e_k` are ρ's
eigenvectors and `f_m` are σ's.  Realized as `normSq` of `(ρ.eigVecᴴ σ.eigVec) k m`.
This is the doubly stochastic matrix fed to `klein_scalar`. -/
def crossOverlap (ρ σ : DensityMatrix n) (k m : n) : ℝ :=
  Complex.normSq ((star ρ.eigVec * σ.eigVec) k m)

/-! ## (1) The Umegaki relative entropy (spectral / overlap form) -/

/-- The **spectral relative-entropy formula** `∑ₖ pₖ log pₖ − ∑ₖ,ₘ |⟨eₖ|fₘ⟩|² pₖ log qₘ`, with
`p, e` the eigenvalues/eigenvectors of `ρ` and `q, f` those of `σ`; equivalently
`Tr ρ log ρ − Tr ρ log σ` with the matrix logarithms taken in the functional calculus with the
convention `log 0 = 0` (`relEntropyReal_eq_traceLog`).

This is the Umegaki relative entropy `D(ρ‖σ)` **only when `ρ.SupportLE σ`**.  Off the support
condition the true value is `+∞` and this formula returns a junk real number; use `relEntropy`
(which is `EReal`-valued and equals `⊤` there) for statements about relative entropy. -/
def relEntropyReal (ρ σ : DensityMatrix n) : ℝ :=
  (∑ k, ρ.eig k * Real.log (ρ.eig k))
    - ∑ k, ∑ m, crossOverlap ρ σ k m * ρ.eig k * Real.log (σ.eig m)

/-- **Trace–spectral bridge (real part).**  Expanding both spectral decompositions, the trace
`Tr(ρ · f(τ))` (with `f(τ)` the Hermitian functional calculus of `τ` at `f`) is the real double
sum `∑ₖ,ₘ pₖ |⟨eₖ|gₘ⟩|² f(qₘ)` with `p, e` the eigendata of `ρ` and `q, g` that of `τ`.  This is
the workhorse identifying the spectral form of relative entropy with its trace form. -/
lemma trace_val_mul_cfc_re (ρ τ : DensityMatrix n) (f : ℝ → ℝ) :
    (ρ.val * τ.posSemidef.1.cfc f).trace.re
      = ∑ k, ∑ m, ρ.eig k * Complex.normSq ((star ρ.eigVec * τ.eigVec) k m) * f (τ.eig m) := by
  have hρ : ρ.val
      = ρ.eigVec * diagonal (fun k => (ρ.eig k : ℂ)) * star ρ.eigVec := by
    unfold DensityMatrix.eigVec
    have h := ρ.posSemidef.1.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    have hRC : (RCLike.ofReal ∘ ρ.posSemidef.1.eigenvalues) = fun k => (ρ.eig k : ℂ) := by
      funext k; rfl
    rw [hRC] at h
    convert h using 2
  have hτ : τ.posSemidef.1.cfc f
      = τ.eigVec * diagonal (fun m => (f (τ.eig m) : ℂ)) * star τ.eigVec := by
    unfold DensityMatrix.eigVec
    have h : τ.posSemidef.1.cfc f
        = (τ.posSemidef.1.eigenvectorUnitary : Matrix n n ℂ)
          * diagonal (RCLike.ofReal ∘ f ∘ τ.posSemidef.1.eigenvalues)
          * star (τ.posSemidef.1.eigenvectorUnitary : Matrix n n ℂ) := by
      simp only [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
    have hRC : (RCLike.ofReal ∘ f ∘ τ.posSemidef.1.eigenvalues)
        = fun m => (f (τ.eig m) : ℂ) := by funext m; rfl
    rw [hRC] at h
    convert h using 2
  have hsQ : star (star ρ.eigVec * τ.eigVec) = star τ.eigVec * ρ.eigVec := by
    rw [star_mul, star_star]
  have e1 : ρ.val * τ.posSemidef.1.cfc f
      = ρ.eigVec * (diagonal (fun k => (ρ.eig k : ℂ)) * star ρ.eigVec * τ.posSemidef.1.cfc f) := by
    rw [hρ]; simp only [mul_assoc]
  have e2 : diagonal (fun k => (ρ.eig k : ℂ)) * star ρ.eigVec * τ.posSemidef.1.cfc f * ρ.eigVec
      = diagonal (fun k => (ρ.eig k : ℂ)) * (star ρ.eigVec * τ.posSemidef.1.cfc f * ρ.eigVec) := by
    simp only [mul_assoc]
  have e3 : star ρ.eigVec
        * (τ.eigVec * diagonal (fun m => (f (τ.eig m) : ℂ)) * star τ.eigVec) * ρ.eigVec
      = star ρ.eigVec * τ.eigVec * diagonal (fun m => (f (τ.eig m) : ℂ))
        * (star τ.eigVec * ρ.eigVec) := by
    simp only [mul_assoc]
  have htrace : (ρ.val * τ.posSemidef.1.cfc f).trace
      = ∑ k, ∑ m, (ρ.eig k : ℂ) * (Complex.normSq ((star ρ.eigVec * τ.eigVec) k m) : ℂ)
          * (f (τ.eig m) : ℂ) := by
    rw [e1, Matrix.trace_mul_comm, e2, hτ, e3, ← hsQ]
    simp only [Matrix.trace, Matrix.diag_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hMkk : (star ρ.eigVec * τ.eigVec * diagonal (fun m => (f (τ.eig m) : ℂ))
          * star (star ρ.eigVec * τ.eigVec)) k k
        = ∑ m, (Complex.normSq ((star ρ.eigVec * τ.eigVec) k m) : ℂ) * (f (τ.eig m) : ℂ) := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Matrix.mul_diagonal, Matrix.star_apply, Complex.star_def, mul_right_comm,
        Complex.mul_conj]
    simp only [Matrix.diagonal_mul]
    rw [hMkk, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    ring
  rw [htrace]
  have hcast : ∀ k m, (ρ.eig k : ℂ) * (Complex.normSq ((star ρ.eigVec * τ.eigVec) k m) : ℂ)
        * (f (τ.eig m) : ℂ)
      = ((ρ.eig k * Complex.normSq ((star ρ.eigVec * τ.eigVec) k m) * f (τ.eig m) : ℝ) : ℂ) := by
    intro k m; push_cast; ring
  simp only [hcast, ← Complex.ofReal_sum, Complex.ofReal_re]

/-- **Unconditional trace decomposition.**  `D(ρ‖σ) = Tr(ρ log ρ) − Tr(ρ log σ)`, with the two
matrix logarithms supplied by the Hermitian functional calculus.  No faithfulness hypothesis is
needed (the `Real.log 0 = 0` convention makes both traces total). -/
lemma relEntropyReal_eq_trace (ρ σ : DensityMatrix n) :
    relEntropyReal ρ σ
      = (ρ.val * ρ.posSemidef.1.cfc Real.log).trace.re
        - (ρ.val * σ.posSemidef.1.cfc Real.log).trace.re := by
  rw [trace_val_mul_cfc_re ρ ρ Real.log, trace_val_mul_cfc_re ρ σ Real.log]
  simp only [relEntropyReal]
  congr 1
  · have hρ1 : star ρ.eigVec * ρ.eigVec = 1 := by
      unfold DensityMatrix.eigVec; exact Unitary.coe_star_mul_self _
    simp only [hρ1]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h0 : ∀ m ∈ Finset.univ, m ≠ k →
        ρ.eig k * Complex.normSq ((1 : Matrix n n ℂ) k m) * Real.log (ρ.eig m) = 0 := by
      intro m _ hmk
      rw [Matrix.one_apply_ne (Ne.symm hmk), Complex.normSq_zero, mul_zero, zero_mul]
    rw [Finset.sum_eq_single k h0 (fun hk => absurd (Finset.mem_univ k) hk),
      Matrix.one_apply_eq, Complex.normSq_one, mul_one]
  · simp only [crossOverlap]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => ?_
    ring

/-- Recognizability bridge: the spectral form equals the trace form `Tr (ρ · (log ρ − log σ))`
built from the matrix logarithm via the Hermitian continuous functional calculus
`Matrix.IsHermitian.cfc Real.log` (purpose-built for matrices).  Provides the textbook
identification with the Umegaki definition `D(ρ‖σ) = Tr ρ (log ρ − log σ)`.  It holds
unconditionally — no faithfulness hypothesis on `σ` is needed (the `Real.log 0 = 0` convention
makes both traces total). -/
theorem relEntropyReal_eq_traceLog (ρ σ : DensityMatrix n) :
    relEntropyReal ρ σ
      = (ρ.val * (ρ.posSemidef.1.cfc Real.log - σ.posSemidef.1.cfc Real.log)).trace.re := by
  rw [relEntropyReal_eq_trace, mul_sub, Matrix.trace_sub, Complex.sub_re]

/-! ## The support condition -/

/-- The **support condition** `supp ρ ⊆ supp σ`, stated as `ker σ ⊆ ker ρ`: every vector killed
by `σ` is killed by `ρ`.  This is exactly the condition under which the Umegaki relative entropy
`D(ρ‖σ)` is finite. -/
def DensityMatrix.SupportLE (ρ σ : DensityMatrix n) : Prop :=
  ∀ v : n → ℂ, σ.val *ᵥ v = 0 → ρ.val *ᵥ v = 0

/-- The support condition is reflexive. -/
theorem DensityMatrix.supportLE_refl (ρ : DensityMatrix n) : ρ.SupportLE ρ := fun _ h => h

/-- A faithful (positive-definite) `σ` dominates every state. -/
theorem DensityMatrix.supportLE_of_posDef (ρ : DensityMatrix n) {σ : DensityMatrix n}
    (hσ : σ.val.PosDef) : ρ.SupportLE σ := by
  intro v hv
  have hinj : Function.Injective σ.val.mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr hσ.isUnit
  have : v = 0 := hinj (by rw [hv, Matrix.mulVec_zero])
  rw [this, Matrix.mulVec_zero]

/-- The spectral decomposition `ρ = U diag(p) Uᴴ` of a density matrix. -/
lemma DensityMatrix.val_eq_spectral (ρ : DensityMatrix n) :
    ρ.val = ρ.eigVec * diagonal (fun k => (ρ.eig k : ℂ)) * star ρ.eigVec := by
  unfold DensityMatrix.eigVec
  have h := ρ.posSemidef.1.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at h
  have hRC : (RCLike.ofReal ∘ ρ.posSemidef.1.eigenvalues) = fun k => (ρ.eig k : ℂ) := by
    funext k; rfl
  rw [hRC] at h
  convert h using 2

/-- The `m`-th column of `σ.eigVec` is an eigenvector of `σ` with eigenvalue `σ.eig m`. -/
lemma DensityMatrix.mulVec_eigVec_col (σ : DensityMatrix n) (m : n) :
    σ.val *ᵥ (fun i => σ.eigVec i m) = (σ.eig m : ℂ) • (fun i => σ.eigVec i m) := by
  have h := σ.posSemidef.1.mulVec_eigenvectorBasis m
  have hcol : (fun i => σ.eigVec i m) = (σ.posSemidef.1.eigenvectorBasis m).ofLp := by
    funext i; simp [DensityMatrix.eigVec, IsHermitian.eigenvectorUnitary_apply]
  rw [hcol, h]
  funext i
  simp [DensityMatrix.eig, Complex.real_smul]

/-- The `ρ`-expectation of the `m`-th eigenvector `fₘ` of `σ` is `∑ₖ pₖ |⟨eₖ|fₘ⟩|²`. -/
lemma DensityMatrix.qform_eigVec_col (ρ σ : DensityMatrix n) (m : n) :
    star (fun i => σ.eigVec i m) ⬝ᵥ (ρ.val *ᵥ (fun i => σ.eigVec i m))
      = ∑ k, ((ρ.eig k * crossOverlap ρ σ k m : ℝ) : ℂ) := by
  have h1 : star (fun i => σ.eigVec i m) ⬝ᵥ (ρ.val *ᵥ (fun i => σ.eigVec i m))
      = (star σ.eigVec * ρ.val * σ.eigVec) m m := by
    simp only [dotProduct, mulVec, Matrix.mul_apply, Pi.star_apply, Matrix.star_apply,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [h1, DensityMatrix.val_eq_spectral ρ]
  have h2 : star σ.eigVec * (ρ.eigVec * diagonal (fun k => (ρ.eig k : ℂ)) * star ρ.eigVec)
      * σ.eigVec = star (star ρ.eigVec * σ.eigVec) * diagonal (fun k => (ρ.eig k : ℂ))
        * (star ρ.eigVec * σ.eigVec) := by
    simp only [star_mul, star_star, mul_assoc]
  rw [h2, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_diagonal, Matrix.star_apply, crossOverlap]
  push_cast
  rw [Complex.normSq_eq_conj_mul_self, Complex.star_def]
  ring

/-- **The support condition in spectral form.**  If `supp ρ ⊆ supp σ`, then every eigenvector of
`σ` with eigenvalue `0` is orthogonal to every eigenvector of `ρ` with nonzero eigenvalue:
`|⟨eₖ|fₘ⟩|² pₖ = 0` whenever `qₘ = 0`. -/
theorem DensityMatrix.SupportLE.overlap_eq_zero {ρ σ : DensityMatrix n} (h : ρ.SupportLE σ)
    {m : n} (hm : σ.eig m = 0) (k : n) : crossOverlap ρ σ k m * ρ.eig k = 0 := by
  have hker : σ.val *ᵥ (fun i => σ.eigVec i m) = 0 := by
    rw [DensityMatrix.mulVec_eigVec_col, hm, Complex.ofReal_zero, zero_smul]
  have hq := DensityMatrix.qform_eigVec_col ρ σ m
  rw [h _ hker, dotProduct_zero, ← Complex.ofReal_sum] at hq
  have hsum : ∑ k, ρ.eig k * crossOverlap ρ σ k m = 0 := by exact_mod_cast hq.symm
  have hnn : ∀ k ∈ Finset.univ, 0 ≤ ρ.eig k * crossOverlap ρ σ k m := fun k _ =>
    mul_nonneg (ρ.eigenvalues_nonneg k) (Complex.normSq_nonneg _)
  have := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum k (Finset.mem_univ k)
  rw [mul_comm]; exact this

/-- **Kraus maps preserve the support condition.**  If `ρ' = ∑ᵢ Kᵢ ρ Kᵢᴴ` and
`σ' = ∑ᵢ Kᵢ σ Kᵢᴴ` for a finite family of (rectangular) operators `Kᵢ`, then
`supp ρ ⊆ supp σ` implies `supp ρ' ⊆ supp σ'`.  No trace-preservation is needed. -/
theorem DensityMatrix.SupportLE.kraus {m : Type*} [Fintype m] [DecidableEq m]
    {ι : Type*} [Fintype ι] (K : ι → Matrix m n ℂ) {ρ σ : DensityMatrix n}
    {ρ' σ' : DensityMatrix m} (hρ' : ρ'.val = ∑ i, K i * ρ.val * (K i)ᴴ)
    (hσ' : σ'.val = ∑ i, K i * σ.val * (K i)ᴴ) (h : ρ.SupportLE σ) : ρ'.SupportLE σ' := by
  intro v hv
  have hterm : ∀ i, star v ⬝ᵥ ((K i * σ.val * (K i)ᴴ) *ᵥ v)
      = star ((K i)ᴴ *ᵥ v) ⬝ᵥ (σ.val *ᵥ ((K i)ᴴ *ᵥ v)) := by
    intro i
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
  have hnn : ∀ i ∈ Finset.univ, 0 ≤ star ((K i)ᴴ *ᵥ v) ⬝ᵥ (σ.val *ᵥ ((K i)ᴴ *ᵥ v)) :=
    fun i _ => σ.posSemidef.dotProduct_mulVec_nonneg _
  have hsum : ∑ i, star ((K i)ᴴ *ᵥ v) ⬝ᵥ (σ.val *ᵥ ((K i)ᴴ *ᵥ v)) = 0 := by
    have : star v ⬝ᵥ (σ'.val *ᵥ v) = 0 := by rw [hv, dotProduct_zero]
    rw [hσ', Matrix.sum_mulVec, dotProduct_sum] at this
    simpa only [hterm] using this
  have hzero : ∀ i, σ.val *ᵥ ((K i)ᴴ *ᵥ v) = 0 := fun i =>
    σ.posSemidef.dotProduct_mulVec_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum i (Finset.mem_univ i))
  rw [hρ', Matrix.sum_mulVec]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h _ (hzero i), Matrix.mulVec_zero]

/-- **Isometric invariance of the support condition.**  For an isometry `V` (`Vᴴ V = 1`) and
`ρ' = V ρ Vᴴ`, `σ' = V σ Vᴴ`: `supp ρ' ⊆ supp σ'` iff `supp ρ ⊆ supp σ`. -/
theorem DensityMatrix.supportLE_isometry_iff {N : Type*} [Fintype N] [DecidableEq N]
    (V : Matrix N n ℂ) (hV : Vᴴ * V = 1) {ρ σ : DensityMatrix n} {ρ' σ' : DensityMatrix N}
    (hρ' : ρ'.val = V * ρ.val * Vᴴ) (hσ' : σ'.val = V * σ.val * Vᴴ) :
    ρ'.SupportLE σ' ↔ ρ.SupportLE σ := by
  constructor
  · intro h w hw
    have h1 : σ'.val *ᵥ (V *ᵥ w) = 0 := by
      rw [hσ', Matrix.mulVec_mulVec, Matrix.mul_assoc, hV, Matrix.mul_one,
        ← Matrix.mulVec_mulVec, hw,
        Matrix.mulVec_zero]
    have h2 := h _ h1
    rw [hρ', Matrix.mulVec_mulVec, Matrix.mul_assoc, hV, Matrix.mul_one,
      ← Matrix.mulVec_mulVec] at h2
    have h3 := congrArg (fun x => Vᴴ *ᵥ x) h2
    rwa [Matrix.mulVec_mulVec, hV, Matrix.one_mulVec, Matrix.mulVec_zero] at h3
  · intro h v hv
    have h1 : σ.val *ᵥ (Vᴴ *ᵥ v) = 0 := by
      have := congrArg (fun x => Vᴴ *ᵥ x) hv
      rwa [hσ', Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hV, Matrix.one_mul,
        ← Matrix.mulVec_mulVec, Matrix.mulVec_zero] at this
    rw [hρ', ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h _ h1, Matrix.mulVec_zero]

/-! ## Klein nonnegativity -/

/-- **Klein's inequality / nonnegativity of relative entropy (Gibbs' inequality).**
`0 ≤ D(ρ‖σ)` whenever `supp ρ ⊆ supp σ`.

Proof: a direct `klein_scalar` instantiation with `p = ρ.eig`, `s = σ.eig` and the doubly
stochastic overlap matrix `D k m = |(ρ.eigVecᴴ σ.eigVec) k m|²`; the support side condition of
`klein_scalar` (`sₘ = 0 ⇒ D k m pₖ = 0`) is exactly `DensityMatrix.SupportLE.overlap_eq_zero`. -/
theorem relEntropyReal_nonneg (ρ σ : DensityMatrix n) (hsupp : ρ.SupportLE σ) :
    0 ≤ relEntropyReal ρ σ := by
  set Q : Matrix n n ℂ := star ρ.eigVec * σ.eigVec with hQ_def
  simp only [relEntropyReal, crossOverlap, ← hQ_def]
  have hρss : star ρ.eigVec * ρ.eigVec = 1 := by
    unfold DensityMatrix.eigVec; exact Unitary.coe_star_mul_self _
  have hρss' : ρ.eigVec * star ρ.eigVec = 1 := by
    unfold DensityMatrix.eigVec; exact Unitary.coe_mul_star_self _
  have hσss : star σ.eigVec * σ.eigVec = 1 := by
    unfold DensityMatrix.eigVec; exact Unitary.coe_star_mul_self _
  have hσss' : σ.eigVec * star σ.eigVec = 1 := by
    unfold DensityMatrix.eigVec; exact Unitary.coe_mul_star_self _
  have hsQ : star Q = star σ.eigVec * ρ.eigVec := by
    rw [hQ_def, star_mul, star_star]
  have hQss' : Q * star Q = 1 := by
    rw [hsQ, hQ_def, mul_assoc, ← mul_assoc σ.eigVec, hσss', one_mul, hρss]
  have hQss : star Q * Q = 1 := by
    rw [hsQ, hQ_def, mul_assoc, ← mul_assoc ρ.eigVec, hρss', one_mul, hσss]
  have hp : ∀ k, 0 ≤ ρ.eig k := fun k => ρ.eigenvalues_nonneg k
  have hs : ∀ m, 0 ≤ σ.eig m := fun m => σ.eigenvalues_nonneg m
  have hD : ∀ k m, 0 ≤ Complex.normSq (Q k m) := fun k m => Complex.normSq_nonneg _
  have hrow : ∀ k, (∑ m, Complex.normSq (Q k m)) = 1 := by
    intro k
    have hc : ((∑ m, Complex.normSq (Q k m) : ℝ) : ℂ) = 1 := by
      rw [Complex.ofReal_sum]
      have he : (∑ m, ((Complex.normSq (Q k m) : ℝ) : ℂ)) = (Q * star Q) k k := by
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Matrix.star_apply, Complex.star_def, Complex.mul_conj]
      rw [he, hQss', Matrix.one_apply_eq]
    exact_mod_cast hc
  have hcol : ∀ m, (∑ k, Complex.normSq (Q k m)) = 1 := by
    intro m
    have hc : ((∑ k, Complex.normSq (Q k m) : ℝ) : ℂ) = 1 := by
      rw [Complex.ofReal_sum]
      have he : (∑ k, ((Complex.normSq (Q k m) : ℝ) : ℂ)) = (star Q * Q) m m := by
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Matrix.star_apply, Complex.star_def, Complex.normSq_eq_conj_mul_self]
      rw [he, hQss, Matrix.one_apply_eq]
    exact_mod_cast hc
  have hsum : (∑ k, ρ.eig k) = ∑ m, σ.eig m := by
    simp only [DensityMatrix.eig, ρ.sum_eigenvalues_eq_one, σ.sum_eigenvalues_eq_one]
  have hsupp : ∀ m k, σ.eig m = 0 → Complex.normSq (Q k m) * ρ.eig k = 0 := fun m k hsm =>
    hsupp.overlap_eq_zero hsm k
  have key : (∑ k, ∑ m, Complex.normSq (Q k m) * ρ.eig k * Real.log (σ.eig m))
      ≤ ∑ k, ρ.eig k * Real.log (ρ.eig k) := by
    have hklein := klein_scalar ρ.eig σ.eig (fun k m => Complex.normSq (Q k m))
      hp hs hD hrow hcol hsum hsupp
    rw [Finset.sum_comm]
    calc (∑ m, ∑ k, Complex.normSq (Q k m) * ρ.eig k * Real.log (σ.eig m))
        = ∑ m, (∑ k, Complex.normSq (Q k m) * ρ.eig k) * Real.log (σ.eig m) := by
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.sum_mul]
      _ ≤ ∑ k, ρ.eig k * Real.log (ρ.eig k) := hklein
  linarith [key]

/-! ## (3) Self / equality cases -/

/-- `D(ρ‖ρ) = 0`: with σ = ρ literally, `Q = ρ.eigVecᴴ ρ.eigVec = 1`, so `D k m = δ_{km}`,
and the cross term collapses to `∑ₖ pₖ log pₖ`, cancelling the first term. -/
theorem relEntropyReal_self_eq_zero (ρ : DensityMatrix n) : relEntropyReal ρ ρ = 0 := by
  have hQ1 : star ρ.eigVec * ρ.eigVec = 1 := by
    unfold DensityMatrix.eigVec; exact Unitary.coe_star_mul_self _
  have hcross : ∀ k,
      (∑ m, Complex.normSq ((1 : Matrix n n ℂ) k m) * ρ.eig k * Real.log (ρ.eig m))
        = ρ.eig k * Real.log (ρ.eig k) := by
    intro k
    have h0 : ∀ m ∈ Finset.univ, m ≠ k →
        Complex.normSq ((1 : Matrix n n ℂ) k m) * ρ.eig k * Real.log (ρ.eig m) = 0 := by
      intro m _ hmk
      rw [Matrix.one_apply_ne (Ne.symm hmk), Complex.normSq_zero, zero_mul, zero_mul]
    rw [Finset.sum_eq_single k h0 (fun hk => absurd (Finset.mem_univ k) hk),
      Matrix.one_apply_eq, Complex.normSq_one, one_mul]
  simp only [relEntropyReal, crossOverlap, hQ1]
  rw [sub_eq_zero]
  exact Finset.sum_congr rfl fun k _ => (hcross k).symm

/-! ## (4) Unitary invariance -/

/-- Conjugation of a density matrix by a unitary `W ↦ W ρ Wᴴ`, again a density matrix. -/
def DensityMatrix.conj (ρ : DensityMatrix n) (W : Matrix.unitaryGroup n ℂ) :
    DensityMatrix n where
  val := (W : Matrix n n ℂ) * ρ.val * star (W : Matrix n n ℂ)
  posSemidef := by
    have h := ρ.posSemidef.mul_mul_conjTranspose_same (W : Matrix n n ℂ)
    rwa [Matrix.star_eq_conjTranspose]
  trace_one := by
    rw [Matrix.star_eq_conjTranspose, Matrix.trace_mul_cycle, ← Matrix.star_eq_conjTranspose,
      Unitary.coe_star_mul_self, one_mul, ρ.trace_one]

/-- **Unitary invariance.** `D(WρWᴴ ‖ WσWᴴ) = D(ρ‖σ)`: conjugation by a unitary permutes the
eigenbases jointly, leaving the eigenvalue families and the overlap matrix invariant. -/
theorem relEntropyReal_conj_invariant (ρ σ : DensityMatrix n) (W : Matrix.unitaryGroup n ℂ) :
    relEntropyReal (ρ.conj W) (σ.conj W) = relEntropyReal ρ σ := by
  have hcancel : ∀ M : Matrix n n ℂ,
      ((W : Matrix n n ℂ) * M * star (W : Matrix n n ℂ)).trace = M.trace := fun M => by
    rw [Matrix.trace_mul_cycle, Unitary.coe_star_mul_self W, one_mul]
  have hcfc_conj : ∀ μ : DensityMatrix n,
      (μ.conj W).posSemidef.1.cfc Real.log
        = (W : Matrix n n ℂ) * μ.posSemidef.1.cfc Real.log * star (W : Matrix n n ℂ) := by
    intro μ
    have hcont : ContinuousOn Real.log (spectrum ℝ μ.val) :=
      (Matrix.finite_real_spectrum (A := μ.val)).continuousOn Real.log
    have hφ : Continuous ⇑(Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) W) := by
      have hc : Continuous (fun x : Matrix n n ℂ =>
          (W : Matrix n n ℂ) * x * star (W : Matrix n n ℂ)) :=
        (continuous_const.mul continuous_id).mul continuous_const
      exact hc.congr fun x => (Unitary.conjStarAlgAut_apply W x).symm
    have ha : IsSelfAdjoint μ.val := μ.posSemidef.1.isSelfAdjoint
    have hφa : IsSelfAdjoint (Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) W μ.val) :=
      ha.map (Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) W)
    have hval : (μ.conj W).val = Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) W μ.val := by
      simp only [Unitary.conjStarAlgAut_apply, DensityMatrix.conj]
    rw [← Matrix.IsHermitian.cfc_eq, ← Matrix.IsHermitian.cfc_eq, hval,
      ← StarAlgHomClass.map_cfc (Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) W) Real.log μ.val
        hcont hφ ha hφa,
      Unitary.conjStarAlgAut_apply]
  have hconj_trace : ∀ μ ν : DensityMatrix n,
      ((μ.conj W).val * (ν.conj W).posSemidef.1.cfc Real.log).trace
        = (μ.val * ν.posSemidef.1.cfc Real.log).trace := by
    intro μ ν
    have hμval : (μ.conj W).val
        = (W : Matrix n n ℂ) * μ.val * star (W : Matrix n n ℂ) := rfl
    have hsw : star (W : Matrix n n ℂ) * (W : Matrix n n ℂ) = 1 := Unitary.coe_star_mul_self W
    rw [hcfc_conj ν, hμval]
    have hprod : (W : Matrix n n ℂ) * μ.val * star (W : Matrix n n ℂ)
          * ((W : Matrix n n ℂ) * ν.posSemidef.1.cfc Real.log * star (W : Matrix n n ℂ))
        = (W : Matrix n n ℂ) * (μ.val * ν.posSemidef.1.cfc Real.log)
          * star (W : Matrix n n ℂ) := by
      simp only [mul_assoc]
      rw [← mul_assoc (star (W : Matrix n n ℂ)) (W : Matrix n n ℂ), hsw, one_mul]
    rw [hprod, hcancel]
  rw [relEntropyReal_eq_trace (ρ.conj W) (σ.conj W), relEntropyReal_eq_trace ρ σ,
    hconj_trace ρ ρ, hconj_trace ρ σ]

/-! ## The `EReal`-valued relative entropy -/

open Classical in
/-- The **Umegaki relative entropy** `D(ρ‖σ) ∈ [0, +∞]`:
`D(ρ‖σ) = Tr ρ (log ρ − log σ)` (the real number `relEntropyReal ρ σ`) when
`supp ρ ⊆ supp σ`, and `D(ρ‖σ) = ⊤` otherwise.  Nonnegative for all states
(`relEntropy_nonneg`). -/
def relEntropy (ρ σ : DensityMatrix n) : EReal :=
  if ρ.SupportLE σ then (relEntropyReal ρ σ : EReal) else ⊤

theorem relEntropy_of_supportLE {ρ σ : DensityMatrix n} (h : ρ.SupportLE σ) :
    relEntropy ρ σ = (relEntropyReal ρ σ : EReal) := by
  classical
  simp [relEntropy, h]

theorem relEntropy_of_not_supportLE {ρ σ : DensityMatrix n} (h : ¬ ρ.SupportLE σ) :
    relEntropy ρ σ = ⊤ := by
  classical
  simp [relEntropy, h]

/-- `D(ρ‖σ) = +∞` exactly when the support condition fails. -/
theorem relEntropy_eq_top_iff {ρ σ : DensityMatrix n} :
    relEntropy ρ σ = ⊤ ↔ ¬ ρ.SupportLE σ := by
  by_cases h : ρ.SupportLE σ
  · rw [relEntropy_of_supportLE h]; simp [h]
  · simp [relEntropy_of_not_supportLE h, h]

/-- For a faithful second argument the relative entropy is the real spectral formula. -/
theorem relEntropy_of_posDef (ρ : DensityMatrix n) {σ : DensityMatrix n} (hσ : σ.val.PosDef) :
    relEntropy ρ σ = (relEntropyReal ρ σ : EReal) :=
  relEntropy_of_supportLE (ρ.supportLE_of_posDef hσ)

/-- **Klein's inequality, unconditionally:** `0 ≤ D(ρ‖σ)` for all states `ρ, σ`. -/
theorem relEntropy_nonneg (ρ σ : DensityMatrix n) : 0 ≤ relEntropy ρ σ := by
  by_cases h : ρ.SupportLE σ
  · rw [relEntropy_of_supportLE h]; exact_mod_cast relEntropyReal_nonneg ρ σ h
  · rw [relEntropy_of_not_supportLE h]; exact le_top

/-- `D(ρ‖ρ) = 0`. -/
theorem relEntropy_self_eq_zero (ρ : DensityMatrix n) : relEntropy ρ ρ = 0 := by
  rw [relEntropy_of_supportLE ρ.supportLE_refl, relEntropyReal_self_eq_zero, EReal.coe_zero]

/-- The support condition is invariant under a joint unitary conjugation. -/
theorem DensityMatrix.supportLE_conj_iff (ρ σ : DensityMatrix n) (W : Matrix.unitaryGroup n ℂ) :
    (ρ.conj W).SupportLE (σ.conj W) ↔ ρ.SupportLE σ := by
  have hW : (W : Matrix n n ℂ)ᴴ * (W : Matrix n n ℂ) = 1 := by
    rw [← Matrix.star_eq_conjTranspose]; exact Unitary.coe_star_mul_self W
  refine DensityMatrix.supportLE_isometry_iff (W : Matrix n n ℂ) hW ?_ ?_
  · change (W : Matrix n n ℂ) * ρ.val * star (W : Matrix n n ℂ) = _
    rw [Matrix.star_eq_conjTranspose]
  · change (W : Matrix n n ℂ) * σ.val * star (W : Matrix n n ℂ) = _
    rw [Matrix.star_eq_conjTranspose]

/-- **Unitary invariance:** `D(WρWᴴ ‖ WσWᴴ) = D(ρ‖σ)`. -/
theorem relEntropy_conj_invariant (ρ σ : DensityMatrix n) (W : Matrix.unitaryGroup n ℂ) :
    relEntropy (ρ.conj W) (σ.conj W) = relEntropy ρ σ := by
  by_cases h : ρ.SupportLE σ
  · rw [relEntropy_of_supportLE h, relEntropy_of_supportLE ((ρ.supportLE_conj_iff σ W).mpr h),
      relEntropyReal_conj_invariant]
  · rw [relEntropy_of_not_supportLE h,
      relEntropy_of_not_supportLE (fun h' => h ((ρ.supportLE_conj_iff σ W).mp h'))]

/-- **Trace form.**  Under the support condition, `D(ρ‖σ) = Tr ρ (log ρ − log σ)` with the matrix
logarithms of the Hermitian functional calculus. -/
theorem relEntropy_eq_traceLog {ρ σ : DensityMatrix n} (h : ρ.SupportLE σ) :
    relEntropy ρ σ
      = (((ρ.val * (ρ.posSemidef.1.cfc Real.log - σ.posSemidef.1.cfc Real.log)).trace.re : ℝ)
          : EReal) := by
  rw [relEntropy_of_supportLE h, relEntropyReal_eq_traceLog]

/-- Non-vacuity of the support condition: for the pure state `σ₀ = |0⟩⟨0|`, the maximally mixed
qubit is not dominated, so `D(I/2 ‖ σ₀) = ⊤` (the real formula would return the junk value
`-log 2`). -/
example :
    relEntropy (DensityMatrix.maximallyMixed : DensityMatrix (Fin 2))
      ⟨Matrix.diagonal ![1, 0], by
        rw [Matrix.posSemidef_diagonal_iff]; intro i; fin_cases i <;> simp,
       by simp [Matrix.trace, Fin.sum_univ_two]⟩ = ⊤ := by
  rw [relEntropy_eq_top_iff]
  intro h
  have := h ![0, 1] (by ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two])
  have h1 := congrFun this 1
  simp [DensityMatrix.maximallyMixed, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h1

/-! ## Monotone maps and the no-section corollary -/

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- A map on density matrices is **relative-entropy monotone** (satisfies the data-processing
inequality) if it never increases the (`EReal`-valued) Umegaki relative entropy, for **all**
pairs of states.  Every CPTP map in Kraus form is monotone: `KrausChannel.isRelEntropyMonotone`. -/
def IsRelEntropyMonotone (Λ : DensityMatrix n → DensityMatrix m) : Prop :=
  ∀ ρ σ : DensityMatrix n, relEntropy (Λ ρ) (Λ σ) ≤ relEntropy ρ σ

/-- **No monotone section under a strict relative-entropy drop.**
If a recovery map `R : m → n` is relative-entropy monotone and is a perfect section of a
coarse-graining `Λ : n → m` on the states `ρ, σ` (`R (Λ ρ) = ρ`, `R (Λ σ) = σ`), then a strict
drop `D(Λρ ‖ Λσ) < D(ρ ‖ σ)` is impossible. -/
theorem no_monotone_section_of_strict_drop
    (Λ : DensityMatrix n → DensityMatrix m) (R : DensityMatrix m → DensityMatrix n)
    (hRmono : IsRelEntropyMonotone R)
    (ρ σ : DensityMatrix n)
    (hsecρ : R (Λ ρ) = ρ) (hsecσ : R (Λ σ) = σ)
    (hstrict : relEntropy (Λ ρ) (Λ σ) < relEntropy ρ σ) :
    False := by
  have h := hRmono (Λ ρ) (Λ σ)
  rw [hsecρ, hsecσ] at h
  exact absurd hstrict (not_lt.mpr h)

end ErgodicTheory.OperatorEntropy
