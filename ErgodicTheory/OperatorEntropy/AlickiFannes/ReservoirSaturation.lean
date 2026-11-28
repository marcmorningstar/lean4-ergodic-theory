/-
Copyright (c) 2026 Marcel Morgenstern. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcel Morgenstern
-/
import ErgodicTheory.OperatorEntropy.AlickiFannes.Construction
import ErgodicTheory.OperatorEntropy.EntropyPure

/-!
# Saturation of the finite ALF entropy reservoir at `d = 2`, at every resolution

The finite-dimensional degeneracy `alfDynamicalEntropy_eq_zero` (`AlickiFannes.FiniteDimZero`)
rests on a *uniform* cap: the von Neumann entropy of the correlation matrix is `≤ log(d²)` at
**every** resolution `n` (`vonNeumannEntropy_corrMatrix_le_log`), so the per-step rate `S/n` dies.
This module shows that the cap is **attained at every resolution `n ≥ 1`, for every dynamics**:

`vonNeumannEntropy_corrMatrix_pauliPartition_eq` : for every unital `⋆`-endomorphism `Φ` of `M₂`
and every `n ≥ 1`, the correlation matrix of the **Pauli operational partition** (`1, X, Y, Z`
scaled by `1/2`) in the maximally mixed state `I/2` has entropy exactly `log 4 = log(2²)`.

## Proof

* `MatStarEndo.trace_map`: a unital `⋆`-endomorphism of a matrix algebra is trace preserving
  (matrix-unit argument), hence a Hilbert–Schmidt isometry and therefore bijective
  (`MatStarEndo.surjective`).
* `pauliPartition_frame` / `pauli_refine_frame`: the refined Pauli family is a **tight frame**:
  `∑_f Tr(r_fᴴ Y) r_f = Y/2` for all `Y`, at every resolution (induction, using surjectivity of
  `Φ` and `∑ᵢ xᵢ xᵢᴴ = 1`).
* `corrMatrix_pauliPartition_mul_self`: hence the correlation (Gram) matrix `C` satisfies
  `C² = C/4`; a state with `C² = c C` has entropy `-log c`
  (`vonNeumannEntropy_of_mul_self_eq_smul`).

So the uniform reservoir bound `S(ρ[X⁽ⁿ⁾]) ≤ log(d²)` is sharp at `d = 2` for every `n`; the rate
`S/n` vanishes only because the reservoir is finite, not because the steps carry no information.
This also shows that the naive `log d` cap is false for the correlation-matrix construction.
-/

open Matrix Real
open scoped ComplexOrder

noncomputable section

namespace ErgodicTheory.OperatorEntropy.AlickiFannes

/-- The **Pauli operational partition** of `Matrix (Fin 2) (Fin 2) ℂ`: the four operators
`(1/2)·Pᵢ`, where `P₀ = 1`, `P₁ = X`, `P₂ = Y`, `P₃ = Z` are the Pauli matrices.  Each `Pᵢ` is
Hermitian and unitary, so `∑ᵢ (op i)ᴴ (op i) = ∑ᵢ (1/4)·Pᵢ² = 4·(1/4)·1 = 1`. -/
def pauliPartition : OperationalPartition 2 4 where
  op := ![!![(1 / 2 : ℂ), 0; 0, 1 / 2],
          !![(0 : ℂ), 1 / 2; 1 / 2, 0],
          !![(0 : ℂ), -Complex.I / 2; Complex.I / 2, 0],
          !![(1 / 2 : ℂ), 0; 0, -1 / 2]]
  partUnity := by
    ext a b
    rw [Matrix.sum_apply, Fin.sum_univ_four]
    fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.tail_cons, Complex.ext_iff, Complex.normSq,
        Complex.div_re, Complex.div_im] <;> norm_num

/-- Each Pauli partition operator is Hermitian (self-adjoint). -/
theorem pauliPartition_op_herm (i : Fin 4) :
    (pauliPartition.op i)ᴴ = pauliPartition.op i := by
  fin_cases i <;>
    · ext a b
      fin_cases a <;> fin_cases b <;>
        simp [pauliPartition, Matrix.conjTranspose_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.tail_cons, Complex.conj_I]

/-- **Pauli trace-orthogonality against the maximally mixed state.**  For the Pauli partition,
`Tr(I/2 · (op a)ᴴ · (op b)) = (1/4)·δ_{ab}`.  This is `Tr(Pᵢᴴ Pⱼ) = 2 δᵢⱼ` scaled by the state
`I/2` and the `(1/2)²` normalisation. -/
theorem trace_maximallyMixed_pauli (a b : Fin 4) :
    ((DensityMatrix.maximallyMixed : DensityMatrix (Fin 2)).val
        * (pauliPartition.op a)ᴴ * pauliPartition.op b).trace
      = if a = b then (1 / 4 : ℂ) else 0 := by
  have hmm : (DensityMatrix.maximallyMixed : DensityMatrix (Fin 2)).val
      = !![(1 / 2 : ℂ), 0; 0, 1 / 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [DensityMatrix.maximallyMixed, Matrix.smul_apply,
        Complex.real_smul, Fintype.card_fin]
  rw [pauliPartition_op_herm, hmm]
  fin_cases a <;> fin_cases b <;>
    simp [pauliPartition, Matrix.trace_fin_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.tail_cons, Complex.ext_iff, Complex.normSq] <;> norm_num

/-- **Saturation of the correlation matrix at `n = 1`.**  For every unital `⋆`-endomorphism `Φ`,
the ALF correlation matrix of the Pauli partition in the maximally mixed state `I/2` is, at a single
step, *itself* the maximally mixed state on the `4`-element index set `Fin 1 → Fin 4`. -/
theorem corrMatrix_pauliPartition_one (Φ : MatStarEndo 2) :
    corrMatrix Φ DensityMatrix.maximallyMixed pauliPartition 1 = DensityMatrix.maximallyMixed := by
  apply DensityMatrix.ext
  rw [corrMatrix_val]
  ext g f
  have hcard : Fintype.card (Fin 1 → Fin 4) = 4 := by
    simp [Fintype.card_fin]
  have hcond : (g = f) ↔ (g 0 = f 0) := by rw [funext_iff, Fin.forall_fin_one]
  rw [corrVal_apply, refine_one, refine_one, trace_maximallyMixed_pauli]
  simp only [DensityMatrix.maximallyMixed, Matrix.smul_apply, Matrix.one_apply, hcard,
    Complex.real_smul]
  by_cases h : g 0 = f 0
  · rw [ite_eq_left h, ite_eq_left (hcond.mpr h)]; norm_num
  · rw [ite_eq_right h, ite_eq_right (fun he => h (hcond.mp he)), mul_zero]

/-! ## Trace preservation and bijectivity of the dynamics -/

section TracePreserving

variable {d : ℕ}

/-- A unital `⋆`-endomorphism of `M_d(ℂ)` is **trace preserving**.  Matrix-unit argument:
`Tr Φ(eᵢⱼ) = 0` for `i ≠ j` and `Tr Φ(eᵢᵢ)` is independent of `i` (by cyclicity of the trace and
multiplicativity), while `∑ᵢ Tr Φ(eᵢᵢ) = Tr Φ(1) = d`. -/
theorem MatStarEndo.trace_map (Φ : MatStarEndo d) (A : Matrix (Fin d) (Fin d) ℂ) :
    (Φ A).trace = A.trace := by
  set E : Fin d → Fin d → Matrix (Fin d) (Fin d) ℂ := fun i j => single i j 1 with hE
  have hcomm : ∀ X Y : Matrix (Fin d) (Fin d) ℂ, (Φ (X * Y)).trace = (Φ (Y * X)).trace := by
    intro X Y; rw [map_mul, map_mul, Matrix.trace_mul_comm]
  have hoff : ∀ i j, i ≠ j → (Φ (E i j)).trace = 0 := by
    intro i j hij
    have h1 : E i j = E i j * E j j := by simp [hE, single_mul_single_same]
    rw [h1, hcomm, show E j j * E i j = 0 from single_mul_single_of_ne _ _ _ _ (Ne.symm hij) _,
      map_zero, Matrix.trace_zero]
  have hdiag : ∀ i j, (Φ (E i i)).trace = (Φ (E j j)).trace := by
    intro i j
    have h1 : E i i = E i j * E j i := by simp [hE, single_mul_single_same]
    have h2 : E j j = E j i * E i j := by simp [hE, single_mul_single_same]
    rw [h1, h2, hcomm]
  have hone : ∀ i, (Φ (E i i)).trace = 1 := by
    intro i
    have hsum : ∑ j, (Φ (E j j)).trace = d := by
      rw [← Matrix.trace_sum, ← map_sum, hE, Matrix.sum_single_one, map_one, Matrix.trace_one,
        Fintype.card_fin]
    rw [Finset.sum_congr rfl (fun j _ => hdiag j i), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at hsum
    have hd : (d : ℂ) ≠ 0 := by
      have : 0 < d := Fin.pos i
      exact_mod_cast this.ne'
    have h2 : (Φ (E i i)).trace * d = 1 * d := by rw [one_mul, mul_comm]; exact hsum
    exact mul_right_cancel₀ hd h2
  have hsingle : ∀ i j (c : ℂ), single i j c = c • E i j := by
    intro i j c; simp [hE, smul_single]
  conv_lhs => rw [Matrix.matrix_eq_sum_single A]
  simp only [map_sum, hsingle, map_smul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
  rw [Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i (fun j _ hji => by rw [hoff i j (Ne.symm hji), mul_zero])
    (fun h => absurd (Finset.mem_univ i) h), hone, mul_one, Matrix.diag_apply]

/-- A unital `⋆`-endomorphism is a Hilbert–Schmidt isometry: `Tr((Φa)ᴴ Φb) = Tr(aᴴ b)`. -/
theorem MatStarEndo.trace_conjTranspose_mul (Φ : MatStarEndo d)
    (a b : Matrix (Fin d) (Fin d) ℂ) : ((Φ a)ᴴ * Φ b).trace = (aᴴ * b).trace := by
  rw [← MatStarEndo.map_conjTranspose, ← map_mul, MatStarEndo.trace_map]

/-- A unital `⋆`-endomorphism of `M_d(ℂ)` is surjective (it is an injective linear endomorphism of
a finite-dimensional space). -/
theorem MatStarEndo.surjective (Φ : MatStarEndo d) : Function.Surjective Φ := by
  have hinj : Function.Injective Φ.toAlgHom.toLinearMap := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro a ha
    have h0 : (aᴴ * a).trace = 0 := by
      rw [← Φ.trace_conjTranspose_mul]
      change Φ a = 0 at ha
      rw [ha, Matrix.conjTranspose_zero, Matrix.zero_mul, Matrix.trace_zero]
    exact Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp h0
  exact LinearMap.injective_iff_surjective.mp hinj

end TracePreserving

/-! ## The Pauli tight frame -/

/-- The Pauli partition also satisfies `∑ᵢ xᵢ xᵢᴴ = 1`. -/
theorem pauliPartition_sum_mul_conjTranspose :
    ∑ i, pauliPartition.op i * (pauliPartition.op i)ᴴ = 1 := by
  have h := pauliPartition.partUnity
  simp only [pauliPartition_op_herm] at h ⊢
  exact h

/-- **Pauli frame identity:** `∑ᵢ Tr(xᵢᴴ Y) xᵢ = Y/2` for every `2 × 2` matrix `Y`. -/
theorem pauliPartition_frame (Y : Matrix (Fin 2) (Fin 2) ℂ) :
    ∑ i, ((pauliPartition.op i)ᴴ * Y).trace • pauliPartition.op i = (1 / 2 : ℂ) • Y := by
  simp only [pauliPartition_op_herm]
  rw [Fin.sum_univ_four]
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [pauliPartition, Matrix.trace_fin_two, Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;>
    ring_nf <;> simp only [Complex.I_sq] <;> ring

/-- **The refined Pauli family is a tight frame at every resolution:**
`∑_f Tr(r_fᴴ Y) r_f = Y/2` with `r_f = refine Φ pauliPartition (n+1) f`. -/
theorem pauli_refine_frame (Φ : MatStarEndo 2) (n : ℕ) (Y : Matrix (Fin 2) (Fin 2) ℂ) :
    ∑ f : Fin (n + 1) → Fin 4,
        ((refine Φ pauliPartition (n + 1) f)ᴴ * Y).trace • refine Φ pauliPartition (n + 1) f
      = (1 / 2 : ℂ) • Y := by
  induction n generalizing Y with
  | zero =>
    have h1 : ∀ f : Fin 1 → Fin 4, refine Φ pauliPartition 1 f = pauliPartition.op (f 0) :=
      refine_one Φ pauliPartition
    simp_rw [h1]
    exact (Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 4)) _
      (fun i => ((pauliPartition.op i)ᴴ * Y).trace • pauliPartition.op i) (fun f => rfl)).trans
      (pauliPartition_frame Y)
  | succ m ih =>
    have hG : ∀ Z : Matrix (Fin 2) (Fin 2) ℂ,
        ∑ g : Fin (m + 1) → Fin 4, ((Φ (refine Φ pauliPartition (m + 1) g))ᴴ * Z).trace
            • Φ (refine Φ pauliPartition (m + 1) g) = (1 / 2 : ℂ) • Z := by
      intro Z
      obtain ⟨W, rfl⟩ := Φ.surjective Z
      simp_rw [Φ.trace_conjTranspose_mul, ← map_smul, ← map_sum, ih W]
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m + 2) => Fin 4))
      (fun f => ((refine Φ pauliPartition (m + 2) f)ᴴ * Y).trace
        • refine Φ pauliPartition (m + 2) f)]
    simp only [Fintype.sum_prod_type, consEquiv_apply]
    have hterm : ∀ (i : Fin 4) (g : Fin (m + 1) → Fin 4),
        ((refine Φ pauliPartition (m + 2) (Fin.cons i g))ᴴ * Y).trace
            • refine Φ pauliPartition (m + 2) (Fin.cons i g)
          = pauliPartition.op i * (((Φ (refine Φ pauliPartition (m + 1) g))ᴴ
              * ((pauliPartition.op i)ᴴ * Y)).trace • Φ (refine Φ pauliPartition (m + 1) g)) := by
      intro i g
      rw [refine_succ, Fin.cons_zero, Fin.tail_cons, Matrix.conjTranspose_mul, Matrix.mul_assoc,
        Matrix.mul_smul]
    simp_rw [hterm]
    simp_rw [← Finset.mul_sum, hG]
    simp_rw [Matrix.mul_smul, ← Matrix.mul_assoc]
    rw [← Finset.smul_sum, ← Finset.sum_mul, pauliPartition_sum_mul_conjTranspose, Matrix.one_mul]

/-! ## The correlation matrix is a scaled projection -/

/-- **`C² = C/4`** for the Pauli correlation matrix at every resolution `n + 1`. -/
theorem corrMatrix_pauliPartition_mul_self (Φ : MatStarEndo 2) (n : ℕ) :
    (corrMatrix Φ DensityMatrix.maximallyMixed pauliPartition (n + 1)).val
        * (corrMatrix Φ DensityMatrix.maximallyMixed pauliPartition (n + 1)).val
      = ((1 / 4 : ℝ) : ℂ)
          • (corrMatrix Φ DensityMatrix.maximallyMixed pauliPartition (n + 1)).val := by
  set r := refine Φ pauliPartition (n + 1) with hr
  have hmm : ∀ A : Matrix (Fin 2) (Fin 2) ℂ,
      ((DensityMatrix.maximallyMixed : DensityMatrix (Fin 2)).val * A).trace
        = (1 / 2 : ℂ) * A.trace := by
    intro A
    simp only [DensityMatrix.maximallyMixed, Fintype.card_fin, Matrix.smul_mul, Matrix.one_mul,
      Matrix.trace_smul, Complex.real_smul]
    norm_num
  have hC : ∀ g f, (corrMatrix Φ DensityMatrix.maximallyMixed pauliPartition (n + 1)).val g f
      = (1 / 2 : ℂ) * ((r g)ᴴ * r f).trace := by
    intro g f
    rw [corrMatrix_val, corrVal_apply, Matrix.mul_assoc, hmm]
  ext g f
  rw [Matrix.mul_apply, Matrix.smul_apply, hC g f]
  simp only [hC]
  have hframe := congrArg (fun M => ((r g)ᴴ * M).trace) (pauli_refine_frame Φ n (r f))
  simp only [Matrix.mul_sum, Matrix.trace_sum, Matrix.mul_smul, Matrix.trace_smul,
    smul_eq_mul] at hframe
  rw [← hr] at hframe
  calc ∑ h, 1 / 2 * ((r g)ᴴ * r h).trace * (1 / 2 * ((r h)ᴴ * r f).trace)
      = 1 / 4 * ∑ h, ((r h)ᴴ * r f).trace * ((r g)ᴴ * r h).trace := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun h _ => ?_; ring
    _ = _ := by rw [hframe]; push_cast; ring

/-- A state with `ρ² = c ρ` (a scaled projection) has von Neumann entropy `-log c`: its
eigenvalues lie in `{0, c}`. -/
theorem vonNeumannEntropy_of_mul_self_eq_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : DensityMatrix ι) (c : ℝ) (h : ρ.val * ρ.val = (c : ℂ) • ρ.val) :
    vonNeumannEntropy ρ = -Real.log c := by
  have hH := ρ.posSemidef.1
  have heig : ∀ i, hH.eigenvalues i = 0 ∨ hH.eigenvalues i = c := by
    intro i
    set v := (hH.eigenvectorBasis i).ofLp with hv
    have hv0 : v ≠ 0 := by
      intro h0
      have := hH.eigenvectorBasis.orthonormal.ne_zero i
      apply this
      rw [← WithLp.ofLp_eq_zero (p := 2)]
      exact h0
    have hev := hH.mulVec_eigenvectorBasis i
    rw [← hv] at hev
    have h2 : (ρ.val * ρ.val) *ᵥ v = ((hH.eigenvalues i) ^ 2 : ℝ) • v := by
      rw [← Matrix.mulVec_mulVec, hev, Matrix.mulVec_smul, hev, smul_smul, sq]
    rw [h, Matrix.smul_mulVec, hev] at h2
    obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hv0 (funext hcon)
    have h3 := congrFun h2 j
    simp only [Pi.smul_apply, Complex.real_smul, smul_eq_mul, Complex.ofReal_pow] at h3
    have h4 : ((c * hH.eigenvalues i - hH.eigenvalues i ^ 2 : ℝ) : ℂ) * v j = 0 := by
      push_cast; linear_combination h3
    have h5' := (mul_eq_zero.mp h4).resolve_right hj
    have h5 : hH.eigenvalues i * (c - hH.eigenvalues i) = 0 := by
      have : (c * hH.eigenvalues i - hH.eigenvalues i ^ 2 : ℝ) = 0 := by exact_mod_cast h5'
      linarith [this]
    rcases mul_eq_zero.mp h5 with h6 | h6
    · exact Or.inl h6
    · exact Or.inr (by linarith)
  have hterm : ∀ i, Real.negMulLog (hH.eigenvalues i) = -Real.log c * hH.eigenvalues i := by
    intro i
    rcases heig i with h0 | h0 <;> rw [h0] <;> simp [Real.negMulLog]; ring
  unfold vonNeumannEntropy
  rw [Finset.sum_congr rfl fun i _ => hterm i, ← Finset.mul_sum, ρ.sum_eigenvalues_eq_one,
    mul_one]

/-- **The reservoir cap `log(d²)` is attained at every resolution, for every dynamics, at
`d = 2`.**  For every unital `⋆`-endomorphism `Φ` of `M₂(ℂ)` and every `n ≥ 1`, the Pauli
operational partition in the maximally mixed state has correlation entropy exactly
`log 4 = log(2²)`, saturating the uniform bound `vonNeumannEntropy_corrMatrix_le_log`. -/
theorem vonNeumannEntropy_corrMatrix_pauliPartition_eq (Φ : MatStarEndo 2) {n : ℕ}
    (hn : 1 ≤ n) :
    vonNeumannEntropy (corrMatrix Φ DensityMatrix.maximallyMixed pauliPartition n)
      = Real.log ((2 : ℝ) ^ 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [vonNeumannEntropy_of_mul_self_eq_smul _ (1 / 4) (corrMatrix_pauliPartition_mul_self Φ m),
    one_div, Real.log_inv, neg_neg]
  norm_num

end ErgodicTheory.OperatorEntropy.AlickiFannes
