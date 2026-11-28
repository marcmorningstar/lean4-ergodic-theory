/-
Copyright (c) 2026 Marcel Morgenstern. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcel Morgenstern
-/
import ErgodicTheory.OperatorEntropy.Lieb.PetzTheorem
import Mathlib.LinearAlgebra.Lagrange

/-!
# Petz's theorem without faithfulness of the first state

`Lieb.petz_equality_recovery_general` needs `ρ, σ, Λρ, Λσ` all faithful.  This module removes the
hypotheses on `ρ` and `Λρ`.

## The mixing argument

If `D(Λρ‖Λσ) = D(ρ‖σ)` then also `D(Λρ_h‖Λσ) = D(ρ_h‖σ)` for the midpoint `ρ_h = (ρ + σ)/2`
(`relEntropyReal_mix_eq_of_eq`).  The proof applies the data-processing inequality to the
**flagged** channel `id₂ ⊗ Λ` on the block-diagonal state `½(|0⟩⟨0| ⊗ ρ + |1⟩⟨1| ⊗ σ)` against
`½(1 ⊗ ρ_h)`; block additivity of the relative entropy (`relEntropyMat_blk`) and the identity
`D(ρ‖Z) + D(σ‖Z) − 2 D(ρ_h‖Z) = const(Z)` turn it into
`D(ρ_h‖σ) ≤ D(Λρ_h‖Λσ)`.  Since `ρ_h` and `Λρ_h` are faithful when `σ, Λσ` are, the faithful
Petz theorem applies to `ρ_h`, and linearity of the Petz map transfers recovery back to `ρ`.
-/

open Matrix Real Polynomial
open scoped ComplexOrder Kronecker MatrixOrder

noncomputable section

namespace ErgodicTheory.OperatorEntropy

/-! ## Block-diagonal matrices `|0⟩⟨0| ⊗ A + |1⟩⟨1| ⊗ B` -/

section Block

variable {n : Type*}

/-- The flag projections `|0⟩⟨0|`, `|1⟩⟨1|`. -/
abbrev flagE (j : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ := single j j 1

/-- The block-diagonal matrix `|0⟩⟨0| ⊗ A + |1⟩⟨1| ⊗ B`. -/
def blk (A B : Matrix n n ℂ) : Matrix (Fin 2 × n) (Fin 2 × n) ℂ := flagE 0 ⊗ₖ A + flagE 1 ⊗ₖ B

lemma flagE_mul_self (j : Fin 2) : flagE j * flagE j = flagE j := by
  simp [flagE, single_mul_single_same]

lemma flagE_mul_ne {i j : Fin 2} (h : i ≠ j) : flagE i * flagE j = 0 :=
  single_mul_single_of_ne _ _ _ _ h _

lemma flagE_add : flagE 0 + flagE 1 = 1 := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [flagE]

lemma blk_mul [Fintype n] (A B C D : Matrix n n ℂ) : blk A B * blk C D = blk (A * C) (B * D) := by
  rw [blk, blk, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    flagE_mul_self, flagE_mul_self, flagE_mul_ne (show (0 : Fin 2) ≠ 1 by decide),
    flagE_mul_ne (show (1 : Fin 2) ≠ 0 by decide), Matrix.zero_kronecker, Matrix.zero_kronecker,
    add_zero, zero_add, blk]

lemma blk_self (A : Matrix n n ℂ) : blk A A = 1 ⊗ₖ A := by
  rw [blk, ← Matrix.add_kronecker, flagE_add]

lemma blk_one [DecidableEq n] : blk (1 : Matrix n n ℂ) 1 = 1 := by
  rw [blk_self, Matrix.one_kronecker_one]

lemma blk_add (A B C D : Matrix n n ℂ) : blk A B + blk C D = blk (A + C) (B + D) := by
  simp only [blk, Matrix.kronecker_add]; abel

lemma blk_smul (c : ℂ) (A B : Matrix n n ℂ) : c • blk A B = blk (c • A) (c • B) := by
  simp only [blk, smul_add, Matrix.kronecker_smul]

lemma blk_sub (A B C D : Matrix n n ℂ) : blk A B - blk C D = blk (A - C) (B - D) := by
  ext p q
  simp only [blk, Matrix.sub_apply, Matrix.add_apply, Matrix.kroneckerMap_apply, mul_sub]
  ring

lemma blk_pow [Fintype n] [DecidableEq n] (A B : Matrix n n ℂ)
    (k : ℕ) : blk A B ^ k = blk (A ^ k) (B ^ k) := by
  induction k with
  | zero => simp [blk_one]
  | succ k ih => rw [pow_succ, ih, blk_mul, pow_succ, pow_succ]

lemma aeval_blk [Fintype n] [DecidableEq n] (A B : Matrix n n ℂ) (p : ℝ[X]) :
    aeval (blk A B) p = blk (aeval A p) (aeval B p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq, blk_add]
  | monomial k c =>
    simp only [aeval_monomial, blk_pow, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul,
      Matrix.one_mul]
    rw [← Complex.coe_smul, blk_smul, Complex.coe_smul, Complex.coe_smul]

lemma blk_isHermitian {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (blk A B).IsHermitian := by
  have h0 : (flagE (0 : Fin 2)).IsHermitian := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [flagE]
  have h1 : (flagE (1 : Fin 2)).IsHermitian := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [flagE]
  exact (h0.kronecker hA).add (h1.kronecker hB)

/-- The functional calculus acts blockwise: `f(blk A B) = blk (f A) (f B)`. -/
lemma cfc_blk [Fintype n] [DecidableEq n] {A B : Matrix n n ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (f : ℝ → ℝ) :
    cfc f (blk A B) = blk (cfc f A) (cfc f B) := by
  classical
  have hM := blk_isHermitian hA hB
  set S : Set ℝ := spectrum ℝ A ∪ spectrum ℝ B ∪ spectrum ℝ (blk A B) with hS
  have hSfin : S.Finite :=
    ((Matrix.finite_real_spectrum (A := A)).union
      (Matrix.finite_real_spectrum (A := B))).union (Matrix.finite_real_spectrum (A := blk A B))
  set p : ℝ[X] := Lagrange.interpolate hSfin.toFinset id f with hp
  have hpf : ∀ x ∈ S, p.eval x = f x := by
    intro x hx
    have := Lagrange.eval_interpolate_at_node (s := hSfin.toFinset) (v := id) (i := x) f
      (Set.injOn_id _) (hSfin.mem_toFinset.mpr hx)
    rw [hp]; exact this
  have e1 : cfc f A = aeval A p := by
    rw [← cfc_polynomial p A hA.isSelfAdjoint]
    exact cfc_congr fun x hx => (hpf x (Or.inl (Or.inl hx))).symm
  have e2 : cfc f B = aeval B p := by
    rw [← cfc_polynomial p B hB.isSelfAdjoint]
    exact cfc_congr fun x hx => (hpf x (Or.inl (Or.inr hx))).symm
  have e3 : cfc f (blk A B) = aeval (blk A B) p := by
    rw [← cfc_polynomial p _ hM.isSelfAdjoint]
    exact cfc_congr fun x hx => (hpf x (Or.inr hx)).symm
  rw [e1, e2, e3, aeval_blk]

lemma trace_blk [Fintype n] (A B : Matrix n n ℂ) : (blk A B).trace = A.trace + B.trace := by
  simp [blk, Matrix.trace_add, Matrix.trace_kronecker, flagE, Matrix.trace_single_eq_same]

/-- **Block additivity** of the trace-form relative entropy. -/
lemma relEntropyMat_blk [Fintype n] [DecidableEq n] {A B C D : Matrix n n ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hC : C.IsHermitian) (hD : D.IsHermitian) :
    Lieb.relEntropyMat (blk A B) (blk C D)
      = Lieb.relEntropyMat A C + Lieb.relEntropyMat B D := by
  simp only [Lieb.relEntropyMat]
  rw [cfc_blk hA hB, cfc_blk hC hD, blk_sub, blk_mul, trace_blk, Complex.add_re]

/-- **Scaling**: `D(cM ‖ cN) = c D(M ‖ N)` for `c > 0`, Hermitian `M` and positive-definite `N`. -/
lemma relEntropyMat_smul [Fintype n] [DecidableEq n] {M N : Matrix n n ℂ}
    (hM : M.IsHermitian) (hN : N.PosDef) {c : ℝ}
    (hc : 0 < c) :
    Lieb.relEntropyMat ((c : ℂ) • M) ((c : ℂ) • N) = c * Lieb.relEntropyMat M N := by
  have hlin : ∀ X : Matrix n n ℂ, X.IsHermitian →
      (c : ℂ) • X = cfc (fun x : ℝ => c * x) X := fun X hX => by
    rw [cfc_const_mul c (fun x : ℝ => x) X, cfc_id' ℝ X hX.isSelfAdjoint, Complex.coe_smul]
  have hlogM : (c : ℂ) • M * cfc Real.log ((c : ℂ) • M)
      = ((c * Real.log c : ℝ) : ℂ) • M + (c : ℂ) • (M * cfc Real.log M) := by
    rw [hlin M hM, ← cfc_comp' Real.log (fun x : ℝ => c * x) M
      (((Matrix.finite_real_spectrum (A := M)).image _).continuousOn _),
      ← cfc_mul (fun x : ℝ => c * x) (fun x => Real.log (c * x)) M
        ((Matrix.finite_real_spectrum (A := M)).continuousOn _)
        ((Matrix.finite_real_spectrum (A := M)).continuousOn _)]
    rw [show (fun x : ℝ => c * x * Real.log (c * x))
        = fun x => (c * Real.log c) * x + c * (x * Real.log x) by
      funext x
      by_cases hx : x = 0
      · simp [hx]
      · rw [Real.log_mul hc.ne' hx]; ring]
    have hfin := Matrix.finite_real_spectrum (A := M)
    rw [cfc_add (a := M) (fun x : ℝ => (c * Real.log c) * x) (fun x => c * (x * Real.log x))
        (hfin.continuousOn _) (hfin.continuousOn _),
      cfc_const_mul _ (fun x : ℝ => x) M, cfc_id' ℝ M hM.isSelfAdjoint,
      cfc_const_mul c (fun x : ℝ => x * Real.log x) M (hfin.continuousOn _),
      ← Lieb.mul_cfc_log hM,
      Complex.coe_smul, Complex.coe_smul]
  have hlogN : cfc Real.log ((c : ℂ) • N)
      = ((Real.log c : ℝ) : ℂ) • (1 : Matrix n n ℂ) + cfc Real.log N := by
    have hNpos : ∀ x ∈ spectrum ℝ N, 0 < x := fun x hx =>
      (StarOrderedRing.isStrictlyPositive_iff_spectrum_pos N hN.1).mp hN.isStrictlyPositive x hx
    rw [hlin N hN.1, ← cfc_comp' Real.log (fun x : ℝ => c * x) N
      (((Matrix.finite_real_spectrum (A := N)).image _).continuousOn _)]
    rw [cfc_congr (g := fun x => Real.log c + Real.log x) fun x hx => by
      simp only; rw [Real.log_mul hc.ne' (hNpos x hx).ne']]
    rw [cfc_add (a := N) (fun _ : ℝ => Real.log c) Real.log
        ((Matrix.finite_real_spectrum (A := N)).continuousOn _)
        ((Matrix.finite_real_spectrum (A := N)).continuousOn _), cfc_const (Real.log c) N,
      Algebra.algebraMap_eq_smul_one, Complex.coe_smul]
  simp only [Lieb.relEntropyMat]
  rw [Matrix.mul_sub, hlogM, hlogN, Matrix.smul_mul, Matrix.mul_add, Matrix.mul_smul,
    Matrix.mul_one, Matrix.mul_sub]
  simp only [Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, Complex.add_re,
    Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  ring

lemma flagE_posSemidef (j : Fin 2) : (flagE j).PosSemidef := by
  have : flagE j = diagonal (fun k => if k = j then (1 : ℂ) else 0) := by
    ext a b; fin_cases j <;> fin_cases a <;> fin_cases b <;> simp [flagE]
  rw [this, Matrix.posSemidef_diagonal_iff]
  intro i; split_ifs <;> simp

-- `[Fintype n]` is used by the matrix products in the proof, not by the statement.
set_option linter.unusedFintypeInType false in
lemma blk_posSemidef [Fintype n] {A B : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (blk A B).PosSemidef :=
  ((flagE_posSemidef 0).kronecker hA).add ((flagE_posSemidef 1).kronecker hB)

/-- `D(X‖Z) = Tr X log X − Tr X log Z`, so `D(a‖Z) + D(b‖Z) − 2 D((a+b)/2‖Z)` does not depend
on `Z`. -/
lemma relEntropyMat_mid_indep [Fintype n] [DecidableEq n] (a b Z W : Matrix n n ℂ) :
    Lieb.relEntropyMat a Z + Lieb.relEntropyMat b Z
        - 2 * Lieb.relEntropyMat (((1 / 2 : ℝ) : ℂ) • a + ((1 / 2 : ℝ) : ℂ) • b) Z
      = Lieb.relEntropyMat a W + Lieb.relEntropyMat b W
        - 2 * Lieb.relEntropyMat (((1 / 2 : ℝ) : ℂ) • a + ((1 / 2 : ℝ) : ℂ) • b) W := by
  simp only [Lieb.relEntropyMat, Matrix.mul_sub, Matrix.add_mul, Matrix.smul_mul,
    Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, Complex.sub_re,
    Complex.add_re, Complex.re_ofReal_mul]
  ring

lemma relEntropyMat_self [Fintype n] [DecidableEq n] (a : Matrix n n ℂ) : Lieb.relEntropyMat a a =
    0 := by
  simp [Lieb.relEntropyMat]

end Block

/-! ## The flagged channel and the mixing lemma -/

section Mixing

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

omit [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] in
lemma kronecker_finsetSum {ι : Type*} [Fintype ι] (A : Matrix (Fin 2) (Fin 2) ℂ)
    (B : ι → Matrix m n ℂ) : ∑ i, A ⊗ₖ B i = A ⊗ₖ ∑ i, B i := by
  ext p q
  simp [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.mul_sum]

/-- The **flagged channel** `id₂ ⊗ Λ`, with Kraus operators `1 ⊗ Kᵢ`. -/
def KrausChannel.flag (Λ : KrausChannel n m) : KrausChannel (Fin 2 × n) (Fin 2 × m) where
  ι := Λ.ι
  K i := (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ Λ.K i
  htp := by
    have h : ∀ i, ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ Λ.K i)ᴴ
          * ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ Λ.K i)
        = (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ ((Λ.K i)ᴴ * Λ.K i) := fun i => by
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
        Matrix.one_mul]
    simp_rw [h]
    rw [kronecker_finsetSum, Λ.htp, Matrix.one_kronecker_one]

lemma KrausChannel.toMat_smul (Λ : KrausChannel n m) (c : ℂ) (X : Matrix n n ℂ) :
    Λ.toMat (c • X) = c • Λ.toMat X := by
  simp only [KrausChannel.toMat, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]

lemma KrausChannel.toMat_add (Λ : KrausChannel n m) (X Y : Matrix n n ℂ) :
    Λ.toMat (X + Y) = Λ.toMat X + Λ.toMat Y := by
  simp only [KrausChannel.toMat, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]

lemma KrausChannel.flag_toMat_blk (Λ : KrausChannel n m) (A B : Matrix n n ℂ) :
    Λ.flag.toMat (blk A B) = blk (Λ.toMat A) (Λ.toMat B) := by
  change ∑ i, ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ Λ.K i) * blk A B
      * ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ Λ.K i)ᴴ = _
  have h : ∀ i, ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ Λ.K i) * blk A B
      * ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ Λ.K i)ᴴ
        = blk (Λ.K i * A * (Λ.K i)ᴴ) (Λ.K i * B * (Λ.K i)ᴴ) := fun i => by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, blk, Matrix.mul_add,
      Matrix.add_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul,
      Matrix.mul_one, Matrix.mul_one, blk]
  simp_rw [h]
  simp only [blk, Finset.sum_add_distrib, kronecker_finsetSum, KrausChannel.toMat]

/-- **The mixing lemma.**  For faithful `σ` and `Λσ`: if `D(Λρ‖Λσ) = D(ρ‖σ)`, then the same holds
for the midpoint `ρ_h = (ρ + σ)/2`. -/
theorem relEntropyReal_mix_eq_of_eq (Λ : KrausChannel n m) (ρ σ : DensityMatrix n)
    (hσ : σ.val.PosDef) (hΛσ : (Λ.toDM σ).val.PosDef)
    (hEq : relEntropyReal (Λ.toDM ρ) (Λ.toDM σ) = relEntropyReal ρ σ) :
    relEntropyReal (Λ.toDM (ρ.mix σ (1 / 2) (by norm_num) (by norm_num))) (Λ.toDM σ)
      = relEntropyReal (ρ.mix σ (1 / 2) (by norm_num) (by norm_num)) σ := by
  set c : ℝ := 1 / 2 with hc
  have hc0 : 0 < c := by norm_num
  set h := ρ.mix σ (1 / 2) (by norm_num) (by norm_num) with hhdef
  have hval : h.val = (c : ℂ) • ρ.val + (c : ℂ) • σ.val := by
    change (1 - 1 / 2 : ℝ) • ρ.val + (1 / 2 : ℝ) • σ.val = _
    rw [Complex.coe_smul, Complex.coe_smul]; norm_num
  have hhpd : h.val.PosDef := mix_posDef hσ (by norm_num) (by norm_num)
  have hΛval : (Λ.toDM h).val = (c : ℂ) • (Λ.toDM ρ).val + (c : ℂ) • (Λ.toDM σ).val := by
    change Λ.toMat h.val = _
    rw [hval, KrausChannel.toMat_add, KrausChannel.toMat_smul, KrausChannel.toMat_smul]; rfl
  have hΛhpd : (Λ.toDM h).val.PosDef := by
    rw [hΛval, Complex.coe_smul, Complex.coe_smul]
    exact Matrix.PosDef.posSemidef_add ((Λ.toDM ρ).posSemidef.smul hc0.le) (hΛσ.smul hc0)
  -- the flagged states
  let τ : DensityMatrix (Fin 2 × n) :=
    { val := (c : ℂ) • blk ρ.val σ.val
      posSemidef := by
        rw [Complex.coe_smul]
        exact (blk_posSemidef ρ.posSemidef σ.posSemidef).smul hc0.le
      trace_one := by
        rw [Matrix.trace_smul, trace_blk, ρ.trace_one, σ.trace_one, hc]; norm_num }
  let Y : DensityMatrix (Fin 2 × n) :=
    { val := (c : ℂ) • blk h.val h.val
      posSemidef := by
        rw [Complex.coe_smul]
        exact (blk_posSemidef h.posSemidef h.posSemidef).smul hc0.le
      trace_one := by
        rw [Matrix.trace_smul, trace_blk, h.trace_one, hc]; norm_num }
  have hYpd : Y.val.PosDef := by
    change ((c : ℂ) • blk h.val h.val).PosDef
    rw [blk_self, Complex.coe_smul]
    exact (Matrix.PosDef.one.kronecker hhpd).smul hc0
  have hΛτ : (Λ.flag.toDM τ).val = (c : ℂ) • blk (Λ.toDM ρ).val (Λ.toDM σ).val := by
    change Λ.flag.toMat ((c : ℂ) • blk ρ.val σ.val) = _
    rw [KrausChannel.toMat_smul, KrausChannel.flag_toMat_blk]; rfl
  have hΛY : (Λ.flag.toDM Y).val = (c : ℂ) • blk (Λ.toDM h).val (Λ.toDM h).val := by
    change Λ.flag.toMat ((c : ℂ) • blk h.val h.val) = _
    rw [KrausChannel.toMat_smul, KrausChannel.flag_toMat_blk]; rfl
  have hΛYpd : (Λ.flag.toDM Y).val.PosDef := by
    rw [hΛY, blk_self, Complex.coe_smul]
    exact (Matrix.PosDef.one.kronecker hΛhpd).smul hc0
  have hdpi := Λ.flag.relEntropyReal_le (τ.supportLE_of_posDef hYpd)
  rw [← Lieb.relEntropyMat_eq_relEntropy _ _ hΛYpd, ← Lieb.relEntropyMat_eq_relEntropy _ _ hYpd,
    hΛτ, hΛY] at hdpi
  change Lieb.relEntropyMat _ _ ≤ Lieb.relEntropyMat ((c : ℂ) • blk ρ.val σ.val)
    ((c : ℂ) • blk h.val h.val) at hdpi
  rw [relEntropyMat_smul (blk_isHermitian (Λ.toDM ρ).posSemidef.1 (Λ.toDM σ).posSemidef.1)
      (by rw [blk_self]; exact Matrix.PosDef.one.kronecker hΛhpd) hc0,
    relEntropyMat_smul (blk_isHermitian ρ.posSemidef.1 σ.posSemidef.1)
      (by rw [blk_self]; exact Matrix.PosDef.one.kronecker hhpd) hc0,
    relEntropyMat_blk (Λ.toDM ρ).posSemidef.1 (Λ.toDM σ).posSemidef.1 hΛhpd.1 hΛhpd.1,
    relEntropyMat_blk ρ.posSemidef.1 σ.posSemidef.1 hhpd.1 hhpd.1] at hdpi
  have hI1 := relEntropyMat_mid_indep ρ.val σ.val h.val σ.val
  have hI2 := relEntropyMat_mid_indep (Λ.toDM ρ).val (Λ.toDM σ).val (Λ.toDM h).val
    (Λ.toDM σ).val
  rw [← hval, relEntropyMat_self, relEntropyMat_self] at hI1
  rw [← hΛval, relEntropyMat_self, relEntropyMat_self] at hI2
  have hdpi_h := Λ.relEntropyReal_le (h.supportLE_of_posDef hσ)
  rw [← Lieb.relEntropyMat_eq_relEntropy _ _ hΛσ, ← Lieb.relEntropyMat_eq_relEntropy _ _ hσ]
    at hdpi_h ⊢
  rw [← Lieb.relEntropyMat_eq_relEntropy _ _ hΛσ, ← Lieb.relEntropyMat_eq_relEntropy _ _ hσ]
    at hEq
  have hc' : c = 1 / 2 := hc
  rw [hc'] at hdpi
  linarith

/-- **Petz recovery from equality, `ρ` arbitrary.**  For a channel `Λ : M_n → M_m` and states
`ρ, σ` with `σ` and `Λσ` faithful (no hypothesis on `ρ` or `Λρ`): if `D(ρ‖σ) = D(Λρ‖Λσ)`, then
`petz σ Λ (Λρ) = ρ`. -/
theorem petz_equality_recovery_of_faithful_ref (Λ : KrausChannel n m) (ρ σ : DensityMatrix n)
    (hσ : σ.val.PosDef) (hΛσ : (Λ.toDM σ).val.PosDef)
    (hEq : relEntropyReal ρ σ = relEntropyReal (Λ.toDM ρ) (Λ.toDM σ)) :
    petz σ Λ (Λ.toDM ρ).val = ρ.val := by
  set h := ρ.mix σ (1 / 2) (by norm_num) (by norm_num) with hhdef
  have hval : h.val = ((1 / 2 : ℝ) : ℂ) • ρ.val + ((1 / 2 : ℝ) : ℂ) • σ.val := by
    change (1 - 1 / 2 : ℝ) • ρ.val + (1 / 2 : ℝ) • σ.val = _
    rw [Complex.coe_smul, Complex.coe_smul]; norm_num
  have hhpd : h.val.PosDef := mix_posDef hσ (by norm_num) (by norm_num)
  have hΛval : (Λ.toDM h).val
      = ((1 / 2 : ℝ) : ℂ) • (Λ.toDM ρ).val + ((1 / 2 : ℝ) : ℂ) • (Λ.toDM σ).val := by
    change Λ.toMat h.val = _
    rw [hval, KrausChannel.toMat_add, KrausChannel.toMat_smul, KrausChannel.toMat_smul]; rfl
  have hΛhpd : (Λ.toDM h).val.PosDef := by
    rw [hΛval, Complex.coe_smul, Complex.coe_smul]
    exact Matrix.PosDef.posSemidef_add ((Λ.toDM ρ).posSemidef.smul (by norm_num))
      (hΛσ.smul (by norm_num))
  have hmix := relEntropyReal_mix_eq_of_eq Λ ρ σ hσ hΛσ hEq.symm
  have hrec := Lieb.petz_equality_recovery_general Λ h σ hhpd hσ hΛhpd hΛσ hmix.symm
  rw [hΛval, petz_add, petz_smul, petz_smul, petz_recovery σ Λ hΛσ, hval] at hrec
  have h2 := add_right_cancel hrec
  exact smul_right_injective _ (by norm_num) h2

/-- **Petz's theorem with faithful reference states.**  For `Λ : M_n → M_m` and states `ρ, σ`
with `σ` and `Λσ` faithful (no hypothesis on `ρ`):
`petz σ Λ (Λρ) = ρ ↔ D(Λρ‖Λσ) = D(ρ‖σ)`. -/
theorem petz_recovery_iff_of_faithful_ref (Λ : KrausChannel n m) {ρ σ : DensityMatrix n}
    (hσ : σ.val.PosDef) (hΛσ : (Λ.toDM σ).val.PosDef) :
    petz σ Λ (Λ.toDM ρ).val = ρ.val ↔ relEntropy (Λ.toDM ρ) (Λ.toDM σ) = relEntropy ρ σ := by
  refine ⟨petz_recovery_imp_relEntropy_eq Λ hΛσ, fun h => ?_⟩
  rw [relEntropy_of_posDef _ hΛσ, relEntropy_of_posDef _ hσ, EReal.coe_eq_coe_iff] at h
  exact petz_equality_recovery_of_faithful_ref Λ ρ σ hσ hΛσ h.symm

end Mixing

end ErgodicTheory.OperatorEntropy
