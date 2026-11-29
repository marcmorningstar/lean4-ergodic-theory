/-
Copyright (c) 2026 Marcel Morgenstern. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcel Morgenstern
-/
module

public import OperatorEntropy.Petz.ChoiLoewner
public import OperatorEntropy.Lieb.ModularOperator
public import OperatorEntropy.Petz.QuadraticFormKernel
public import OperatorEntropy.PartialTrace

/-!
# The twisted Petz isometry for the partial trace

For the partial trace `Tr_B` on a bipartite system `ℂ^A ⊗ ℂ^B`, this file defines the isometry
`W` of Hilbert–Schmidt spaces used in the `⟹` direction of Petz's theorem and proves three
identities for it.  They are the case of the partial trace (the tracial conditional expectation)
of Carlen–Vershynina, *Recovery map stability for the DPI*, eq. (2.3),
`U⋆ Δ_{σ,ρ} U = Δ_{σ_N,ρ_N}`.

With `ω_A := Tr_B ω`, the maps are

* `petzW ω X = (X · ω_A^{-1/2} ⊗ 1_B) · ω^{1/2}`      — the isometry,
* `petzWadj ω Z = Tr_B(Z · ω^{1/2}) · ω_A^{-1/2}`      — its Hilbert–Schmidt adjoint,
* `modularMap τ ω Z = τ · Z · ω^{-1}`                  — the relative modular map `Δ_{τ,ω}`.

## Main results

* `partialTraceRight_kron_one_mul`, `partialTraceRight_mul_kron_one` — the identities
  `Tr_B((Y ⊗ 1)·M) = Y · Tr_B M` and `Tr_B(M·(Y ⊗ 1)) = Tr_B M · Y`.
* `petzW_isometry` — `W⋆ W = 1`: `petzWadj ω (petzW ω X) = X`.
* `petzW_cyclic` — `W (ω_A^{1/2}) = ω^{1/2}`: `W` maps the output cyclic vector to the input one.
* `petzW_modular_compression` — `W⋆ Δ_{τ,ω} W (X) = τ_A · X · ω_A^{-1} = Δ_{τ_A,ω_A}(X)`
  (Carlen–Vershynina (2.3)).

`OperatorEntropy/Petz/Vectorisation.lean` writes `petzW` as a rectangular matrix on the
vectorised Hilbert–Schmidt space (`petzWvec_isometry`, `petzWvec_cyclic`,
`petzWvec_modular_compression`).  There the identities give, with the operator-Jensen inequality
`rect_isometry_neg_log_loewner`, a Loewner pair `A ≤ B` whose gap annihilates the cyclic vector
(`posSemidef_vec_expectation_re_zero`); this is used in
`OperatorEntropy/Petz/PartialTraceSufficiency.lean` (`partialTrace_equality_imp_intertwinesIt`).
-/

@[expose] public section

open Matrix Real
open scoped ComplexOrder Kronecker MatrixOrder

noncomputable section

namespace OperatorEntropy.Lieb

open OperatorEntropy

/-! ## Functional-calculus power algebra (general index type) -/

section RpowAlgebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `R^{1/2} · R^{1/2} = R` for a positive-definite matrix. -/
private lemma rpow_half_sq {R : Matrix ι ι ℂ} (hR : R.PosDef) :
    R ^ (1 / 2 : ℝ) * R ^ (1 / 2 : ℝ) = R := by
  rw [← CFC.rpow_add hR.isUnit, show (1 / 2 + 1 / 2 : ℝ) = 1 by norm_num,
    CFC.rpow_one R hR.isStrictlyPositive.nonneg]

/-- `R^{-1/2} · R^{-1/2} = R^{-1}` for a positive-definite matrix. -/
private lemma rpow_negHalf_sq {R : Matrix ι ι ℂ} (hR : R.PosDef) :
    R ^ (-(1 / 2) : ℝ) * R ^ (-(1 / 2) : ℝ) = R ^ (-1 : ℝ) := by
  rw [← CFC.rpow_add hR.isUnit]; norm_num

/-- The conjugation cancellation `R^{-1/2} · R · R^{-1/2} = 1`. -/
private lemma rpow_negHalf_conj {R : Matrix ι ι ℂ} (hR : R.PosDef) :
    R ^ (-(1 / 2) : ℝ) * R * R ^ (-(1 / 2) : ℝ) = 1 := by
  have hsp := hR.isStrictlyPositive
  calc R ^ (-(1 / 2) : ℝ) * R * R ^ (-(1 / 2) : ℝ)
      = R ^ (-(1 / 2) : ℝ) * (R ^ (1 / 2 : ℝ) * R ^ (1 / 2 : ℝ)) * R ^ (-(1 / 2) : ℝ) := by
        rw [rpow_half_sq hR]
    _ = (R ^ (-(1 / 2) : ℝ) * R ^ (1 / 2 : ℝ)) * (R ^ (1 / 2 : ℝ) * R ^ (-(1 / 2) : ℝ)) := by
        noncomm_ring
    _ = 1 * 1 := by
        rw [CFC.rpow_neg_mul_rpow (1 / 2) hsp, CFC.rpow_mul_rpow_neg (1 / 2) hsp]
    _ = 1 := mul_one 1

/-- The modular collapse `R^{1/2} · R^{-1} · R^{1/2} = 1`. -/
private lemma rpow_half_negOne_half {R : Matrix ι ι ℂ} (hR : R.PosDef) :
    R ^ (1 / 2 : ℝ) * R ^ (-1 : ℝ) * R ^ (1 / 2 : ℝ) = 1 := by
  have hsp := hR.isStrictlyPositive
  calc R ^ (1 / 2 : ℝ) * R ^ (-1 : ℝ) * R ^ (1 / 2 : ℝ)
      = R ^ (1 / 2 : ℝ) * (R ^ (-(1 / 2) : ℝ) * R ^ (-(1 / 2) : ℝ)) * R ^ (1 / 2 : ℝ) := by
        rw [rpow_negHalf_sq hR]
    _ = (R ^ (1 / 2 : ℝ) * R ^ (-(1 / 2) : ℝ)) * (R ^ (-(1 / 2) : ℝ) * R ^ (1 / 2 : ℝ)) := by
        noncomm_ring
    _ = 1 * 1 := by
        rw [CFC.rpow_mul_rpow_neg (1 / 2) hsp, CFC.rpow_neg_mul_rpow (1 / 2) hsp]
    _ = 1 := mul_one 1

end RpowAlgebra

/-! ## Partial-trace pull-out identities -/

variable {nA nB : Type*} [Fintype nA] [DecidableEq nA] [Fintype nB] [DecidableEq nB]

omit [DecidableEq nA] in
/-- **Left pull-out.** An operator of the form `Y ⊗ 1_B` on the left factors out of the right
partial trace: `Tr_B((Y ⊗ 1) · M) = Y · Tr_B M`. -/
theorem partialTraceRight_kron_one_mul (Y : Matrix nA nA ℂ)
    (M : Matrix (nA × nB) (nA × nB) ℂ) :
    partialTraceRight ((Y ⊗ₖ (1 : Matrix nB nB ℂ)) * M) = Y * partialTraceRight M := by
  ext i i'
  simp only [partialTraceRight_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kronecker_apply, Matrix.one_apply, mul_ite, ite_mul, mul_one, mul_zero, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.mul_sum]
  rw [Finset.sum_comm]

omit [DecidableEq nA] in
/-- **Right pull-out.** An operator of the form `Y ⊗ 1_B` on the right factors out of the right
partial trace: `Tr_B(M · (Y ⊗ 1)) = Tr_B M · Y`. -/
theorem partialTraceRight_mul_kron_one (M : Matrix (nA × nB) (nA × nB) ℂ)
    (Y : Matrix nA nA ℂ) :
    partialTraceRight (M * (Y ⊗ₖ (1 : Matrix nB nB ℂ))) = partialTraceRight M * Y := by
  ext i i'
  simp only [partialTraceRight_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kronecker_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_mul]
  rw [Finset.sum_comm]

/-! ## The twisted Petz isometry (operator form) -/

/-- The twisted Petz isometry (operator form):
`W(X) = (X · ω_A^{-1/2} ⊗ 1_B) · ω^{1/2}`, where `ω_A = Tr_B ω`.  It maps the input HS space
`Matrix nA nA ℂ` into the dilated HS space `Matrix (nA × nB) (nA × nB) ℂ`. -/
def petzW (ω : Matrix (nA × nB) (nA × nB) ℂ) (X : Matrix nA nA ℂ) :
    Matrix (nA × nB) (nA × nB) ℂ :=
  ((X * (partialTraceRight ω) ^ (-(1 / 2) : ℝ)) ⊗ₖ (1 : Matrix nB nB ℂ)) * ω ^ (1 / 2 : ℝ)

/-- The Hilbert–Schmidt adjoint of `petzW`: `W⋆(Z) = Tr_B(Z · ω^{1/2}) · ω_A^{-1/2}`. -/
def petzWadj (ω : Matrix (nA × nB) (nA × nB) ℂ) (Z : Matrix (nA × nB) (nA × nB) ℂ) :
    Matrix nA nA ℂ :=
  partialTraceRight (Z * ω ^ (1 / 2 : ℝ)) * (partialTraceRight ω) ^ (-(1 / 2) : ℝ)

/-- The relative modular map `Δ_{τ,ω}(Z) = τ · Z · ω^{-1}` on the dilated HS space. -/
def modularMap (τ ω : Matrix (nA × nB) (nA × nB) ℂ) (Z : Matrix (nA × nB) (nA × nB) ℂ) :
    Matrix (nA × nB) (nA × nB) ℂ :=
  τ * Z * ω ^ (-1 : ℝ)

/-- **`W⋆ W = 1`.**  `petzW ω` is an isometry of the input Hilbert–Schmidt space:
`petzWadj ω (petzW ω X) = X`. -/
theorem petzW_isometry (ω : Matrix (nA × nB) (nA × nB) ℂ) (hω : ω.PosDef)
    (hωA : (partialTraceRight ω).PosDef) (X : Matrix nA nA ℂ) :
    petzWadj ω (petzW ω X) = X := by
  unfold petzWadj petzW
  rw [mul_assoc, rpow_half_sq hω, partialTraceRight_kron_one_mul,
    show X * (partialTraceRight ω) ^ (-(1 / 2) : ℝ) * partialTraceRight ω
        * (partialTraceRight ω) ^ (-(1 / 2) : ℝ)
      = X * ((partialTraceRight ω) ^ (-(1 / 2) : ℝ) * partialTraceRight ω
        * (partialTraceRight ω) ^ (-(1 / 2) : ℝ)) from by noncomm_ring,
    rpow_negHalf_conj hωA, mul_one]

/-- **`W(ω_A^{1/2}) = ω^{1/2}`.**  The isometry maps the output cyclic vector `ω_A^{1/2}` to the
input cyclic vector `ω^{1/2}`. -/
theorem petzW_cyclic (ω : Matrix (nA × nB) (nA × nB) ℂ)
    (hωA : (partialTraceRight ω).PosDef) :
    petzW ω ((partialTraceRight ω) ^ (1 / 2 : ℝ)) = ω ^ (1 / 2 : ℝ) := by
  unfold petzW
  rw [CFC.rpow_mul_rpow_neg (1 / 2) hωA.isStrictlyPositive, Matrix.one_kronecker_one,
    Matrix.one_mul]

/-- **`W⋆ Δ_{τ,ω} W = Δ_{τ_A,ω_A}`** (Carlen–Vershynina (2.3)).  The compression by `W` of the
relative modular map `Δ_{τ,ω}` of the bipartite system is the output relative modular map
`Δ_{τ_A,ω_A}(X) = τ_A · X · ω_A^{-1}`, with `τ_A = Tr_B τ`, `ω_A = Tr_B ω`. -/
theorem petzW_modular_compression (τ ω : Matrix (nA × nB) (nA × nB) ℂ) (hω : ω.PosDef)
    (hωA : (partialTraceRight ω).PosDef) (X : Matrix nA nA ℂ) :
    petzWadj ω (modularMap τ ω (petzW ω X))
      = partialTraceRight τ * X * (partialTraceRight ω) ^ (-1 : ℝ) := by
  unfold petzWadj modularMap petzW
  rw [show τ * (((X * (partialTraceRight ω) ^ (-(1 / 2) : ℝ)) ⊗ₖ (1 : Matrix nB nB ℂ))
          * ω ^ (1 / 2 : ℝ)) * ω ^ (-1 : ℝ) * ω ^ (1 / 2 : ℝ)
        = τ * ((X * (partialTraceRight ω) ^ (-(1 / 2) : ℝ)) ⊗ₖ (1 : Matrix nB nB ℂ))
          * (ω ^ (1 / 2 : ℝ) * ω ^ (-1 : ℝ) * ω ^ (1 / 2 : ℝ)) from by noncomm_ring,
    rpow_half_negOne_half hω, mul_one, partialTraceRight_mul_kron_one,
    show partialTraceRight τ * (X * (partialTraceRight ω) ^ (-(1 / 2) : ℝ))
          * (partialTraceRight ω) ^ (-(1 / 2) : ℝ)
        = partialTraceRight τ * X * ((partialTraceRight ω) ^ (-(1 / 2) : ℝ)
          * (partialTraceRight ω) ^ (-(1 / 2) : ℝ)) from by noncomm_ring,
    rpow_negHalf_sq hωA]

end OperatorEntropy.Lieb

end

