/-
Copyright (c) 2026 Marcel Morgenstern. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcel Morgenstern
-/
module

public import OperatorEntropy.Petz.IsometryRigidity
public import OperatorEntropy.Petz.QuadraticFormKernel

/-!
# Two lemmas on contractions for the equality case of Petz's theorem

Two facts about a contraction `W` (`Wᴴ W ≤ 1`), used in the proof of
`OperatorEntropy.Lieb.petz_equality_recovery_general` (`OperatorEntropy.Petz.KrausSufficiency`),
where `W` is the vectorised Petz map.

## Notation

* `W : Matrix (Fin M) (Fin N) ℂ` maps the output space `Fin N` into the input space `Fin M`;
  `Wᴴ W : Fin N → Fin N` is a contraction, `Wᴴ W ≤ 1`.
* `Δ : Matrix (Fin M) (Fin M) ℂ` is the input relative modular operator (positive definite).
* `Δout : Matrix (Fin N) (Fin N) ℂ` is the output relative modular operator (positive definite).
* `ξ : Fin N → ℂ` is the output cyclic vector; `W *ᵥ ξ` is the input cyclic vector.

## Main results

* `contraction_defect_mulVec_eq_zero`: for a contraction `W`, `⟪Wξ, Wξ⟫ = ⟪ξ, ξ⟫` implies
  `(1 − WᴴW) *ᵥ ξ = 0`.  So `W` acts isometrically at `ξ`, although `Wᴴ W = 1` may fail.
* `compression_shift_le`: if `WᴴΔW ≤ Δout` and `1 − WᴴW ⪰ 0`, then `Wᴴ (Δ + t) W ≤ Δout + t`,
  because `(Δout + t) − Wᴴ(Δ+t)W = (Δout − WᴴΔW) + t·(1 − WᴴW) ⪰ 0`.
-/

@[expose] public section

open Matrix MeasureTheory Set
open scoped MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator

noncomputable section

namespace OperatorEntropy.Lieb

variable {M N : ℕ}

/-! ## The defect of a contraction at a vector of preserved norm -/

/-- For a contraction `W` (`Wᴴ W ≤ 1`), if `⟪Wξ, Wξ⟫ = ⟪ξ, ξ⟫` then the defect
`E := 1 − WᴴW ⪰ 0` annihilates `ξ`: `(1 − WᴴW) *ᵥ ξ = 0`. -/
lemma contraction_defect_mulVec_eq_zero (W : Matrix (Fin M) (Fin N) ℂ) (ξ : Fin N → ℂ)
    (hWc : Wᴴ * W ≤ 1)
    (hsat : star (W *ᵥ ξ) ⬝ᵥ (W *ᵥ ξ) = star ξ ⬝ᵥ ξ) :
    (1 - Wᴴ * W) *ᵥ ξ = 0 := by
  have hE : (1 - Wᴴ * W).PosSemidef := Matrix.le_iff.mp hWc
  have hqf : star ξ ⬝ᵥ (Wᴴ * W) *ᵥ ξ = star (W *ᵥ ξ) ⬝ᵥ (W *ᵥ ξ) := by
    have h := qform_conj W 1 ξ
    rw [Matrix.mul_one, Matrix.one_mulVec] at h
    exact h
  have hzero : star ξ ⬝ᵥ (1 - Wᴴ * W) *ᵥ ξ = 0 := by
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.one_mulVec, hqf, hsat, sub_self]
  exact posSemidef_vec_expectation_zero hE hzero

/-! ## The compression shift inequality -/

/-- **Compression shift inequality.**  Since `WᴴΔW ≤ Δout` and `1 − WᴴW ⪰ 0`,
`Wᴴ (Δ + t) W ≤ Δout + t`, because
`(Δout + t) − Wᴴ(Δ+t)W = (Δout − WᴴΔW) + t·(1 − WᴴW) ⪰ 0`. -/
lemma compression_shift_le (W : Matrix (Fin M) (Fin N) ℂ)
    (Δ : Matrix (Fin M) (Fin M) ℂ) (Δout : Matrix (Fin N) (Fin N) ℂ)
    (hWc : Wᴴ * W ≤ 1) (hcompLe : Wᴴ * Δ * W ≤ Δout) {t : ℝ} (ht : 0 < t) :
    Wᴴ * (Δ + algebraMap ℝ (Matrix (Fin M) (Fin M) ℂ) t) * W
      ≤ Δout + algebraMap ℝ (Matrix (Fin N) (Fin N) ℂ) t := by
  have hE : (1 - Wᴴ * W).PosSemidef := Matrix.le_iff.mp hWc
  have hcomp : (Δout - Wᴴ * Δ * W).PosSemidef := Matrix.le_iff.mp hcompLe
  have hreg : Wᴴ * algebraMap ℝ (Matrix (Fin M) (Fin M) ℂ) t * W = t • (Wᴴ * W) := by
    rw [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  rw [Matrix.le_iff]
  have hexpand : (Δout + algebraMap ℝ (Matrix (Fin N) (Fin N) ℂ) t)
      - Wᴴ * (Δ + algebraMap ℝ (Matrix (Fin M) (Fin M) ℂ) t) * W
      = (Δout - Wᴴ * Δ * W) + t • (1 - Wᴴ * W) := by
    rw [Matrix.mul_add, Matrix.add_mul, hreg, Algebra.algebraMap_eq_smul_one, smul_sub]
    abel
  rw [hexpand]
  exact hcomp.add (hE.smul ht.le)

end OperatorEntropy.Lieb

end

