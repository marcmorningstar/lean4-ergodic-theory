/-
Copyright (c) 2026 Marcel Morgenstern. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcel Morgenstern
-/
module

public import OperatorEntropy.Petz.ModularIntertwining

/-!
# Quadratic forms of positive semidefinite matrices

Linear-algebra lemmas used in the `⟹` direction of Petz's theorem
(`partialTrace_equality_imp_intertwinesIt` in `OperatorEntropy.Petz.PartialTraceSufficiency`,
`channel_equality_imp_intertwinesIt` in `OperatorEntropy.Petz.KrausSufficiency`).  There the
equality of relative entropies says that the quadratic form of a positive semidefinite Loewner gap
`B − A` vanishes (in real part) at a cyclic vector `ξ`; the lemmas below then give `(B − A) ξ = 0`.

## Main results

* `posSemidef_vec_expectation_zero`: a positive semidefinite matrix `G` with `⟪ξ, Gξ⟫ = 0`
  satisfies `Gξ = 0`.
* `qform_conj`: the quadratic form of an isometric compression `Wᴴ M W` at `ξ` equals that of `M`
  at `W ξ`.
* `posSemidef_vec_expectation_re_zero`: a positive-semidefinite matrix whose quadratic expectation
  on `ξ` has vanishing real part annihilates `ξ`.
-/

@[expose] public section

open Matrix Real
open scoped ComplexOrder Kronecker MatrixOrder

noncomputable section

namespace OperatorEntropy.Lieb

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ## The vector-kernel lemma -/

/-- A positive-semidefinite matrix `G` whose quadratic form vanishes at a vector `ξ`
(`⟪ξ, Gξ⟫ = 0`) annihilates `ξ` (`Gξ = 0`), since `⟪ξ, Gξ⟫ = ‖√G · ξ‖²`; this is
`Matrix.PosSemidef.dotProduct_mulVec_zero_iff`. -/
lemma posSemidef_vec_expectation_zero {ι : Type*} [Fintype ι]
    {G : Matrix ι ι ℂ} (hG : G.PosSemidef) {ξ : ι → ℂ}
    (h : star ξ ⬝ᵥ G *ᵥ ξ = 0) : G *ᵥ ξ = 0 :=
  hG.dotProduct_mulVec_zero_iff.mp h

/-! ## Isometric-compression quadratic-form helpers

For a rectangular compression `Wᴴ M W` the quadratic form at `ξ` is that of `M` at `W ξ`
(`qform_conj`), and a positive-semidefinite matrix whose quadratic form at `ξ` has vanishing real
part annihilates `ξ` (`posSemidef_vec_expectation_re_zero`). -/

/-- **Quadratic form of a compression.** For any (rectangular) `W`, matrix `M`, and vector `ξ`,
the quadratic form of the compression `Wᴴ M W` at `ξ` equals the quadratic form of `M` at `W ξ`:
`⟪ξ, (Wᴴ M W) ξ⟫ = ⟪W ξ, M (W ξ)⟫`. -/
lemma qform_conj {p q : Type*} [Fintype p] [Fintype q]
    (W : Matrix p q ℂ) (M : Matrix p p ℂ) (ξ : q → ℂ) :
    star ξ ⬝ᵥ (Wᴴ * M * W) *ᵥ ξ = star (W *ᵥ ξ) ⬝ᵥ M *ᵥ (W *ᵥ ξ) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.star_mulVec]

/-- A positive-semidefinite `G` whose quadratic form at `ξ` has vanishing real part annihilates
`ξ` (the imaginary part vanishes anyway, since the quadratic form of a positive-semidefinite
matrix is a nonnegative real). -/
lemma posSemidef_vec_expectation_re_zero {ι : Type*} [Fintype ι]
    {G : Matrix ι ι ℂ} (hG : G.PosSemidef) {ξ : ι → ℂ}
    (hre : (star ξ ⬝ᵥ G *ᵥ ξ).re = 0) : G *ᵥ ξ = 0 := by
  have hnn : (0 : ℂ) ≤ star ξ ⬝ᵥ G *ᵥ ξ := hG.dotProduct_mulVec_nonneg ξ
  obtain ⟨_, him⟩ := Complex.le_def.mp hnn
  have hz : star ξ ⬝ᵥ G *ᵥ ξ = 0 := by
    apply Complex.ext
    · simp only [Complex.zero_re]; exact hre
    · simpa using him.symm
  exact posSemidef_vec_expectation_zero hG hz

end OperatorEntropy.Lieb

end
