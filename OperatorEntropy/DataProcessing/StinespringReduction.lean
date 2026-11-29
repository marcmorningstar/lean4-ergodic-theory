/-
Copyright (c) 2026 Marcel Morgenstern. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcel Morgenstern
-/
module

public import OperatorEntropy.RelativeEntropy
public import OperatorEntropy.RelEntropyAdditivity
public import OperatorEntropy.Additivity
public import OperatorEntropy.Subadditivity
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# The Stinespring reduction of the data-processing inequality

The data-processing inequality (DPI, monotonicity of the Umegaki relative entropy under a quantum
channel) reduces, via the Stinespring dilation, to the partial trace.  This file states that case
as the proposition

`RelEntropyMonotoneUnderPartialTrace` : partial-trace monotonicity of relative entropy,

which is proved by `relEntropyMonotone_partialTrace`
(`OperatorEntropy/DataProcessing/GeneralInput.lean`) using Lieb's joint convexity.  This file
proves the two elementary steps that reduce a Stinespring channel to the partial trace:

* `relEntropy_embed_invariant` — the isometric embedding `ρ ↦ (ρ ⊗ α)ᵁ` (adjoin a faithful
  ancilla, then conjugate by a unitary `U`) leaves relative entropy invariant.  This follows from
  unitary invariance (`relEntropyReal_conj_invariant`) and ancilla invariance
  (`relEntropy_ancilla_invariant`).
* `partialTraceRight_kron` — tracing out an adjoined ancilla returns the input, so the trivial
  dilation `U = 1` gives the identity channel (`stinespring_trivial_dilation`).

`stinespring_relEntropy_monotone` then states: given the partial-trace DPI (hypothesis `hdpi`),
every Stinespring channel `Λ ρ = ((ρ ⊗ α)ᵁ)_A` (with a faithful ancilla `α` and a unitary `U`) is
relative-entropy monotone on faithful states.
-/

@[expose] public section

open Matrix Real
open scoped ComplexOrder Kronecker

noncomputable section

namespace OperatorEntropy

/-! ## The partial-trace DPI, as a single explicit `Prop` -/

/-- **The partial-trace data-processing inequality**, as a proposition: tracing out a subsystem
does not increase the Umegaki relative entropy of two states (faithful second argument).  It is
equivalent to strong subadditivity of the von Neumann entropy, and is proved by
`relEntropyMonotone_partialTrace` (`OperatorEntropy/DataProcessing/GeneralInput.lean`).

The `Prop` is universe-polymorphic: `RelEntropyMonotoneUnderPartialTrace.{u, v}` quantifies over
subsystems `nA : Type u`, `nE : Type v`, and `relEntropyMonotone_partialTrace` proves it at every
pair of universes. -/
def RelEntropyMonotoneUnderPartialTrace.{u, v} : Prop :=
  ∀ {nA : Type u} {nE : Type v} [Fintype nA] [DecidableEq nA] [Fintype nE] [DecidableEq nE]
    (ρ σ : DensityMatrix (nA × nE)), σ.val.PosDef →
      relEntropyReal (DensityMatrix.partialTraceRight ρ) (DensityMatrix.partialTraceRight σ)
        ≤ relEntropyReal ρ σ

/-! ## Tracing out an adjoined ancilla returns the input -/

section Reduction

variable {nA nB : Type*} [Fintype nA] [DecidableEq nA] [Fintype nB] [DecidableEq nB]

/-- **The partial trace of a product is the left factor.**  `Tr_B (ρ ⊗ α) = ρ` for any state
`α` (only `Tr α = 1` is used): adjoining an ancilla and tracing it out is the identity. -/
theorem partialTraceRight_kron (ρ : DensityMatrix nA) (α : DensityMatrix nB) :
    (ρ.kron α).partialTraceRight = ρ := by
  ext i i'
  change ∑ j : nB, (ρ.val ⊗ₖ α.val) (i, j) (i', j) = ρ.val i i'
  simp only [Matrix.kronecker_apply]
  rw [← Finset.mul_sum]
  have htr : (∑ j : nB, α.val j j) = 1 := by
    simpa only [Matrix.trace, Matrix.diag_apply] using α.trace_one
  rw [htr, mul_one]

/-- Tracing out the left factor of a Kronecker product recovers the right factor:
`Tr_A (ρ ⊗ σ) = σ`, since `ρ` has unit trace. -/
theorem partialTraceLeft_kron (ρ : DensityMatrix nA) (σ : DensityMatrix nB) :
    (ρ.kron σ).partialTraceLeft = σ := by
  apply DensityMatrix.ext
  ext j j'
  have htr : ∑ i : nA, ρ.val i i = 1 := ρ.trace_one
  simp only [DensityMatrix.partialTraceLeft, DensityMatrix.kron,
    partialTraceLeft_apply, Matrix.kronecker_apply, ← Finset.sum_mul, htr, one_mul]

end Reduction

/-! ## Isometric-embedding invariance and the Stinespring reduction -/

section Stinespring

variable {n e : Type*} [Fintype n] [DecidableEq n] [Fintype e] [DecidableEq e]

/-- **Isometric-embedding invariance.**  Adjoining a faithful ancilla `α` and conjugating by a
unitary `U` (an isometric embedding of `n` into `n × e`) leaves relative entropy
unchanged: `D((ρ ⊗ α)ᵁ ‖ (σ ⊗ α)ᵁ) = D(ρ ‖ σ)`, for faithful `α` and `σ`.  Follows from unitary
invariance (`relEntropyReal_conj_invariant`) and ancilla invariance
(`relEntropy_ancilla_invariant`). -/
theorem relEntropy_embed_invariant (ρ σ : DensityMatrix n) (α : DensityMatrix e)
    (U : Matrix.unitaryGroup (n × e) ℂ) (hα : α.val.PosDef) (hσ : σ.val.PosDef) :
    relEntropyReal ((ρ.kron α).conj U) ((σ.kron α).conj U) = relEntropyReal ρ σ := by
  rw [relEntropyReal_conj_invariant, relEntropy_ancilla_invariant ρ σ α hα hσ]

/-- **The trivial dilation is the identity channel.**  With `U = 1` the Stinespring channel
`ρ ↦ ((ρ ⊗ α)ᵁ)_A` is the identity. -/
theorem stinespring_trivial_dilation (ρ : DensityMatrix n) (α : DensityMatrix e) :
    ((ρ.kron α).conj 1).partialTraceRight = ρ := by
  have hconj : (ρ.kron α).conj 1 = ρ.kron α := by
    ext i i'
    change ((1 : Matrix (n × e) (n × e) ℂ) * (ρ.kron α).val
        * star (1 : Matrix (n × e) (n × e) ℂ)) i i' = (ρ.kron α).val i i'
    rw [star_one, mul_one, one_mul]
  rw [hconj, partialTraceRight_kron]

end Stinespring

/-! ## The Stinespring reduction of the data-processing inequality -/

section MonoReduction

universe u v

variable {n : Type u} {e : Type v} [Fintype n] [DecidableEq n] [Fintype e] [DecidableEq e]

/-- **Stinespring reduction of the data-processing inequality.**  Given the partial-trace DPI
(`hdpi`), every Stinespring channel `Λ ρ = ((ρ ⊗ α)ᵁ)_A` (adjoin a faithful ancilla `α`,
conjugate by a unitary `U`, trace out the ancilla) is relative-entropy monotone on faithful
states: `D(Λ ρ ‖ Λ σ) ≤ D(ρ ‖ σ)`.

The proof applies `hdpi` to the two dilated states and rewrites the right-hand side with
`relEntropy_embed_invariant`. -/
theorem stinespring_relEntropy_monotone
    (hdpi : RelEntropyMonotoneUnderPartialTrace.{u, v})
    (α : DensityMatrix e) (U : Matrix.unitaryGroup (n × e) ℂ)
    (hα : α.val.PosDef) (ρ σ : DensityMatrix n) (hσ : σ.val.PosDef) :
    relEntropyReal (((ρ.kron α).conj U).partialTraceRight)
        (((σ.kron α).conj U).partialTraceRight)
      ≤ relEntropyReal ρ σ := by
  have hU : IsUnit (U : Matrix (n × e) (n × e) ℂ) :=
    ⟨⟨(U : Matrix (n × e) (n × e) ℂ), star (U : Matrix (n × e) (n × e) ℂ),
        Unitary.coe_mul_star_self U, Unitary.coe_star_mul_self U⟩, rfl⟩
  have hσkron : ((σ.kron α).conj U).val.PosDef := by
    have hval : ((σ.kron α).conj U).val
        = (U : Matrix (n × e) (n × e) ℂ) * (σ.kron α).val
          * star (U : Matrix (n × e) (n × e) ℂ) := rfl
    rw [hval, Matrix.IsUnit.posDef_star_right_conjugate_iff hU]
    exact Matrix.PosDef.kronecker hσ hα
  have hstep := hdpi (nA := n) (nE := e) ((ρ.kron α).conj U) ((σ.kron α).conj U) hσkron
  rw [relEntropy_embed_invariant ρ σ α U hα hσ] at hstep
  exact hstep

end MonoReduction

end OperatorEntropy
