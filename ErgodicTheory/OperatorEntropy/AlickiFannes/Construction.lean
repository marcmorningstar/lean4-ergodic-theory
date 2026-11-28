/-
Copyright (c) 2026 Marcel Morgenstern. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcel Morgenstern
-/
import ErgodicTheory.OperatorEntropy.AlickiFannes.Refinement

/-!
# The ALF correlation matrix and quantum dynamical entropy

Building on the time-ordered refinement of `Refinement`, this module constructs the
Alicki–Fannes (ALF) correlation density matrix and the resulting
quantum dynamical entropy of a finite-dimensional quantum dynamics.

Given a unital `⋆`-algebra endomorphism `Φ` (`MatStarEndo d`, Mathlib's `StarAlgHom`), a state `ρ`,
and an operational partition `X`, the
**correlation matrix** `corrMatrix Φ ρ X n` is the `(Fin n → Fin k)`-indexed matrix with entries
`⟨g, f⟩ ↦ Tr(ρ · (refine g)ᴴ · (refine f))`.  It is a genuine density matrix:

* `trace_one` is the telescoping identity `∑_f (refine f)ᴴ (refine f) = 1` together with
  `Tr ρ = 1`;
* positive semidefiniteness is the Gram/`Tr(ρ Tᴴ T) ≥ 0` argument: the quadratic form
  `x⋆ M x` equals `Tr(T ρ Tᴴ)` for `T = ∑_f x_f · refine f`, and `T ρ Tᴴ` is positive
  semidefinite with nonnegative trace.

The **ALF entropy rate of a partition** is `limsup_n S(corrMatrix n)/n` (Alicki–Fannes' definition),
and the **dynamical entropy** is the supremum over all operational partitions.  The infimum rate
`inf_{n ≥ 1} S(corrMatrix n)/n` (`alfEntropyRateInf`) is recorded as well; both are shown to be
`0` (hence equal) in `FiniteDimZero`.

The refinement is `refine Φ X n f = x_{f 0} · Φ(x_{f 1}) ⋯ Φⁿ⁻¹(x_{f (n-1)})` and the matrix entry
is `Tr(ρ · r_gᴴ r_f)`; Alicki–Fannes write the refined partition as `Θⁿ⁻¹(X) ∘ ⋯ ∘ X` with entries
`ω(x_j* x_i)` — the same construction up to the order convention of the products and a transpose
of the correlation matrix, neither of which changes the spectrum.

Reference: R. Alicki and M. Fannes, *Defining quantum dynamical entropy*, Lett. Math. Phys. **32**
(1994) 75–82; R. Alicki and M. Fannes, *Quantum Dynamical Systems*, OUP (2001), Ch. 12. -/

open Matrix Real
open scoped ComplexOrder

noncomputable section

namespace ErgodicTheory.OperatorEntropy.AlickiFannes

variable {d : ℕ}

/-- The (unnormalised) correlation matrix of the ALF construction, as a raw matrix:
`corrVal Φ ρ X n g f = Tr(ρ · (refine Φ X n g)ᴴ · (refine Φ X n f))`. -/
def corrVal (Φ : MatStarEndo d) (ρ : DensityMatrix (Fin d))
    {k : ℕ} (X : OperationalPartition d k) (n : ℕ) :
    Matrix (Fin n → Fin k) (Fin n → Fin k) ℂ :=
  fun g f => (ρ.val * (refine Φ X n g)ᴴ * refine Φ X n f).trace

theorem corrVal_apply (Φ : MatStarEndo d) (ρ : DensityMatrix (Fin d))
    {k : ℕ} (X : OperationalPartition d k) (n : ℕ) (g f : Fin n → Fin k) :
    corrVal Φ ρ X n g f = (ρ.val * (refine Φ X n g)ᴴ * refine Φ X n f).trace := rfl

/-- The correlation matrix is Hermitian. -/
theorem corrVal_isHermitian (Φ : MatStarEndo d) (ρ : DensityMatrix (Fin d))
    {k : ℕ} (X : OperationalPartition d k) (n : ℕ) :
    (corrVal Φ ρ X n).IsHermitian := by
  have hρH : ρ.valᴴ = ρ.val := ρ.posSemidef.1
  refine Matrix.IsHermitian.ext fun g f => ?_
  rw [corrVal_apply, corrVal_apply, ← Matrix.trace_conjTranspose, conjTranspose_mul,
    conjTranspose_mul, conjTranspose_conjTranspose, hρH, ← mul_assoc, trace_mul_cycle]

/-- The correlation matrix is positive semidefinite: the quadratic form `x⋆ M x` equals
`Tr(T ρ Tᴴ)` with `T = ∑_f x_f · refine f`, which is a trace of a positive semidefinite matrix. -/
theorem corrVal_posSemidef (Φ : MatStarEndo d) (ρ : DensityMatrix (Fin d))
    {k : ℕ} (X : OperationalPartition d k) (n : ℕ) :
    (corrVal Φ ρ X n).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (corrVal_isHermitian Φ ρ X n) fun x => ?_
  set T := ∑ f : Fin n → Fin k, x f • refine Φ X n f with hT
  have hmat : T * ρ.val * Tᴴ
      = ∑ g, star (x g) • ∑ f, x f • (refine Φ X n f * ρ.val * (refine Φ X n g)ᴴ) := by
    rw [hT, conjTranspose_sum]
    simp only [conjTranspose_smul, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
  have hR : (T * ρ.val * Tᴴ).trace
      = ∑ g, ∑ f, star (x g) * (corrVal Φ ρ X n g f * x f) := by
    rw [hmat]
    simp only [trace_sum, trace_smul, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun f _ => ?_
    rw [corrVal_apply, trace_mul_cycle, trace_mul_cycle]
    ring
  have hL : star x ⬝ᵥ (corrVal Φ ρ X n *ᵥ x)
      = ∑ g, ∑ f, star (x g) * (corrVal Φ ρ X n g f * x f) := by
    simp only [dotProduct, mulVec, Pi.star_apply, Finset.mul_sum]
  have hkey : star x ⬝ᵥ (corrVal Φ ρ X n *ᵥ x) = (T * ρ.val * Tᴴ).trace := by
    rw [hL, hR]
  rw [hkey]
  exact (ρ.posSemidef.mul_mul_conjTranspose_same T).trace_nonneg

/-- The trace of the correlation matrix is `1`: telescoping plus `Tr ρ = 1`. -/
theorem corrVal_trace_one (Φ : MatStarEndo d) (ρ : DensityMatrix (Fin d))
    {k : ℕ} (X : OperationalPartition d k) (n : ℕ) :
    (corrVal Φ ρ X n).trace = 1 := by
  have h1 : (corrVal Φ ρ X n).trace = ∑ g, corrVal Φ ρ X n g g := by
    simp only [Matrix.trace, Matrix.diag_apply]
  rw [h1]
  simp only [corrVal_apply]
  rw [← trace_sum]
  simp only [mul_assoc]
  rw [← Finset.mul_sum, sum_refine_conjTranspose_mul_refine, mul_one]
  exact ρ.trace_one

/-- The **correlation density matrix** of the ALF construction: the density matrix on the
classical index set `Fin n → Fin k` with entries `Tr(ρ · (refine g)ᴴ · (refine f))`. -/
def corrMatrix (Φ : MatStarEndo d) (ρ : DensityMatrix (Fin d))
    {k : ℕ} (X : OperationalPartition d k) (n : ℕ) : DensityMatrix (Fin n → Fin k) where
  val := fun g f => (ρ.val * (refine Φ X n g)ᴴ * refine Φ X n f).trace
  posSemidef := corrVal_posSemidef Φ ρ X n
  trace_one := corrVal_trace_one Φ ρ X n

@[simp]
theorem corrMatrix_val (Φ : MatStarEndo d) (ρ : DensityMatrix (Fin d))
    {k : ℕ} (X : OperationalPartition d k) (n : ℕ) :
    (corrMatrix Φ ρ X n).val = corrVal Φ ρ X n := rfl

/-- The **Alicki–Fannes entropy rate of an operational partition** `X`:
`h(Φ, ρ, X) = limsup_n S(ρ[X⁽ⁿ⁾]) / n`, the `limsup` of the per-step von Neumann entropy of the
correlation matrix (Alicki–Fannes 1994, Def. of `h_{ω,Θ}(X)`).  The real-valued `limsup` is
meaningful because the sequence is bounded: `0 ≤ S(ρ[X⁽ⁿ⁾])/n ≤ 2 log d / n`
(`isBoundedUnder_alfEntropySeq_div`, `FiniteDimZero.lean`). -/
def alfEntropyPartition (Φ : MatStarEndo d) (ρ : DensityMatrix (Fin d))
    {k : ℕ} (X : OperationalPartition d k) : ℝ :=
  Filter.limsup (fun n : ℕ => vonNeumannEntropy (corrMatrix Φ ρ X n) / n) Filter.atTop

theorem alfEntropyPartition_eq (Φ : MatStarEndo d) (ρ : DensityMatrix (Fin d))
    {k : ℕ} (X : OperationalPartition d k) :
    alfEntropyPartition Φ ρ X
      = Filter.limsup (fun n : ℕ => vonNeumannEntropy (corrMatrix Φ ρ X n) / n)
          Filter.atTop := rfl

/-- The **infimum rate** `inf_{n ≥ 1} S(ρ[X⁽ⁿ⁾]) / n` of an operational partition.  The set is
nonempty (`n = 1`) and bounded below by `0` (`alfEntropyRateInf_nonneg`), so the `sInf` is a
genuine infimum, not a junk value; in finite dimension it agrees with the Alicki–Fannes `limsup`
rate (`alfEntropyPartition_eq_rateInf`). -/
def alfEntropyRateInf (Φ : MatStarEndo d) (ρ : DensityMatrix (Fin d))
    {k : ℕ} (X : OperationalPartition d k) : ℝ :=
  sInf ((fun n : ℕ => vonNeumannEntropy (corrMatrix Φ ρ X n) / n) '' Set.Ici 1)

/-- The set defining `alfEntropyRateInf` is nonempty and bounded below by `0`. -/
theorem alfEntropyRateInf_set_nonempty_bddBelow (Φ : MatStarEndo d) (ρ : DensityMatrix (Fin d))
    {k : ℕ} (X : OperationalPartition d k) :
    ((fun n : ℕ => vonNeumannEntropy (corrMatrix Φ ρ X n) / n) '' Set.Ici 1).Nonempty ∧
      0 ∈ lowerBounds ((fun n : ℕ => vonNeumannEntropy (corrMatrix Φ ρ X n) / n) '' Set.Ici 1) :=
  ⟨⟨_, 1, Set.mem_Ici.mpr le_rfl, rfl⟩, by
    rintro x ⟨n, _, rfl⟩
    exact div_nonneg (vonNeumannEntropy_nonneg _) (Nat.cast_nonneg n)⟩

/-- The infimum rate is nonnegative. -/
theorem alfEntropyRateInf_nonneg (Φ : MatStarEndo d) (ρ : DensityMatrix (Fin d))
    {k : ℕ} (X : OperationalPartition d k) : 0 ≤ alfEntropyRateInf Φ ρ X :=
  le_csInf (alfEntropyRateInf_set_nonempty_bddBelow Φ ρ X).1
    (alfEntropyRateInf_set_nonempty_bddBelow Φ ρ X).2

/-- The **ALF quantum dynamical entropy** of `Φ` in the state `ρ`: the supremum of the
partition entropy rate over all finite operational partitions of unity. -/
def alfDynamicalEntropy (Φ : MatStarEndo d) (ρ : DensityMatrix (Fin d)) : EReal :=
  ⨆ k : ℕ, ⨆ X : OperationalPartition d k, ((alfEntropyPartition Φ ρ X : ℝ) : EReal)

end ErgodicTheory.OperatorEntropy.AlickiFannes
