/-
Copyright (c) 2026 Marcel Morgenstern. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcel Morgenstern
-/
module

public import OperatorEntropy.EntropyRank
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.Order.LiminfLimsup

/-!
# Alicki–Fannes entropy of a classical measure-preserving system

A measure-preserving map `T` of a probability space `(X, μ)` defines the abelian dynamical system
`(L^∞(μ), f ↦ f ∘ T, ∫ · dμ)`. This module defines its Alicki–Fannes dynamical entropy.

* `ClassicalOperationalPartition μ ι`: an operational partition of unity in `L^∞(μ)`, i.e. a
  finite family `f : ι → X → ℂ` of measurable functions with `‖f i x‖ ≤ 1` for all `x` and
  `∑ i, ‖f i x‖ ^ 2 = 1` for `μ`-a.e. `x`. The identity `∑ i, f̄ᵢ fᵢ = 1` is an identity in
  `L^∞(μ)`, so it is only required almost everywhere; the pointwise bound `‖f i x‖ ≤ 1` (which
  holds a.e. anyway) picks a bounded representative and makes every integral below finite.
* `ClassicalOperationalPartition.refine`: the time refinement
  `f⁽ⁿ⁾_w = ∏_{t < n} f_{w t} ∘ T^t`, indexed by `w : Fin n → ι`.
* `ClassicalOperationalPartition.corrMatrix`: the correlation matrix
  `ρ[f]ᵢⱼ = ∫ conj (f i) * f j dμ`, a density matrix (`OperatorEntropy.DensityMatrix`).
* `ClassicalOperationalPartition.alfEntropyRate`: `H[f, T] = limsup_n S(ρ[f⁽ⁿ⁾]) / n`, with `S`
  the von Neumann entropy. The sequence is bounded by `log |ι|`
  (`vonNeumannEntropy_corrMatrix_refine_le`), so the real `limsup` is a limit superior of a
  bounded sequence.
* `alfDynamicalEntropyClassical`: the supremum of `H[f, T]` over all finite partitions of unity,
  and `alfDynamicalEntropySimple`: the same supremum over the partitions whose functions take
  finitely many values.

The comparison with the Kolmogorov–Sinai entropy is in `ErgodicTheory.Quantum.ClassicalIndicator`
and `ErgodicTheory.Quantum.ClassicalSimple`.

## References

* R. Alicki and M. Fannes, *Defining quantum dynamical entropy*, Lett. Math. Phys. **32** (1994)
  75–82.
* R. Alicki and M. Fannes, *Quantum Dynamical Systems*, Oxford University Press (2001).
-/

@[expose] public section

open MeasureTheory Filter OperatorEntropy Matrix
open scoped ComplexOrder

noncomputable section

namespace ErgodicTheory.Quantum

variable {X : Type*} [MeasurableSpace X]

/-- An operational partition of unity of the abelian algebra `L^∞(μ)`: measurable functions
`f i : X → ℂ` bounded by `1` with `∑ i, ‖f i x‖ ^ 2 = 1` for `μ`-almost every `x`. -/
structure ClassicalOperationalPartition (μ : Measure X) (ι : Type*) [Fintype ι] where
  /-- The functions of the partition. -/
  toFun : ι → X → ℂ
  /-- Each function is measurable. -/
  measurable : ∀ i, Measurable (toFun i)
  /-- Each function is bounded by `1`. -/
  norm_le_one : ∀ i x, ‖toFun i x‖ ≤ 1
  /-- The partition-of-unity identity `∑ i, f̄ᵢ fᵢ = 1`, almost everywhere. -/
  sum_norm_sq : ∀ᵐ x ∂μ, ∑ i, ‖toFun i x‖ ^ 2 = 1

namespace ClassicalOperationalPartition

variable {μ : Measure X} {ι : Type*} [Fintype ι]

/-- Each function of a partition of unity is integrable for a finite measure. -/
theorem integrable [IsFiniteMeasure μ] (P : ClassicalOperationalPartition μ ι) (i : ι) :
    Integrable (P.toFun i) μ :=
  Integrable.of_bound (P.measurable i).aestronglyMeasurable 1
    (Eventually.of_forall (P.norm_le_one i))

/-- The products `f̄ᵢ fⱼ` are integrable for a finite measure. -/
theorem integrable_star_mul [IsFiniteMeasure μ] (P : ClassicalOperationalPartition μ ι)
    (i j : ι) : Integrable (fun x => star (P.toFun i x) * P.toFun j x) μ := by
  refine Integrable.of_bound
    ((continuous_star.measurable.comp (P.measurable i)).mul
      (P.measurable j)).aestronglyMeasurable 1
    (Eventually.of_forall fun x => ?_)
  rw [norm_mul, norm_star]
  exact (mul_le_mul (P.norm_le_one i x) (P.norm_le_one j x) (norm_nonneg _) zero_le_one).trans_eq
    (one_mul 1)

/-- The time refinement of a partition of unity under `T`:
`f⁽ⁿ⁾_w = ∏_{t < n} f_{w t} ∘ T^t`, indexed by words `w : Fin n → ι`. -/
def refine {T : X → X} (P : ClassicalOperationalPartition μ ι) (hT : MeasurePreserving T μ μ)
    (n : ℕ) : ClassicalOperationalPartition μ (Fin n → ι) where
  toFun w x := ∏ t : Fin n, P.toFun (w t) (T^[t] x)
  measurable w :=
    Finset.measurable_prod _ fun t _ => (P.measurable (w t)).comp (hT.measurable.iterate t)
  norm_le_one w x := by
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun t _ => P.norm_le_one _ _
  sum_norm_sq := by
    have h : ∀ t : Fin n, ∀ᵐ x ∂μ, ∑ i, ‖P.toFun i (T^[t] x)‖ ^ 2 = 1 := fun t =>
      (hT.iterate t).quasiMeasurePreserving.ae P.sum_norm_sq
    filter_upwards [ae_all_iff.mpr h] with x hx
    have hprod : ∏ t : Fin n, ∑ i, ‖P.toFun i (T^[t] x)‖ ^ 2 = 1 :=
      Finset.prod_eq_one fun t _ => hx t
    rw [Fintype.prod_sum] at hprod
    rw [← hprod]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [norm_prod, Finset.prod_pow]

/-- The functions of the refinement are products of the functions along the orbit. -/
@[simp]
theorem refine_toFun {T : X → X} (P : ClassicalOperationalPartition μ ι)
    (hT : MeasurePreserving T μ μ) (n : ℕ) (w : Fin n → ι) (x : X) :
    (P.refine hT n).toFun w x = ∏ t : Fin n, P.toFun (w t) (T^[t] x) := rfl

/-- A partition of unity is simple if each of its functions takes finitely many values. -/
def IsSimple (P : ClassicalOperationalPartition μ ι) : Prop :=
  ∀ i, (Set.range (P.toFun i)).Finite

/-- The quadratic form of the correlation matrix is `∫ ‖∑ⱼ vⱼ fⱼ‖² dμ`. -/
theorem star_dotProduct_corr_eq [IsFiniteMeasure μ] (P : ClassicalOperationalPartition μ ι)
    (v : ι → ℂ) :
    star v ⬝ᵥ ((fun i j => ∫ x, star (P.toFun i x) * P.toFun j x ∂μ : Matrix ι ι ℂ) *ᵥ v)
      = ∫ x, ((‖∑ j, v j * P.toFun j x‖ ^ 2 : ℝ) : ℂ) ∂μ := by
  have hpt : ∀ x, ((‖∑ j, v j * P.toFun j x‖ ^ 2 : ℝ) : ℂ)
      = ∑ i, ∑ j, star (v i) * (star (P.toFun i x) * P.toFun j x * v j) := by
    intro x
    rw [Complex.ofReal_pow, ← Complex.conj_mul', map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [map_mul, Complex.star_def]
    ring
  simp_rw [hpt]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    ((P.integrable_star_mul i j).mul_const _).const_mul _]
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => ((P.integrable_star_mul i j).mul_const _).const_mul _,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, integral_mul_const]

variable [DecidableEq ι]

/-- The correlation matrix `ρ[f]ᵢⱼ = ∫ conj (f i) * f j dμ` of a partition of unity, as a
density matrix: it is the Gram matrix of the `f i` in `L²(μ)`, and its trace is
`∫ ∑ᵢ ‖f i‖² dμ = 1`. -/
def corrMatrix [IsProbabilityMeasure μ] (P : ClassicalOperationalPartition μ ι) :
    DensityMatrix ι where
  val i j := ∫ x, star (P.toFun i x) * P.toFun j x ∂μ
  posSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v => ?_
    · refine Matrix.IsHermitian.ext fun i j => ?_
      simp only [Complex.star_def]
      rw [← integral_conj]
      congr 1
      funext x
      simp only [map_mul, Complex.conj_conj]
      ring
    · rw [star_dotProduct_corr_eq, integral_complex_ofReal]
      exact_mod_cast integral_nonneg fun x => sq_nonneg _
  trace_one := by
    change ∑ i, ∫ x, star (P.toFun i x) * P.toFun i x ∂μ = 1
    rw [← integral_finsetSum _ fun i _ => P.integrable_star_mul i i]
    have h : (fun x => ∑ i, star (P.toFun i x) * P.toFun i x) =ᵐ[μ] fun _ => (1 : ℂ) := by
      filter_upwards [P.sum_norm_sq] with x hx
      rw [← Complex.ofReal_one, ← hx, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    rw [integral_congr_ae h, integral_const, probReal_univ, one_smul]

/-- The entries of the correlation matrix are `∫ conj (f i) * f j dμ`. -/
@[simp]
theorem corrMatrix_val_apply [IsProbabilityMeasure μ] (P : ClassicalOperationalPartition μ ι)
    (i j : ι) : P.corrMatrix.val i j = ∫ x, star (P.toFun i x) * P.toFun j x ∂μ := rfl

/-- The entropy of the `n`-th correlation matrix is at most `n log |ι|`. -/
theorem vonNeumannEntropy_corrMatrix_refine_le [IsProbabilityMeasure μ] {T : X → X}
    (P : ClassicalOperationalPartition μ ι) (hT : MeasurePreserving T μ μ) (n : ℕ) :
    vonNeumannEntropy (P.refine hT n).corrMatrix ≤ n * Real.log (Fintype.card ι) := by
  refine (vonNeumannEntropy_le_log_card _).trans_eq ?_
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow]

/-- The Alicki–Fannes entropy rate of a partition of unity:
`H[f, T] = limsup_n S(ρ[f⁽ⁿ⁾]) / n`. -/
def alfEntropyRate [IsProbabilityMeasure μ] {T : X → X} (P : ClassicalOperationalPartition μ ι)
    (hT : MeasurePreserving T μ μ) : ℝ :=
  limsup (fun n : ℕ => vonNeumannEntropy (P.refine hT n).corrMatrix / n) atTop

/-- The sequence `S(ρ[f⁽ⁿ⁾]) / n` lies in `[0, log |ι|]`, so the `limsup` defining
`alfEntropyRate` is a limit superior of a bounded sequence. -/
theorem vonNeumannEntropy_corrMatrix_refine_div_mem_Icc [IsProbabilityMeasure μ] {T : X → X}
    (P : ClassicalOperationalPartition μ ι) (hT : MeasurePreserving T μ μ) (n : ℕ) :
    vonNeumannEntropy (P.refine hT n).corrMatrix / n ∈ Set.Icc 0 (Real.log (Fintype.card ι)) := by
  refine ⟨div_nonneg (vonNeumannEntropy_nonneg _) n.cast_nonneg, ?_⟩
  rcases n.eq_zero_or_pos with rfl | hn
  · simp only [Nat.cast_zero, div_zero]
    rcases isEmpty_or_nonempty ι with hι | hι
    · simp
    · exact Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
  · rw [div_le_iff₀ (by exact_mod_cast hn), mul_comm]
    exact P.vonNeumannEntropy_corrMatrix_refine_le hT n

end ClassicalOperationalPartition

variable (μ : Measure X) [IsProbabilityMeasure μ] {T : X → X}

/-- The Alicki–Fannes dynamical entropy of the classical system `(X, μ, T)`: the supremum of
`H[f, T]` over all finite operational partitions of unity of `L^∞(μ)`. -/
def alfDynamicalEntropyClassical (hT : MeasurePreserving T μ μ) : EReal :=
  ⨆ k : ℕ, ⨆ P : ClassicalOperationalPartition μ (Fin k), ((P.alfEntropyRate hT : ℝ) : EReal)

/-- The Alicki–Fannes dynamical entropy over simple partitions: the supremum of `H[f, T]` over
the finite operational partitions of unity whose functions take finitely many values. -/
def alfDynamicalEntropySimple (hT : MeasurePreserving T μ μ) : EReal :=
  ⨆ k : ℕ, ⨆ P : {P : ClassicalOperationalPartition μ (Fin k) // P.IsSimple},
    ((P.1.alfEntropyRate hT : ℝ) : EReal)

/-- Restricting the supremum to simple partitions can only decrease it. -/
theorem alfDynamicalEntropySimple_le_alfDynamicalEntropyClassical
    (hT : MeasurePreserving T μ μ) :
    alfDynamicalEntropySimple μ hT ≤ alfDynamicalEntropyClassical μ hT :=
  iSup_mono fun _ => iSup_le fun P => le_iSup_of_le P.1 le_rfl

end ErgodicTheory.Quantum
