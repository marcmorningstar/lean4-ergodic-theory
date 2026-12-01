/-
Copyright (c) 2026 Marcel Morgenstern. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcel Morgenstern
-/
module

public import ErgodicTheory.Quantum.ClassicalPartition
public import ErgodicTheory.Entropy.KolmogorovSinai.System
public import OperatorEntropy.DiagonalSpectrum

/-!
# Indicator partitions: Alicki–Fannes entropy is at least Kolmogorov–Sinai entropy

For a finite measurable partition `P` of a probability space, the indicator functions `1_{P i}`
form an operational partition of unity of `L^∞(μ)` (`ofMeasurePartition`). Its time refinement
`∏_{t < n} 1_{P (w t)} ∘ T^t` is the indicator family of the cells of the `n`-fold join
`⋁_{t < n} T^{-t} P` (`refine_ofMeasurePartition_toFun`), and the correlation matrix of an
indicator family of a partition is diagonal with the measures of the cells on the diagonal
(`corrMatrix_val_of_indicator`). Hence:

* `vonNeumannEntropy_corrMatrix_refine_ofMeasurePartition`: `S(ρ[1_P⁽ⁿ⁾]) = H(⋁_{t < n} T^{-t} P)`;
* `alfEntropyRate_ofMeasurePartition`: `H[1_P, T] = h(T, P)`;
* `ksEntropy_le_alfDynamicalEntropyClassical`: `h_KS(T) ≤ h_AF(T)`.
-/

@[expose] public section

open MeasureTheory Filter OperatorEntropy ErgodicTheory.Entropy
open scoped ComplexOrder

noncomputable section

namespace ErgodicTheory.Entropy

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {ι : Type*} [Fintype ι]

/-- Almost every point lies in exactly one cell of a finite measurable partition. -/
theorem MeasurePartition.ae_existsUnique_mem_cells (P : MeasurePartition μ ι) :
    ∀ᵐ x ∂μ, ∃ i, x ∈ P.cells i ∧ ∀ j, x ∈ P.cells j → j = i := by
  have h : ∀ᵐ x ∂μ, ∀ i j, x ∈ P.cells i → x ∈ P.cells j → i = j := by
    rw [ae_all_iff]; intro i
    rw [ae_all_iff]; intro j
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ _ _ => hij
    · filter_upwards [measure_eq_zero_iff_ae_notMem.mp (P.aedisjoint hij)] with x hx hi hj
      exact absurd ⟨hi, hj⟩ hx
  filter_upwards [h] with x hx
  have hx' : x ∈ ⋃ i, P.cells i := P.cover ▸ Set.mem_univ x
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx'
  exact ⟨i, hi, fun j hj => hx j i hj hi⟩

end ErgodicTheory.Entropy

namespace ErgodicTheory.Quantum

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {ι : Type*} [Fintype ι]

namespace ClassicalOperationalPartition

/-- The indicator partition of unity `(1_{P i})ᵢ` of a finite measurable partition `P`. -/
def ofMeasurePartition (P : MeasurePartition μ ι) : ClassicalOperationalPartition μ ι where
  toFun i := (P.cells i).indicator 1
  measurable i := measurable_one.indicator (P.measurable i)
  norm_le_one i x := by
    by_cases h : x ∈ P.cells i <;> simp [h]
  sum_norm_sq := by
    filter_upwards [P.ae_existsUnique_mem_cells] with x ⟨i, hi, hu⟩
    rw [Finset.sum_eq_single i (fun j _ hj => by
        rw [Set.indicator_of_notMem fun h => hj (hu j h)]; simp) (by simp),
      Set.indicator_of_mem hi]
    simp

/-- The functions of the indicator partition are the indicators of the cells. -/
@[simp]
theorem ofMeasurePartition_toFun (P : MeasurePartition μ ι) (i : ι) :
    (ofMeasurePartition P).toFun i = (P.cells i).indicator 1 := rfl

/-- Indicator partitions are simple: each function takes only the values `0` and `1`. -/
theorem isSimple_ofMeasurePartition (P : MeasurePartition μ ι) :
    (ofMeasurePartition P).IsSimple := by
  intro i
  refine (Set.toFinite ({0, 1} : Set ℂ)).subset ?_
  rintro _ ⟨x, rfl⟩
  by_cases h : x ∈ P.cells i <;> simp [h]

/-- The time refinement of an indicator partition is the indicator family of the cells of the
`n`-fold join `⋁_{t < n} T^{-t} P`. -/
theorem refine_ofMeasurePartition_toFun {T : X → X} (hT : MeasurePreserving T μ μ)
    (P : MeasurePartition μ ι) (n : ℕ) (w : Fin n → ι) :
    ((ofMeasurePartition P).refine hT n).toFun w = (ksJoinCells P.cells T n w).indicator 1 := by
  funext x
  simp only [refine_toFun, ofMeasurePartition_toFun]
  by_cases hx : x ∈ ksJoinCells P.cells T n w
  · rw [Set.indicator_of_mem hx]
    rw [ksJoinCells_apply, Set.mem_iInter] at hx
    exact Finset.prod_eq_one fun t _ => by
      rw [Set.indicator_of_mem (Set.mem_preimage.mp (hx t)), Pi.one_apply]
  · rw [Set.indicator_of_notMem hx]
    rw [ksJoinCells_apply, Set.mem_iInter, not_forall] at hx
    obtain ⟨t, ht⟩ := hx
    exact Finset.prod_eq_zero (Finset.mem_univ t)
      (Set.indicator_of_notMem (fun h => ht (Set.mem_preimage.mpr h)) _)

variable [IsProbabilityMeasure μ] {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The correlation matrix of the indicator family of a finite measurable partition `R` is
diagonal, with the measures of the cells on the diagonal. -/
theorem corrMatrix_val_of_indicator (g : ClassicalOperationalPartition μ κ)
    (R : MeasurePartition μ κ) (hg : ∀ w, g.toFun w = (R.cells w).indicator 1) :
    g.corrMatrix.val = Matrix.diagonal fun w => ((μ.real (R.cells w) : ℝ) : ℂ) := by
  ext v w
  rw [corrMatrix_val_apply, hg, hg]
  have hfun : (fun x => star ((R.cells v).indicator (1 : X → ℂ) x) * (R.cells w).indicator 1 x)
      = (R.cells v ∩ R.cells w).indicator fun _ => (1 : ℂ) := by
    funext x
    by_cases hv : x ∈ R.cells v <;> by_cases hw : x ∈ R.cells w <;> simp [hv, hw]
  rw [hfun, integral_indicator_const _ ((R.measurable v).inter (R.measurable w))]
  by_cases hvw : v = w
  · subst hvw
    simp
  · rw [Matrix.diagonal_apply_ne _ hvw, measureReal_def, R.aedisjoint hvw]
    simp

/-- The von Neumann entropy of the correlation matrix of the indicator family of a finite
measurable partition `R` is the Shannon entropy of `R`. -/
theorem vonNeumannEntropy_corrMatrix_of_indicator (g : ClassicalOperationalPartition μ κ)
    (R : MeasurePartition μ κ) (hg : ∀ w, g.toFun w = (R.cells w).indicator 1) :
    vonNeumannEntropy g.corrMatrix = entropy μ R.cells := by
  have hcorr := corrMatrix_val_of_indicator g R hg
  have hpsd : (Matrix.diagonal fun w => ((μ.real (R.cells w) : ℝ) : ℂ)).PosSemidef :=
    hcorr ▸ g.corrMatrix.posSemidef
  have htr : (Matrix.diagonal fun w => ((μ.real (R.cells w) : ℝ) : ℂ)).trace = 1 :=
    hcorr ▸ g.corrMatrix.trace_one
  have hρ : g.corrMatrix = ⟨_, hpsd, htr⟩ := DensityMatrix.ext hcorr
  rw [hρ, vonNeumannEntropy_diagonal, entropy_def]
  rfl

variable [DecidableEq ι]

/-- **Diagonal collapse.** The correlation matrix of the `n`-th refinement of the indicator
partition of `P` has von Neumann entropy `H(⋁_{t < n} T^{-t} P)`. -/
theorem vonNeumannEntropy_corrMatrix_refine_ofMeasurePartition {T : X → X}
    (hT : MeasurePreserving T μ μ) (P : MeasurePartition μ ι) (n : ℕ) :
    vonNeumannEntropy ((ofMeasurePartition P).refine hT n).corrMatrix = ksEntropySeq T P n :=
  vonNeumannEntropy_corrMatrix_of_indicator _ (ksJoin hT P n)
    (refine_ofMeasurePartition_toFun hT P n)

/-- The Alicki–Fannes entropy rate of the indicator partition of `P` is the Kolmogorov–Sinai
entropy `h(T, P)` of `P`. -/
theorem alfEntropyRate_ofMeasurePartition {T : X → X} (hT : MeasurePreserving T μ μ)
    (P : MeasurePartition μ ι) :
    (ofMeasurePartition P).alfEntropyRate hT = ksEntropyPartition T P := by
  unfold alfEntropyRate
  simp_rw [vonNeumannEntropy_corrMatrix_refine_ofMeasurePartition]
  exact (tendsto_ksEntropySeq hT P).limsup_eq

end ClassicalOperationalPartition

open ClassicalOperationalPartition

variable [IsProbabilityMeasure μ]

/-- **Kolmogorov–Sinai entropy is at most Alicki–Fannes entropy.** For a measure-preserving map
`T` of a probability space, `h_KS(T)` is at most the Alicki–Fannes entropy over all partitions of
unity, since every finite measurable partition gives an indicator partition of unity with the
same entropy rate. -/
theorem ksEntropy_le_alfDynamicalEntropyClassical {T : X → X} (hT : MeasurePreserving T μ μ) :
    ksEntropy μ T ≤ alfDynamicalEntropyClassical μ hT :=
  iSup_mono fun _ => iSup_le fun P => le_iSup_of_le (ofMeasurePartition P)
    (by rw [alfEntropyRate_ofMeasurePartition])

/-- Kolmogorov–Sinai entropy is at most the Alicki–Fannes entropy over simple partitions of
unity (indicator partitions are simple). -/
theorem ksEntropy_le_alfDynamicalEntropySimple {T : X → X} (hT : MeasurePreserving T μ μ) :
    ksEntropy μ T ≤ alfDynamicalEntropySimple μ hT :=
  iSup_mono fun _ => iSup_le fun P =>
    le_iSup_of_le (⟨ofMeasurePartition P, isSimple_ofMeasurePartition P⟩ :
      {P : ClassicalOperationalPartition μ _ // P.IsSimple})
    (by rw [alfEntropyRate_ofMeasurePartition])

end ErgodicTheory.Quantum
