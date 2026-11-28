/-
Copyright (c) 2026 Marcel Morgenstern. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcel Morgenstern
-/
import ErgodicTheory.OperatorEntropy.GrowingTower.ChainAlgebra
import ErgodicTheory.OperatorEntropy.GrowingTower.ChainState
import ErgodicTheory.OperatorEntropy.GrowingTower.ModularClock
import ErgodicTheory.OperatorEntropy.GrowingTower.FaithfulBlocks
import ErgodicTheory.OperatorEntropy.DataProcessing.Kraus
import Mathlib.Analysis.Subadditive

/-!
# The quantum Bernoulli shift: shifted windows and the mean entropy

The one-sided qubit chain is represented by its finite levels `A_N = M_{2^N}` (carriers
`Qbits N`), and the **shift** is the unital `⋆`-embedding `θ = shiftAdjoinQubit : A_N → A_{N+1}`,
`x ↦ 1 ⊗ x`; its iterates are `shiftIter a = θᵃ : A_b → A_{b+a}`.  A state of the chain is a
family `ω N` of density matrices on the levels.

## Main definitions

* `qbitsSplit b a : Qbits (b + a) ≃ Qbits a × Qbits b` — the first `a` sites and the remaining
  `b` sites of a length-`(b+a)` block.
* `windowState ω a b` — the restriction of `ω (b + a)` to the window `θᵃ(A_b)` (sites
  `a, …, a + b - 1`); `trace_windowState_mul` proves that it is **exactly the state composed with
  the `a`-fold shift**: `Tr(windowState ω a b · x) = Tr(ω (b+a) · θᵃ x)`.
* `ShiftInvariantChainState` — a family of local states that is consistent under restriction
  (`ω (b+a)` restricted to its first `a` sites is `ω a`) and **shift invariant** (its restriction
  to every shifted window `θᵃ(A_b)` is `ω b`).
* `ShiftInvariantChainState.meanEntropy` — the entropy rate `lim_N S(ω N)/N`; it exists by
  Fekete's lemma because shift invariance makes `N ↦ S(ω N)` subadditive
  (`ShiftInvariantChainState.subadditive`, `tendsto_meanEntropy`).
* `quantumBernoulliShift ρ` — the product (Bernoulli) state `ρ^{⊗N}` as a shift-invariant chain
  state.

## Main results

* `windowState_rhoPow` — every shifted window of the Bernoulli state is again `ρ^{⊗b}`.
* `windowEntropy_eq`, `tendsto_windowEntropy_div` — the entropy of the length-`k` window
  `θᵃ(A_k)` at any offset `a` is `k · S(ρ)`, so the window entropy rate is `S(ρ)`.
* `meanEntropy_quantumBernoulliShift` — **the entropy rate of the quantum Bernoulli shift is the
  von Neumann entropy of the one-site state**: `meanEntropy (quantumBernoulliShift ρ) = S(ρ)`.
* `chain_seal_dephase_channel` — at every level, no quantum channel undoes the dephasing of site
  `0` on the Bernoulli blocks.

## Scope

The completed quasi-local C\*-algebra `⊗_ℕ M₂` and its GNS representation are not constructed
(Mathlib has no noncommutative inductive limit); the chain is handled through its consistent family
of finite marginals, which is all the mean-entropy statements need.  The mean entropy is the
standard entropy rate of a translation-invariant state (Bratteli–Robinson II, §6.2.4; Ohya–Petz,
*Quantum Entropy and Its Use*, Ch. 10); for the quantum Bernoulli shift it coincides with the
Connes–Narnhofer–Thirring dynamical entropy (Connes–Narnhofer–Thirring 1987), which is *not*
formalised here.
-/

open Matrix Real Filter Topology
open scoped ComplexOrder Kronecker

noncomputable section

namespace ErgodicTheory.OperatorEntropy

/-! ## The iterated shift `A_n ↪ A_{n+k}` -/

/-- The **`k`-fold shift** `A_n ↪ A_{n+k}`, iterating the capacity-enlargement embedding
`shiftAdjoinQubit` (`A ↦ 1 ⊗ A`) `k` times.  The carrier `Qbits (n + (k+1))` is definitionally
`Fin 2 × Qbits (n + k)`, so the recursion typechecks without casts. -/
def shiftIter {n : ℕ} :
    (k : ℕ) → Matrix (Qbits n) (Qbits n) ℂ → Matrix (Qbits (n + k)) (Qbits (n + k)) ℂ
  | 0, M => M
  | (k + 1), M => shiftAdjoinQubit (shiftIter k M)

/-- Zero iterations of the shift is the identity map. -/
theorem shiftIter_zero {n : ℕ} (M : Matrix (Qbits n) (Qbits n) ℂ) : shiftIter 0 M = M := rfl

/-- The recursive step: `shiftIter (k+1) = shiftAdjoinQubit ∘ shiftIter k`. -/
theorem shiftIter_succ {n : ℕ} (k : ℕ) (M : Matrix (Qbits n) (Qbits n) ℂ) :
    shiftIter (k + 1) M = shiftAdjoinQubit (shiftIter k M) := rfl

/-- The iterated shift maps the identity to the identity. -/
theorem shiftIter_one {n : ℕ} (k : ℕ) :
    shiftIter k (1 : Matrix (Qbits n) (Qbits n) ℂ) = 1 := by
  induction k with
  | zero => rfl
  | succ j ih => rw [shiftIter_succ, ih, shiftAdjoinQubit_one]

/-- The iterated shift is multiplicative. -/
theorem shiftIter_mul {n : ℕ} (k : ℕ) (M N : Matrix (Qbits n) (Qbits n) ℂ) :
    shiftIter k (M * N) = shiftIter k M * shiftIter k N := by
  induction k with
  | zero => rfl
  | succ j ih =>
      rw [shiftIter_succ, ih, shiftAdjoinQubit_mul, ← shiftIter_succ, ← shiftIter_succ]

/-- The iterated shift commutes with the conjugate transpose. -/
theorem shiftIter_star {n : ℕ} (k : ℕ) (M : Matrix (Qbits n) (Qbits n) ℂ) :
    (shiftIter k M)ᴴ = shiftIter k Mᴴ := by
  induction k with
  | zero => rfl
  | succ j ih => rw [shiftIter_succ, shiftAdjoinQubit_star, ih, ← shiftIter_succ]

/-- The iterated shift is injective. -/
theorem shiftIter_injective {n : ℕ} (k : ℕ) :
    Function.Injective (shiftIter (n := n) k) := by
  induction k with
  | zero => exact fun M N h => h
  | succ j ih =>
      intro M N h
      rw [shiftIter_succ, shiftIter_succ] at h
      exact ih (shiftAdjoinQubit_injective _ h)

/-! ## The site-translation certificate (temporal stationarity) -/

/-- **The site-translation certificate.** The fixed state `rhoPow ρ`, read through `k`
shift-iterates of a level-`n` observable `x`, returns the level-`n` marginal:
`τ_{n+k}(shiftIter k x) = τ_n(x)`, where `τ_m(y) := trace ((rhoPow ρ m).val * y)`.  This is the
shift-invariance of the whole hierarchy — the temporal stationarity of the quantum Bernoulli shift
("the past slides out"): a level-`n` observable, however far the shift carries its window, is still
evaluated by the level-`n` state. -/
theorem shiftIter_pairing (ρ : DensityMatrix (Fin 2)) (n k : ℕ)
    (x : Matrix (Qbits n) (Qbits n) ℂ) :
    ((rhoPow ρ (n + k)).val * shiftIter k x).trace = ((rhoPow ρ n).val * x).trace := by
  induction k with
  | zero => rfl
  | succ j ih =>
      have key := rhoPow_shiftAdjoinQubit_pairing ρ (n + j) (shiftIter j x)
      exact key.trans ih

/-! ## Entropy is invariant under isometric embeddings and reindexing -/

section Reindex

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- `S(ρ) = -Tr(ρ log ρ)` with the functional-calculus logarithm. -/
theorem vonNeumannEntropy_eq_neg_trace (ρ : DensityMatrix n) :
    vonNeumannEntropy ρ = -(ρ.val * cfc Real.log ρ.val).trace.re := by
  rw [Lieb.mul_cfc_log ρ.posSemidef.1, Lieb.trace_cfc_re_eq_sum ρ.posSemidef.1, vonNeumannEntropy,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.negMulLog, neg_mul]

/-- The von Neumann entropy is invariant under an isometric embedding `ρ ↦ V ρ Vᴴ`. -/
theorem vonNeumannEntropy_isometryConj (V : Matrix m n ℂ) (hV : Vᴴ * V = 1)
    (ρ : DensityMatrix n) : vonNeumannEntropy (ρ.isometryConj V hV) = vonNeumannEntropy ρ := by
  rw [vonNeumannEntropy_eq_neg_trace, vonNeumannEntropy_eq_neg_trace,
    trace_isometryConj_mul_cfc_log]

/-- The permutation isometry of an equivalence `e : n ≃ m`. -/
def permIso (e : n ≃ m) : Matrix m n ℂ := Matrix.of fun i j => if e.symm i = j then 1 else 0

omit [Fintype n] [DecidableEq m] in
theorem permIso_isometry (e : n ≃ m) : (permIso e)ᴴ * permIso e = 1 := by
  ext j j'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, permIso, Matrix.of_apply,
    apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul, Matrix.one_apply]
  rw [Finset.sum_eq_single (e j)]
  · simp
  · intro i _ hi
    have : e.symm i ≠ j := fun h => hi (by rw [← h, Equiv.apply_symm_apply])
    simp [this]
  · simp

/-- Reindexing a state along an equivalence. -/
def DensityMatrix.reindex (e : n ≃ m) (ρ : DensityMatrix n) : DensityMatrix m :=
  ρ.isometryConj (permIso e) (permIso_isometry e)

theorem DensityMatrix.reindex_val_apply (e : n ≃ m) (ρ : DensityMatrix n) (i i' : m) :
    (ρ.reindex e).val i i' = ρ.val (e.symm i) (e.symm i') := by
  change (permIso e * ρ.val * (permIso e)ᴴ) i i' = _
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, permIso, Matrix.of_apply,
    apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- The von Neumann entropy is invariant under reindexing. -/
theorem vonNeumannEntropy_reindex (e : n ≃ m) (ρ : DensityMatrix n) :
    vonNeumannEntropy (ρ.reindex e) = vonNeumannEntropy ρ :=
  vonNeumannEntropy_isometryConj _ _ ρ

end Reindex

/-! ## Splitting a block into its first `a` and last `b` sites -/

instance : Unique (Qbits 0) := inferInstanceAs (Unique (Fin 1))

/-- The identity of `M_{2^{a+1}}` splits as `1 ⊗ 1`. -/
theorem one_qbits_succ_apply (a : ℕ) (s s' : Fin 2) (u u' : Qbits a) :
    (1 : Matrix (Qbits (a + 1)) (Qbits (a + 1)) ℂ) (s, u) (s', u')
      = (1 : Matrix (Fin 2) (Fin 2) ℂ) s s' * (1 : Matrix (Qbits a) (Qbits a) ℂ) u u' := by
  rw [← shiftAdjoinQubit_one a]
  rfl

/-- `Qbits (b + a) ≃ Qbits a × Qbits b`: the first `a` sites (the left factor, where the shift
inserts fresh sites) and the remaining `b` sites. -/
def qbitsSplit (b : ℕ) : (a : ℕ) → Qbits (b + a) ≃ Qbits a × Qbits b
  | 0 => (Equiv.uniqueProd (Qbits b) (Qbits 0)).symm
  | (a + 1) => (Equiv.prodCongr (Equiv.refl (Fin 2)) (qbitsSplit b a)).trans
      (Equiv.prodAssoc (Fin 2) (Qbits a) (Qbits b)).symm

theorem qbitsSplit_symm_zero (b : ℕ) (p : Qbits 0 × Qbits b) :
    (qbitsSplit b 0).symm p = p.2 := by
  simp [qbitsSplit]

theorem qbitsSplit_symm_succ (b a : ℕ) (s : Fin 2) (u : Qbits a) (v : Qbits b) :
    (qbitsSplit b (a + 1)).symm ((s, u), v) = (s, (qbitsSplit b a).symm (u, v)) := rfl

/-- The `a`-fold shift of a level-`b` observable, read through the splitting, is `1 ⊗ x`. -/
theorem shiftIter_split_apply (b a : ℕ) (x : Matrix (Qbits b) (Qbits b) ℂ)
    (p q : Qbits a × Qbits b) :
    shiftIter a x ((qbitsSplit b a).symm p) ((qbitsSplit b a).symm q)
      = (1 : Matrix (Qbits a) (Qbits a) ℂ) p.1 q.1 * x p.2 q.2 := by
  induction a with
  | zero =>
    obtain ⟨u, v⟩ := p
    obtain ⟨u', v'⟩ := q
    rw [Subsingleton.elim u u', Matrix.one_apply_eq, one_mul, qbitsSplit_symm_zero,
      qbitsSplit_symm_zero]
    rfl
  | succ a ih =>
    obtain ⟨⟨s, u⟩, v⟩ := p
    obtain ⟨⟨s', u'⟩, v'⟩ := q
    rw [qbitsSplit_symm_succ, qbitsSplit_symm_succ, shiftIter_succ]
    change ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ shiftIter a x) (s, _) (s', _) = _
    rw [Matrix.kronecker_apply, ih (u, v) (u', v')]
    change _ = (1 : Matrix (Qbits (a + 1)) (Qbits (a + 1)) ℂ) (s, u) (s', u') * x v v'
    rw [one_qbits_succ_apply, mul_assoc]

/-- The Bernoulli state, read through the splitting, is the product `ρ^{⊗a} ⊗ ρ^{⊗b}`. -/
theorem rhoPow_split_apply (ρ : DensityMatrix (Fin 2)) (b a : ℕ) (p q : Qbits a × Qbits b) :
    (rhoPow ρ (b + a)).val ((qbitsSplit b a).symm p) ((qbitsSplit b a).symm q)
      = (rhoPow ρ a).val p.1 q.1 * (rhoPow ρ b).val p.2 q.2 := by
  induction a with
  | zero =>
    obtain ⟨u, v⟩ := p
    obtain ⟨u', v'⟩ := q
    have h1 : (rhoPow ρ 0).val u u' = 1 := by
      rw [Subsingleton.elim u u']
      simp [rhoPow, DensityMatrix.maximallyMixed]
    rw [h1, one_mul, qbitsSplit_symm_zero, qbitsSplit_symm_zero]
    rfl
  | succ a ih =>
    obtain ⟨⟨s, u⟩, v⟩ := p
    obtain ⟨⟨s', u'⟩, v'⟩ := q
    rw [qbitsSplit_symm_succ, qbitsSplit_symm_succ]
    change (ρ.val ⊗ₖ (rhoPow ρ (b + a)).val) (s, _) (s', _)
      = (ρ.val ⊗ₖ (rhoPow ρ a).val) (s, u) (s', u') * _
    rw [Matrix.kronecker_apply, Matrix.kronecker_apply, ih (u, v) (u', v'), mul_assoc]

/-! ## Shifted windows -/

/-- The level-`(b+a)` state of a chain, split into its first `a` and last `b` sites. -/
def splitState (ω : (N : ℕ) → DensityMatrix (Qbits N)) (a b : ℕ) :
    DensityMatrix (Qbits a × Qbits b) :=
  (ω (b + a)).reindex (qbitsSplit b a)

/-- The **shifted window state**: the restriction of `ω (b + a)` to the window `θᵃ(A_b)` of `b`
sites starting at site `a`. -/
def windowState (ω : (N : ℕ) → DensityMatrix (Qbits N)) (a b : ℕ) : DensityMatrix (Qbits b) :=
  (splitState ω a b).partialTraceLeft

/-- **The window state is the state composed with the `a`-fold shift:**
`Tr(windowState ω a b · x) = Tr(ω (b + a) · θᵃ x)` for every level-`b` observable `x`. -/
theorem trace_windowState_mul (ω : (N : ℕ) → DensityMatrix (Qbits N)) (a b : ℕ)
    (x : Matrix (Qbits b) (Qbits b) ℂ) :
    ((windowState ω a b).val * x).trace = ((ω (b + a)).val * shiftIter a x).trace := by
  set e := (qbitsSplit b a).symm with he
  set M := (ω (b + a)).val with hM
  set S := shiftIter a x with hS
  have hR : (M * S).trace = ∑ p, ∑ q, M (e p) (e q) * S (e q) (e p) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    rw [← Equiv.sum_comp e]
    exact Finset.sum_congr rfl fun p _ => (Equiv.sum_comp e _).symm
  have hS' : ∀ p q, S (e q) (e p) = (1 : Matrix (Qbits a) (Qbits a) ℂ) q.1 p.1 * x q.2 p.2 :=
    fun p q => shiftIter_split_apply b a x q p
  have hW : ∀ v v', (windowState ω a b).val v v' = ∑ u, M (e (u, v)) (e (u, v')) := by
    intro v v'
    change ∑ u, ((ω (b + a)).reindex (qbitsSplit b a)).val (u, v) (u, v') = _
    simp only [DensityMatrix.reindex_val_apply]
    rfl
  rw [hR]
  simp only [hS', Matrix.one_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_zero]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, hW, Finset.sum_mul,
    Fintype.sum_prod_type]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]
  conv_rhs => rw [Finset.sum_comm]; enter [2, v]; rw [Finset.sum_comm]

/-- **Every shifted window of the Bernoulli state is a Bernoulli block:**
`windowState (rhoPow ρ) a b = ρ^{⊗b}` for every offset `a`. -/
theorem windowState_rhoPow (ρ : DensityMatrix (Fin 2)) (a b : ℕ) :
    windowState (rhoPow ρ) a b = rhoPow ρ b := by
  have hsplit : splitState (rhoPow ρ) a b = (rhoPow ρ a).kron (rhoPow ρ b) := by
    apply DensityMatrix.ext
    ext p q
    rw [splitState, DensityMatrix.reindex_val_apply, rhoPow_split_apply]
    rfl
  rw [windowState, hsplit, partialTraceLeft_kron]

/-- The restriction of the Bernoulli state to its first `a` sites is `ρ^{⊗a}`. -/
theorem splitState_rhoPow_partialTraceRight (ρ : DensityMatrix (Fin 2)) (a b : ℕ) :
    (splitState (rhoPow ρ) a b).partialTraceRight = rhoPow ρ a := by
  have hsplit : splitState (rhoPow ρ) a b = (rhoPow ρ a).kron (rhoPow ρ b) := by
    apply DensityMatrix.ext
    ext p q
    rw [splitState, DensityMatrix.reindex_val_apply, rhoPow_split_apply]
    rfl
  rw [hsplit, partialTraceRight_kron]

/-! ## The window entropy rate of the Bernoulli shift -/

/-- The von Neumann entropy of the length-`k` window `θᵃ(A_k)` of the Bernoulli state. -/
def windowEntropy (ρ : DensityMatrix (Fin 2)) (a k : ℕ) : ℝ :=
  vonNeumannEntropy (windowState (rhoPow ρ) a k)

/-- The window entropy is `k · S(ρ)`, independently of the offset `a`. -/
theorem windowEntropy_eq (ρ : DensityMatrix (Fin 2)) (a k : ℕ) :
    windowEntropy ρ a k = k * vonNeumannEntropy ρ := by
  rw [windowEntropy, windowState_rhoPow]
  exact blockEntropy_eq ρ k

/-- **The window entropy rate of the quantum Bernoulli shift is `S(ρ)`**, at every offset. -/
theorem tendsto_windowEntropy_div (ρ : DensityMatrix (Fin 2)) (a : ℕ) :
    Tendsto (fun k : ℕ => windowEntropy ρ a k / k) atTop (𝓝 (vonNeumannEntropy ρ)) := by
  refine Tendsto.congr' ?_ tendsto_const_nhds
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [windowEntropy_eq]
  field_simp

/-! ## Shift-invariant chain states and their mean entropy -/

/-- A **shift-invariant state of the one-sided qubit chain**, given by its local states
`ω N` on the levels `A_N`: consistent under restriction to the first `a` sites, and invariant
under the shift: the restriction to every shifted window `θᵃ(A_b)` is `ω b`. -/
structure ShiftInvariantChainState where
  /-- The local state on the level `A_N` (the first `N` sites). -/
  ω : (N : ℕ) → DensityMatrix (Qbits N)
  /-- Consistency: restricting `ω (b + a)` to its first `a` sites gives `ω a`. -/
  restrict : ∀ a b, (splitState ω a b).partialTraceRight = ω a
  /-- Shift invariance: the restriction of `ω (b + a)` to the window `θᵃ(A_b)` is `ω b`. -/
  shift_invariant : ∀ a b, windowState ω a b = ω b

namespace ShiftInvariantChainState

variable (W : ShiftInvariantChainState)

/-- In terms of observables, shift invariance says `ω (b + a) ∘ θᵃ = ω b`. -/
theorem trace_shiftIter (a b : ℕ) (x : Matrix (Qbits b) (Qbits b) ℂ) :
    ((W.ω (b + a)).val * shiftIter a x).trace = ((W.ω b).val * x).trace := by
  rw [← trace_windowState_mul, W.shift_invariant]

/-- **Subadditivity of the block entropy**, from subadditivity of the von Neumann entropy and
shift invariance: `S(ω (b + a)) ≤ S(ω a) + S(ω b)`. -/
theorem subadditive : Subadditive (fun N => vonNeumannEntropy (W.ω N)) := by
  intro a b
  have h := vonNeumannEntropy_subadditive (splitState W.ω b a)
  rw [splitState, vonNeumannEntropy_reindex] at h
  have h2 : (splitState W.ω b a).partialTraceLeft = W.ω a := W.shift_invariant b a
  have h3 : (splitState W.ω b a).partialTraceRight = W.ω b := W.restrict b a
  rw [splitState] at h2 h3
  rw [h2, h3] at h
  change vonNeumannEntropy (W.ω (a + b)) ≤ _
  linarith [h]

theorem bddBelow_entropy_div : BddBelow (Set.range fun N : ℕ => vonNeumannEntropy (W.ω N) / N) :=
  ⟨0, by rintro _ ⟨N, rfl⟩; exact div_nonneg (vonNeumannEntropy_nonneg _) (Nat.cast_nonneg N)⟩

/-- The **mean entropy** (entropy rate) `lim_N S(ω N) / N` of a shift-invariant chain state. -/
def meanEntropy : ℝ := W.subadditive.lim

/-- The block-entropy rate converges to the mean entropy (Fekete). -/
theorem tendsto_meanEntropy :
    Tendsto (fun N : ℕ => vonNeumannEntropy (W.ω N) / N) atTop (𝓝 W.meanEntropy) :=
  W.subadditive.tendsto_lim W.bddBelow_entropy_div

end ShiftInvariantChainState

/-- The **quantum Bernoulli shift** with one-site state `ρ`: the product state `ρ^{⊗N}` of the
one-sided qubit chain, as a shift-invariant chain state. -/
def quantumBernoulliShift (ρ : DensityMatrix (Fin 2)) : ShiftInvariantChainState where
  ω := rhoPow ρ
  restrict := splitState_rhoPow_partialTraceRight ρ
  shift_invariant := windowState_rhoPow ρ

/-- **The entropy rate of the quantum Bernoulli shift is the one-site von Neumann entropy:**
`meanEntropy (quantumBernoulliShift ρ) = S(ρ)`. -/
theorem meanEntropy_quantumBernoulliShift (ρ : DensityMatrix (Fin 2)) :
    (quantumBernoulliShift ρ).meanEntropy = vonNeumannEntropy ρ := by
  refine tendsto_nhds_unique (quantumBernoulliShift ρ).tendsto_meanEntropy ?_
  have h := tendsto_windowEntropy_div ρ 0
  refine h.congr' (Eventually.of_forall fun k => ?_)
  rw [windowEntropy, windowState_rhoPow]
  rfl

/-! ## The per-stage dephasing seal against every channel -/

/-- **The chain seal.**  At every level `n`, for every faithful single-site state `ρ` (the chain's
own Bernoulli block `ρ^{⊗n}` is then faithful), no quantum channel on `M₂ ⊗ M_{2ⁿ}` undoes the
dephasing of site `0` on both the coherent probe `ρ_r ⊗ ρ^{⊗n}` and the diagonal reference
`diagState s ⊗ ρ^{⊗n}`. -/
theorem chain_seal_dephase_channel (ρ : DensityMatrix (Fin 2)) (hρ : ρ.val.PosDef)
    (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1) (n : ℕ)
    (R : KrausChannel (Fin 2 × Qbits n) (Fin 2 × Qbits n))
    (hsecρ : R.toDM ((dephaseKronId (Qbits n)).toDM ((rhoR r hr0 hr1).kron (rhoPow ρ n)))
      = (rhoR r hr0 hr1).kron (rhoPow ρ n))
    (hsecσ : R.toDM ((dephaseKronId (Qbits n)).toDM ((diagState s hs0 hs1).kron (rhoPow ρ n)))
      = (diagState s hs0 hs1).kron (rhoPow ρ n)) : False :=
  quantum_seal_dephase_kron_channel r hr0 hr1 s hs0 hs1 (rhoPow ρ n) (rhoPow_posDef ρ hρ n) R
    hsecρ hsecσ

/-! ## The growing quantum world -/

/-- A **growing quantum world**: a faithful single-qubit state with strictly positive entropy.  Its
dynamics is the quantum Bernoulli shift `W.chain = quantumBernoulliShift W.ρ` of the one-sided
qubit chain; the theorems below derive its properties (positive entropy rate, a seal at every
level against every quantum channel, a non-commutative base factor). -/
structure GrowingQuantumWorld where
  /-- The one-site state. -/
  ρ : DensityMatrix (Fin 2)
  /-- The one-site state is faithful. -/
  faithful : ρ.val.PosDef
  /-- The one-site state is genuinely mixed. -/
  entropy_pos : 0 < vonNeumannEntropy ρ

namespace GrowingQuantumWorld

variable (W : GrowingQuantumWorld)

/-- The chain state of the world: the quantum Bernoulli shift of its one-site state. -/
def chain : ShiftInvariantChainState := quantumBernoulliShift W.ρ

/-- **Aliveness:** the entropy rate of the world's chain is the one-site entropy, hence positive. -/
theorem meanEntropy_eq : W.chain.meanEntropy = vonNeumannEntropy W.ρ :=
  meanEntropy_quantumBernoulliShift W.ρ

theorem meanEntropy_pos : 0 < W.chain.meanEntropy := by
  rw [meanEntropy_eq]; exact W.entropy_pos

/-- **The seal at every level:** for the world's own block `ρ^{⊗n}`, no quantum channel undoes the
dephasing of site `0` on the probe `ρ_r ⊗ ρ^{⊗n}` and the reference `diagState s ⊗ ρ^{⊗n}`. -/
theorem sealed (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1) (n : ℕ)
    (R : KrausChannel (Fin 2 × Qbits n) (Fin 2 × Qbits n))
    (hsecρ : R.toDM ((dephaseKronId (Qbits n)).toDM ((rhoR r hr0 hr1).kron (W.chain.ω n)))
      = (rhoR r hr0 hr1).kron (W.chain.ω n))
    (hsecσ : R.toDM ((dephaseKronId (Qbits n)).toDM ((diagState s hs0 hs1).kron (W.chain.ω n)))
      = (diagState s hs0 hs1).kron (W.chain.ω n)) : False :=
  chain_seal_dephase_channel W.ρ W.faithful r hr0 hr1 s hs0 hs1 n R hsecρ hsecσ

/-- A concrete world: the faithful coherent qubit state `ρ_{1/2}`. -/
def balanced : GrowingQuantumWorld where
  ρ := rhoR (1 / 2) (by norm_num) (by norm_num)
  faithful := rhoR_posDef _ _ _
  entropy_pos := by
    rw [vonNeumannEntropy_rhoR]
    exact Real.binEntropy_pos (by norm_num) (by norm_num)

end GrowingQuantumWorld

end ErgodicTheory.OperatorEntropy

end
