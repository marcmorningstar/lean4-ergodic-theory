/-
Copyright (c) 2026 Marcel Morgenstern. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcel Morgenstern
-/
module

public import OperatorEntropy.DataProcessing.StinespringReduction
public import OperatorEntropy.DataProcessing.Kraus

/-!
# Consequences of the data-processing inequality

Stinespring channels, recovery maps, and the easy direction of Petz's theorem.  From the
data-processing inequality `KrausChannel.relEntropy_le`
(`OperatorEntropy/DataProcessing/Kraus.lean`, for every CPTP map `M_n → M_m` in Kraus form and
all states) this file proves:

* `KrausChannel.appendAncilla` — the channel `ρ ↦ ρ ⊗ α` (any ancilla state `α`) in Kraus form,
  and `relEntropy_kron_ancilla`: `D(ρ ⊗ α ‖ σ ⊗ α) = D(ρ ‖ σ)` for all states (`≤` is the
  data-processing inequality for `appendAncilla`, `≥` for the partial trace).
* `relEntropy_stinespring_le` — monotonicity under every mixed-ancilla Stinespring channel
  `ρ ↦ Tr_e(U (ρ ⊗ α) Uᴴ)`, for all `α, ρ, σ`; and the real-valued form for faithful states,
  `monotonicity_relEntropy_under_stinespring`.
* `KrausChannel.no_recovery_of_strict_drop` — a strict relative-entropy drop under any map `Λ`
  rules out every CPTP recovery channel `R` with `R (Λ ρ) = ρ`, `R (Λ σ) = σ`.
* `KrausChannel.relEntropy_eq_of_recovery` — if a CPTP map `R` inverts a channel `Λ` on `ρ, σ`, the
  data-processing inequality is saturated.
* `petzChannel`, `petzChannel_toMat` — for a channel `Λ : M_n → M_m` with `Λ σ` faithful, the Petz
  map `petz σ Λ` is itself a CPTP map `M_m → M_n` in Kraus form;
  `petz_recovery_imp_relEntropy_eq` — the `⟸` direction of Petz's theorem for faithful `Λσ`
  (the support-condition-only version is `relEntropy_eq_of_petz_recovery`):
  `petz σ Λ (Λ ρ) = ρ` implies `D(Λ ρ ‖ Λ σ) = D(ρ ‖ σ)` for every Kraus channel `n → m` and all
  states `ρ, σ` with `Λ σ` faithful.

The converse `⟹` (equality ⟹ Petz recovery) is `petz_equality_recovery`
(`OperatorEntropy/Petz/Compression.lean`), built on `Lieb.petz_equality_recovery_general`
(`OperatorEntropy/Petz/KrausSufficiency.lean`); see that module for its exact hypotheses.
-/

@[expose] public section

open Matrix Real
open scoped ComplexOrder Kronecker MatrixOrder

noncomputable section

namespace OperatorEntropy

/-! ## The ancilla-appending channel -/

section Ancilla

variable {n e : Type*} [Fintype n] [DecidableEq n] [Fintype e] [DecidableEq e]

/-- `√α (√α)ᴴ = α` for a state `α`. -/
lemma DensityMatrix.sqrt_mul_conjTranspose_sqrt (α : DensityMatrix e) :
    CFC.sqrt α.val * (CFC.sqrt α.val)ᴴ = α.val := by
  have hsa : IsSelfAdjoint (CFC.sqrt α.val) := (CFC.sqrt_nonneg α.val).isSelfAdjoint
  rw [← Matrix.star_eq_conjTranspose, hsa.star_eq]
  exact CFC.sqrt_mul_sqrt_self α.val α.posSemidef.nonneg

/-- The Kraus operators `𝟙 ⊗ (√α eₖ)` of the ancilla-appending channel. -/
def ancillaKraus (n : Type*) [DecidableEq n] (α : DensityMatrix e) (k : e) :
    Matrix (n × e) n ℂ :=
  Matrix.of fun p i' => if p.1 = i' then CFC.sqrt α.val p.2 k else 0

omit [Fintype n] in
lemma ancillaKraus_apply (α : DensityMatrix e) (k : e) (p : n × e) (i' : n) :
    ancillaKraus n α k p i' = if p.1 = i' then CFC.sqrt α.val p.2 k else 0 := rfl

lemma ancillaKraus_gram (α : DensityMatrix e) (k : e) (a b : n) :
    ((ancillaKraus n α k)ᴴ * ancillaKraus n α k) a b
      = if a = b then ∑ x, star (CFC.sqrt α.val x k) * CFC.sqrt α.val x k else 0 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [conjTranspose_apply, ancillaKraus_apply]
  rw [Finset.sum_eq_single a]
  · by_cases h : a = b
    · subst h; simp
    · simp [h]
  · intro y _ hy; simp [hy]
  · simp

lemma ancillaKraus_conj_apply (α : DensityMatrix e) (k : e) (M : Matrix n n ℂ) (p q : n × e) :
    (ancillaKraus n α k * M * (ancillaKraus n α k)ᴴ) p q
      = M p.1 q.1 * (CFC.sqrt α.val p.2 k * star (CFC.sqrt α.val q.2 k)) := by
  simp only [Matrix.mul_apply, conjTranspose_apply, ancillaKraus_apply, ite_mul, zero_mul,
    apply_ite star, star_zero, mul_ite, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  ring

lemma sum_ancillaKraus (α : DensityMatrix e) :
    ∑ k, (ancillaKraus n α k)ᴴ * ancillaKraus n α k = 1 := by
  have hL := α.sqrt_mul_conjTranspose_sqrt
  have htr : ∑ k, ∑ j, star (CFC.sqrt α.val j k) * CFC.sqrt α.val j k = 1 := by
    have h1 := congrArg Matrix.trace hL
    rw [α.trace_one] at h1
    rw [← h1, Finset.sum_comm]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    ring
  ext a b
  simp only [Matrix.sum_apply, ancillaKraus_gram, Matrix.one_apply]
  by_cases hab : a = b
  · simp only [hab, ite_true]; exact htr
  · simp [hab]

/-- The ancilla-appending channel `ρ ↦ ρ ⊗ α`, a Kraus channel `M_n → M_{n×e}`, for any
ancilla state `α` (faithful or not). -/
def KrausChannel.appendAncilla (n : Type*) [Fintype n] [DecidableEq n] (α : DensityMatrix e) :
    KrausChannel n (n × e) where
  ι := e
  K := ancillaKraus n α
  htp := sum_ancillaKraus α

theorem KrausChannel.appendAncilla_toDM (α : DensityMatrix e) (ρ : DensityMatrix n) :
    (KrausChannel.appendAncilla n α).toDM ρ = ρ.kron α := by
  have hL := α.sqrt_mul_conjTranspose_sqrt
  apply DensityMatrix.ext
  change ∑ k, ancillaKraus n α k * ρ.val * (ancillaKraus n α k)ᴴ = ρ.val ⊗ₖ α.val
  ext p q
  rw [Matrix.sum_apply, Matrix.kronecker_apply, ← hL, Matrix.mul_apply, Finset.mul_sum]
  simp only [ancillaKraus_conj_apply, Matrix.conjTranspose_apply]

/-- **Ancilla invariance for all states:** `D(ρ ⊗ α ‖ σ ⊗ α) = D(ρ ‖ σ)`. -/
theorem relEntropy_kron_ancilla (ρ σ : DensityMatrix n) (α : DensityMatrix e) :
    relEntropy (ρ.kron α) (σ.kron α) = relEntropy ρ σ := by
  refine le_antisymm ?_ ?_
  · have h := (KrausChannel.appendAncilla n α).relEntropy_le ρ σ
    rwa [KrausChannel.appendAncilla_toDM, KrausChannel.appendAncilla_toDM] at h
  · have h := relEntropy_partialTraceRight_le (ρ.kron α) (σ.kron α)
    rwa [partialTraceRight_kron, partialTraceRight_kron] at h

end Ancilla

/-! ## Stinespring channels -/

section Stinespring

variable {n e : Type*} [Fintype n] [DecidableEq n] [Fintype e] [DecidableEq e]

/-- **Data-processing inequality for a mixed-ancilla Stinespring channel**
`Λ ρ = Tr_e(U (ρ ⊗ α) Uᴴ)`, for every ancilla state `α`, every unitary `U` and all states
`ρ, σ`. -/
theorem relEntropy_stinespring_le (α : DensityMatrix e) (U : Matrix.unitaryGroup (n × e) ℂ)
    (ρ σ : DensityMatrix n) :
    relEntropy (((ρ.kron α).conj U).partialTraceRight) (((σ.kron α).conj U).partialTraceRight)
      ≤ relEntropy ρ σ := by
  calc _ ≤ relEntropy ((ρ.kron α).conj U) ((σ.kron α).conj U) :=
        relEntropy_partialTraceRight_le _ _
    _ = relEntropy ρ σ := by rw [relEntropy_conj_invariant, relEntropy_kron_ancilla]

/-- The real-valued form of `relEntropy_stinespring_le` for a faithful second argument (both
sides are then finite). -/
theorem monotonicity_relEntropy_under_stinespring
    (α : DensityMatrix e) (U : Matrix.unitaryGroup (n × e) ℂ) (hα : α.val.PosDef)
    (ρ σ : DensityMatrix n) (hσ : σ.val.PosDef) :
    relEntropyReal (((ρ.kron α).conj U).partialTraceRight)
        (((σ.kron α).conj U).partialTraceRight)
      ≤ relEntropyReal ρ σ :=
  stinespring_relEntropy_monotone Lieb.relEntropyMonotone_partialTrace α U hα ρ σ hσ

@[deprecated (since := "2026-07-04")]
alias monotonicity_relEntropy_under_CPTP := monotonicity_relEntropy_under_stinespring

end Stinespring

/-! ## No recovery under a strict drop; recovery forces saturation -/

section Recovery

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- **No CPTP recovery under a strict relative-entropy drop.**  If an arbitrary map
`Λ : states(n) → states(m)` strictly decreases the relative entropy of `ρ, σ`, then no
quantum channel `R : M_m → M_n` (Kraus form) recovers both states. -/
theorem KrausChannel.no_recovery_of_strict_drop
    (Λ : DensityMatrix n → DensityMatrix m) (R : KrausChannel m n) (ρ σ : DensityMatrix n)
    (hstrict : relEntropy (Λ ρ) (Λ σ) < relEntropy ρ σ)
    (hρ : R.toDM (Λ ρ) = ρ) (hσ : R.toDM (Λ σ) = σ) : False :=
  no_monotone_section_of_strict_drop Λ R.toDM R.isRelEntropyMonotone ρ σ hρ hσ hstrict

/-- **Recovery forces saturation of the data-processing inequality.**  If a channel `R : M_m → M_n`
inverts the channel `Λ : M_n → M_m` on `ρ` and `σ`, then `D(Λ ρ ‖ Λ σ) = D(ρ ‖ σ)`, without
faithfulness or support hypotheses. -/
theorem KrausChannel.relEntropy_eq_of_recovery (Λ : KrausChannel n m) (R : KrausChannel m n)
    {ρ σ : DensityMatrix n} (hρ : R.toDM (Λ.toDM ρ) = ρ) (hσ : R.toDM (Λ.toDM σ) = σ) :
    relEntropy (Λ.toDM ρ) (Λ.toDM σ) = relEntropy ρ σ := by
  refine le_antisymm (Λ.relEntropy_le ρ σ) ?_
  have h := R.relEntropy_le (Λ.toDM ρ) (Λ.toDM σ)
  rwa [hρ, hσ] at h

/-- **No monotone section under a strict relative-entropy drop**, real-valued form: for a map `R`
that is monotone against faithful second arguments, `R ∘ Λ` cannot fix `ρ` and `σ` when `Λ`
strictly decreases their relative entropy and `Λ σ` is faithful. -/
theorem no_section_of_strict_relEntropy_drop
    (Λ : DensityMatrix n → DensityMatrix m) (R : DensityMatrix m → DensityMatrix n)
    (hRmono : ∀ x y : DensityMatrix m, y.val.PosDef →
      relEntropyReal (R x) (R y) ≤ relEntropyReal x y)
    (ρ σ : DensityMatrix n) (hΛσ : (Λ σ).val.PosDef)
    (hsecρ : R (Λ ρ) = ρ) (hsecσ : R (Λ σ) = σ)
    (hstrict : relEntropyReal (Λ ρ) (Λ σ) < relEntropyReal ρ σ) : False := by
  have h := hRmono (Λ ρ) (Λ σ) hΛσ
  rw [hsecρ, hsecσ] at h
  linarith

/-- **No Stinespring recovery under a strict relative-entropy drop**, real-valued form with a
faithful ancilla (a special case of `KrausChannel.no_recovery_of_strict_drop`). -/
theorem no_stinespring_section_of_strict_relEntropy_drop {e : Type*} [Fintype e] [DecidableEq e]
    (Λ : DensityMatrix n → DensityMatrix n)
    (α : DensityMatrix e) (U : Matrix.unitaryGroup (n × e) ℂ) (hα : α.val.PosDef)
    (ρ σ : DensityMatrix n) (hΛσ : (Λ σ).val.PosDef)
    (hsecρ : (((Λ ρ).kron α).conj U).partialTraceRight = ρ)
    (hsecσ : (((Λ σ).kron α).conj U).partialTraceRight = σ)
    (hstrict : relEntropyReal (Λ ρ) (Λ σ) < relEntropyReal ρ σ) : False :=
  no_section_of_strict_relEntropy_drop Λ (fun x => ((x.kron α).conj U).partialTraceRight)
    (fun x y hy => monotonicity_relEntropy_under_stinespring α U hα x y hy)
    ρ σ hΛσ hsecρ hsecσ hstrict

/-- **No Stinespring recovery under a strict relative-entropy drop**, for every ancilla state `α`
(faithful or not) and every unitary `U`: if `D(Λρ‖Λσ) < D(ρ‖σ)` (in `[0, ∞]`), the dilation map
`x ↦ Tr_e(U (x ⊗ α) Uᴴ)` cannot send `Λ ρ` to `ρ` and `Λ σ` to `σ`. -/
theorem no_stinespring_section_of_relEntropy_lt {e : Type*} [Fintype e] [DecidableEq e]
    (Λ : DensityMatrix n → DensityMatrix n)
    (α : DensityMatrix e) (U : Matrix.unitaryGroup (n × e) ℂ) (ρ σ : DensityMatrix n)
    (hsecρ : (((Λ ρ).kron α).conj U).partialTraceRight = ρ)
    (hsecσ : (((Λ σ).kron α).conj U).partialTraceRight = σ)
    (hstrict : relEntropy (Λ ρ) (Λ σ) < relEntropy ρ σ) : False := by
  have h := relEntropy_stinespring_le α U (Λ ρ) (Λ σ)
  rw [hsecρ, hsecσ] at h
  exact absurd hstrict (not_lt.mpr h)

/-- **Recovery implies equality** for abstract maps that are monotone against a faithful second
argument (real-valued form).  For channels in Kraus form the statement without faithfulness
hypotheses is `KrausChannel.relEntropy_eq_of_recovery`. -/
theorem relEntropyReal_eq_of_monotone_section
    (Λ : DensityMatrix n → DensityMatrix m) (R : DensityMatrix m → DensityMatrix n)
    (hΛmono : ∀ x y : DensityMatrix n, y.val.PosDef →
      relEntropyReal (Λ x) (Λ y) ≤ relEntropyReal x y)
    (hRmono : ∀ x y : DensityMatrix m, y.val.PosDef →
      relEntropyReal (R x) (R y) ≤ relEntropyReal x y)
    (ρ σ : DensityMatrix n) (hσ : σ.val.PosDef) (hΛσ : (Λ σ).val.PosDef)
    (hsecρ : R (Λ ρ) = ρ) (hsecσ : R (Λ σ) = σ) :
    relEntropyReal (Λ ρ) (Λ σ) = relEntropyReal ρ σ := by
  refine le_antisymm (hΛmono ρ σ hσ) ?_
  have h := hRmono (Λ ρ) (Λ σ) hΛσ
  rw [hsecρ, hsecσ] at h
  exact h

end Recovery

/-! ## The Petz map is a channel; the `⟸` direction of Petz's theorem -/

-- `[DecidableEq p]` is needed by `cfc` on matrices but does not occur syntactically in the type.
set_option linter.unusedDecidableInType false in
/-- The matrix square root is Hermitian. -/
lemma conjTranspose_cfcSqrt {p : Type*} [Fintype p] [DecidableEq p] (A : Matrix p p ℂ) :
    (CFC.sqrt A)ᴴ = CFC.sqrt A := by
  rw [← Matrix.star_eq_conjTranspose]; exact (CFC.sqrt_nonneg A).isSelfAdjoint.star_eq

section PetzChannel

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- The Kraus operators `√σ Kᵢᴴ (Λσ)^{-1/2}` of the Petz recovery map. -/
def petzKraus (σ : DensityMatrix n) (Λ : KrausChannel n m) (i : Λ.ι) : Matrix n m ℂ :=
  CFC.sqrt σ.val * (Λ.K i)ᴴ * CFC.sqrt (Ring.inverse (Λ.toDM σ).val)


/-- Completeness of the Petz Kraus operators: `∑ᵢ Rᵢᴴ Rᵢ = (Λσ)^{-1/2} Λ(σ) (Λσ)^{-1/2} = 1`. -/
lemma sum_petzKraus (σ : DensityMatrix n) (Λ : KrausChannel n m) (hΛσ : (Λ.toDM σ).val.PosDef) :
    ∑ i, (petzKraus σ Λ i)ᴴ * petzKraus σ Λ i = 1 := by
  have hS := CFC.conjSqrt_ringInverse_self (Λ.toDM σ).val hΛσ.isStrictlyPositive
  rw [CFC.conjSqrt_apply] at hS
  have hΛ : (Λ.toDM σ).val = ∑ i, Λ.K i * σ.val * (Λ.K i)ᴴ := rfl
  have hr := CFC.sqrt_mul_sqrt_self σ.val σ.posSemidef.nonneg
  set S := CFC.sqrt (Ring.inverse (Λ.toDM σ).val) with hSdef
  have hSH : Sᴴ = S := conjTranspose_cfcSqrt _
  set r := CFC.sqrt σ.val with hrdef
  have hrH : rᴴ = r := conjTranspose_cfcSqrt _
  have hterm : ∀ i, (petzKraus σ Λ i)ᴴ * petzKraus σ Λ i = S * (Λ.K i * σ.val * (Λ.K i)ᴴ) * S := by
    intro i
    simp only [petzKraus, ← hSdef, ← hrdef, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hSH, hrH]
    rw [← hr]
    simp only [Matrix.mul_assoc]
  rw [Finset.sum_congr rfl fun i _ => hterm i, ← Finset.sum_mul, ← Finset.mul_sum, ← hΛ, hS]

/-- For a channel `Λ` with faithful output `Λ σ`, the Petz recovery map as a channel
`M_m → M_n` in Kraus form. -/
def petzChannel (σ : DensityMatrix n) (Λ : KrausChannel n m) (hΛσ : (Λ.toDM σ).val.PosDef) :
    KrausChannel m n where
  ι := Λ.ι
  K := petzKraus σ Λ
  htp := sum_petzKraus σ Λ hΛσ

/-- The Kraus action of `petzChannel` is the Petz map `petz σ Λ`. -/
theorem petzChannel_toMat (σ : DensityMatrix n) (Λ : KrausChannel n m)
    (hΛσ : (Λ.toDM σ).val.PosDef) (X : Matrix m m ℂ) :
    (petzChannel σ Λ hΛσ).toMat X = petz σ Λ X := by
  change ∑ i, petzKraus σ Λ i * X * (petzKraus σ Λ i)ᴴ = _
  simp only [petz_eq_conjSqrt σ Λ hΛσ, CFC.conjSqrt_apply, KrausChannel.adj, petzKraus,
    Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, conjTranspose_cfcSqrt, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.mul_assoc]

/-- **Petz's theorem, `⟸` direction, faithful `Λσ`** (see `relEntropy_eq_of_petz_recovery` for the
support-condition-only version).  For every quantum channel
`Λ : M_n → M_m` in Kraus form and all states `ρ, σ` with `Λ σ` faithful: if the Petz recovery map
reconstructs `ρ` (`petz σ Λ (Λ ρ) = ρ`), then the data-processing inequality is saturated,
`D(Λ ρ ‖ Λ σ) = D(ρ ‖ σ)` (as `EReal`; in particular both sides are finite or both are `⊤`). -/
theorem petz_recovery_imp_relEntropy_eq (Λ : KrausChannel n m) {ρ σ : DensityMatrix n}
    (hΛσ : (Λ.toDM σ).val.PosDef) (hrec : petz σ Λ (Λ.toDM ρ).val = ρ.val) :
    relEntropy (Λ.toDM ρ) (Λ.toDM σ) = relEntropy ρ σ := by
  refine Λ.relEntropy_eq_of_recovery (petzChannel σ Λ hΛσ) ?_ ?_
  · exact DensityMatrix.ext ((petzChannel_toMat σ Λ hΛσ _).trans hrec)
  · exact DensityMatrix.ext ((petzChannel_toMat σ Λ hΛσ _).trans (petz_recovery_of_posDef σ Λ hΛσ))

end PetzChannel

end OperatorEntropy
