/-
Copyright (c) 2026 Marcel Morgenstern. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcel Morgenstern
-/
module

public import OperatorEntropy.DephasingNoRecovery
public import OperatorEntropy.RelEntropyAdditivity
public import OperatorEntropy.DataProcessing.Channels
public import OperatorEntropy.Petz.RecoveryMap

/-!
# No recovery from partial dephasing

`OperatorEntropy/DephasingNoRecovery.lean` shows that no Stinespring recovery channel undoes the
dephasing of a coherent qubit state.  This file extends the statement from `M₂` to the partial
dephasing channel on `M₂ ⊗ M_blk` for an arbitrary block `blk` (dephase the first qubit, leave the
block unchanged): the strict relative-entropy drop, and hence the no-recovery statement, persist
after tensoring with any block state, for every `blk`.  Taking `blk` to be a level `M_{2ⁿ}` of the
qubit tower gives the statement at every level of the chain.  It is proved against every quantum
channel in Kraus form, against every Stinespring dilation (any ancilla state), and for the Petz
map.

## Main definitions

* `dephaseKronId blk` — the partial-dephasing channel `Δ ⊗ id_blk` on `M₂ ⊗ M_blk`, with Kraus
  operators `Kᵢ ⊗ 1` for the qubit-dephasing Kraus operators `Kᵢ`.

## Main results

* `dephaseKronId_toDM_kron` — the channel factorizes on product states,
  `(Δ ⊗ id)(x ⊗ β) = (Δ x) ⊗ β`.
* `relEntropy_drop_rhoR_diagState` — the strict data-processing drop on the qubit for the pair
  `(ρ_r, diagState s)`, whose dephased images `I/2 ≠ diagState s` are distinct.
* `relEntropy_lt_dephaseKronId_rhoR`, `relEntropy_lt_dephaseKronId_plusState` — the strict drop
  persists after tensoring with any block state `β` (ancilla invariance of the relative entropy);
  `relEntropy_strict_drop_dephasing_kron` is the real-valued form for faithful `β`.
* `no_dilation_recovers_dephaseKronId_rhoR`, `no_dilation_recovers_dephaseKronId_plusState` — no
  Stinespring channel recovers the partially dephased states `ρ_r ⊗ β`, `|+⟩⟨+| ⊗ β`.
* `no_channel_recovers_dephase_rhoR`, `no_channel_recovers_dephase_plusState`,
  `no_channel_recovers_dephaseKronId_rhoR`, `no_channel_recovers_dephaseKronId_plusState` — the
  same against every quantum channel, on `M₂` and on `M₂ ⊗ M_blk`.
* `petz_dephase_rhoR_ne` — the Petz map does not recover `ρ_r`.

The statements concern one application of the channel.  The reference pair `(ρ_r, diagState s)`
has distinct dephased images; for a pair with equal images the section hypotheses alone would
force the two states to be equal (see `OperatorEntropy/DephasingNoRecovery.lean`).
-/

@[expose] public section

open Matrix Real
open scoped ComplexOrder Kronecker

noncomputable section

namespace OperatorEntropy

/-! ## A sum–Kronecker distributivity helper -/

/-- Pulling a finite sum out of the left factor of a Kronecker product:
`∑ i, (Mᵢ ⊗ N) = (∑ i, Mᵢ) ⊗ N`. -/
lemma sum_kronecker_right {ι' κ μ : Type*} [Fintype ι']
    (M : ι' → Matrix κ κ ℂ) (N : Matrix μ μ ℂ) :
    (∑ i, M i ⊗ₖ N) = (∑ i, M i) ⊗ₖ N :=
  (map_sum ((Matrix.kroneckerBilinear (R := ℂ) (α := ℂ)).flip N) M Finset.univ).symm

/-! ## The partial-dephasing channel `Δ ⊗ id` -/

/-- The partial dephasing (pinching) channel `Δ ⊗ id_blk` on `M₂ ⊗ M_blk`: it dephases the
first qubit (erasing its coherences) and leaves the block algebra `M_blk` unchanged.  Its Kraus
operators are `Kᵢ ⊗ 1` for the qubit-dephasing Kraus operators `Kᵢ` (the diagonal projections). -/
def dephaseKronId (blk : Type*) [Fintype blk] [DecidableEq blk] :
    KrausChannel (Fin 2 × blk) (Fin 2 × blk) where
  ι := Fin 2
  K := fun i => dephase.K i ⊗ₖ (1 : Matrix blk blk ℂ)
  htp := by
    have hstep : ∀ i : Fin 2,
        (dephase.K i ⊗ₖ (1 : Matrix blk blk ℂ))ᴴ * (dephase.K i ⊗ₖ (1 : Matrix blk blk ℂ))
          = ((dephase.K i)ᴴ * dephase.K i) ⊗ₖ (1 : Matrix blk blk ℂ) := by
      intro i
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
        Matrix.one_mul]
    have hsum : (∑ i : Fin 2, (dephase.K i)ᴴ * dephase.K i) = 1 := dephase.htp
    simp_rw [hstep]
    rw [sum_kronecker_right, hsum, Matrix.one_kronecker_one]

/-! ## The channel factorizes on product states -/

/-- **Partial dephasing factorizes on product states:** `(Δ ⊗ id)(x ⊗ β) = (Δ x) ⊗ β`.  The Kraus
sum `∑ᵢ (Kᵢ ⊗ 1)(x ⊗ β)(Kᵢ ⊗ 1)ᴴ` splits over the tensor factors and leaves `β` unchanged. -/
theorem dephaseKronId_toDM_kron {blk : Type*} [Fintype blk] [DecidableEq blk]
    (x : DensityMatrix (Fin 2)) (β : DensityMatrix blk) :
    (dephaseKronId blk).toDM (x.kron β) = (dephase.toDM x).kron β := by
  apply DensityMatrix.ext
  change (∑ i : Fin 2, (dephase.K i ⊗ₖ (1 : Matrix blk blk ℂ)) * (x.val ⊗ₖ β.val)
      * (dephase.K i ⊗ₖ (1 : Matrix blk blk ℂ))ᴴ)
    = (∑ i : Fin 2, dephase.K i * x.val * (dephase.K i)ᴴ) ⊗ₖ β.val
  have hstep : ∀ i : Fin 2,
      (dephase.K i ⊗ₖ (1 : Matrix blk blk ℂ)) * (x.val ⊗ₖ β.val)
          * (dephase.K i ⊗ₖ (1 : Matrix blk blk ℂ))ᴴ
        = (dephase.K i * x.val * (dephase.K i)ᴴ) ⊗ₖ β.val := by
    intro i
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  simp_rw [hstep]
  rw [sum_kronecker_right]

/-! ## Strict drops on the qubit (reference state `diagState s`) -/

/-- **Strict data-processing drop for the faithful `ρ_r` against the fixed point `diagState s`.**
`ρ_r` and its dephased image `I/2` have the same computational-basis diagonal `(½, ½)`, so the
cross terms against `diagState s` cancel in the difference, and the drop is
`log 2 − h₂((1+r)/2) > 0`.  The dephased images are distinct
(`Δρ_r = I/2 ≠ diagState s = Δ(diagState s)`). -/
theorem relEntropy_drop_rhoR_diagState (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1) :
    relEntropyReal (dephase.toDM (rhoR r hr0 hr1)) (dephase.toDM (diagState s hs0 hs1))
      < relEntropyReal (rhoR r hr0 hr1) (diagState s hs0 hs1) := by
  rw [dephase_rhoR, dephase_diagState, relEntropy_diagState, relEntropy_diagState,
    rhoR_val_re, rhoR_val_re, maximallyMixed_val_re, maximallyMixed_val_re,
    vonNeumannEntropy_maximallyMixed, Fintype.card_fin]
  have hlt := vonNeumannEntropy_rhoR_lt r hr0 hr1
  have h2 : Real.log ((2 : ℕ) : ℝ) = Real.log 2 := by norm_num
  rw [h2]
  linarith

/-- **Strict data-processing drop for the pure `|+⟩⟨+|` against the fixed point `diagState s`.**
The drop is `S(I/2) − S(|+⟩⟨+|) = log 2 > 0`. -/
theorem relEntropy_drop_plusState_diagState (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1) :
    relEntropyReal (dephase.toDM plusState) (dephase.toDM (diagState s hs0 hs1))
      < relEntropyReal plusState (diagState s hs0 hs1) := by
  rw [dephase_plusState, dephase_diagState, relEntropy_diagState, relEntropy_diagState,
    plusState_val_re, plusState_val_re, maximallyMixed_val_re, maximallyMixed_val_re,
    vonNeumannEntropy_plusState, vonNeumannEntropy_maximallyMixed, Fintype.card_fin]
  have h2 : Real.log ((2 : ℕ) : ℝ) = Real.log 2 := by norm_num
  rw [h2]
  linarith [Real.log_pos (show (1 : ℝ) < 2 by norm_num)]

/-! ## The strict drop after tensoring with a block -/

/-- **The strict drop persists under `⊗ β`** (faithful family).  Partial dephasing of `ρ_r ⊗ β`
against `diagState s ⊗ β` strictly lowers the relative entropy: `β` is a common faithful ancilla,
so `relEntropyReal` is unchanged by it (ancilla invariance), and the strict drop
`relEntropy_drop_rhoR_diagState` on the qubit applies. -/
theorem relEntropy_strict_drop_dephasing_kron {blk : Type*} [Fintype blk] [DecidableEq blk]
    (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1)
    (β : DensityMatrix blk) (hβ : β.val.PosDef) :
    relEntropyReal ((dephaseKronId blk).toDM ((rhoR r hr0 hr1).kron β))
        ((dephaseKronId blk).toDM ((diagState s hs0 hs1).kron β))
      < relEntropyReal ((rhoR r hr0 hr1).kron β) ((diagState s hs0 hs1).kron β) := by
  have hσ1 : (dephase.toDM (diagState s hs0 hs1)).val.PosDef := by
    rw [dephase_diagState]; exact diagState_posDef s hs0 hs1
  rw [dephaseKronId_toDM_kron, dephaseKronId_toDM_kron,
    relEntropy_ancilla_invariant _ _ β hβ hσ1,
    relEntropy_ancilla_invariant _ _ β hβ (diagState_posDef s hs0 hs1)]
  exact relEntropy_drop_rhoR_diagState r hr0 hr1 s hs0 hs1

/-- **The strict drop persists under `⊗ β`** (pure family).  Partial dephasing of `|+⟩⟨+| ⊗ β`
against `diagState s ⊗ β` strictly lowers the relative entropy. -/
theorem relEntropy_strict_drop_dephasing_kron_pure {blk : Type*} [Fintype blk] [DecidableEq blk]
    (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1) (β : DensityMatrix blk) (hβ : β.val.PosDef) :
    relEntropyReal ((dephaseKronId blk).toDM (plusState.kron β))
        ((dephaseKronId blk).toDM ((diagState s hs0 hs1).kron β))
      < relEntropyReal (plusState.kron β) ((diagState s hs0 hs1).kron β) := by
  have hσ1 : (dephase.toDM (diagState s hs0 hs1)).val.PosDef := by
    rw [dephase_diagState]; exact diagState_posDef s hs0 hs1
  rw [dephaseKronId_toDM_kron, dephaseKronId_toDM_kron,
    relEntropy_ancilla_invariant _ _ β hβ hσ1,
    relEntropy_ancilla_invariant _ _ β hβ (diagState_posDef s hs0 hs1)]
  exact relEntropy_drop_plusState_diagState s hs0 hs1

/-! ## The strict drops in `EReal` form, for every block state -/

/-- The qubit-level strict drop for `ρ_r`, in `EReal` form. -/
theorem relEntropy_lt_dephase_rhoR_diagState (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1) :
    relEntropy (dephase.toDM (rhoR r hr0 hr1)) (dephase.toDM (diagState s hs0 hs1))
      < relEntropy (rhoR r hr0 hr1) (diagState s hs0 hs1) := by
  have h := relEntropy_drop_rhoR_diagState r hr0 hr1 s hs0 hs1
  have hpd : (dephase.toDM (diagState s hs0 hs1)).val.PosDef := by
    rw [dephase_diagState]; exact diagState_posDef s hs0 hs1
  rw [relEntropy_of_posDef _ hpd, relEntropy_of_posDef _ (diagState_posDef s hs0 hs1)]
  exact_mod_cast h

/-- The qubit-level strict drop for `|+⟩⟨+|`, in `EReal` form. -/
theorem relEntropy_lt_dephase_plusState_diagState (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1) :
    relEntropy (dephase.toDM plusState) (dephase.toDM (diagState s hs0 hs1))
      < relEntropy plusState (diagState s hs0 hs1) := by
  have h := relEntropy_drop_plusState_diagState s hs0 hs1
  have hpd : (dephase.toDM (diagState s hs0 hs1)).val.PosDef := by
    rw [dephase_diagState]; exact diagState_posDef s hs0 hs1
  rw [relEntropy_of_posDef _ hpd, relEntropy_of_posDef _ (diagState_posDef s hs0 hs1)]
  exact_mod_cast h

/-- **The strict drop persists under `⊗ β` for every block state `β`** (faithful family,
`EReal` form): `D((Δ ⊗ id)(ρ_r ⊗ β) ‖ (Δ ⊗ id)(diagState s ⊗ β)) < D(ρ_r ⊗ β ‖ diagState s ⊗ β)`,
by ancilla invariance `relEntropy_kron_ancilla`. -/
theorem relEntropy_lt_dephaseKronId_rhoR {blk : Type*} [Fintype blk] [DecidableEq blk]
    (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1)
    (β : DensityMatrix blk) :
    relEntropy ((dephaseKronId blk).toDM ((rhoR r hr0 hr1).kron β))
        ((dephaseKronId blk).toDM ((diagState s hs0 hs1).kron β))
      < relEntropy ((rhoR r hr0 hr1).kron β) ((diagState s hs0 hs1).kron β) := by
  rw [dephaseKronId_toDM_kron, dephaseKronId_toDM_kron, relEntropy_kron_ancilla,
    relEntropy_kron_ancilla]
  exact relEntropy_lt_dephase_rhoR_diagState r hr0 hr1 s hs0 hs1

/-- **The strict drop persists under `⊗ β` for every block state `β`** (pure family, `EReal`
form). -/
theorem relEntropy_lt_dephaseKronId_plusState {blk : Type*} [Fintype blk] [DecidableEq blk]
    (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1) (β : DensityMatrix blk) :
    relEntropy ((dephaseKronId blk).toDM (plusState.kron β))
        ((dephaseKronId blk).toDM ((diagState s hs0 hs1).kron β))
      < relEntropy (plusState.kron β) ((diagState s hs0 hs1).kron β) := by
  rw [dephaseKronId_toDM_kron, dephaseKronId_toDM_kron, relEntropy_kron_ancilla,
    relEntropy_kron_ancilla]
  exact relEntropy_lt_dephase_plusState_diagState s hs0 hs1

/-! ## No recovery, for every block -/

/-- **No Stinespring recovery of a partially dephased faithful state.**
For an arbitrary block `blk` (in particular every tower level `M_{2ⁿ}`) and any block state `β`,
the partial-dephasing channel `Δ ⊗ id_blk` sends the faithful coherent state `ρ_r ⊗ β` to
`(I/2) ⊗ β`, whereas the diagonal reference `diagState s ⊗ β` is a fixed point.  The relative
entropy against `diagState s ⊗ β` strictly drops (`relEntropy_lt_dephaseKronId_rhoR`), so no
Stinespring channel on `M₂ ⊗ M_blk` (any ancilla state `α`, any unitary `U`) inverts the partial
dephasing on `ρ_r ⊗ β` and `diagState s ⊗ β` simultaneously.  (Petz 1986/2003; Ohya–Petz,
*Quantum Entropy and Its Use*, Springer.) -/
theorem no_dilation_recovers_dephaseKronId_rhoR {blk : Type*} [Fintype blk] [DecidableEq blk]
    {e : Type*} [Fintype e] [DecidableEq e]
    (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1)
    (β : DensityMatrix blk) (α : DensityMatrix e) (U : Matrix.unitaryGroup ((Fin 2 × blk) × e) ℂ)
    (hsecρ :
      ((((dephaseKronId blk).toDM ((rhoR r hr0 hr1).kron β)).kron α).conj U).partialTraceRight
        = (rhoR r hr0 hr1).kron β)
    (hsecσ :
      ((((dephaseKronId blk).toDM ((diagState s hs0 hs1).kron β)).kron α).conj U).partialTraceRight
        = (diagState s hs0 hs1).kron β) : False :=
  no_stinespring_section_of_relEntropy_lt (dephaseKronId blk).toDM α U
    ((rhoR r hr0 hr1).kron β) ((diagState s hs0 hs1).kron β) hsecρ hsecσ
    (relEntropy_lt_dephaseKronId_rhoR r hr0 hr1 s hs0 hs1 β)

/-- **No Stinespring recovery of a partially dephased pure state.**  The analogue of
`no_dilation_recovers_dephase_plusState` for the maximally coherent qubit `|+⟩⟨+|` tensored with
an arbitrary block state `β`, for any ancilla state `α` and unitary `U`. -/
theorem no_dilation_recovers_dephaseKronId_plusState {blk : Type*} [Fintype blk] [DecidableEq blk]
    {e : Type*} [Fintype e] [DecidableEq e]
    (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1)
    (β : DensityMatrix blk) (α : DensityMatrix e) (U : Matrix.unitaryGroup ((Fin 2 × blk) × e) ℂ)
    (hsecρ : ((((dephaseKronId blk).toDM (plusState.kron β)).kron α).conj U).partialTraceRight
      = plusState.kron β)
    (hsecσ :
      ((((dephaseKronId blk).toDM ((diagState s hs0 hs1).kron β)).kron α).conj U).partialTraceRight
        = (diagState s hs0 hs1).kron β) : False :=
  no_stinespring_section_of_relEntropy_lt (dephaseKronId blk).toDM α U
    (plusState.kron β) ((diagState s hs0 hs1).kron β) hsecρ hsecσ
    (relEntropy_lt_dephaseKronId_plusState s hs0 hs1 β)

/-- **No quantum channel undoes the dephasing of a faithful coherent qubit** against a faithful
diagonal reference: for every Kraus channel `R` on `M₂`, `R (Δ ρ_r) = ρ_r` and
`R (Δ (diagState s)) = diagState s` cannot both hold. -/
theorem no_channel_recovers_dephase_rhoR (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1) (R : KrausChannel (Fin 2) (Fin 2))
    (hsecρ : R.toDM (dephase.toDM (rhoR r hr0 hr1)) = rhoR r hr0 hr1)
    (hsecσ : R.toDM (dephase.toDM (diagState s hs0 hs1)) = diagState s hs0 hs1) : False :=
  KrausChannel.no_recovery_of_strict_drop dephase.toDM R _ _
    (relEntropy_lt_dephase_rhoR_diagState r hr0 hr1 s hs0 hs1) hsecρ hsecσ

/-- **No quantum channel undoes the dephasing of `|+⟩⟨+|`** against a faithful diagonal
reference: for every Kraus channel `R` on `M₂`, `R (Δ |+⟩⟨+|) = |+⟩⟨+|` and
`R (Δ (diagState s)) = diagState s` cannot both hold. -/
theorem no_channel_recovers_dephase_plusState (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1)
    (R : KrausChannel (Fin 2) (Fin 2))
    (hsecρ : R.toDM (dephase.toDM plusState) = plusState)
    (hsecσ : R.toDM (dephase.toDM (diagState s hs0 hs1)) = diagState s hs0 hs1) : False :=
  KrausChannel.no_recovery_of_strict_drop dephase.toDM R _ _
    (relEntropy_lt_dephase_plusState_diagState s hs0 hs1) hsecρ hsecσ

/-- **The Petz map does not recover the dephased coherent state:**
`P_{diagState s, Δ}(Δ ρ_r) ≠ ρ_r`, since Petz recovery would force equality in the
data-processing inequality, which is strict here. -/
theorem petz_dephase_rhoR_ne (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1) :
    petz (diagState s hs0 hs1) dephase (dephase.toDM (rhoR r hr0 hr1)).val
      ≠ (rhoR r hr0 hr1).val := by
  intro h
  have hpd : (dephase.toDM (diagState s hs0 hs1)).val.PosDef := by
    rw [dephase_diagState]; exact diagState_posDef s hs0 hs1
  have heq := petz_recovery_imp_relEntropy_eq dephase hpd h
  exact absurd heq (relEntropy_lt_dephase_rhoR_diagState r hr0 hr1 s hs0 hs1).ne

/-- **No channel recovers a partially dephased faithful state.**  For an arbitrary block `blk`
and any block state `β`, no CPTP map `R` on `M₂ ⊗ M_blk` (any Kraus channel; this includes every
Stinespring channel) inverts the partial dephasing `Δ ⊗ id` simultaneously on `ρ_r ⊗ β` and on
`diagState s ⊗ β`.  This is the strict drop `relEntropy_lt_dephaseKronId_rhoR` combined with the
general data-processing inequality `KrausChannel.relEntropy_le`. -/
theorem no_channel_recovers_dephaseKronId_rhoR {blk : Type*} [Fintype blk] [DecidableEq blk]
    (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1)
    (β : DensityMatrix blk) (R : KrausChannel (Fin 2 × blk) (Fin 2 × blk))
    (hsecρ : R.toDM ((dephaseKronId blk).toDM ((rhoR r hr0 hr1).kron β)) = (rhoR r hr0 hr1).kron β)
    (hsecσ : R.toDM ((dephaseKronId blk).toDM ((diagState s hs0 hs1).kron β))
      = (diagState s hs0 hs1).kron β) : False :=
  KrausChannel.no_recovery_of_strict_drop (dephaseKronId blk).toDM R _ _
    (relEntropy_lt_dephaseKronId_rhoR r hr0 hr1 s hs0 hs1 β) hsecρ hsecσ

/-- **No channel recovers a partially dephased pure state:** the analogue of
`no_channel_recovers_dephaseKronId_rhoR` for `|+⟩⟨+| ⊗ β`, for every block state `β`. -/
theorem no_channel_recovers_dephaseKronId_plusState {blk : Type*} [Fintype blk] [DecidableEq blk]
    (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1)
    (β : DensityMatrix blk) (R : KrausChannel (Fin 2 × blk) (Fin 2 × blk))
    (hsecρ : R.toDM ((dephaseKronId blk).toDM (plusState.kron β)) = plusState.kron β)
    (hsecσ : R.toDM ((dephaseKronId blk).toDM ((diagState s hs0 hs1).kron β))
      = (diagState s hs0 hs1).kron β) : False :=
  KrausChannel.no_recovery_of_strict_drop (dephaseKronId blk).toDM R _ _
    (relEntropy_lt_dephaseKronId_plusState s hs0 hs1 β) hsecρ hsecσ

end OperatorEntropy
