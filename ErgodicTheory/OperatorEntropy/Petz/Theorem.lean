/-
Copyright (c) 2026 Marcel Morgenstern. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcel Morgenstern
-/
import ErgodicTheory.OperatorEntropy.DataProcessing.Channels
import ErgodicTheory.OperatorEntropy.Petz.KrausSufficiency

/-!
# Petz's theorem for quantum channels `M_n → M_m`

For a quantum channel `Λ : M_n → M_m` in Kraus form (`KrausChannel n m`, input and output
dimensions may differ) the data-processing inequality `D(Λρ‖Λσ) ≤ D(ρ‖σ)` holds for all states
(`KrausChannel.relEntropy_le`).  Petz's theorem characterises the equality case through the Petz
recovery map `P_{σ,Λ}(X) = σ^{1/2} Λ†((Λσ)^{-1/2} X (Λσ)^{-1/2}) σ^{1/2}`:

* `petz_recovery_imp_relEntropy_eq` (`⟸`): if `P_{σ,Λ}(Λρ) = ρ` then `D(Λρ‖Λσ) = D(ρ‖σ)`, for
  **all** states `ρ, σ` with `Λσ` faithful (needed to define the Petz map);
* `Lieb.petz_equality_recovery_general` (`⟹`): if `D(Λρ‖Λσ) = D(ρ‖σ)` then `P_{σ,Λ}(Λρ) = ρ`,
  under the hypothesis that `ρ, σ, Λρ, Λσ` are all faithful.

`petz_recovery_iff_of_faithful` combines the two; the general statement under the support
condition only is `petz_recovery_iff` (`OperatorEntropy/Petz/Compression.lean`).
`OperatorEntropy/Petz/Support.lean` removes the hypotheses on `ρ` and
`Λρ` (`petz_recovery_iff_of_faithful_ref`), and `OperatorEntropy/Petz/Compression.lean` removes the
remaining ones by compression to supports (`petz_recovery_iff`: only `ρ.SupportLE σ`).
-/

open scoped ComplexOrder

noncomputable section

namespace ErgodicTheory.OperatorEntropy

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- **Petz's theorem** (faithful case) for a channel `Λ : M_n → M_m`: the Petz map recovers `ρ`
from `Λρ` if and only if the data-processing inequality is saturated, `D(Λρ‖Λσ) = D(ρ‖σ)`. -/
theorem petz_recovery_iff_of_faithful (Λ : KrausChannel n m) {ρ σ : DensityMatrix n}
    (hρ : ρ.val.PosDef) (hσ : σ.val.PosDef)
    (hΛρ : (Λ.toDM ρ).val.PosDef) (hΛσ : (Λ.toDM σ).val.PosDef) :
    petz σ Λ (Λ.toDM ρ).val = ρ.val ↔ relEntropy (Λ.toDM ρ) (Λ.toDM σ) = relEntropy ρ σ := by
  refine ⟨petz_recovery_imp_relEntropy_eq Λ hΛσ, fun h => ?_⟩
  rw [relEntropy_of_posDef _ hΛσ, relEntropy_of_posDef _ hσ, EReal.coe_eq_coe_iff] at h
  exact Lieb.petz_equality_recovery_general Λ ρ σ hρ hσ hΛρ hΛσ h.symm

end ErgodicTheory.OperatorEntropy
