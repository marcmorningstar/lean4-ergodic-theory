# Declaration renames

Declarations renamed during the definition and statement audit. Statements are unchanged unless
noted; only the names (and, for sections, the section names) differ.

## Part 6a: Cocycle, Ergodic, Lyapunov, TwoSided, MultiplicativeErgodic

| Old name | New name | Note |
|---|---|---|
| `ErgodicTheory.vSlowSingularStep_antitone` | `ErgodicTheory.vSlowSingularStep_mono` | the statement is monotone in the cut |
| `ErgodicTheory.ae_crux` | `ErgodicTheory.ae_inf_eq_bot_of_neg_sum` | a.e. form of `inf_eq_bot_of_neg_sum` |
| `ErgodicTheory.crux_succ` | `ErgodicTheory.Vsucc_inf_Wsidx_eq_bot` | |
| `ErgodicTheory.crux_succ_backward` | `ErgodicTheory.V_inf_Wsidx_succ_eq_bot` | |
| hypothesis `hcrux` / `hcruxx` (`TwoSided/Splitting.lean`, `TwoSided/Transversality.lean`) | `htrans` / `htransx` | |
| `section Crux` (`Lyapunov/ExteriorNorm/Plucker.lean`) | `section SingularValueProduct` | |
| `section Crux` (`Lyapunov/Extensions/Regularity.lean`) | `section GammaKIdentification` | |
| blueprint label `ae_crux` (`twosided.tex`) | `ae_inf_eq_bot_of_neg_sum` | |
| blueprint label `ae_limsup_restricted_backward_le` (`twosided.tex`) | `ae_tendsto_restricted_backward` | label now matches the Lean name; the statement is the convergence |

## Part 6b: Entropy, Krieger, Smooth, MeasureTheory

| Old name | New name | Note |
|---|---|---|
| `ErgodicTheory.Krieger.lintegral_condInfoMaxFun_le_of_layer` | `ErgodicTheory.Krieger.lintegral_condInfoMaxFun_le` | statement changed: the hypothesis `hlayer` (the proved `condInfoMaxFun_layer_le`) is dropped; moved from `Krieger/SMB/Pointwise.lean` to `Krieger/SMB/ChungMaker.lean` |
| `ErgodicTheory.Krieger.capacity_final` | `ErgodicTheory.Krieger.capacity_lt` | |
| `ErgodicTheory.stage_step` | `ErgodicTheory.exists_not_sepFam_famE_succ` | |
| `ErgodicTheory.IsSealed` | `ErgodicTheory.NoContinuousSection` | |
| `ErgodicTheory.isSealed_coanalyticSet` | `ErgodicTheory.coanalyticSet_noContinuousSection` | |
| `section SMBHeadline` (`Krieger/SMB/Pointwise.lean`) | `section PointwiseFromTail` | |
| `section Leaf1`, `section Leaf2`, `section Assembly` (`Krieger/SMB/ChungMaker.lean`) | `section ChungTail`, `section MakerTail`, `section TelescopingLimit` | |
| `section Novikov4711` (`MeasureTheory/CompactSectionProjection.lean`) | `section CompactSectionProjection` | |
| `section SigmaGlue` (`Smooth/RokhlinExpanding.lean`) | `section StrictFutureSigma` | |
| local `hengine` (`Krieger/SMB/Basic.lean`) | `hbound` | |
| blueprint label `thm:dst-headline` (`dst.tex`) | `thm:dst-lyapunov-projector` | |
