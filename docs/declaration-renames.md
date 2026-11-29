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

## Part 6c: Continuous, Livsic, Multifractal, Examples

| Old name | New name | Note |
|---|---|---|
| `ErgodicTheory.ksEntropy_bernConstSuspension_time_one_irrational` | `ErgodicTheory.ksEntropy_bernConstSuspension_time_one` | holds for every roof `r > 0`, not only irrational ones |
| `ErgodicTheory.ksEntropy_bernConstSuspension_time_one` | `ErgodicTheory.ksEntropy_bernConstSuspension_time_one_of_eq_div` | the rational-roof version (`r = a / b`) |
| `ErgodicTheory.ksEntropy_bernConstSuspension_time_one_mul` | `ErgodicTheory.ksEntropy_bernConstSuspension_time_one_mul_of_eq_div` | the rational-roof version; the name `ksEntropy_bernConstSuspension_time_one_mul` now denotes the new statement for every `r > 0` |
| `ErgodicTheory.exponents_const` | `ErgodicTheory.exponents_const_of_symm` | needs `Mᵀ = M` |
| `ErgodicTheory.ae_suspensionMeasure_hasFlowExponent` | `ErgodicTheory.ae_suspensionMeasure_hasFlowExponent_of_measurableSet_image` | takes the measurability of the quotient image as a hypothesis |
| `ErgodicTheory.ae_suspensionMeasure_hasFlowExponent_unconditional` | `ErgodicTheory.ae_suspensionMeasure_hasFlowExponent_of_measurableSet` | takes the measurability of the base exponent set as a hypothesis |
| `ErgodicTheory.Multifractal.ergodic_bernSuspensionFlow_uncond` | `ErgodicTheory.Multifractal.isErgodic_bernSuspensionFlow` | statement restated as `(bernSuspensionFlow ν).IsErgodic` (equivalent) |
| `ErgodicTheory.Multifractal.ergodic_bernSuspensionFlow` | (same name) | statement changed: the hypothesis `hbase : Ergodic biShiftEquiv (bernZ ν)` (the proved `ergodic_biShiftEquiv_bernZ`) is dropped |
| `ErgodicTheory.Multifractal.bernSuspensionWitness` | `ErgodicTheory.Multifractal.bernSuspensionCoordPartition` | |
| `ErgodicTheory.Multifractal.measure_bernSuspensionWitness_cell` | `ErgodicTheory.Multifractal.measure_bernSuspensionCoordPartition_cell` | |
| `ErgodicTheory.Multifractal.measure_bernSuspensionWitness_cell_toReal` | `ErgodicTheory.Multifractal.measure_bernSuspensionCoordPartition_cell_toReal` | |
| `ErgodicTheory.Multifractal.isHeterogeneous_bernSuspensionWitness` | `ErgodicTheory.Multifractal.isHeterogeneous_bernSuspensionCoordPartition` | |
| `ErgodicTheory.Multifractal.partitionFunctionMeasure_bernSuspensionWitness_eq` | `ErgodicTheory.Multifractal.partitionFunctionMeasure_bernSuspensionCoordPartition_eq` | |
| `ErgodicTheory.CatMapToral.livsic_catVarRoofHolderFlow_witness` | `ErgodicTheory.CatMapToral.isHolderFlowCoboundaryVar_zero_catVarRoof` | |
| `ErgodicTheory.CatMapToral.coarseAWPartitionJunk` | `ErgodicTheory.CatMapToral.coarseAWComplPartition` | |
| `ErgodicTheory.CatMapToral.coarseAWPartitionJunk_cells_eq` | `ErgodicTheory.CatMapToral.coarseAWComplPartition_cells_eq` | |
| `ErgodicTheory.CatMapToral.measurableSet_catProj_image_awBox_junk` | `ErgodicTheory.CatMapToral.measurableSet_catProj_image_awBox'` | |
| hypothesis `hwall` (`Examples/CatMap/Entropy/GridPartition.lean`) | `hatom` | |
| `section Crux` (`Livsic/Abstract.lean`) | `section ClosingBound` | |
| `section Sanity` (`Livsic/BiShift/Metric.lean`) | `section MetricInstances` | |
| `section Assembly` (`Livsic/Rigidity/Bounded.lean`) | `section BoundedRigidity` | |
| `section Headline` (`Continuous/Suspension/Exponent/BoundedRoof.lean`) | `section RealTimeExponent` | |
| `section HeadlineTransfer` (`Continuous/Suspension/Disintegration.lean`) | `section ExponentTransfer` | |
| `section HeadlineSection` (`Continuous/Suspension/SectionMeasure.lean`) | `section SectionExponent` | |
| `section Final` (`Continuous/Suspension/Exponent/QuotientFunction.lean`) | `section FlowExponentFunction` | |
| `section Unconditional`, `section Final` (`Continuous/Suspension/Exponent/SpaceLevel.lean`) | `section MeasurableExponentSet`, `section MeasurableCocycle` | |
| `section Assembly` (`Continuous/Suspension/Cocycle/Quotient.lean`) | `section QuotientCocycle` | |
| `section Nlap` (`Continuous/Suspension/Cocycle/LapNorm.lean`) | `section ReturnTimeNorm` | |
| blueprint label `lem:livsic-crux` (`livsic.tex`) | `lem:livsic-closing-bound` | |
| blueprint label `thm:livsic-flow-tier1` (`livsic.tex`) | `thm:livsic-flow-induced-obstruction` | |
