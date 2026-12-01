# Changelog

Release tags follow the Lean toolchain version (`v4.36.0` is the release for Lean 4.36.0 and
Mathlib v4.36.0), as in Mathlib and Batteries. There is no separate package version.

## Unreleased

- **Breaking: total definitions.** `ksEntropySeq`, `ksEntropyPartition`, `ksEntropy`,
  `condKsEntropySeq`, `condKsEntropyPartition`, `condKsEntropy`, `chosenLam`, `exponents`,
  `topExponent`, `botExp`, `sumPosExp`, `sumNonnegExp`, `sumNegExp`, `sumAllExp`, `gammaK` and
  `UnstableJacobianRate` no longer take proofs: write `ksEntropy μ T`, `ksEntropyPartition T P`,
  `condKsEntropy 𝒜 μ T`, `exponents μ T A`, `gammaK μ T A k`, `UnstableJacobianRate μ T χ`.
  `Krieger.StageCapacity` takes `e μ` in place of the measure-preservation proof. Theorems whose
  hypotheses served only to form these terms lose those hypotheses (for example `le_ksEntropy`,
  `sumPosExp_nonneg`, `ksEntropySeq_zero`, `ksEntropySeq_nonneg`, `factor_relative_eq`). New
  lemmas `ksEntropySeq_def`, `condKsEntropySeq_def`, `ksEntropyPartition_eq_lim`,
  `condKsEntropyPartition_eq_lim`. No declaration is removed.
- New `oseledets_filtration_normedSpace` (`ErgodicTheory.Lyapunov.NormedSpace`): the Oseledets
  filtration theorem for cocycles of continuous linear maps on a finite-dimensional real normed
  space; with `clmCocycle`, `toEuclideanMatrix`, `MeasurableSubspace.measurableSet_mem`.
- New `ErgodicTheory.Continuous.AddAction`: `MeasurePreservingFlow.ofAddAction`,
  `ofVAddInvariantMeasure`, `toAddAction` and their compatibility lemmas.
- New `OperatorEntropy.vonNeumannEntropy_eq_trace_cfc`.
- **Breaking: scoped instances.** The instances on Mathlib types (`MeasurableMul₂`/`MeasurableAdd₂`
  and `OpensMeasurableSpace` on matrices, `PolishSpace C(X, X)`,
  `PolishSpace (ProbabilityMeasure X)`, `IsProbabilityMeasure` of Haar measure on `UnitAddCircle`,
  `Fintype (countablePartition α n)`, `IsUltrametricDist` on shift spaces) are now `scoped`; use
  `open scoped ErgodicTheory` (or `ErgodicTheory.Entropy`, `ErgodicTheory.Livsic`) outside the
  namespaces.
- About 250 `omit ... in` lines removed by moving instance arguments from `variable` blocks to
  the declarations that use them.

- New module `ErgodicTheory.Smooth.Pesin.UnstableJacobian`: the unstable-Jacobian growth rate
  `unstableJacobianGrowthRate A T x = limsup (1/n) ∑ᵢ log⁺ σᵢ(A⁽ⁿ⁾(x))`, defined for every
  cocycle; it is a.e. a limit and equals `∑ λᵢ⁺` (`ae_tendsto_sum_posLog_singularValues`,
  `ae_unstableJacobianGrowthRate_eq_sumPosExp`, `integral_unstableJacobianGrowthRate`,
  `sumPosExp_eq_sum_max`). By `unstableJacobianRate_unstableJacobianGrowthRate` the predicate
  `UnstableJacobianRate` has a concrete witness, and
  `pesin_entropy_formula_unstableJacobianGrowthRate` states the integral form of Pesin's formula
  with that integrand instead of an assumed one;
  `pesin_entropy_formula_unstableJacobianGrowthRate_of_ae_eq` is the version for a cocycle equal
  to the derivative a.e. (critical points allowed, so it applies to the Chebyshev maps).
- The docstring of `pesin_entropy_formula_spectral` records that its hypotheses cannot be met for
  `d = 1`; the docstrings of `pesin_entropy_formula` and `UnstableJacobianRate` point to the new
  results.
- Explanatory `--` comments inside proofs are removed (about 3,400 lines); all other docstrings,
  module docstrings and section notes are unchanged. No declaration is removed or renamed.
- The `Build` workflow runs Mathlib's environment linter. Design deviations from Mathlib are listed
  in [docs/mathlib-conventions.md](docs/mathlib-conventions.md).

- Migration of `ErgodicTheory` and `OperatorEntropy` to the Lean module system (Mathlib's file
  layout: `module`, `public import`, `@[expose] public section`); `lake build` no longer warns that
  the files import Mathlib without a `module` header. No declaration is renamed or restated; the
  definitions `cexVec`, `hodgeForm`, `growthSeq`, `Aclm`, `diagMap` and `makerSum`, which occur in
  public statements, are no longer `private`. Details in
  [docs/mathlib-conventions.md](docs/mathlib-conventions.md).

- Statement audit of `OperatorEntropy` and `ErgodicTheory.Quantum` (renames listed in
  [docs/declaration-renames.md](docs/declaration-renames.md), part 6d; module renames
  `AlickiFannes.ReservoirSaturation` → `AlickiFannes.PauliPartition`,
  `AlickiFannes.NonCommutativeCertificate` → `AlickiFannes.NoCommonMasa`,
  `GrowingTower.FaithfulBlocks` → `GrowingTower.BlockPosDef`,
  `GrowingTower.DephasingLift` → `GrowingTower.PartialDephasing`):
  - Lieb's joint convexity for all states: new `relEntropy_mix_le` (`EReal`-valued, no faithfulness
    or support hypotheses), `relEntropyReal_mix_le`, `relEntropyMat_mix_le_of_posDef`,
    `DensityMatrix.SupportLE.mix` (new module `OperatorEntropy.Lieb.JointConvexityStates`);
  - Petz recovery for every state: `petz_recovery` now has no hypothesis on `Λσ` (the faithful
    version is `petz_recovery_of_posDef`); new `petz_recovery_iff_supportLE_and_relEntropy_eq`
    (Petz's theorem for all states) and `DensityMatrix.supportLE_of_petz_eq`;
  - the no-recovery theorems for dephasing no longer assume a faithful ancilla or a faithful block
    state (`no_dilation_recovers_*`, `no_channel_recovers_dephaseKronId_rhoR`,
    `no_channel_recovers_dephaseKronId_rhoPow`); new `no_stinespring_section_of_relEntropy_lt`,
    `no_channel_recovers_dephase_plusState`, `no_channel_recovers_dephaseKronId_plusState` and the
    `EReal` strict drops `relEntropy_lt_dephaseKronId_rhoR`, `relEntropy_lt_dephaseKronId_plusState`;
  - `Lieb.relEntropyMat_eq_relEntropyReal` (was `relEntropyMat_eq_relEntropy`) drops its unused
    faithfulness hypothesis;
  - `Quantum.alfDynamicalEntropyAbelian_eq_ksEntropy`, `ksEntropy_le_alfDynamicalEntropy`,
    `alfDynamicalEntropyAbelianFull_eq_ksEntropy` and `ksEntropy_perm_eq_alfDynamicalEntropy_adPerm`
    drop the full-support hypothesis, via the new `Quantum.ksEntropy_perm_eq_zero`;
  - instance of the Alicki–Fannes theorem for classical systems:
    `Examples.Rokhlin.alfDynamicalEntropyClassical_doublingInterval` (`h_AF = log 2`, new module
    `ErgodicTheory.Examples.Rokhlin.DoublingAlickiFannes`);
  - redundant `[Nonempty ι]` instances dropped from `ae_limsup_div_infoFun_le_log_card`,
    `lintegral_exp_infoFun_sub_log_card_le_one`, the atom-count bounds of `Entropy/Ruelle`,
    `crudeRuelle_le_log_deriv_rate`, `ksEntropyPartition_prod_le` and their callers
    `doublingMap_ksEntropyPartition_le_sumPosExp`, `catTorus_ksEntropyPartition_le_logLambda`.

- Repair of the vacuous `pesin_formula_expanding` (its hypotheses, global differentiability and
  uniform expansion on all of `ℝᵈ` together with an absolutely continuous ergodic invariant
  probability, were jointly unsatisfiable):
  - `pesin_formula_expanding` now assumes a measurable invertible log-integrable matrix field `A`
    representing the derivative on the pieces `ξᵢ ∩ U` of a partition generating mod 0
    (`IsPiecewiseDiffPartition`), expansion `K‖v‖ ≤ ‖A x v‖` only `μ`-a.e., and concludes
    `h_μ(T) = ∑ λᵢ⁺ ∧ ∑ λᵢ⁺ = ∫ log|det A| dμ`; instance: the doubling map `x ↦ 2x mod 1` of
    `[0, 1)` (new module `ErgodicTheory.Examples.Rokhlin.DoublingInterval`,
    `pesin_formula_doublingInterval`, `ksEntropy_doublingInterval`, `h = log 2`);
  - new predicate `IsPiecewiseDiffPartition` (injectivity and derivative within each piece
    `ξᵢ ∩ U`, `U` of full measure) with `IsInjectivityPartition.isPiecewiseDiffPartition`;
  - `ksEntropyPartition_eq_integral_log_abs_det` takes `IsGeneratingMod0` instead of
    `IsGenerating`, an `IsPiecewiseDiffPartition` with derivative field `D` instead of global
    differentiability, and concludes `h(T, ξ) = ∫ log|det D| dμ`; new
    `ksEntropy_eq_integral_log_abs_det`, `condEntropy_comap_eq_integral_log_abs_det_of_piecewise`
    (`condEntropy_comap_eq_integral_log_abs_det` is its differentiable case),
    `condEntropy_strictFuture_eq_comap_of_generatingMod0`,
    `condEntropy_eq_of_le_of_le_eventuallyMeasurableSpace`, `strictFuture_eq_comap_iSup`,
    `det_toEuclideanCLM`; the internal objects `transferDensity`, `branchWeight`, `condProb`,
    `jacLog` and the per-cell lemmas of `Smooth/RokhlinExpanding.lean` take the derivative field
    `D` and the set `U`;
  - `log_le_exponents_of_expanding`, `exponents_pos_of_expanding`,
    `sumPosExp_eq_sumAllExp_of_expanding` and `sumPosExp_eq_integral_log_abs_det_of_expanding` are
    stated for an arbitrary measurable matrix cocycle over an ergodic system, expanding `μ`-a.e.
    (previously: the derivative cocycle of a globally differentiable map, expanding everywhere);
    new `cocycle_expanding_bound_of_forall_iterate`, `ae_forall_iterate_of_ae`;
  - new `Examples.Rokhlin.isGeneratingMod0_of_semiconj` (generation mod 0 along a
    measure-preserving semiconjugacy).

- Statement audit of `Continuous`, `Livsic`, `Multifractal`, `Examples` (renames listed in
  [docs/declaration-renames.md](docs/declaration-renames.md), part 6c; module renames
  `Continuous.Suspension.Exponent.Unconditional` → `…Exponent.SpaceLevel` and
  `Multifractal.Bernoulli.Suspension.MultifractalWitness` → `…Suspension.RenyiDimension`):
  - `Multifractal.ergodic_bernSuspensionFlow` took the proved `ergodic_biShiftEquiv_bernZ` as a
    hypothesis; the hypothesis is dropped, and `ergodic_bernSuspensionFlow_uncond` becomes
    `isErgodic_bernSuspensionFlow : (bernSuspensionFlow ν).IsErgodic`;
  - new `MeasurePreservingFlow.isErgodic_iff_ae_invariant` and
    `IsErgodic.measure_eq_zero_or_compl_of_ae_invariant`: for a jointly measurable flow on an
    s-finite space, `IsErgodic` (tested on strictly invariant sets) is equivalent to the usual
    definition tested on sets invariant mod `μ`;
  - `ksEntropy_bernConstSuspension_time_one_irrational` holds for every roof `r > 0` and is renamed
    `ksEntropy_bernConstSuspension_time_one`; the rational-roof versions get the suffix `_of_eq_div`;
    new `ksEntropy_bernConstSuspension_time_one_mul` for every `r > 0`;
  - `exponents_const` (symmetric generators only) is renamed `exponents_const_of_symm`;
  - docstrings and blueprint record the junk values of `suspensionMeasure` (for `∫ τ = 0`),
    `localDimension`, `renyiRateSup`/`renyiRateInf` (for `q < 0`), and the blueprint no longer
    claims what is not formalised (the bi-Lipschitz comparison of `embDist` with the route gauge,
    the failure of the triangle inequality for `routeDist`, the topology of `embDistVar`,
    non-ergodicity of the time-`1` map for rational roofs other than `1`); the blueprint statements
    of `renyiEntropy` (the `q = 1` branch) and `renyiRateSup_bern` (every `q`) now match the Lean.

- Statement audit of `Entropy`, `Krieger`, `Smooth`, `MeasureTheory` (renames listed in
  [docs/declaration-renames.md](docs/declaration-renames.md), part 6b):
  - `lintegral_condInfoMaxFun_le_of_layer` took the proved layer-cake bound
    `condInfoMaxFun_layer_le` as a hypothesis; it is replaced by `lintegral_condInfoMaxFun_le`
    (Chung's bound `∫ g* ≤ H(P) + 1` with no hypothesis);
  - `IsInjectivityPartition` loses its field `meas` (it repeated `MeasurePartition.measurable`);
    `IsInjectivityPartition.meas` is now a theorem;
  - dropped the instance hypothesis `[Nonempty ι]` (implied by a partition of a probability
    space) from `ae_tendsto_div_infoFun`, `tendsto_integral_abs_div_infoFun_sub`,
    `upperSMBInMeasure_of_ergodic`, `ae_tendsto_div_of_breiman_telescoping`,
    `tendsto_measure_div_gt_of_breiman_telescoping`, `ksEntropyPartition_eq_condEntropy_iSup`,
    `integral_condInfoFun_futureSigma_eq`, `ae_tendsto_birkhoffAverage_condInfoFun_futureSigma` and
    `ae_tendsto_div_infoFun_of_tail`; consequently `[Nonempty (Fin m)]` from every Rokhlin/Pesin
    statement in `ErgodicTheory/Smooth/` (`integral_log_abs_det_le_ksEntropy`,
    `ksEntropyPartition_eq_integral_log_abs_det`, the `pesin_entropy_formula*` family, ...) and
    `[Nonempty α₀]` from the symbolic-dimension theorems of `Multifractal.SymbolicDimension` and
    `Multifractal.Bernoulli.Dimension`; `[StandardBorelSpace (EuclideanSpace ℝ (Fin d))]` from
    `ksEntropyPartition_eq_integral_log_abs_det`; `MeasurePartition.index_nonempty` moved to
    `ErgodicTheory.Entropy.Partition.Basic`;
  - new: `IsFactorMap.measurePreserving` (the target of a factor map is measure preserving, so
    the hypothesis `hS` of `abramov_rokhlin` always holds), `isFactorMap_fst`,
    `derivativeCocycle_id`, `Examples.Chebyshev.integrable_posLog_rnDeriv`;
  - instances: Krieger's theorem for the cat map, a three-cell two-sided generator
    (`CatMapToral.exists_isGeneratingTwoSidedMod0_fin_three`, new module
    `ErgodicTheory.Examples.CatMap.Krieger`); `example`s for the hypotheses of
    `margulisRuelle_sharp`, `abramov_rokhlin`, `sumAllExp_le_ksEntropy_le_sumPosExp` and
    `pesin_entropy_formula_one_dim`;
  - docstrings record the junk values of `entropy`, `infoFun` and `derivativeCocycle`, and the
    use of `CountableEntropy` by the Krieger proof.

- Statement audit of `Cocycle`, `Ergodic`, `Lyapunov`, `TwoSided` (renames listed in
  [docs/declaration-renames.md](docs/declaration-renames.md)):
  - removed the hypothesis `Measurable T` wherever `MeasurePreserving T μ μ` or `Ergodic T μ` is
    also assumed (it is implied), from `condExp_invariants_comp`, `condExp_invariants_comp_self`,
    `ae_tendsto_cdiv`, `ae_limsup_le_liminf_div`, `ae_liminf_ofReal_fdefect_lt_top`,
    `aemeasurable_liminf_ofReal_fdefect`, `ae_liminf_fdefect_lt_top`, `ae_bot_lt_ereal_limsup`,
    `int_limsup_div_integrable_aux`, `integrable_logNorm_cocycle`,
    `integrable_logNorm_inv_cocycle`, `integrable_posLogNorm_cocycle`, `integrable_posLogSprod`,
    `integrable_logSprod`, `bddBelow_logSprod`, `integral_logSprod_subadditive`,
    `gammaKInf_eq_lim`, `tendsto_integral_logSprod`, `tendsto_logNorm_orbit_div_atTop_zero`,
    `tendsto_logNorm_inv_orbit_div_atTop_zero`, `tendsto_logNorm_compound_orbit_div_atTop_zero`,
    `integrable_restLog`, `bddBelow_restLog_means`, `oseledets_filtration_of_slowflag` and
    `oseledets_filtration_of_upper'`;
  - `reverse_graded_overlap_bound`, `vslow_bridge_bound_of_forward_graded` and
    `limsup_le_of_mem_vslow` no longer take Ruelle's cofactor bound as a hypothesis `hrev` (it is
    the proved `RuelleCofactor.entry_reverse_bound_of_orthogonal`); `limsup_le_of_mem_vslow` no
    longer takes the forward overlap hypothesis `hfwd` (satisfied by every pair of orthonormal
    bases) or the bases `b'`, `g`, and its hypothesis `hbridge` and the conclusion of
    `vslow_bridge_bound_of_forward_graded` drop an unused premise;
  - new: `exponents_eq_of_ae_tendsto`, `exponents_eq_iff`, `chosenLam_eq_of_ae_tendsto` (the
    spectrum `exponents` is determined by its defining a.e. limit, independently of the choice in
    its definition) and `cocycle_backwardGen_iterate`.

- Pesin's entropy formula (`ErgodicTheory/Smooth/Pesin/`): the two-sided bound
  `sumAllExp_le_ksEntropy_le_sumPosExp` (`∑ λᵢ ≤ h_μ(T) ≤ ∑ λᵢ⁺` with no sign condition on the
  spectrum), from the new lower bound `sumAllExp_le_ksEntropy_of_ae_eq`; Pesin's formula for a
  spectrum of constant sign (`pesin_entropy_formula_of_sign`), for a nonpositive spectrum
  (`pesin_entropy_formula_of_exponents_nonpos`) and in dimension one with no spectral hypothesis
  (`pesin_entropy_formula_one_dim`); and versions with the spectral hypothesis replaced by
  `⨅ n, (1/(n+1)) ∫ log ‖(A⁽ⁿ⁺¹⁾)⁻¹‖ dμ ≤ 0` (`pesin_entropy_formula_of_iInf_logNorm_inv_nonpos`),
  `∫ log ‖A⁻¹‖ dμ ≤ 0` (`pesin_entropy_formula_of_integral_logNorm_inv_nonpos`) or
  `‖v‖ ≤ ‖DₓT v‖` a.e. (`pesin_entropy_formula_of_noncontracting`). The new statements need only
  `log⁺ ρ ∈ L¹(μ)` for the density (`integrable_log_rnDeriv_of_integrable_posLog`,
  `integral_log_abs_det_le_ksEntropy_of_posLog`). `pesin_entropy_formula_of_ae_eq`,
  `pesin_entropy_formula_spectral` and `pesin_entropy_formula` keep their statements and are now
  corollaries of `pesin_entropy_formula_of_sign`.
- New module `ErgodicTheory.Lyapunov.Extensions.BottomExponent`: the bottom exponent as a pointwise
  limit and as `- ⨅ n, (1/(n+1)) ∫ log ‖(A⁽ⁿ⁺¹⁾)⁻¹‖ dμ` (`tendsto_log_norm_inv_cocycle`,
  `exponents_bot_eq_neg_iInf`), the characterisation `exponents_nonneg_iff_iInf_nonpos` with its
  sufficient conditions, `exponents_nonneg_iff_of_dim_one`, and
  `sumAllExp_eq_sumPosExp_add_sumNegExp`.
- New instances of `pesin_entropy_formula_of_ae_eq`: the Chebyshev polynomials of every degree
  `n ≥ 2` with the arcsine law (`ErgodicTheory.Examples.ChebyshevDegree`, `ksEntropy_chebN`:
  `h = log n`; `chebN 2 = cheb`), and the products `(x, y) ↦ (Tₘ(x), Tₙ(y))` on `ℝ²` with the
  product arcsine law (`ErgodicTheory.Examples.ChebyshevProduct`, `exponents_chebProd`: exponents
  `max (log m) (log n)` and `min (log m) (log n)`; `ksEntropy_chebProd`: `h = log m + log n`), with
  the ergodicity of `(θ₁, θ₂) ↦ (mθ₁, nθ₂)` on the two-torus (`ergodic_torusMul`).
  `Examples.Chebyshev.integrable_log_arcsineDensity` is split out of `integrable_log_rnDeriv`.
- The finite-dimensional quantum layer is now a separate Lean library `OperatorEntropy` in the
  same repository (sources in `OperatorEntropy/`, root module `OperatorEntropy`, a default build
  target with the same lint flags). Declarations `ErgodicTheory.OperatorEntropy.*` are renamed to
  `OperatorEntropy.*` (prefix change only). `OperatorEntropy` does not import `ErgodicTheory`:
  - `ErgodicTheory.rate_to_zero_of_cumulative_bounded` and `ErgodicTheory.sum_negMulLog_le_log_card`,
    used only by the quantum layer, moved to `OperatorEntropy.Analysis.{BoundedRate,NegMulLogBound}`
    as `OperatorEntropy.rate_to_zero_of_cumulative_bounded` and
    `OperatorEntropy.sum_negMulLog_le_log_card`;
  - the three modules that use Kolmogorov–Sinai entropy (`AlickiFannes.AbelianCorner`,
    `AbelianCornerSystem`, `AbelianFekete`) moved to `ErgodicTheory/Quantum/`, and their
    declarations from `ErgodicTheory.OperatorEntropy.AlickiFannes.*` to `ErgodicTheory.Quantum.*`.
    These are the only `ErgodicTheory` modules that import `OperatorEntropy`.

  `make lint` runs the environment linter on both libraries. The module moves are listed in
  [docs/module-renames.md](docs/module-renames.md).
- Alicki–Fannes entropy of classical systems (`ErgodicTheory/Quantum/Classical*.lean`): operational
  partitions of unity of `L^∞(μ)` (`ClassicalOperationalPartition`), their time refinement and
  correlation matrices, the entropy rate `alfEntropyRate`, and the Alicki–Fannes entropies
  `alfDynamicalEntropyClassical` (all partitions of unity) and `alfDynamicalEntropySimple`
  (partitions of unity whose functions take finitely many values). New theorems:
  `ksEntropy_le_alfDynamicalEntropyClassical` (`h_KS ≤ h_AF`) and
  `ksEntropy_eq_alfDynamicalEntropySimple` (`h_KS = h_AF` over simple partitions of unity), with
  `OperatorEntropy.vonNeumannEntropy_le_sum_negMulLog_diag` and
  `OperatorEntropy.vonNeumannEntropy_eq_of_gram` in the new module `OperatorEntropy.GramEntropy`.
- The Alicki–Fannes theorem for classical systems
  (`ErgodicTheory/Quantum/ClassicalUpperBound.lean`): `alfDynamicalEntropyClassical_le_ksEntropy`
  (`h_AF ≤ h_KS` over all bounded measurable partitions of unity), hence `ksEntropy_eq_alfDynamicalEntropyClassical` (`h_KS = h_AF`) and
  `alfDynamicalEntropySimple_eq_alfDynamicalEntropyClassical`. The proof approximates the partition
  of unity by a finite measurable partition on whose cells it is nearly constant, writes the
  correlation matrix as a mixture over the cells of the join, and bounds each cell by induction on
  `n` with subadditivity. New matrix lemmas in `OperatorEntropy.MixtureEntropy`:
  `vonNeumannEntropy_le_mixture` (`S(∑ pₐ σₐ) ≤ H(p) + ∑ pₐ S(σₐ)`),
  `vonNeumannEntropy_le_mixture_of_le` and `vonNeumannEntropy_le_of_re_quadForm` (entropy of a
  nearly pure state). `ClassicalOperationalPartition.star_dotProduct_corr_eq` is now public.
- **Breaking:** `ksEntropy_eq_alfDynamicalEntropy` now states `ksEntropy hT =
  alfDynamicalEntropyClassical μ hT` (all bounded partitions of unity); the equality over simple
  partitions of unity is `ksEntropy_eq_alfDynamicalEntropySimple`. The former statement of that
  name (Kolmogorov–Sinai entropy of a permutation of `Fin d` equals the Alicki–Fannes entropy of
  `Ad P_σ`, both sides `0`) is kept as
  `ErgodicTheory.Quantum.ksEntropy_perm_eq_alfDynamicalEntropy_adPerm`.
- Removed every `unusedArguments` finding of Mathlib's environment linter (79 before, plus the
  findings they uncovered): unused instance arguments such as `[NeZero d]`,
  `[IsProbabilityMeasure μ]`, `[IsFiniteMeasure μ]`, `[SFinite μ]` and `[Fintype n]` were dropped,
  so statements only become more general. `suspensionBaseProj_eq_fst_comp_unitEquiv` lost its
  unused explicit measure argument `ν`. `lake exe runLinter ErgodicTheory` now reports nothing.
- `Makefile` targets `build`, `test`, `lint`, `blueprint`, `checkdecls`, `clean` and `help`.
- Reorganised the file layout: modules are grouped into topic subdirectories
  (`Continuous/Suspension/`, `Examples/CatMap/`, `Entropy/{Partition,Conditional,KolmogorovSinai,
  Relative,Product}/`, `Krieger/{Tower,SMB,Coding}/`, `Livsic/{BiShift,Rigidity,Flow}/`,
  `Lyapunov/Singular/` (absorbing the former top-level `Singular/`), `Multifractal/{Bernoulli,Renyi,
  Flow}/`, `OperatorEntropy/{DataProcessing,Petz}/`, ...), prefixes repeated by the directory were
  dropped, and 90 modules whose names recorded a stage of the work (`...Final`, `...2`, `...Glue`,
  `...Seal`, `...Core`, `...StepProof`, `...Assembly`, ...) were renamed after their content. Three
  pairs of small fragments were merged, so there are 442 modules instead of 445. No declaration or
  namespace changed; downstream code only needs new `import` lines. Selected renames:

  | Old module | New module |
  |---|---|
  | `Continuous.SuspensionFlowExponentValue` + `...Final` | `Continuous.Suspension.Exponent.Unconditional` |
  | `Lyapunov.Extensions.SingularRankMeasurable2` + `SingularRankMinor` | `Lyapunov.Singular.Rank.Minor` |
  | `Entropy.LowerBoundGlue` | `Entropy.KolmogorovSinai.AtomDecayLowerBound` |
  | `OperatorEntropy.QuantumSeal` | `OperatorEntropy.DephasingNoRecovery` |
  | `Krieger.CodingStepProof` | `Krieger.FiniteGenerator` |
  | `TwoSided.SplittingAssembly` | `TwoSided.Splitting` |
  | `Examples.CatMapMixing` | `Examples.CatMap.Mixing` |

  The full old → new mapping (274 modules) is in [docs/module-renames.md](docs/module-renames.md).

## `v4.36.0`

Many statements changed incompatibly: hypotheses were removed, conditional theorems were replaced
by unconditional ones, and several declarations were renamed or deleted. Changes relative to
the last release before toolchain-version tags (then called 1.2.0):

### Toolchain

- Lean and Mathlib bumped to `v4.36.0`.
- Finite-dimensional quantum additions made before the main rework: reservoir saturation of the
  correlation entropy (Pauli partition), the growing qubit tower, the directed-local quantum
  Bernoulli shift and the finite modular automorphism group.

### Theorems proved or strengthened

- **Krieger's finite generator theorem** (`Krieger.krieger_finite_generator`) is now
  unconditional: the former `KriegerCodingData` hypothesis (constructible from the conclusion) is
  gone; the coding step is proved (`krieger_coding_step`, `krieger_stage_lemma`). Stated on a
  standard Borel space with `h(e) < log k` in `EReal`. New: ergodic automorphisms of non-atomic
  spaces are aperiodic (`krieger_finite_generator_of_nullSingleton`).
- **Margulis–Ruelle inequality** (`margulisRuelle_sharp`): the old statement carried an
  unsatisfiable hypothesis and was vacuous; it is now proved for `C¹` maps of `ℝᵈ` and ergodic
  measures with compact support (transition counts, dyadic grids, local volume count).
- **Pesin formula**: new `pesin_entropy_formula_of_ae_eq` for cocycles agreeing with `DT` a.e.
  (critical points on a null set allowed; `log|det DT|` integrability derived). New instance:
  the Chebyshev map, `Examples.Chebyshev.pesin_formula_cheb`, `ksEntropy_cheb` (`h = log 2`).
  `pesin_formula_doublingMap` is stated for the derivative cocycle of the lift.
- **Shannon–McMillan–Breiman**: `Krieger.ae_tendsto_div_infoFun` is the unconditional pointwise
  theorem; new `L¹` version `tendsto_integral_abs_div_infoFun_sub`.
- **Kolmogorov–Sinai generator theorems mod 0** (`ksEntropy_eq_ksEntropyPartition_of_generatingMod0`,
  two-sided `ksEntropy_eq_ksEntropyPartition_of_isGeneratingTwoSidedMod0`); entropy of Krieger's
  generator.
- **Abramov–Rokhlin** (`Entropy.abramov_rokhlin`): no generator hypotheses; any factor map from a
  standard Borel system onto a countably generated one.
- **Kingman / Furstenberg–Kesten**: the limit is identified (`tendsto_kingman_ergodic_iInf`,
  `furstenbergKesten_norm_eq_iInf`, `furstenbergKesten_norm_inv_eq_iInf`); `EReal` versions
  without lower bounds (`tendsto_kingman_ergodic_ereal`, `furstenbergKesten_top_ereal`).
- **Singular cocycles**: the one-sided Oseledets theorem without invertibility
  (`oseledets_filtration_singular`), per-index exponents and inverse-free band-projector
  convergence; `forwardSingularExponent` is the genuine `EReal` exponent (no `log⁺` clamp);
  `measurable_orthProjMatrix_lambdaSublevel` needs only measurability of `A` and `T`. Example
  `diag(1/2, 0)`.
- **Two-sided MET**: sub-exponential angles (`oseledets_splitting_angle`).
- **Flow MET**: `oseledets_flow` now assumes ergodicity of the flow (Pugh–Shub argument:
  all but countably many time-`t` maps are ergodic, on countably generated spaces) and gives
  equivariance at every point and time; the old time-one statement is `oseledets_flow_timeOne`;
  new `oseledets_flow_of_ergodic_time`, `oseledets_flow_of_ergodic_time_everywhere`. The cat-map
  suspension flow instantiates it.
- **Livšic**: measurable and continuous Livšic theorems for constant-roof suspension flows;
  Hölder flow Livšic without the redundant boundedness/integrability hypotheses; two-sided
  measurable Livšic (`Livsic.livsic_measurable_rigidity_biShift`) and Katok–Hasselblatt 19.2.4
  for one- and two-sided Bernoulli shifts; `catTorus_eigenfunction_ae_zero` with an a.e.
  eigen-equation.
- **Multifractal**: Hausdorff dimension of a measure (`measureDimH`, `measureLowerDimH`);
  `measureDimH_bern_eq_Hnu_div_log_two` for every probability vector; Rényi entropy at `q = 1`
  is the Shannon entropy.
- **Quantum layer**: `relEntropy` is `EReal`-valued (`⊤` outside the support condition; the
  spectral formula is `relEntropyReal`); `KrausChannel` allows rectangular Kraus operators
  `M_n → M_m`; the data-processing inequality for every channel and all states
  (`KrausChannel.relEntropy_le`); Petz's theorem in both directions under the support condition
  only (`petz_recovery_iff`; the faithful variant is `petz_recovery_iff_of_faithful`), with the
  Petz map defined through the generalised inverse; no-recovery statements against every channel;
  the mean entropy of the quantum Bernoulli shift.
- Unused hypotheses were removed from many theorems (Kingman, Krieger towers, suspensions,
  Hölder Livšic, the dimension-zero MET cases, top-gap envelope, Rokhlin, and others).

### Renamed

- `OperatorEntropy/CNT/` → `OperatorEntropy/AlickiFannes/`, namespace `CNT` → `AlickiFannes`,
  `cnt*` → `alf*` (e.g. `cntDynamicalEntropy_eq_zero` → `alfDynamicalEntropy_eq_zero`,
  `ksEntropy_eq_cntDynamicalEntropy` → `ksEntropy_eq_alfDynamicalEntropy`). The construction is
  the Alicki–Fannes one; the dynamics is Mathlib's `StarAlgHom`.
- `ae_tendsto_div_infoFun` (parametrised variant) → `ae_tendsto_div_of_breiman_telescoping`.
- `abramovRokhlin_partition_of_W3` → `abramovRokhlin_partition_of_tendsto_condCellSeq`.
- `step0_unitary` → `dilation_unitaryConj_spec`.
- Files: `Entropy/Fekete` → `PullbackPartition`, `Subadditive` → `PreimageInvariance`,
  `Subadditive2` → `JoinSubadditive`, `TwoSided/KingmanMeans` → `Ergodic/Kingman/Limit`;
  in `OperatorEntropy/Lieb/`: `Step0Dilation` → `MixedAncillaDilation`, `DilationProto` →
  `UnitaryCompletion`, `PetzSufficiencyB` → `ResolventSpan`, `RigidityTail` →
  `IsometryRigidity`, `ContractionRigiditySkeleton` → `ContractionRigidity`, `PetzEqualityM3sc`
  → `PetzEqualityKernel`, `PetzEqualityRecovery28` → `PetzEqualityMixedAncilla`.
- Declarations moved out of Mathlib root namespaces into `ErgodicTheory` (`compactCap`,
  `IsChoquetCapacity`, pushforward-continuity and covering lemmas); `AnalyticSet.{inter,union,prod}'`
  lost their primes.

### Removed

- The conditional Krieger infrastructure (`KriegerCodingData`, `AlignedTowerCastle`,
  `BracketedTowerSystem`, `StageInput`, `RefiningTowerCode`, `ColumnLayoutData`,
  `ColumnCodeData`, sentinel prefix codes) and the countable-generator layer
  (`KeaneSerafin*`, `exists_countable_twoSided_generator*`).
- `MargulisRuelleAbstract` and the conditional Margulis–Ruelle wrappers
  (`margulisRuelle_le_sumPosExp`, `margulisRuelle_sharp_of_atomVolProd`, …).
- `abramov_rokhlin_of_W3`, `abramov_rokhlin_of_generator` (superseded by the unconditional
  theorem).
- Singular-cocycle wrappers that took their conclusions' key steps as hypotheses
  (`SingularSlowSpaceUnconditional`, `SingularBandConverge`, `SingularLambdaBarMeasurable`,
  `SingularStratumExponent`, the clamped-exponent files `SingularExponentGenLog`,
  `SingularPerDirectionExponent`, `SingularDetGrowth`), and the gated graph theorem.
- The local maximal ergodic theorem and Birkhoff-sum API (`maxBirkhoff`, `measurable_birkhoffSum`,
  `integrable_birkhoffSum`, `birkhoffSum_congr_ae`, …), replaced by Mathlib's.
- The closed-fact bundles `QuantumBernoulliShift`, `GrowingQuantumWorld` (`_exists`), replaced by
  data-carrying structures with theorems; `UnitalStarEndo`.
- `specList_eq_expEnum_of_subsets_standing` and other restatements padded with unused hypotheses.

### Documentation and tooling

- README rewritten (AI-authorship statement, hypotheses of the main results, scope and
  limitations); `CITATION.cff`; bibliography wired into the blueprint.
- Project-history jargon removed from docstrings; most `maxHeartbeats` bumps and linter disables
  removed (7 bumps remain, each justified).
- CI runs `lake build` (including the axiom audit) and `checkdecls` on pushes and pull requests.

## Before toolchain-version tags (1.2.0, 1.1.0, 1.0.0)

Earlier releases under semantic version numbers, built against older toolchains; their tags were retired when the
repository adopted toolchain-version tags.
