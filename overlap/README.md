# Files that share a lot with their originals

Every chat updates its own files here. Numbers: `python3 -I overlap/analyse.py [prefix] [--decls]` (text comparison, compiles nothing).
Last full count: 2 January 2027, 146 files (after T2).

**Two tests**
- **Identical lines:** share of code lines that also occur in the original. Re-wrapping a line hides a copy from this test.
- **Near-copied proofs:** theorem and lemma proofs of 40+ tokens that are at least 80% similar to a proof in the original file, compared word by word with line breaks ignored. Renamed theorems are caught too. This is the number that matters.

The count is **127 near-copied proofs in 49 files**. The line test misses 96 of them, in 45 files. Another 83 definitions in 50 files are near-copies; the script reports them separately (`defs`), because shared definitions are often kept on purpose so that later files still fit.

**How to read the reasons**
- **Statements:** the overlap is theorem statements, names and definitions, kept on purpose so other files still fit. Harmless.
- **Forced:** there is only one sensible way to prove it. Write this only after trying another argument.
- **Copied:** the proof was taken over with little change and needs a redo.

## Near-copied proofs (the list for T3)

All of these count as **copied** until someone redoes them or marks them forced. They were flagged by the script; only a few were read side by side. Sorted by the amount of copied proof. In brackets: tokens, similarity.

| File | Identical lines | Near-copied proofs | Notes |
|---|---|---|---|
| Lib/General/Analysis/HolomorphicIntegrals | 40% | 10: `DiscreteSeries.IsAnalyticFamily.analyticAt_integral` (51, 82%), `integral_cauchyKernel_circleMap` (154, 94%), `DiscreteSeries.IsAnalyticFamily.of_analyticAt` (142, 84%), `analyticAt_of_eventually_differentiableAt` (179, 84%), `hasFDerivAt_mvPolynomial_eval` (63, 86%), `New.eq_fderiv_of_double` (178, 100%), `New.norm_sub_le_of_holomorphic_bdd` (80, 81%), `New.aestronglyMeasurable_clm_of_apply` (123, 96%), `New.eventually_differentiableAt_integral` (361, 80%), `New.norm_det_star_mul_self_add_vecMulVec` (135, 91%) | The most near-copied proofs after Adeles/Basic, and longer ones. |
| New/Reduction/OneSidedBound | 29% | 4: `eventually_exists_data_scales` (201, 91%), `eventually_abs_primeRemainder_exp_le` (354, 94%), `eventually_primeRemainder_natCast_le` (378, 85%), `grh` (291, 93%) | Includes the proof of `grh` itself. Not listed before. |
| Lib/Analytic/DirichletTheta | 32% | 4: `cpow_smul_thetaSeries` (57, 91%), `exists_pos_le_norm_gaussianMellin` (53, 96%), `gaussianTheta_poisson_summation` (403, 96%), `integral_norm_thetaSeries_div` (446, 94%) | Listed here before with 0 copied proofs; that was wrong. The Poisson step `poisson_summation_gaussianMonomial` is redone (T2): it now comes from the Gaussian summation theorem in Lib/General/Analysis/GaussianSummation, the odd case by differentiating in the shift. The four above still follow the original and are T3 work. |
| New/Reduction/Data/Existence | 46% | 6: `exists_three_term_free` (444, 98%), `modEq_orderOf_of_div_pow_eq` (90, 100%), `exists_isLeast_pow` (157, 81%), `log_floor_exp_mem_Icc` (71, 89%), `exists_isLeast_dvd_and_exp_lt` (200, 97%), `eventually_exists_data` (231, 94%) | The search for the primes and scales is the original's. 16 sorries besides. |
| New/Reduction/MainInequality | 48% | 1: `star_inequality` (829, 96%) | `star_inequality` keeps the original's steps. The Gram determinant lemmas around it are new. |
| New/Reduction/PrimeSums | 27% | 7: `sum_aPlaces_primeSum` (80, 92%), `sum_log_weight` (52, 88%), `card_aPlaces_mul_mainPrimeSum` (44, 91%), `lambdaKResidueClass_mul_posPart_le_ite` (144, 82%), `primeSum_le` (157, 90%), `jetSize_mem_Icc` (140, 90%), `directionAmount_mem_Icc` (154, 96%) | Half of its proofs of 3+ lines. Not listed before. |
| Lib/Adelic/Adeles/Basic | 45% | 12: `locMap_algebraMap` (99, 100%), `HasPrimitiveRoot5040.exists_mul_self_eq_neg_one_and_mul_star_eq_two` (44, 100%), `valuation_star` (60, 100%), `isCompact_Ô` (59, 100%), `isOpen_Ô` (40, 100%), `continuous_singleAdele` (69, 100%), `algebraMap_mem_Ô` (50, 100%), `exists_forall_sub_mem_asIdeal_pow` (74, 84%), `FinPlace.comap_surjective` (46, 100%), `FinPlace.exists_gal_comap_eq` (57, 100%), `below_star` (41, 100%), `continuous_adeleCombination` (52, 100%) | All are short (40 to 99 tokens); its agent calls them forced, not yet checked one by one. Mathlib's adele types are kept on purpose because 680 files use them. Low priority. |
| New/Reduction/Data/FieldsAndPlaces | 49% | 6: `dvd_d_add_one_div_four_of_dvd_q₁` (119, 100%), `q₁_mul_d_dvd_q₂` (145, 89%), `placeOfInt_pow` (54, 100%), `placeMulEquiv_placeOfInt` (67, 95%), `d_pow_ne_neg_one` (169, 98%), `placeClass_placeOfInt_eq_neg_one_iff` (111, 98%) | The elementary congruence lemmas are the original's. The field and place models are new, with 26 sorries. |
| Lib/Analytic/Primes | 54% | 5: `hasSum_residueClass_one` (182, 99%), `norm_term_le_exp_mul` (82, 91%), `summable_vonMangoldt_not_prime` (91, 98%), `exists_shift_le_re_exponent` (207, 91%), `analyticOnNhd_sub_mul_sum_term` (101, 100%) | Skeleton with 7 sorries, and the finished lemmas around them are copied. T4 should redo both together. |
| New/Reduction/Lattices/Heights | 39% | 3: `rpow_mul` (165, 100%), `prod` (61, 92%), `nonneg_of_one` (384, 82%) |  |
| New/Reduction/Lattices/TwistedLattice | 40% | 4: `Carries.fromBlocks` (62, 86%), `IndexLe.sumElim` (111, 80%), `indexLe_card_mul` (263, 91%), `heightLe_pow_mul_det_gram` (93, 85%) |  |
| New/Reduction/Lattices/Colength | 33% | 3: `ColengthDvd.of_det_dvd` (330, 88%), `colengthDvd_top_smul_top` (40, 100%), `colengthDvd_sup_span` (112, 81%) |  |
| Lib/Analytic/QuadraticTwist | 43% | 2: `norm_gaussianMellin_mul_LFunction_le` (252, 81%), `eventually_rpow_lt_thetaTailIntegral` (213, 86%) | Skeleton with 30 sorries; two finished estimates are copied. |
| Lib/General/Algebra/FittingIdealsAndLengths | 35% | 3: `relLength_add_length_inf` (56, 86%), `mem_of_forall_form_eq_zero` (121, 80%), `fittingIdeal.exists_addVal_le_relLength` (279, 81%) |  |
| Lib/General/NumberTheory/GaussValuation | 44% | 3: `gaussVal_eq_add_sum_roots` (51, 100%), `ellVal_eval_eq_add_sum_roots` (61, 100%), `exists_one_add_pow_eq` (341, 83%) | Root sums and the residue field follow the original. The Newton polygon part is new. |
| Lib/General/Algebra/SeriesCongruences | 36% | 6: `exists_eq_pow_add_pow_of_coeff_mul_ne_zero` (119, 91%), `coeff_primePowerSeries_odd_mul_even` (73, 84%), `hasSum_primePowerSeries_odd_mul_even` (89, 100%), `C_dvd_iff_forall_dvd_coeff` (58, 83%), `C_dvd_iff_dvd_coeff` (40, 100%), `dvd_sub_smul_of_dvd_sub` (44, 95%) |  |
| Lib/General/LinearAlgebra/Eigenvalues | 20% | 3: `exists_eigenvector_mem_range_of_commute` (109, 86%), `trace_restrict_iInf_maxGenEigenspace_ne_zero` (128, 93%), `exists_eigenvector_and_forall_eigenvalue_eq` (65, 100%) |  |
| New/Spanning/MainTerm/SieveSystem | 36% | 3: `posSemidef_prod_mul` (40, 96%), `SieveSystem.integrable_and_integral_sum_update` (134, 100%), `SieveSystem.sum_nonneg_and_lowerSemicontinuousAt` (106, 100%) |  |
| Lib/Analytic/EntireLFunction | 30% | 2: `quadTwist_ne_one` (138, 84%), `LSeriesHasSum_mul_vonMangoldt` (120, 84%) |  |
| Lib/General/Algebra/SeriesBounds | 20% | 4: `logOf_expSubst` (73, 85%), `norm_coeff_expSubst_le_one` (89, 90%), `norm_coeff_pow_le_of_lt` (43, 100%), `norm_coeff_subst_le_of_lt` (44, 100%) |  |
| Lib/General/Algebra/ResidueSums | 27% | 2: `derivative_nodal_sign_of_strictAnti` (119, 93%), `derivative_nodal_sign_of_strictMono` (126, 94%) |  |
| Lib/General/LinearAlgebra/TensorChains | 37% | 1: `pure_sum` (235, 98%) |  |
| Lib/Shimura/ComplexTheta/AppellHumbertData | 23% | 2: `IsAppellHumbert.thetaShift_mem` (151, 86%), `IsAppellHumbert.isCompact_range_norm_thetaShift` (82, 88%) |  |
| Lib/General/Algebra/LevelModulus | 12% | 1: `GaloisRep.eval₂_prod_eq_zero_of_mul_pow` (200, 93%) |  |
| Lib/GLn/SchurModule/SchurMatrix | 21% | 2: `sum_schur_smul_nablaBasis` (86, 86%), `tableau_col_injective` (104, 80%) |  |
| Lib/General/Algebra/LongExactSequences | 42% | 2: `allBijective_iff_forall_bijectiveUpTo` (68, 97%), `exists_preimage_mod_f` (113, 85%) |  |
| Lib/Shimura/ComplexTheta/DimensionFormula | 21% | 2: `IsAppellHumbert.finite_thetaSpace` (91, 85%), `New.ThetaTori.eq_zero_of_differentiable_of_mul_eq_zero` (89, 85%) |  |
| Lib/General/Analysis/MeanValueAndTaylor | 40% | 2: `taylorAtZero_comp_mul` (96, 80%), `contDiff_matrix_exp` (81, 100%) |  |
| New/Reduction/Data/Sizes | 29% | 2: `m_sq_mem_Icc` (99, 83%), `m_pow_le_two_pow_l₀` (54, 96%) |  |
| Lib/Analytic/PrimeNumberTheorem/Tauberian | 3% | 1: `eventually_log_pow_le_and_pow_le_exp_sqrt` (149, 82%) |  |
| Lib/Adelic/QuotientMeasure/UnfoldingInStages | 36% | 1: `New.integral_quotMeasure_eq_integral_cosetMeasure` (132, 100%) | The one proof is the original's word for word. It was called forced setup before; not yet rechecked. |
| Lib/Adelic/Hecke/ClassSums | 20% | 1: `HasFiniteType.of_le` (79, 89%) |  |
| Lib/General/Measure/IntegralOperators | 26% | 1: `New.isCocompact_prod` (77, 82%) |  |
| Lib/Adelic/Adeles/StrongApproximation | 26% | 1: `eq_zero_of_forall_stdAddChar_eq_one` (74, 80%) |  |
| Lib/General/Topology | 18% | 1: `MonoidHom.IsGeneratorModKer.exists_mul_eq` (73, 80%) |  |
| Lib/Cohomology/Etale/BijectiveComparisons | 18% | 1: `HasUniversalPoints.isCohomEquiv_incl_iff` (68, 81%) |  |
| Lib/DiscreteSeries/Holomorphic/HighestVectorExtension | 16% | 1: `kTypeNormSq_pos` (58, 91%) |  |
| Lib/General/Groups/CharacterTheory | 22% | 1: `IsClassFunction.mem_virtualChars` (56, 94%) |  |
| Lib/Cyclotomic/Voronoi | 19% | 1: `sum_range_mul_eq_sum_sum` (52, 86%) |  |
| Lib/General/Groups/ProfiniteCharacters | 22% | 1: `expUnit_eq_one_iff` (49, 84%) |  |
| Lib/General/LinearAlgebra/PartnerAlgebra | 35% | 1: `isPrimitiveMatrix_firstCols` (49, 93%) |  |
| Lib/Adelic/Witt/WittTheorem | 29% | 1: `exists_orthonormal_frame_Ô` (48, 91%) | One short step that only unpacks the theorem before it. |
| Lib/General/Algebra/CartanMap | 9% | 1: `TrivialOn.conj_apply_eq_of_mk_eq` (48, 91%) |  |
| Lib/General/Algebra/PerfectAlgebras | 46% | 1: `perfectRing_of_pow_surjective` (47, 80%) | Weak file besides: most results are only stated (14 sorries). |
| Lib/General/Algebra/AbsIntegrallyClosed | 50% | 1: `exists_root_of_coeffs_subset_range` (43, 95%) |  |
| Lib/General/NumberTheory/PadicLimitsValuation | 26% | 1: `Selmer.dvd_iff_ellVal_le` (42, 100%) |  |
| Lib/Adelic/QuotientMeasure/IwasawaUnfolding | 37% | 1: `New.lintegral_tsum_enorm_block` (41, 87%) |  |
| Lib/CM/Sigma/ThetaSections | 16% | 1: `sigma_add_two_t` (94, 80%) | One eight-line evaluation of the sign and exponent at the period 2t; probably forced, not yet tried another way. |
| Lib/ClassField/GaloisCohomology/KummerCyclicClasses | 12% | 1: `QZChar.cyclicClass_spec` (239, 94%) | The summary theorem, which only combines the lemmas before it. Those lemmas are new. |

## Many shared lines, but no near-copied proofs

Files with 35% or more identical lines. No redo needed.

| File | Identical lines | Why |
|---|---|---|
| Lib/Speed | 100% | Compiler settings, no mathematics. |
| Statements | 100% | The target theorem. It must not change. |
| Lib/GaloisRep/BaseChange/Defs | 66% | **Statements**: a 200-line file that is nearly all definitions (twisted norm, tameness, matching pairs). The few short proofs are new. |
| Lib/General/NumberTheory/CoefficientInclusion | 51% | **Statements, forced.** 58 lines of mostly one-line facts. |
| Lib/ClassField/GaloisCohomology/ContinuousCocycles | 50% | **Statements**: explicit cochains were already the original's model, so definitions and statements are kept. The flagged items are definitions. |
| Lib/ClassField/Places/GaloisDefs | 47% | **Statements**: a file of definitions. |
| New/Reduction/Data/AdmissibleData | 47% | **Statements.** Mostly the definition of the data and its derived numbers, whose names must stay. |
| Lib/Adelic/Unitary/Defs | 45% | **Statements**: mostly definitions that 660 later files use. |
| Lib/General/Groups/CongruenceSubgroups | 42% | **Statements** and instance declarations. |
| Lib/Base | 40% | **Statements.** One small lemma; its proof is new. |
| Lib/GLn/SchurModule/Basic | 40% | **Statements**: definitions and lemma statements kept so that 387 later files still fit. The two flagged items are definitions. |
| Lib/GLn/SchurModule/TensorModel | 40% | **Statements**; no proof is the original's. |
| Lib/Adelic/Adeles/AdditiveCharacter | 38% | **Statements**; a few forced one-line steps. |
| Lib/General/Groups/BesselGroups | 37% | **Forced.** 28 one-line facts about block matrices. |
| Lib/General/Measure/IdempotentKernel | 37% | **Statements.** |
| Lib/General/LinearAlgebra/IdempotentRadical | 35% | **Statements.** |

## Fixed by a redo
Zeros/Criterion 100% → 1%, Zeros/PrimeError 86% → 14%, Zeros/PrimeNumberTheorem 85% → 11%, ShortAndEnough 69% → 24%,
AdicCompletion 68% → 27%, IntegralPowerSeries 76% → 32%, SeriesBounds 66% → 20%, SeriesCongruences 68% → 36%,
BlockFittingBound 68% → 24%, MultivariatePolynomials 59% → 13%,
DirichletTheta 57% → 32% by lines (but 4 near-copied proofs remain, see above), EntireLFunction 52% → 31%. Cause in all twelve: **copied**. The files were already
concrete, and the chunks were large.
