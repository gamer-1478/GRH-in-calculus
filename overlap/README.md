# Files that share a lot with their originals

Every chat updates the rows of its own files. Numbers: `python3 -I overlap/analyse.py [prefix] [--decls]` (text comparison, compiles nothing).
A file is listed here if 35% or more of its code lines also occur in the original, or if proofs were copied.

**How to read the reasons**
- **Statements:** the overlap is theorem statements, names and definitions, kept on purpose so other files still fit. Harmless.
- **Forced:** short or standard steps with essentially one way to write them.
- **Copied:** proofs taken over with little change. This is the agent cutting corners, and the file needs a redo.
- **Same argument:** new text, but the original's line of reasoning.

"Copied proofs" counts proofs of 3+ lines where at least 80% of the lines are the original's. This line count misses copies whose lines were re-wrapped; see the token check at the end.

## Needs a redo
| File | Identical lines | Copied proofs | Why |
|---|---|---|---|
| New/Reduction/Data/FieldsAndPlaces | 49% | 8 of 14 | **Copied** for the elementary congruence lemmas (divisibility, `placeOfInt`). The field and place models are new. Redo those 8 proofs when its sorries are filled. |
| New/Reduction/MainInequality | 48% | 1 of 1 | **Copied** in one place: the proof of `star_inequality` keeps the original's steps. The Gram determinant lemmas around it are new. |
| Lib/General/NumberTheory/GaussValuation | 44% | 7 of 24 | **Copied / same argument** for the closed residue field, generic points and root sums, as its agent reported. The Newton polygon part is new. |
| Lib/Adelic/Adeles/Basic | 45% | 12 of 52 | **Copied**, all short (3 to 7 lines): `locMap_algebraMap`, `isCompact_Ô`, `isOpen_Ô`, `valuation_star`, `algebraMap_mem_Ô`, `FinPlace.exists_gal_comap_eq` and similar. The agent calls them forced. The rest is **statements**, and Mathlib's adele types are kept on purpose because 680 files use them. Low priority. |
| Lib/Analytic/DirichletTheta | 40% | 0 of 24 by lines, 5 by tokens | **Same argument, re-wrapped.** The line check shows no copied proofs, but the token check finds 5 near-copies at 91 to 100%: `poisson_summation_gaussianMonomial`, `gaussianTheta_poisson_summation`, `integral_norm_thetaSeries_div`, `cpow_smul_thetaSeries`, `exists_pos_le_norm_gaussianMellin`. The earlier redo (57% → 40%) mostly re-wrapped them. Needs T3 (and T2 for the Poisson step). |

## Checked, no redo needed
| File | Identical lines | Copied proofs | Why |
|---|---|---|---|
| Statements | 100% | – | The target theorem. It must not change. |
| Lib/Speed | 100% | – | Compiler settings, no mathematics. |
| Lib/General/NumberTheory/CoefficientInclusion | 51% | 0 of 4 | **Statements, forced.** 58 lines of mostly one-line facts. |
| Lib/General/Algebra/AbsIntegrallyClosed | 50% | 1 of 9 | **Statements.** Small file; one short proof kept. |
| Lib/Analytic/Primes | 54% | none | **Statements**, but for a bad reason: 7 proof steps are missing, so little else is left. Skeleton; see GAPS.md. |
| Lib/Analytic/QuadraticTwist | 43% | 0 of 18 | **Statements**, same bad reason: 30 sorries. Skeleton; see GAPS.md. |
| New/Reduction/Data/AdmissibleData | 47% | 0 of 6 | **Statements.** Mostly the definition of the data and its derived numbers, whose names must stay. |
| New/Reduction/Data/Existence | 46% | 3 of 21 | **Statements**, long hypotheses; three short scale lemmas kept. |
| Lib/General/Algebra/PerfectAlgebras | 46% | 0 of 6 | **Statements**, but for a bad reason: most results are only stated (14 sorries) and restated rather than remodelled. Weak file; see GAPS.md. |
| Lib/General/Algebra/LongExactSequences | 42% | 1 of 10 | **Statements.** |
| Lib/General/Groups/CongruenceSubgroups | 42% | 0 of 25 | **Statements** and instance declarations. |
| New/Reduction/Lattices/TwistedLattice | 40% | 1 of 17 | **Statements.** |
| Lib/General/Analysis/HolomorphicIntegrals | 40% | 3 of 23 | **Statements**, long integrability hypotheses. |
| Lib/General/Analysis/MeanValueAndTaylor | 40% | 1 of 15 | **Statements.** |
| New/Reduction/Lattices/Heights | 39% | 1 of 8 | **Statements.** |
| Lib/General/Groups/BesselGroups | 37% | 2 of 9 | **Forced.** 28 one-line facts about block matrices. |
| Lib/General/Measure/IdempotentKernel | 37% | 1 of 7 | **Statements.** |
| Lib/General/LinearAlgebra/TensorChains | 37% | 3 of 14 | **Statements, forced**; three short proofs kept. |
| Lib/Adelic/QuotientMeasure/IwasawaUnfolding | 38% | 1 | **Statements**; one 4-line measurability lemma kept. The Iwasawa formula itself follows the original's argument, rewritten. |
| Lib/Adelic/QuotientMeasure/UnfoldingInStages | 36% | 1 | **Statements**; one proof is forced setup. |
| Lib/GLn/SchurModule/Basic | 42% | 0 | **Statements**: definitions and lemma statements kept so that 387 later files still fit. The two flagged items are definitions. |
| Lib/GLn/SchurModule/TensorModel | 40% | 0 | **Statements**; no proof is the original's. |
| New/Spanning/MainTerm/SieveSystem | 36% | 1 | **Statements** and the long structure definition; one short induction (`posSemidef_prod_mul`) and two one-step packaging proofs kept. |
| Lib/Adelic/Unitary/Defs | 45% | 0 | **Statements**: mostly definitions that 660 later files use. |
| Lib/Adelic/Adeles/AdditiveCharacter | 38% | 0 | **Statements**; a few forced one-line steps. |
| Lib/GaloisRep/BaseChange/Defs | 66% | 0 of its proofs | **Statements**: a 200-line file that is nearly all definitions (twisted norm, tameness, matching pairs). The few short proofs are new. |
| Lib/ClassField/GaloisCohomology/ContinuousCocycles | 50% | see note | **Statements**: explicit cochains were already the original's model, so definitions and statements are kept. The flagged items are definitions. |
| Lib/ClassField/Places/GaloisDefs | 47% | see note | **Statements**: a file of definitions. |
| Lib/General/Algebra/SeriesCongruences | 36% | 2 of 20 | **Statements.** Already redone once (was 68%). |
| Lib/General/LinearAlgebra/IdempotentRadical | 35% | 0 of 13 | **Statements.** |
| Lib/General/LinearAlgebra/PartnerAlgebra | 35% | 1 of 18 | **Statements.** |
| Lib/General/Algebra/FittingIdealsAndLengths | 35% | 0 of 21 | **Statements**; 9 sorries. |

## Fixed by a redo
Zeros/Criterion 100% → 1%, Zeros/PrimeError 86% → 14%, Zeros/PrimeNumberTheorem 85% → 11%, ShortAndEnough 69% → 24%,
AdicCompletion 68% → 27%, IntegralPowerSeries 76% → 32%, SeriesBounds 66% → 20%, SeriesCongruences 68% → 36%,
BlockFittingBound 68% → 24%, MultivariatePolynomials 59% → 13%,
DirichletTheta 57% → 40% (9 copied proofs → 0 by lines, but 5 near-copies by tokens, see below), EntireLFunction 52% → 31%. Cause in all twelve: **copied**. The files were already
concrete, and the chunks were large.

## Near-copies found by the token check

`overlap/analyse.py` now also compares each declaration token by token, ignoring line breaks and spacing, so a re-wrapped
copy no longer hides. It flags a proof or body of 40+ tokens whose token sequence is at least 80% similar to the original's
(Python `difflib` ratio). Run `python3 -I overlap/analyse.py [prefix] --decls`, or `--tokens-only` for one line per item.

Count on 2027-01-02 (main at the Q008 merge), without Statements.lean: **144 proofs in 51 files**, and
**84 definitions, instances or structures in 47 files**. Of the proofs, 107 in 48 files were missed by the
line check (it needs 80% of whole lines to match). The first pass reported 88 proofs in 39 files; the difference is
probably the files merged since (Q004, Q005, Q008) and where the line is drawn, not checked further.

These have **not been checked one by one yet**: a flagged proof can still be forced (one sensible way to write it). T3
chats should mark each as redone or forced here. Definitions are listed separately because a kept definition is often
intended (other files need the same object).

| File | Proofs | Definitions | Flagged proofs (tokens, similarity) |
|---|---|---|---|
| Lib/Adelic/Adeles/Basic | 14 | 1 | `locMap_algebraMap` (107, 100%), `HasPrimitiveRoot5040.exists_isPrimitiveRoot_of_dvd` (50, 80%), `HasPrimitiveRoot5040.exists_mul_self_eq_neg_one_and_mul_star_eq_two` (51, 100%), `valuation_star` (64, 100%), `isCompact_Ô` (64, 100%), `isOpen_Ô` (44, 100%), `continuous_singleAdele` (75, 100%), `algebraMap_mem_Ô` (54, 100%), `exists_forall_sub_mem_asIdeal_pow` (79, 85%), `FinPlace.comap_surjective` (52, 100%), `FinPlace.exists_gal_comap_eq` (61, 100%), `below_star` (45, 100%), `star_singleAdele` (41, 100%), `continuous_adeleCombination` (55, 100%) |
| Lib/General/Analysis/HolomorphicIntegrals | 10 | 0 | `DiscreteSeries.IsAnalyticFamily.analyticAt_integral` (55, 83%), `integral_cauchyKernel_circleMap` (160, 95%), `DiscreteSeries.IsAnalyticFamily.of_analyticAt` (149, 84%), `analyticAt_of_eventually_differentiableAt` (190, 84%), `hasFDerivAt_mvPolynomial_eval` (70, 87%), `New.eq_fderiv_of_double` (187, 100%), `New.norm_sub_le_of_holomorphic_bdd` (85, 83%), `New.aestronglyMeasurable_clm_of_apply` (129, 97%), `New.eventually_differentiableAt_integral` (369, 81%), `New.norm_det_star_mul_self_add_vecMulVec` (140, 92%) |
| New/Reduction/PrimeSums | 8 | 0 | `sum_aPlaces_primeSum` (86, 93%), `sum_log_weight` (58, 90%), `card_aPlaces_mul_mainPrimeSum` (48, 92%), `lambdaKResidueClass_mul_posPart_le_ite` (152, 83%), `primeSum_le` (165, 91%), `jetSize_mem_Icc` (151, 91%), `directionAmount_mem_Icc` (165, 97%), `le_mainAmount` (40, 98%) |
| New/Reduction/Data/Existence | 7 | 3 | `exists_three_term_free` (459, 98%), `modEq_orderOf_of_div_pow_eq` (95, 100%), `exists_isLeast_pow` (166, 82%), `log_floor_exp_mem_Icc` (75, 90%), `exists_isLeast_dvd_and_exp_lt` (207, 97%), `eventually_exists_data_of_isAdmissibleData` (40, 96%), `eventually_exists_data` (245, 95%) |
| Lib/General/Algebra/SeriesCongruences | 7 | 0 | `exists_eq_pow_add_pow_of_coeff_mul_ne_zero` (126, 92%), `coeff_primePowerSeries_odd_mul_even` (79, 85%), `hasSum_primePowerSeries_odd_mul_even` (95, 100%), `C_dvd_iff_forall_dvd_coeff` (61, 84%), `continuous_pderiv` (40, 100%), `C_dvd_iff_dvd_coeff` (44, 100%), `dvd_sub_smul_of_dvd_sub` (48, 96%) |
| New/Reduction/Data/FieldsAndPlaces | 6 | 0 | `dvd_d_add_one_div_four_of_dvd_q₁` (127, 100%), `q₁_mul_d_dvd_q₂` (154, 89%), `placeOfInt_pow` (60, 100%), `placeMulEquiv_placeOfInt` (73, 96%), `d_pow_ne_neg_one` (180, 99%), `placeClass_placeOfInt_eq_neg_one_iff` (116, 98%) |
| Lib/Analytic/DirichletTheta | 5 | 0 | `cpow_smul_thetaSeries` (61, 91%), `poisson_summation_gaussianMonomial` (243, 100%), `exists_pos_le_norm_gaussianMellin` (57, 96%), `gaussianTheta_poisson_summation` (413, 96%), `integral_norm_thetaSeries_div` (461, 94%) |
| New/Reduction/Lattices/TwistedLattice | 4 | 2 | `Carries.fromBlocks` (65, 87%), `IndexLe.sumElim` (118, 81%), `indexLe_card_mul` (274, 92%), `heightLe_pow_mul_det_gram` (100, 86%) |
| New/Reduction/Lattices/Colength | 4 | 1 | `ColengthDvd.of_det_dvd` (344, 88%), `colengthDvd_top_smul_top` (44, 100%), `colengthDvd_sup_span` (119, 83%), `IsOntoUpToColength.exists_relLength_le` (44, 95%) |
| Lib/General/Algebra/FittingIdealsAndLengths | 4 | 0 | `relLength_add_length_inf` (60, 87%), `mul_det_mem_fittingIdeal` (150, 81%), `mem_of_forall_form_eq_zero` (127, 82%), `fittingIdeal.exists_addVal_le_relLength` (291, 82%) |
| Lib/General/Algebra/SeriesBounds | 4 | 0 | `logOf_expSubst` (78, 87%), `norm_coeff_expSubst_le_one` (93, 91%), `norm_coeff_pow_le_of_lt` (47, 100%), `norm_coeff_subst_le_of_lt` (48, 100%) |
| Lib/General/LinearAlgebra/Eigenvalues | 4 | 0 | `exists_eigenvector_mem_range_of_commute` (116, 88%), `trace_restrict_iInf_maxGenEigenspace_ne_zero` (135, 94%), `exists_eigenvector_and_forall_eigenvalue_eq` (69, 100%), `exists_eigenvector_of_trace_identity` (127, 80%) |
| New/Reduction/OneSidedBound | 4 | 0 | `eventually_exists_data_scales` (208, 92%), `eventually_abs_primeRemainder_exp_le` (369, 94%), `eventually_primeRemainder_natCast_le` (392, 86%), `grh` (305, 94%) |
| New/Spanning/MainTerm/SieveSystem | 3 | 2 | `posSemidef_prod_mul` (45, 97%), `SieveSystem.integrable_and_integral_sum_update` (137, 100%), `SieveSystem.sum_nonneg_and_lowerSemicontinuousAt` (109, 100%) |
| Lib/Analytic/EntireLFunction | 3 | 1 | `quadTwist_ne_one` (148, 86%), `entireL_ne_zero` (56, 81%), `LSeriesHasSum_mul_vonMangoldt` (126, 86%) |
| Lib/General/NumberTheory/GaussValuation | 3 | 1 | `gaussVal_eq_add_sum_roots` (58, 100%), `ellVal_eval_eq_add_sum_roots` (66, 100%), `exists_one_add_pow_eq` (359, 84%) |
| New/Reduction/Lattices/Heights | 3 | 1 | `rpow_mul` (171, 100%), `prod` (67, 93%), `nonneg_of_one` (406, 83%) |
| Lib/General/Algebra/IntegralPowerSeries | 3 | 0 | `New.continuous_pderiv_of_continuousMul` (40, 100%), `expSubst_sum` (46, 82%), `New.jet_rename` (41, 100%) |
| Lib/Shimura/ComplexTheta/DimensionFormula | 3 | 0 | `IsAppellHumbert.finite_thetaSpace` (100, 86%), `IsAppellHumbert.finrank_thetaSpace_pos` (42, 91%), `New.ThetaTori.eq_zero_of_differentiable_of_mul_eq_zero` (95, 86%) |
| New/Reduction/Data/Sizes | 3 | 0 | `m_sq_mem_Icc` (108, 85%), `m_pow_le_two_pow_l₀` (59, 97%), `f_mem_Icc` (79, 81%) |
| Lib/Analytic/QuadraticTwist | 2 | 2 | `norm_gaussianMellin_mul_LFunction_le` (260, 82%), `eventually_rpow_lt_thetaTailIntegral` (220, 87%) |
| Lib/DiscreteSeries/Holomorphic/HighestVectorExtension | 2 | 2 | `New.exists_eq_expU_mul_expU` (52, 81%), `kTypeNormSq_pos` (64, 92%) |
| Lib/General/Algebra/LongExactSequences | 2 | 2 | `allBijective_iff_forall_bijectiveUpTo` (70, 97%), `exists_preimage_mod_f` (119, 86%) |
| Lib/General/LinearAlgebra/TensorChains | 2 | 1 | `pure_sum` (243, 99%), `lift_ofPairs` (220, 80%) |
| Lib/Shimura/ComplexTheta/AppellHumbertData | 2 | 1 | `IsAppellHumbert.thetaShift_mem` (155, 87%), `IsAppellHumbert.isCompact_range_norm_thetaShift` (87, 89%) |
| Lib/Adelic/Adeles/AdditiveCharacter | 2 | 0 | `exists_hasFundDomain_toAdele` (40, 98%), `finite_setOf_map_toAdele_mem` (40, 100%) |
| Lib/Adelic/QuotientMeasure/IwasawaUnfolding | 2 | 0 | `New.integrable_prod_count_of_lintegral_lt_top` (43, 100%), `New.lintegral_tsum_enorm_block` (44, 88%) |
| Lib/Adelic/QuotientMeasure/UnfoldingInStages | 2 | 0 | `New.integral_quotMeasure_eq_integral_cosetMeasure` (144, 100%), `New.dense_eq_zero_of_integral_cosetMeasure_eq_zero` (92, 80%) |
| Lib/GLn/SchurModule/SchurMatrix | 2 | 0 | `sum_schur_smul_nablaBasis` (91, 88%), `tableau_col_injective` (112, 81%) |
| Lib/General/Algebra/ResidueSums | 2 | 0 | `derivative_nodal_sign_of_strictAnti` (123, 94%), `derivative_nodal_sign_of_strictMono` (130, 94%) |
| Lib/General/Analysis/MeanValueAndTaylor | 2 | 0 | `taylorAtZero_comp_mul` (102, 82%), `contDiff_matrix_exp` (89, 100%) |
| Lib/GLn/SchurModule/Basic | 1 | 4 | `sum_schur_smul_eq_rowSubst_of_exists` (40, 81%) |
| Lib/Cohomology/Etale/BijectiveComparisons | 1 | 3 | `HasUniversalPoints.isCohomEquiv_incl_iff` (72, 82%) |
| Lib/Adelic/Hecke/ClassSums | 1 | 2 | `HasFiniteType.of_le` (86, 89%) |
| Lib/DiscreteSeries/FlenstedJensen/FlagDensities | 1 | 2 | `integrable_mul_left_of_isFlagDensity` (127, 81%) |
| Lib/General/Groups/CharacterTheory | 1 | 2 | `IsClassFunction.mem_virtualChars` (61, 95%) |
| Lib/Cyclotomic/Voronoi | 1 | 1 | `sum_range_mul_eq_sum_sum` (57, 87%) |
| Lib/General/LinearAlgebra/PartnerAlgebra | 1 | 1 | `isPrimitiveMatrix_firstCols` (51, 94%) |
| Lib/General/Measure/IntegralOperators | 1 | 1 | `New.isCocompact_prod` (84, 84%) |
| Lib/General/NumberTheory/CoefficientRings | 1 | 1 | `length_le_of_card_dvd` (42, 94%) |
| Lib/Adelic/Adeles/StrongApproximation | 1 | 0 | `eq_zero_of_forall_stdAddChar_eq_one` (79, 82%) |
| Lib/Analytic/PrimeNumberTheorem/Tauberian | 1 | 0 | `eventually_log_pow_le_and_pow_le_exp_sqrt` (155, 84%) |
| Lib/General/Algebra/AbsIntegrallyClosed | 1 | 0 | `exists_root_of_coeffs_subset_range` (48, 96%) |
| Lib/General/Algebra/CartanMap | 1 | 0 | `TrivialOn.conj_apply_eq_of_mk_eq` (52, 92%) |
| Lib/General/Algebra/PerfectAlgebras | 1 | 0 | `perfectRing_of_pow_surjective` (52, 81%) |
| Lib/General/Groups/ProfiniteCharacters | 1 | 0 | `expUnit_eq_one_iff` (53, 86%) |
| Lib/General/LinearAlgebra/IdempotentRadical | 1 | 0 | `semiconjBy_radicalHom_aeval_sub` (56, 80%) |
| Lib/General/NumberTheory/ImaginaryQuadraticField | 1 | 0 | `q_eq_pow_inertiaDeg` (42, 100%) |
| Lib/General/NumberTheory/PadicLimitsValuation | 1 | 0 | `Selmer.dvd_iff_ellVal_le` (48, 100%) |
| Lib/General/Topology | 1 | 0 | `MonoidHom.IsGeneratorModKer.exists_mul_eq` (79, 81%) |
| New/Reduction/MainInequality | 1 | 0 | `star_inequality` (866, 96%) |
| Lib/ClassField/GaloisCohomology/ContinuousCocycles | 0 | 5 | – |
| Lib/GaloisRep/BaseChange/Defs | 0 | 5 | – |
| Lib/Cohomology/Etale/Basic | 0 | 4 | – |
| Lib/Weil/Construction/HeisenbergModel | 0 | 4 | – |
| New/Reduction/Data/AdmissibleData | 0 | 4 | – |
| Lib/Adelic/Unitary/Defs | 0 | 2 | – |
| Lib/GLn/SchurModule/TensorModel | 0 | 2 | – |
| Lib/General/LinearAlgebra/IntegralLattices | 0 | 2 | – |
| Lib/General/Measure/QuadricDisintegration | 0 | 2 | – |
| Lib/General/NumberTheory/CMFields | 0 | 2 | – |
| Lib/Adelic/QuotientMeasure/Basic | 0 | 1 | – |
| Lib/GLn/SchurModule/MinorBasis | 0 | 1 | – |
| Lib/GaloisRep/Hilbert90/UnitaryGroups | 0 | 1 | – |
| Lib/General/Algebra/AdicCompletion | 0 | 1 | – |
| Lib/General/Algebra/BlockFittingBound | 0 | 1 | – |
| Lib/General/Analysis/FourierTransforms | 0 | 1 | – |
| Lib/General/LinearAlgebra/BlockEmbeddings | 0 | 1 | – |
| Lib/General/LinearAlgebra/MatrixPolynomials | 0 | 1 | – |
| Lib/General/LinearAlgebra/PolarDecomposition | 0 | 1 | – |
| Lib/General/Measure/FibreMeasure | 0 | 1 | – |
| Lib/General/Measure/HaarModulus | 0 | 1 | – |
| Lib/General/Measure/IdempotentKernel | 0 | 1 | – |
| Lib/Weil/Construction/WeilOperators | 0 | 1 | – |
| New/Reduction/Data/LevelAndTwists | 0 | 1 | – |
| New/Reduction/Zeros/PrimeError | 0 | 1 | – |
