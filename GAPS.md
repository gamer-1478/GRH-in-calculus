# Gaps and interface changes

Kept by the orchestrator; agents read it but do not edit it. Details for each file are in progress.md.

## Statements weaker than the original, or removed (must be recovered where a later file needs them)
- **LevelAndTwists (C004):** finite places are degree-one only; `IsAutomorphic` is only a necessary condition.
- **Lift characters (C004/C003):** they depend on `ChosenChars D`, but `star_inequality` and `grh` do not mention it. A later chunk (New/ChosenPlaces) must construct one fixed `ChosenChars D` from the data.
- **LevelModulus, CartanMap, LongExactSequences, CohomologyBaseChange, PerfectAlgebras (C007):** category/sheaf/Ext exports removed; use `MatComplex`, `MatRep`, `Modulus`, `AllBijective`. `baseChangeMap` is defined on cycles only.
- **LineBundles, ProjectiveSpace (C009a):** projective varieties only; points over local rings only; fpqc descent of frames and sections removed; `absFrobenius` maps to the Frobenius twist.
- **GeometricPoints (C009b):** `dense_smoothLocus_of_isDenseFamily` gives one smooth point on an irreducible hypersurface, not a dense smooth locus.
- **GaloisCovers (C009b):** `exists_generic_member` is about analytic ℂⁿ-valued families; integral-closure and smooth base-change results for Galois coverings removed.
- **PointsOfProperSchemes (C009b):** `exists_hom_of_rel` is about abelian groups; the functor names `IsOpenSubfunctor`, `IsSeparatedFunctor`, `IsCharting`, `specOver`, `IsAffinelyCovered`, `HasCoveringPoints` are replaced (see progress.md).
- **SmoothnessCriterion (C010):** `exists_landsIn_smoothOfRelativeDimension` is about an affine system and an arc, and concludes with an `EtaleChart`; `IsImmersiveFamily` replaces `IsHolomorphicImmersionAt`. Users: Lib/Shimura/ThetaModuli/UniversalFamily, Uniformisation/HolomorphicFamilies, IntegralModel/BallImmersion, IntegralModel/TowerExistence.


## Definitions that moved (import them, do not redefine)
- `LevelPlaces`, `Modulus`: Lib/General/Algebra/LevelModulus. `AllBijective`: LongExactSequences.
- `coordSection`, `H0_ext`, `ThetaTori.formSpan`, `map_homogeneousSubmodule_eq_formSpan`: Lib/General/Geometry/SerreTheorem (from Lib/Shimura).
- `faithfulChar`, `IsFaithfulMulChar`: Lib/General/Geometry/GaloisCovers (from Lib/LocalGL/Green/TauFunctions).

## Instructions for particular later chunks
- New/Determinant/Twist/LongForms: use `volume_one_div_volume_targetLattice` (ratios of volumes are basis-free, single volumes are not).
- Lib/Cohomology/Etale/Basic: restate `IsGaloisCovering` with `IsGaloisCoordinates`.
- Lib/Shimura: supply the entire uniformisation that `isIntegral_of_uniformisation` expects.
- Lib/Analytic/Landau: reuse the lemmas in New/Reduction/Zeros/Criterion without creating an import cycle.

## Sorries that other files depend on (fill first)
- **Lib/Analytic/QuadraticTwist (30) and Primes (7): skeletons.** `exists_entireL_quadTwist_ne_zero` (used by New/Reduction/Zeros/Criterion, so by `grh`) and `exists_prime_modEq_one_log_mem` (used by New/Reduction/Data/Existence) have the original statements, but most proof steps are missing. Zeros/Criterion has no sorry of its own and still rests on this.
- Lib/Analytic/DirichletTheta (6), EntireLFunction (1), Landau (1): bookkeeping and Taylor regrouping.
- Lib/General/Algebra/FittingIdealsAndLengths: `length_coker_eq_addVal_det`, `exists_matrix_addVal_det_le_length`.
- New/Reduction/Data/Magnitudes and LevelAndTwists: the `sandwich_*` size bounds.
- Lib/General/Geometry/LineBundles: `mem_range_algebraMap_of_tmul_eq`.
- Lib/General/Geometry/GeometricPoints: `exists_not_dvd_pderiv`.
- Lib/General/Geometry/SmoothnessCriterion: `exists_generates_away`.

## Q006 (Lib/Weil), checked
- `Lib/Weil/Construction/HeisenbergModel.lean`: 2 sorries, both in the new `New.HeisenbergRn.isVacuum` (Gaussian convolution identity and integrability on ℝⁿ × ℝⁿ). Nothing in the original depends on it. Low priority; fill by completing the square and Fubini.

## Q010 (Lib/Cohomology/Etale: Basic, BijectiveComparisons, DenseSubfunctors), checked
- 89 lines containing `sorry` (61 / 16 / 12). All are in proofs or proof fields; no definition has missing data. Many are routine (additivity, naturality, functor laws). **Fill first in the sorry phase**, since 484 files rest on these.
- The hard ones: `CochainCx` long exact sequence (`exact_i_p`, `exact_p_δ`, `exact_δ_i`), `H.map_id`, `H.map_comp`, `bijective_resToKer`, `H.sourceSeq`, `H.subsingleton_repr`, `H.subsingleton_coind`, `cech_descent_step`, `bijectiveUpTo_of_cech_pred`, `isBijective_of_fibres`, `pull_cocycleClass`, `mayer_vietoris_shortExact`, `IsCohomDense.isCohomEquiv`, `HasPartitions.hasZariskiDescent`.
- `IsTangentPoly` with a `d × d` matrix on `k^d` is not weaker: the original works over a field with a space of dimension `d`.
- Missing exports go to chunk Q010b: `mapExactFunctor` beyond restriction, `map_cocycleClass`, `exists_map_extClass_comp`, `pointsToBase`, `specAlg`, `freeAb.homEquiv`, `pull_hom_covariant`, `pull_push`, `id_pull`, `subsingleton_of_id_eq_zero`, `pointMap_id_bijective_of_fullyFaithful`, `fst_surjective_and_kerIdeal_sq_eq_bot`, `locallyConstant_mem_of_indicator`, laws of the Yoneda product `H.comp`.

## Q010b (repair of Lib/Cohomology/Etale), checked
- The missing exports listed under Q010 are restored (forms in DEFINITIONS.md). Still absent, with no users outside the folder: `HasAbFunctorExt`, `homReprEquiv_comp`, `reprBy_map_down`, `H.mapHom_apply`, `boundaryFromCoker_comp_π`, `shortExact_boundaryFromCoker_π`.
- `Cogen` was wrong in Q010 (the double character group is not injective, e.g. for ℤ/2) and is now all maps `CharacterModule M → ℚ/ℤ`. `H.subsingleton_coind`, still a sorry, is now a true statement.
- **Fill first:** `H.deltaSource_eq` (`deltaSource x = (-1)^(n+1) • extClass · x`; the sign was derived by hand in degree 0 only) and `H.delta_delta_anticomm`. All source-side connecting map lemmas rest on the first. If the sign turns out wrong, every user of it must change.
- Sorries now: Basic 52, BijectiveComparisons 14, DenseSubfunctors 12.

## Q032 (Lib/DiscreteSeries: HighestVectorExtension, FlagDensities), checked
- No sorries, nothing weakened. Written against the **original** versions of `Lib/DiscreteSeries/FlenstedJensen/Defs` (`expU`, `maxCompactU`, `IsBorelMatrix`, `diagChar`, `IsHolOfWeight`, …), `Haar/CayleyChart` and `GlModule`, which were not rewritten yet. Q015 and Q018 must keep those names and types, or adapt these two files.

## Q092 (Lib/Cohomology: CupProduct, Site, RelativeChains, LerayHirsch), checked
- No sorries of their own; they rest on the open ones in Lib/Cohomology/Etale (`H.sigma_bijective`, `H.subsingleton_repr`, `four_lemma`, …).
- The cup product is still the Yoneda composite. An explicit front face / back face cochain formula was not added.
- Changed forms later files must follow (`TotalH`, `HodgeTest.Hom`, `EtaleChart` coordinates, `truncMap`, `relFreeAb.shortExact*`): see DEFINITIONS.md.
- `Site` drops small lemmas nobody else used: `EtaleChart.existsUnique_univPoint`, `HodgeTest.{withIndex_map_snd_single, comp_fst, comp_snd_apply, baseProj_apply, id_fst, id_snd_apply, snd_sqZeroExt_map_apply}`.

## Renamed because two files declared the same name
- `Lib/General/Geometry/EtaleCharts`: `New.Variety.IsClosedClass` (finite unions of basic open sets) is now `New.Variety.IsClosedUnionClass`. `IsClosedClass` means the one in Lib/Cohomology/Etale/BijectiveComparisons.
- `New/Reduction/IntegralTargetForms`: `New.det_gram_comp` (basis form) is now `New.det_gram_basis_comp`. `det_gram_comp` means the one in Lib/General/LinearAlgebra/GramDeterminant.
- `Lib/General/Algebra/LevelModulus`: `New.residueDatum` over ℚ_ℓ is now `New.padicResidueDatum`, with `isSchwartzBruhat_padicResidueDatum`. `residueDatum` means the adelic one in Lib/General/LinearAlgebra/BlockEmbeddings. The chunk with New/OneLift/FalseLifts/BottomOfTower also needs `isSchwartzBruhat_residueDatum` for the adelic one, which is **not stated anywhere yet**.
- `check_names.py` lists such clashes; run it after each chunk.

## Compile fixes (pull request #4)
- COMPILES.md and DOES_NOT_COMPILE.md record what Lean accepts.
- Small assumptions were added to make proofs go through. Later files must supply them: `[Countable I]` in `fourier_inversion` and `eq_zero_of_quotMean_mul_eq_zero` (Lib/General/Analysis/FourierTransforms), `[Nontrivial S]` in `isAdicComplete_of_free` (Lib/General/Algebra/AdicCompletion), `[T2Space X]` in `New.DiscreteSeries.integrable_of_compactSpace` (Lib/General/Groups/CongruenceSubgroups).
- In Lib/General/Algebra/CartanMap the `MatRep` notions are now in the namespace `New.DiscreteModule.MatRep`, so `New.DiscreteModule.IsShortExact` means the one in ContinuousCocycles.
