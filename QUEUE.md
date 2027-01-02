# Work queue

Every chat updates the status of its own task. Status: [ ] todo, [~] running, [x] done.
Definitions used by the most files come first, and files of one topic stay together.
A chunk may start when every chunk after "needs" is [x]. "below n files" = how many files rest on it. `requeue.py` rebuilds the order; `check_needs.py` checks the "needs" lists, also through files that are already written.

# Extra tasks

Claim one by marking it [~] and pushing that one-line commit to main. Take the first free one you can do.

## [x] T1: repair the trackers (token-level overlap check, overlap/README.md, GAPS.md, unlisted files, rule changes in AGENT_NOTES.md and BRIEF.md)
## [x] T2: concept pilot, one Gaussian summation theorem (survey in CONCEPTS.md, then prove it and rederive the Poisson step of DirichletTheta); blocks Q045, Q091, Q106, Q154 — done, pull request #7 (stacked on #6); Q045, Q091, Q106 and Q154 may start once it is merged
## [ ] T3: redo the near-copied proofs, one file each, claimed as "T3: <file>" — needs T1
## [ ] T4: fill the sorries other files rest on, one file each, claimed as "T4: <file>" (QuadraticTwist, Primes, then Cohomology/Etale/Basic)
## [~] T5: fix the files under "Fails on its own errors" in DOES_NOT_COMPILE.md, one file each, claimed as "T5: <file>" (needs Lean)
## [x] T5: Lib/Analytic/EntireLFunction — done (the Lean chat): compiles
## [x] T5: Lib/Cyclotomic/Voronoi — done (the Lean chat): compiles
## [x] T5: Lib/Adelic/QuotientMeasure/MovingTheQuotient — done (the Lean chat): compiles
## [x] T5: Lib/ClassField/Places/GaloisDefs — done (the Lean chat): compiles
## [x] T5: Lib/GaloisRep/BaseChange/Defs — done (the Lean chat): compiles
## [x] T5: Lib/Shimura/ComplexTheta/AppellHumbertData — done (the Lean chat): compiles
## [x] T5: Lib/Cohomology/Etale/Basic — done (the Lean chat): compiles
## [x] T5: Lib/Analytic/Landau — done (the Lean chat): compiles
## [x] T5: Lib/Analytic/QuadraticTwist — done (the Lean chat): compiles
## [x] T5: New/Reduction/Zeros/PrimeError — done (the Lean chat): compiles
## [x] T5: Lib/Analytic/PrimeNumberTheorem/LFunctionGrowth — done (the Lean chat): compiles
## [x] T5: Lib/Analytic/PrimeNumberTheorem/Tauberian — done (the Lean chat): compiles
## [x] T5: Lib/ClassField/GaloisCohomology/ContinuousCocycles — done (the Lean chat): compiles
## [x] T5: Lib/GaloisRep/Hilbert90/TameActions — done (the Lean chat): compiles
## [x] T5: Lib/General/LinearAlgebra/IdempotentRadical — done (the Lean chat): compiles
## [x] T5: Lib/Shimura/ComplexTheta/DimensionFormula — done (the Lean chat): compiles
## [ ] T5: Lib/Analytic/PrimeNumberTheorem/ZeroFreeRegion — fails on its own errors, shown once the files it imports compiled
## [ ] T5: Lib/CM/Sigma/Basic — fails on its own errors, shown once the files it imports compiled
## [ ] T5: Lib/ClassField/Places/ProfiniteGalois — fails on its own errors, shown once the files it imports compiled
## [ ] T5: Lib/Cohomology/Etale/BijectiveComparisons — fails on its own errors, shown once the files it imports compiled
## [ ] T5: Lib/GaloisRep/Hilbert90/UnitaryGroups — fails on its own errors, shown once the files it imports compiled
## [ ] T5: Lib/General/Groups/ProfiniteCharacters — fails on its own errors, shown once the files it imports compiled
## [ ] T6: rewrite the next ready chunk in QUEUE.md (see check_needs.py)

# To do and running

## [~] Q011: Lib/Adelic/Unitary (4 files, 1367 lines, below 474 files) — needs Q007 — running
- src/Lib/Adelic/Unitary/GramMatrix.lean
- src/Lib/Adelic/Unitary/CongruenceLevels.lean
- src/Lib/Adelic/Unitary/WeakApproximation.lean
- src/Lib/Adelic/Unitary/RationalPoints.lean

## [~] Q012: Lib/ClassField/GaloisCohomology + Lib/ClassField/HeckeCharacter + Lib/ClassField/HeckeL (3 files, 1917 lines, below 468 files) — needs Q004, Q005, Q009 — running
- src/Lib/ClassField/HeckeCharacter/Basic.lean
- src/Lib/ClassField/HeckeL/EulerProduct.lean
- src/Lib/ClassField/GaloisCohomology/TateIndexFormula.lean

## [ ] Q013: Lib/Adelic/Reduction + Lib/Weil/Construction + Lib/Weil/Fock (4 files, 2474 lines, below 467 files) — needs Q006, Q011, Q012, Q018
- src/Lib/Weil/Construction/WeilData.lean
- src/Lib/Weil/Fock/Basic.lean
- src/Lib/Weil/Fock/WeightedNorms.lean
- src/Lib/Adelic/Reduction/MinkowskiTheorems.lean

## [~] Q015: Lib/DiscreteSeries/Haar (4 files, 2156 lines, below 435 files) — needs Q007 — running
- src/Lib/DiscreteSeries/Haar/CayleyChart.lean
- src/Lib/DiscreteSeries/Haar/GramCoordinates.lean
- src/Lib/DiscreteSeries/Haar/GramPolar.lean
- src/Lib/DiscreteSeries/Haar/TotalMass.lean

## [ ] Q016: Lib/Adelic/Adeles + Lib/Adelic/Reduction (3 files, 2207 lines, below 432 files) — needs Q011, Q013, Q014
- src/Lib/Adelic/Adeles/LocalFactors.lean
- src/Lib/Adelic/Reduction/FirstMinimumShortBases.lean
- src/Lib/Adelic/Reduction/FiniteVolume.lean

## [ ] Q017: Lib/PadicHodge/PeriodRings (4 files, 3112 lines, below 428 files) — needs Q004
- src/Lib/PadicHodge/PeriodRings/AxTheorem.lean
- src/Lib/PadicHodge/PeriodRings/Ainf.lean
- src/Lib/PadicHodge/PeriodRings/CrystallineRings.lean
- src/Lib/PadicHodge/PeriodRings/DeRhamPeriods.lean

## [ ] Q018: Lib/DiscreteSeries/FlenstedJensen + Lib/DiscreteSeries/Holomorphic + Lib/DiscreteSeries/Rigidity (4 files, 1719 lines, below 420 files) — needs Q015
- src/Lib/DiscreteSeries/FlenstedJensen/Defs.lean
- src/Lib/DiscreteSeries/Rigidity/RepresentationsAndCasimirs.lean
- src/Lib/DiscreteSeries/FlenstedJensen/RightDerivatives.lean
- src/Lib/DiscreteSeries/Holomorphic/MaximalCompactMinors.lean

## [ ] Q020: Lib/ClassField/Local + Lib/ClassField/LocalDuality + Lib/ClassField/Places (3 files, 1587 lines, below 373 files) — needs Q009, Q012, Q017
- src/Lib/ClassField/Places/DecompositionCompletion.lean
- src/Lib/ClassField/LocalDuality/KummerFiniteness.lean
- src/Lib/ClassField/Local/InvariantMap.lean

## [ ] Q021: Lib/PadicHodge/Crystalline + Lib/PadicHodge/Kisin (2 files, 1526 lines, below 371 files) — needs Q017, Q020
- src/Lib/PadicHodge/Crystalline/Basic.lean
- src/Lib/PadicHodge/Kisin/Charts.lean

## [ ] Q022: Lib/ClassField/Local + Lib/ClassField/LocalDuality + Lib/ClassField/Places (3 files, 2025 lines, below 370 files) — needs Q007, Q009, Q020, Q021
- src/Lib/ClassField/Places/TameInertia.lean
- src/Lib/ClassField/LocalDuality/DualityInequality.lean
- src/Lib/ClassField/Local/ArtinMap.lean

## [ ] Q023: Lib/LocalGL/Green + Lib/LocalGL/Iwahori (2 files, 1933 lines, below 368 files) — needs Q002, Q007
- src/Lib/LocalGL/Iwahori/ParahoricStructure.lean
- src/Lib/LocalGL/Green/HallAlgebra.lean

## [ ] Q024: Lib/Weil/Construction + Lib/Weil/Unramified (3 files, 2242 lines, below 365 files) — needs Q011, Q016, Q023
- src/Lib/Weil/Unramified/HeckeGL.lean
- src/Lib/Weil/Unramified/SplitHecke.lean
- src/Lib/Weil/Construction/FiniteMultiplier.lean

## [ ] Q025: Lib/ClassField/Global + Lib/ClassField/HeckeL (3 files, 1712 lines, below 340 files) — needs Q007, Q012, Q022
- src/Lib/ClassField/HeckeL/IdelicThetaSum.lean
- src/Lib/ClassField/HeckeL/ContinuationAtOne.lean
- src/Lib/ClassField/Global/ArtinMap.lean

## [ ] Q026: Lib/ClassField/Global (5 files, 2678 lines, below 338 files) — needs Q016, Q025
- src/Lib/ClassField/Global/AlbertBrauerHasseNoether.lean
- src/Lib/ClassField/Global/ArtinReciprocity.lean
- src/Lib/ClassField/Global/NormTheorems.lean
- src/Lib/ClassField/Global/Chebotarev.lean
- src/Lib/ClassField/Global/ExistenceTheorem.lean

## [ ] Q027: Lib/PadicComparison + Lib/PadicComparison/Descent (2 files, 1177 lines, below 316 files) — needs Q010b, Q017
- src/Lib/PadicComparison/Descent/TestCategory.lean
- src/Lib/PadicComparison/Completion.lean

## [ ] Q028: Lib/Adelic/AutomorphicForms + Lib/Adelic/Reduction + Lib/Adelic/TraceFormula (3 files, 963 lines, below 314 files) — needs Q002, Q016
- src/Lib/Adelic/Reduction/DefiniteClassSums.lean
- src/Lib/Adelic/AutomorphicForms/Basic.lean
- src/Lib/Adelic/TraceFormula/LevelAlgebra.lean

## [ ] Q030: Lib/GaloisRep/Main (2 files, 641 lines, below 297 files) — needs Q016, Q024, Q026, Q029
- src/Lib/GaloisRep/Main/SelmerModules.lean
- src/Lib/GaloisRep/Main/Defs.lean

## [ ] Q031: Lib/Cohomology/Etale + Lib/Cohomology/ProperBaseChange (3 files, 1715 lines, below 288 files) — needs Q010b, Q027
- src/Lib/Cohomology/Etale/FilteredLimits.lean
- src/Lib/Cohomology/Etale/EllAdicCohomology.lean
- src/Lib/Cohomology/ProperBaseChange/PlaceSpace.lean

## [ ] Q033: Lib/Shimura/AbelianScheme (4 files, 1772 lines, below 280 files) — needs Q003, Q010b, Q031
- src/Lib/Shimura/AbelianScheme/Basic.lean
- src/Lib/Shimura/AbelianScheme/TangentCoordinates.lean
- src/Lib/Shimura/AbelianScheme/Pairings.lean
- src/Lib/Shimura/AbelianScheme/IsogenyFlatness.lean

## [ ] Q034: Lib/DiscreteSeries/FlenstedJensen + Lib/DiscreteSeries/Theta (3 files, 2068 lines, below 278 files) — needs Q013, Q014, Q018, Q019, Q032
- src/Lib/DiscreteSeries/FlenstedJensen/CasimirEigenfunction.lean
- src/Lib/DiscreteSeries/FlenstedJensen/PsiKTypes.lean
- src/Lib/DiscreteSeries/Theta/FockDualPair.lean

## [ ] Q035: Lib/Weil/Construction (2 files, 1552 lines, below 277 files) — needs Q006, Q011, Q013, Q024
- src/Lib/Weil/Construction/FiniteCocycle.lean
- src/Lib/Weil/Construction/AdelicRepresentation.lean

## [ ] Q036: Lib/GLn/SchurModule (4 files, 2249 lines, below 273 files) — needs Q003, Q007, Q008, Q019, Q034
- src/Lib/GLn/SchurModule/WeylKernel.lean
- src/Lib/GLn/SchurModule/GramMatrix.lean
- src/Lib/GLn/SchurModule/SchurOrthogonality.lean
- src/Lib/GLn/SchurModule/LeadingRows.lean

## [ ] Q037: Lib/Weil/Fock + Lib/Weil/MixedModel (3 files, 1700 lines, below 271 files) — needs Q013, Q018, Q024, Q034
- src/Lib/Weil/Fock/PolynomialVectors.lean
- src/Lib/Weil/Fock/OscillatorPair.lean
- src/Lib/Weil/MixedModel/SchwartzBruhat.lean

## [ ] Q038: Lib/ClassField/Global + Lib/ClassField/HeckeCharacter (2 files, 1397 lines, below 270 files) — needs Q010b, Q012, Q022, Q024, Q026, Q030
- src/Lib/ClassField/Global/CMSplittingCharacters.lean
- src/Lib/ClassField/HeckeCharacter/AlgebraicValues.lean

## [ ] Q039: Lib/Weil/Construction + Lib/Weil/MixedModel (3 files, 2031 lines, below 268 files) — needs Q035, Q037
- src/Lib/Weil/Construction/VacuumProjections.lean
- src/Lib/Weil/Construction/ProductsAndTransport.lean
- src/Lib/Weil/MixedModel/NamedData.lean

## [ ] Q040: Lib/Weil/DualPair + Lib/Weil/MixedModel (3 files, 2516 lines, below 261 files) — needs Q016, Q035, Q039
- src/Lib/Weil/DualPair/Defs.lean
- src/Lib/Weil/DualPair/ShortIsotropicVectors.lean
- src/Lib/Weil/MixedModel/IsotropicSplitting.lean

## [ ] Q041: Lib/Weil/MixedModel (4 files, 2426 lines, below 252 files) — needs Q013, Q018, Q039, Q040
- src/Lib/Weil/MixedModel/RealTheta.lean
- src/Lib/Weil/MixedModel/ZeroTerm.lean
- src/Lib/Weil/MixedModel/ThetaInvariance.lean
- src/Lib/Weil/MixedModel/FockSections.lean

## [ ] Q042: Lib/Shimura/Uniformisation (3 files, 2448 lines, below 249 files) — needs Q003, Q008, Q010b, Q019, Q027, Q033
- src/Lib/Shimura/Uniformisation/HolomorphicFamilies.lean
- src/Lib/Shimura/Uniformisation/AdelicFrames.lean
- src/Lib/Shimura/Uniformisation/LieExponential.lean

## [ ] Q043: Lib/Weil + Lib/Weil/Construction (4 files, 1722 lines, below 247 files) — needs Q008, Q016, Q040, Q041, Q042
- src/Lib/Weil/Construction/ThetaJets.lean
- src/Lib/Weil/Construction/ThetaDictionary.lean
- src/Lib/Weil/Construction/FourierInversion.lean
- src/Lib/Weil/TameGaussSum.lean

## [ ] Q044: Lib/Adelic + Lib/Adelic/AutomorphicForms + Lib/Adelic/Witt (3 files, 1828 lines, below 243 files) — needs Q010b, Q028, Q030, Q036, Q038, Q040, Q043
- src/Lib/Adelic/AutomorphicForms/SmoothAlgebraicForms.lean
- src/Lib/Adelic/Landherr.lean
- src/Lib/Adelic/Witt/IwasawaDecomposition.lean

## [ ] Q045: Lib/SiegelWeil + Lib/SiegelWeil/Tower (3 files, 1256 lines, below 241 files) — needs Q003, Q012, Q024, Q028
- src/Lib/SiegelWeil/Mass.lean
- src/Lib/SiegelWeil/NeighbourLattices.lean
- src/Lib/SiegelWeil/Tower/PrincipalIdeles.lean

## [ ] Q046: Lib/DiscreteSeries/FlenstedJensen + Lib/DiscreteSeries/Rigidity (3 files, 2518 lines, below 230 files) — needs Q032, Q034
- src/Lib/DiscreteSeries/Rigidity/HighestVectorsAndFiltration.lean
- src/Lib/DiscreteSeries/FlenstedJensen/SquareIntegrability.lean
- src/Lib/DiscreteSeries/Rigidity/KernelFixes.lean

## [ ] Q047: Lib/Adelic/Adeles + Lib/Adelic/AutomorphicForms (2 files, 1047 lines, below 226 files) — needs Q001, Q028, Q045, Q046
- src/Lib/Adelic/Adeles/SemilocalProducts.lean
- src/Lib/Adelic/AutomorphicForms/RealConvolution.lean

## [ ] Q048: Lib/Weil/Periods (1 files, 941 lines, below 211 files) — needs Q011, Q046
- src/Lib/Weil/Periods/Grading.lean

## [ ] Q049: Lib/LocalGL/Green (2 files, 1546 lines, below 211 files) — needs Q023
- src/Lib/LocalGL/Green/CuspidalFunctions.lean
- src/Lib/LocalGL/Green/TauFunctions.lean

## [ ] Q050: Lib/PadicHodge + Lib/PadicHodge/Crystalline + Lib/PadicHodge/Kisin (4 files, 1710 lines, below 205 files) — needs Q021, Q022
- src/Lib/PadicHodge/TateSen.lean
- src/Lib/PadicHodge/Crystalline/HodgeTateForms.lean
- src/Lib/PadicHodge/Kisin/KummerChartExistence.lean
- src/Lib/PadicHodge/ArtinSchreierSequence.lean

## [ ] Q051: Lib/Weil/Construction + Lib/Weil/DualPair (3 files, 1575 lines, below 202 files) — needs Q028, Q037, Q041, Q044, Q048
- src/Lib/Weil/Construction/CanonicalTheta.lean
- src/Lib/Weil/DualPair/WeilAction.lean
- src/Lib/Weil/DualPair/FiniteAction.lean

## [ ] Q052: Lib/Shimura/GoodReduction + Lib/Shimura/HeckeTower + Lib/Shimura/ThetaNormality (3 files, 2196 lines, below 201 files) — needs Q008, Q024, Q042
- src/Lib/Shimura/HeckeTower/HeckeData.lean
- src/Lib/Shimura/GoodReduction/TorsionSizes.lean
- src/Lib/Shimura/ThetaNormality/NormalGeneration.lean

## [ ] Q053: Lib/GLn/SchurModule (1 files, 379 lines, below 192 files) — needs Q044
- src/Lib/GLn/SchurModule/SchurNorm.lean

## [ ] Q054: Lib/PadicHodge/Crystalline + Lib/PadicHodge/Kisin (3 files, 1869 lines, below 185 files) — needs Q021, Q050
- src/Lib/PadicHodge/Kisin/Bicommutant.lean
- src/Lib/PadicHodge/Crystalline/FixedRatios.lean
- src/Lib/PadicHodge/Crystalline/HodgeTateJumps.lean

## [ ] Q055: Lib/PadicHodge/Crystalline + Lib/PadicHodge/Kisin (2 files, 1822 lines, below 182 files) — needs Q054
- src/Lib/PadicHodge/Crystalline/Regularity.lean
- src/Lib/PadicHodge/Kisin/PeriodMatrixBasis.lean

## [ ] Q056: Lib/ClassField/HeckeCharacter (2 files, 626 lines, below 178 files) — needs Q040, Q047
- src/Lib/ClassField/HeckeCharacter/SplitTameCharacters.lean
- src/Lib/ClassField/HeckeCharacter/SplittingCharacters.lean

## [ ] Q057: Lib/Adelic/AutomorphicForms (3 files, 1813 lines, below 176 files) — needs Q027, Q047, Q053
- src/Lib/Adelic/AutomorphicForms/HeckeEigenforms.lean
- src/Lib/Adelic/AutomorphicForms/PAdicGauge.lean
- src/Lib/Adelic/AutomorphicForms/AutomorphicAsAlgebraic.lean

## [ ] Q058: Lib/DiscreteSeries + Lib/DiscreteSeries/Bruhat (3 files, 2555 lines, below 172 files) — needs Q007, Q016
- src/Lib/DiscreteSeries/CuspKernel.lean
- src/Lib/DiscreteSeries/Bruhat/FloorGroups.lean
- src/Lib/DiscreteSeries/Bruhat/FloorMeasures.lean

## [ ] Q059: Lib/Weil/DualPair (6 files, 3168 lines, below 164 files) — needs Q040, Q047, Q051, Q058
- src/Lib/Weil/DualPair/ThetaLiftConvergence.lean
- src/Lib/Weil/DualPair/KernelDecay.lean
- src/Lib/Weil/DualPair/KernelLaws.lean
- src/Lib/Weil/DualPair/MixedModel.lean
- src/Lib/Weil/DualPair/GaloisLaw.lean
- src/Lib/Weil/DualPair/Flip.lean

## [ ] Q060: Lib/PadicHodge (1 files, 543 lines, below 162 files) — needs Q055
- src/Lib/PadicHodge/RadiusLemma.lean

## [ ] Q061: Lib/PadicHodge/Kisin (1 files, 509 lines, below 162 files) — needs Q055
- src/Lib/PadicHodge/Kisin/PeriodMatrixFrame.lean

## [ ] Q062: Lib/GaloisRep/Main (1 files, 530 lines, below 162 files) — needs Q030, Q054, Q055
- src/Lib/GaloisRep/Main/LocalConditions.lean

## [ ] Q063: Lib/SiegelWeil/SingularForms (1 files, 842 lines, below 156 files) — needs Q041, Q044, Q056
- src/Lib/SiegelWeil/SingularForms/CentreCoefficients.lean

## [ ] Q064: Lib/CM (4 files, 2173 lines, below 153 files) — needs Q014
- src/Lib/CM/GoodReduction.lean
- src/Lib/CM/KroneckerLimit.lean
- src/Lib/CM/ConjugateCurve.lean
- src/Lib/CM/FiniteLattices.lean

## [ ] Q065: Lib/CM/FormalGroup + Lib/CM/Integrality (6 files, 2876 lines, below 151 files) — needs Q014, Q030, Q042, Q049, Q064
- src/Lib/CM/Integrality/Doubling.lean
- src/Lib/CM/Integrality/TorsionValues.lean
- src/Lib/CM/FormalGroup/IntegralParameter.lean
- src/Lib/CM/Integrality/IntegralSections.lean
- src/Lib/CM/Integrality/IsogenyIntegrality.lean
- src/Lib/CM/Integrality/LogTheta.lean

## [ ] Q066: Lib/PadicHodge (1 files, 1105 lines, below 149 files) — needs Q026, Q042, Q049, Q062
- src/Lib/PadicHodge/Characters.lean

## [ ] Q067: Lib/GaloisRep/Pseudocharacter (1 files, 654 lines, below 149 files) — needs Q020, Q027, Q036
- src/Lib/GaloisRep/Pseudocharacter/SemisimpleRepresentations.lean

## [ ] Q068: Lib/PadicHodge/Limit (1 files, 726 lines, below 146 files) — needs Q030, Q042, Q049, Q060, Q061, Q067
- src/Lib/PadicHodge/Limit/CrystallineLimit.lean

## [ ] Q069: Lib/ClassField/Avatar + Lib/ClassField/HeckeCharacter (2 files, 888 lines, below 142 files) — needs Q038, Q056, Q059, Q063, Q066, Q068
- src/Lib/ClassField/Avatar/HeckeBaseChange.lean
- src/Lib/ClassField/HeckeCharacter/TameModulus.lean

## [ ] Q070: New/Derivatives/Field (2 files, 1425 lines, below 139 files) — needs Q004, Q038
- src/New/Derivatives/Field/PrimeDecomposition.lean
- src/New/Derivatives/Field/WeilData.lean

## [ ] Q071: Lib/CM + Lib/CM/FormalGroup (3 files, 1555 lines, below 138 files) — needs Q004, Q012, Q064, Q065
- src/Lib/CM/ChowlaSelberg.lean
- src/Lib/CM/FormalGroup/PrimeNotation.lean
- src/Lib/CM/FormalGroup/InseparableDegree.lean

## [ ] Q072: New/Derivatives/Field + New/Derivatives/Vacuum (4 files, 2857 lines, below 137 files) — needs Q042, Q043, Q051, Q057, Q064, Q070, Q071
- src/New/Derivatives/Vacuum/TightFrames.lean
- src/New/Derivatives/Vacuum/IntegralVacuum.lean
- src/New/Derivatives/Field/ChosenPlaces.lean
- src/New/Derivatives/Vacuum/ShortVectors.lean

## [ ] Q073: Lib/Adelic/AutomorphicForms + Lib/Adelic/TraceFormula (3 files, 1843 lines, below 130 files) — needs Q024, Q035, Q038, Q047, Q052, Q058
- src/Lib/Adelic/AutomorphicForms/UnipotentRadical.lean
- src/Lib/Adelic/AutomorphicForms/Cuspidality.lean
- src/Lib/Adelic/TraceFormula/ChangingSigns.lean

## [ ] Q074: Lib/DiscreteSeries/Theta (4 files, 2380 lines, below 125 files) — needs Q034, Q037, Q046
- src/Lib/DiscreteSeries/Theta/FockJointHarmonics.lean
- src/Lib/DiscreteSeries/Theta/CasimirComparison.lean
- src/Lib/DiscreteSeries/Theta/BlockRule.lean
- src/Lib/DiscreteSeries/Theta/LocalCorrespondence.lean

## [ ] Q075: Lib/LocalGL/Green + Lib/LocalGL/Shintani (4 files, 2779 lines, below 124 files) — needs Q005, Q007, Q023, Q042, Q049
- src/Lib/LocalGL/Shintani/CosetRootChoice.lean
- src/Lib/LocalGL/Shintani/CosetDescent.lean
- src/Lib/LocalGL/Green/LabelCharacters.lean
- src/Lib/LocalGL/Shintani/LiftingGreenCharacters.lean

## [ ] Q076: Lib/Weil (2 files, 1720 lines, below 123 files) — needs Q059, Q073, Q074
- src/Lib/Weil/Lift.lean
- src/Lib/Weil/Seesaw.lean

## [ ] Q077: Lib/Weil/CompactLift + Lib/Weil/DualPair + Lib/Weil/Unramified (3 files, 1653 lines, below 118 files) — needs Q051, Q059, Q063, Q069, Q076
- src/Lib/Weil/Unramified/HeckeTransfer.lean
- src/Lib/Weil/CompactLift/ThetaKernelDefs.lean
- src/Lib/Weil/DualPair/ThetaIntegrals.lean

## [ ] Q078: Lib/DiscreteSeries/Bessel (3 files, 2303 lines, below 114 files) — needs Q015, Q018, Q058
- src/Lib/DiscreteSeries/Bessel/Basic.lean
- src/Lib/DiscreteSeries/Bessel/UnipotentHaarMeasure.lean
- src/Lib/DiscreteSeries/Bessel/SchurBound.lean

## [ ] Q079: New/UpperBound/Objects + New/UpperBound/Seesaw (3 files, 2273 lines, below 108 files) — needs Q038, Q051, Q056, Q057, Q072, Q075
- src/New/UpperBound/Seesaw/AdmissibleCombinations.lean
- src/New/UpperBound/Objects/LabelsAndIndexTypes.lean
- src/New/UpperBound/Objects/LiftLawsModuloN.lean

## [ ] Q081: Lib/GLn + Lib/GLn/Branching (2 files, 1866 lines, below 105 files) — needs Q036, Q053
- src/Lib/GLn/Dual.lean
- src/Lib/GLn/Branching/NormBound.lean

## [ ] Q082: New/Spanning/Bessel (2 files, 1276 lines, below 104 files) — needs Q078, Q080
- src/New/Spanning/Bessel/Basic.lean
- src/New/Spanning/Bessel/Orthonormality.lean

## [ ] Q083: Lib/GLn/Branching (1 files, 526 lines, below 101 files) — needs Q081
- src/Lib/GLn/Branching/IntegralMap.lean

## [ ] Q084: New/UpperBound/Objects (4 files, 2639 lines, below 98 files) — needs Q052, Q069, Q074, Q077, Q079, Q083
- src/New/UpperBound/Objects/Weights.lean
- src/New/UpperBound/Objects/LiftChains.lean
- src/New/UpperBound/Objects/Columns.lean
- src/New/UpperBound/Objects/InsertBlock.lean

## [ ] Q085: Lib/Weil/CompactLift + Lib/Weil/DualPair + Lib/Weil/MixedModel + Lib/Weil/Periods (5 files, 2273 lines, below 96 files) — needs Q001, Q042, Q048, Q051, Q057, Q059, Q069, Q076, Q077
- src/Lib/Weil/MixedModel/AdaptedSplitting.lean
- src/Lib/Weil/CompactLift/DefiniteThetaLift.lean
- src/Lib/Weil/DualPair/HolomorphicData.lean
- src/Lib/Weil/Periods/Equivariant.lean
- src/Lib/Weil/Periods/BesselIntegral.lean

## [ ] Q086: New/UpperBound/Objects (3 files, 3009 lines, below 91 files) — needs Q057, Q069, Q076, Q077, Q079, Q081, Q084
- src/New/UpperBound/Objects/AuxiliaryPair.lean
- src/New/UpperBound/Objects/Parameters.lean
- src/New/UpperBound/Objects/Rows.lean

## [ ] Q087: New/Spanning/Unfolding (2 files, 1712 lines, below 89 files) — needs Q016, Q028, Q052, Q082
- src/New/Spanning/Unfolding/Setup.lean
- src/New/Spanning/Unfolding/BesselLevelStructure.lean

## [ ] Q088: New/UpperBound/Kernels + New/UpperBound/Size (2 files, 1915 lines, below 82 files) — needs Q056, Q059, Q071, Q072, Q077, Q079, Q081, Q084
- src/New/UpperBound/Kernels/JetConjugatesAndBounds.lean
- src/New/UpperBound/Size/ShortColumns.lean

## [ ] Q089: Lib/SiegelWeil/Formula (2 files, 1791 lines, below 81 files) — needs Q059, Q077
- src/Lib/SiegelWeil/Formula/LagrangianZeroTerms.lean
- src/Lib/SiegelWeil/Formula/WeilRange.lean

## [ ] Q090: New/Spanning/Frames + New/Spanning/Multiplicities + New/Spanning/RemainingTerms (4 files, 1909 lines, below 77 files) — needs Q028, Q047, Q058, Q086, Q087
- src/New/Spanning/RemainingTerms/Box.lean
- src/New/Spanning/Multiplicities/HeckeEigensystems.lean
- src/New/Spanning/Frames/Lengths.lean
- src/New/Spanning/Frames/TwoGauges.lean

## [ ] Q091: Lib/SiegelWeil/SingularForms + Lib/SiegelWeil/Tower + Lib/SiegelWeil/UnramifiedSeries (3 files, 1896 lines, below 71 files) — needs Q045, Q056, Q057, Q063, Q069, Q085
- src/Lib/SiegelWeil/SingularForms/UnimodularCoefficients.lean
- src/Lib/SiegelWeil/Tower/LineTerms.lean
- src/Lib/SiegelWeil/UnramifiedSeries/VacuumCoefficients.lean

## [ ] Q093: Lib/Weil/MixedModel + Lib/Weil/Periods (2 files, 1626 lines, below 66 files) — needs Q001, Q041, Q043, Q077, Q091
- src/Lib/Weil/MixedModel/Slices.lean
- src/Lib/Weil/Periods/DescentVanishing.lean

## [ ] Q094: Lib/General/NumberTheory (1 files, 802 lines, below 64 files) — needs Q011, Q013, Q042
- src/Lib/General/NumberTheory/LatticeCovolumes.lean

## [ ] Q095: New/Spanning/RemainingTerms + New/Spanning/Unfolding (4 files, 2447 lines, below 63 files) — needs Q016, Q045, Q087, Q090, Q094
- src/New/Spanning/RemainingTerms/SiegelLemma.lean
- src/New/Spanning/RemainingTerms/Discriminants.lean
- src/New/Spanning/Unfolding/Terms.lean
- src/New/Spanning/RemainingTerms/OrbitSize.lean

## [ ] Q096: Lib/PadicComparison/Descent (2 files, 1561 lines, below 62 files) — needs Q031, Q092
- src/Lib/PadicComparison/Descent/TestCovers.lean
- src/Lib/PadicComparison/Descent/AlmostDescent.lean

## [ ] Q097: Lib/DiscreteSeries/Bruhat (6 files, 2241 lines, below 60 files) — needs Q058, Q078
- src/Lib/DiscreteSeries/Bruhat/BigCell.lean
- src/Lib/DiscreteSeries/Bruhat/QuadricBlocks.lean
- src/Lib/DiscreteSeries/Bruhat/FourierKernels.lean
- src/Lib/DiscreteSeries/Bruhat/ComplexPlace.lean
- src/Lib/DiscreteSeries/Bruhat/SphereFibres.lean
- src/Lib/DiscreteSeries/Bruhat/FloorFibre.lean

## [ ] Q098: New/Spanning/RemainingTerms + New/Spanning/Unfolding (4 files, 2940 lines, below 59 files) — needs Q095, Q097
- src/New/Spanning/Unfolding/Link.lean
- src/New/Spanning/RemainingTerms/BorderedDeterminant.lean
- src/New/Spanning/Unfolding/ReducedPoints.lean
- src/New/Spanning/Unfolding/Packing.lean

## [ ] Q099: New/Determinant/AuxiliaryForms + New/Determinant/Exchange + New/Determinant/Norms (3 files, 1058 lines, below 59 files) — needs Q086, Q093
- src/New/Determinant/Norms/VectorKernel.lean
- src/New/Determinant/Exchange/NegativeIndices.lean
- src/New/Determinant/AuxiliaryForms/GridPaths.lean

## [ ] Q100: Lib/SiegelWeil/RallisInner + Lib/SiegelWeil/UnramifiedSeries (3 files, 2313 lines, below 59 files) — needs Q089, Q091
- src/Lib/SiegelWeil/UnramifiedSeries/RallisSeries.lean
- src/Lib/SiegelWeil/RallisInner/Doubling.lean
- src/Lib/SiegelWeil/RallisInner/SharpData.lean

## [ ] Q101: Lib/PadicComparison + Lib/PadicComparison/HodgeTate (3 files, 1692 lines, below 59 files) — needs Q017, Q027, Q092, Q096
- src/Lib/PadicComparison/HodgeTate/ExtCocycles.lean
- src/Lib/PadicComparison/HodgeTate/GenericFibre.lean
- src/Lib/PadicComparison/ToricTower.lean

## [ ] Q102: New/OneLift + New/OneLift/ComparisonOperator + New/OneLift/HeckeValues (3 files, 2264 lines, below 58 files) — needs Q075, Q085, Q086, Q088, Q099
- src/New/OneLift/HeckeValues/CharacterLift.lean
- src/New/OneLift/TestedForms.lean
- src/New/OneLift/ComparisonOperator/ExchangeData.lean

## [ ] Q103: Lib/Shimura/ThetaModuli (2 files, 2094 lines, below 56 files) — needs Q042, Q052
- src/Lib/Shimura/ThetaModuli/FlatClosure.lean
- src/Lib/Shimura/ThetaModuli/PELThetaTori.lean

## [ ] Q104: Lib/Cohomology + Lib/Cohomology/ProperBaseChange (2 files, 1631 lines, below 55 files) — needs Q003, Q027, Q092, Q101
- src/Lib/Cohomology/TorsionTheories.lean
- src/Lib/Cohomology/ProperBaseChange/LineCharts.lean

## [ ] Q105: Lib/Shimura + Lib/Shimura/ThetaModuli + Lib/Shimura/Transfer (4 files, 2014 lines, below 54 files) — needs Q033, Q042, Q052, Q073, Q103
- src/Lib/Shimura/ThetaGroup.lean
- src/Lib/Shimura/ArcExtension.lean
- src/Lib/Shimura/Transfer/MarkedPairs.lean
- src/Lib/Shimura/ThetaModuli/ThetaFamilyRigidity.lean

## [ ] Q106: Lib/SiegelWeil/Tower (6 files, 3338 lines, below 51 files) — needs Q045, Q069, Q077, Q091, Q093
- src/Lib/SiegelWeil/Tower/LineGaussSums.lean
- src/Lib/SiegelWeil/Tower/RealConeIntegral.lean
- src/Lib/SiegelWeil/Tower/FiniteTateIntegral.lean
- src/Lib/SiegelWeil/Tower/ConstantTerm.lean
- src/Lib/SiegelWeil/Tower/LargeSideConstantTerm.lean
- src/Lib/SiegelWeil/Tower/TestVector.lean

## [ ] Q107: Lib/PadicComparison/HodgeTate + Lib/PadicComparison/Primitive (3 files, 1875 lines, below 51 files) — needs Q031, Q050, Q096, Q101, Q104
- src/Lib/PadicComparison/Primitive/PeriodCoefficients.lean
- src/Lib/PadicComparison/Primitive/Periods.lean
- src/Lib/PadicComparison/HodgeTate/Map.lean

## [ ] Q108: New/Derivatives/Divisibility + New/Derivatives/FormalGroup + New/Derivatives/Vacuum (5 files, 1606 lines, below 50 files) — needs Q010b, Q043, Q065, Q072, Q079
- src/New/Derivatives/FormalGroup/Resolution.lean
- src/New/Derivatives/Divisibility/NormalForm.lean
- src/New/Derivatives/Divisibility/NullFrames.lean
- src/New/Derivatives/Vacuum/Scale.lean
- src/New/Derivatives/Vacuum/JetIntegrality.lean

## [ ] Q109: Lib/DiscreteSeries/Character (4 files, 3121 lines, below 50 files) — needs Q036, Q046
- src/Lib/DiscreteSeries/Character/WeylCharacterFormula.lean
- src/Lib/DiscreteSeries/Character/OpenOrbitIntegral.lean
- src/Lib/DiscreteSeries/Character/MultiplicityOrbitalIntegral.lean
- src/Lib/DiscreteSeries/Character/FormalDegree.lean

## [ ] Q110: Lib/CM/FormalGroup (1 files, 319 lines, below 49 files) — needs Q065, Q071
- src/Lib/CM/FormalGroup/FormalParameter.lean

## [ ] Q111: New/Derivatives/FormalGroup (3 files, 1662 lines, below 48 files) — needs Q072, Q108, Q110
- src/New/Derivatives/FormalGroup/FrobeniusCongruence.lean
- src/New/Derivatives/FormalGroup/Exponent.lean
- src/New/Derivatives/FormalGroup/ThetaProducts.lean

## [ ] Q112: Lib/Shimura/HeckeTower + Lib/Shimura/Uniformisation (2 files, 1927 lines, below 48 files) — needs Q024, Q033, Q042, Q052, Q103, Q105
- src/Lib/Shimura/HeckeTower/Model.lean
- src/Lib/Shimura/Uniformisation/BallModel.lean

## [ ] Q113: New/Determinant/Exchange (3 files, 1843 lines, below 47 files) — needs Q106
- src/New/Determinant/Exchange/MatchingPartners.lean
- src/New/Determinant/Exchange/StableSpacesStandardData.lean
- src/New/Determinant/Exchange/EquivariantDifference.lean

## [ ] Q114: Lib/Cohomology/ProjectiveLine (2 files, 1603 lines, below 47 files) — needs Q104, Q107
- src/Lib/Cohomology/ProjectiveLine/ChernClass.lean
- src/Lib/Cohomology/ProjectiveLine/PerfectLine.lean

## [ ] Q115: Lib/Cohomology/Etale + Lib/Cohomology/ProperBaseChange (3 files, 2758 lines, below 46 files) — needs Q031, Q033, Q092, Q104, Q114
- src/Lib/Cohomology/ProperBaseChange/SubringSplitting.lean
- src/Lib/Cohomology/Etale/ProperFunctors.lean
- src/Lib/Cohomology/ProperBaseChange/Theorem.lean

## [ ] Q116: New/Spanning/Unfolding (3 files, 2991 lines, below 45 files) — needs Q001, Q078, Q082, Q098
- src/New/Spanning/Unfolding/CutoffIntegral.lean
- src/New/Spanning/Unfolding/AmplitudeSums.lean
- src/New/Spanning/Unfolding/Climbing.lean

## [ ] Q117: New/Determinant/Chain + New/Determinant/Norms (2 files, 1593 lines, below 45 files) — needs Q090, Q100, Q102, Q113
- src/New/Determinant/Norms/AdjointThetaLift.lean
- src/New/Determinant/Chain/SquareLaw.lean

## [ ] Q118: Lib/Cohomology/Hodge + Lib/Cohomology/ProjectiveLine (3 files, 2470 lines, below 44 files) — needs Q092, Q096, Q101, Q114, Q115
- src/Lib/Cohomology/ProjectiveLine/TiltedLineFormula.lean
- src/Lib/Cohomology/Hodge/DepthVanishing.lean
- src/Lib/Cohomology/Hodge/GrothendieckSymbol.lean

## [ ] Q119: New/Spanning/Frames (5 files, 3314 lines, below 43 files) — needs Q058, Q090, Q097
- src/New/Spanning/Frames/Levels.lean
- src/New/Spanning/Frames/Correlations.lean
- src/New/Spanning/Frames/QuadricVolumes.lean
- src/New/Spanning/Frames/QuadricPlancherel.lean
- src/New/Spanning/Frames/Depth.lean

## [ ] Q120: Lib/GaloisRep/BaseChange (4 files, 3151 lines, below 43 files) — needs Q024, Q026, Q038, Q052, Q057
- src/Lib/GaloisRep/BaseChange/CommutingHeckeFamilies.lean
- src/Lib/GaloisRep/BaseChange/GlobalRoot.lean
- src/Lib/GaloisRep/BaseChange/StepMatchingPairs.lean
- src/Lib/GaloisRep/BaseChange/CongruenceLevelMatching.lean

## [ ] Q121: New/OneLift/ComparisonOperator + New/OneLift/HeckeValues (3 files, 2024 lines, below 42 files) — needs Q057, Q102, Q113, Q117
- src/New/OneLift/HeckeValues/CharacterLiftNorm.lean
- src/New/OneLift/ComparisonOperator/OneExchange.lean
- src/New/OneLift/ComparisonOperator/GluedLattices.lean

## [ ] Q122: Lib/Shimura/Uniformisation (3 files, 1738 lines, below 41 files) — needs Q033, Q042, Q105, Q112
- src/Lib/Shimura/Uniformisation/AppellHumbert.lean
- src/Lib/Shimura/Uniformisation/TorusModel.lean
- src/Lib/Shimura/Uniformisation/ModelExists.lean

## [ ] Q123: Lib/Shimura/CongruenceRelation + Lib/Shimura/TraceFormula (3 files, 2347 lines, below 41 files) — needs Q016, Q033, Q105, Q112
- src/Lib/Shimura/TraceFormula/DefiniteTrace.lean
- src/Lib/Shimura/TraceFormula/MarkedDefiniteSums.lean
- src/Lib/Shimura/CongruenceRelation/KernelReduction.lean

## [ ] Q124: Lib/PadicComparison/Duality (2 files, 1707 lines, below 41 files) — needs Q114, Q118
- src/Lib/PadicComparison/Duality/LineIntegration.lean
- src/Lib/PadicComparison/Duality/GoodPairs.lean

## [ ] Q125: New/Determinant/AuxiliaryForms + New/Determinant/Twist (3 files, 1223 lines, below 40 files) — needs Q059, Q088, Q099, Q102, Q117, Q121
- src/New/Determinant/Twist/FitTwists.lean
- src/New/Determinant/AuxiliaryForms/PathData.lean
- src/New/Determinant/AuxiliaryForms/RegularParameters.lean

## [ ] Q126: Lib/LocalGL/Iwahori (4 files, 2692 lines, below 40 files) — needs Q007, Q023, Q024, Q042, Q075
- src/Lib/LocalGL/Iwahori/QuadraticRelation.lean
- src/Lib/LocalGL/Iwahori/HeckeDegrees.lean
- src/Lib/LocalGL/Iwahori/SphericalExponents.lean
- src/Lib/LocalGL/Iwahori/SortedExponents.lean

## [ ] Q127: New/Derivatives/Divisibility + New/Derivatives/Sharpness + New/Derivatives/Vacuum (3 files, 1856 lines, below 39 files) — needs Q072, Q088, Q108, Q111
- src/New/Derivatives/Divisibility/Count.lean
- src/New/Derivatives/Sharpness/NearPairs.lean
- src/New/Derivatives/Vacuum/StandardDataProducts.lean

## [ ] Q128: Lib/Cohomology + Lib/Cohomology/PointClass + Lib/Cohomology/ProjectiveLine (3 files, 1640 lines, below 39 files) — needs Q027, Q118, Q124
- src/Lib/Cohomology/ProjectiveLine/ConstantLineFormula.lean
- src/Lib/Cohomology/SmoothBaseChange.lean
- src/Lib/Cohomology/PointClass/NoetherNormalization.lean

## [ ] Q129: Lib/Cohomology/Hodge (3 files, 1689 lines, below 38 files) — needs Q003, Q092, Q118
- src/Lib/Cohomology/Hodge/Kunneth.lean
- src/Lib/Cohomology/Hodge/DiagonalClass.lean
- src/Lib/Cohomology/Hodge/FixedPointFormula.lean

## [ ] Q130: Lib/Shimura/IntegralModel (2 files, 1550 lines, below 37 files) — needs Q049, Q112, Q122, Q123
- src/Lib/Shimura/IntegralModel/UniversalFamily.lean
- src/Lib/Shimura/IntegralModel/BallImmersion.lean

## [ ] Q131: Lib/Cohomology/PointClass (3 files, 2227 lines, below 37 files) — needs Q107, Q118, Q128, Q129
- src/Lib/Cohomology/PointClass/ProjectiveSpace.lean
- src/Lib/Cohomology/PointClass/ProjectiveNonvanishing.lean
- src/Lib/Cohomology/PointClass/LinearIndependence.lean

## [ ] Q132: Lib/PadicComparison/Crystalline + Lib/PadicComparison/HodgeTate + Lib/PadicComparison/Primitive (4 files, 1665 lines, below 36 files) — needs Q027, Q062, Q101, Q107, Q128
- src/Lib/PadicComparison/Primitive/ComparisonTheorem.lean
- src/Lib/PadicComparison/HodgeTate/GaloisWeight.lean
- src/Lib/PadicComparison/Crystalline/DividedPowerEnvelope.lean
- src/Lib/PadicComparison/HodgeTate/PeriodMap.lean

## [ ] Q133: Lib/GaloisRep/Main + Lib/GaloisRep/Pseudocharacter (4 files, 1831 lines, below 36 files) — needs Q030, Q051, Q053, Q066, Q067, Q085, Q100
- src/Lib/GaloisRep/Main/AttachedRepresentations.lean
- src/Lib/GaloisRep/Main/ThetaLift.lean
- src/Lib/GaloisRep/Main/DivisibleSelmerModules.lean
- src/Lib/GaloisRep/Pseudocharacter/Pseudorepresentations.lean

## [ ] Q134: Lib/Shimura/GoodReduction + Lib/Shimura/ThetaNormality + Lib/Shimura/Transfer (3 files, 1748 lines, below 35 files) — needs Q042, Q052, Q103, Q105, Q112
- src/Lib/Shimura/Transfer/Lefschetz.lean
- src/Lib/Shimura/ThetaNormality/RiemannRelation.lean
- src/Lib/Shimura/GoodReduction/GaussSums.lean

## [ ] Q135: Lib/Shimura/Deformation + Lib/Shimura/TraceFormula (3 files, 1752 lines, below 35 files) — needs Q112, Q123, Q126
- src/Lib/Shimura/Deformation/TangentCount.lean
- src/Lib/Shimura/Deformation/TangentBound.lean
- src/Lib/Shimura/TraceFormula/TestFunction.lean

## [ ] Q136: Lib/PadicComparison + Lib/PadicComparison/Crystalline (2 files, 2107 lines, below 35 files) — needs Q107, Q132
- src/Lib/PadicComparison/Crystalline/ComparisonMap.lean
- src/Lib/PadicComparison/CrystallineFrobenius.lean

## [ ] Q137: Lib/ClassField + Lib/ClassField/GreenbergWiles (2 files, 1596 lines, below 35 files) — needs Q026, Q038, Q120
- src/Lib/ClassField/Grunwald.lean
- src/Lib/ClassField/GreenbergWiles/SelmerLevels.lean

## [ ] Q138: New/Spanning/Frames (4 files, 2801 lines, below 34 files) — needs Q082, Q119
- src/New/Spanning/Frames/Densities.lean
- src/New/Spanning/Frames/OneFrame.lean
- src/New/Spanning/Frames/Gains.lean
- src/New/Spanning/Frames/Shells.lean

## [ ] Q139: Lib/Shimura/GoodReduction + Lib/Shimura/ThetaModuli (3 files, 2647 lines, below 34 files) — needs Q103, Q122, Q130, Q134, Q135
- src/Lib/Shimura/ThetaModuli/FamilyFromPoints.lean
- src/Lib/Shimura/GoodReduction/MultiplicativeNorm.lean
- src/Lib/Shimura/ThetaModuli/UniversalFamily.lean

## [ ] Q140: Lib/Shimura/CongruenceRelation + Lib/Shimura/Transfer (3 files, 1985 lines, below 34 files) — needs Q053, Q109, Q123, Q128, Q130, Q134, Q135
- src/Lib/Shimura/CongruenceRelation/HeckeNeighbours.lean
- src/Lib/Shimura/CongruenceRelation/EichlerShimura.lean
- src/Lib/Shimura/Transfer/WeightOccurs.lean

## [ ] Q141: Lib/PadicHodge + Lib/PadicHodge/Limit (2 files, 1819 lines, below 34 files) — needs Q054, Q062, Q068
- src/Lib/PadicHodge/Limit/TraceLimit.lean
- src/Lib/PadicHodge/BlochKato.lean

## [ ] Q142: Lib/GaloisRep/BaseChange + Lib/GaloisRep/Main (3 files, 2163 lines, below 34 files) — needs Q016, Q044, Q052, Q057, Q066, Q120, Q123, Q133, Q137, Q141
- src/Lib/GaloisRep/Main/QuadraticStep.lean
- src/Lib/GaloisRep/Main/CuspidalTypes.lean
- src/Lib/GaloisRep/BaseChange/TwistedTraceIdentity.lean

## [ ] Q143: Lib/Cohomology (1 files, 295 lines, below 34 files) — needs Q131
- src/Lib/Cohomology/WoodsHole.lean

## [ ] Q144: Lib/Shimura + Lib/Shimura/IntegralModel (3 files, 1719 lines, below 33 files) — needs Q068, Q112, Q130, Q134, Q136, Q140, Q142, Q143
- src/Lib/Shimura/IntegralModel/TowerExistence.lean
- src/Lib/Shimura/IntegralModel/PELDataExistence.lean
- src/Lib/Shimura/Eigenspace.lean

## [ ] Q145: Lib/GaloisRep + Lib/GaloisRep/BaseChange (3 files, 2154 lines, below 33 files) — needs Q030, Q057, Q120, Q133, Q142
- src/Lib/GaloisRep/KillingPolynomials.lean
- src/Lib/GaloisRep/WeightCongruence.lean
- src/Lib/GaloisRep/BaseChange/PrimeDegreeTransfer.lean

## [ ] Q146: New/OneLift/ComparisonOperator + New/OneLift/HeckeValues (4 files, 1731 lines, below 32 files) — needs Q088, Q102, Q106, Q121, Q125
- src/New/OneLift/HeckeValues/TwistedRatio.lean
- src/New/OneLift/HeckeValues/CentralAction.lean
- src/New/OneLift/ComparisonOperator/DeterminantProducts.lean
- src/New/OneLift/ComparisonOperator/LineCoordinates.lean

## [ ] Q147: Lib/GaloisRep/Main (3 files, 2051 lines, below 32 files) — needs Q069, Q133, Q139, Q140, Q142, Q144, Q145
- src/Lib/GaloisRep/Main/SeedRepresentation.lean
- src/Lib/GaloisRep/Main/SplitCase.lean
- src/Lib/GaloisRep/Main/OddRank.lean

## [ ] Q148: Lib/SiegelWeil/OneVector (6 files, 2405 lines, below 31 files) — needs Q045, Q058, Q085, Q089, Q097
- src/Lib/SiegelWeil/OneVector/FinitePlaceDensity.lean
- src/Lib/SiegelWeil/OneVector/ResidueClasses.lean
- src/Lib/SiegelWeil/OneVector/ClassGaussSums.lean
- src/Lib/SiegelWeil/OneVector/SemilocalDensityBounds.lean
- src/Lib/SiegelWeil/OneVector/StandardQuadrics.lean
- src/Lib/SiegelWeil/OneVector/SiegelClassSum.lean

## [ ] Q149: Lib/DiscreteSeries/Bessel + Lib/DiscreteSeries/Haar + Lib/DiscreteSeries/Holomorphic (4 files, 2026 lines, below 31 files) — needs Q015, Q046, Q078, Q085
- src/Lib/DiscreteSeries/Haar/GramFibre.lean
- src/Lib/DiscreteSeries/Bessel/FrameFibre.lean
- src/Lib/DiscreteSeries/Holomorphic/ModelFunction.lean
- src/Lib/DiscreteSeries/Holomorphic/PeaksAwayFromCusp.lean

## [ ] Q150: Lib/Adelic/AutomorphicForms + Lib/Adelic/TraceFormula + Lib/Adelic/Witt (7 files, 1864 lines, below 31 files) — needs Q007, Q015, Q016, Q024, Q047, Q057, Q083
- src/Lib/Adelic/AutomorphicForms/BlockPeriods.lean
- src/Lib/Adelic/TraceFormula/TestFunction.lean
- src/Lib/Adelic/Witt/SmoothWitt.lean
- src/Lib/Adelic/TraceFormula/Stretch.lean
- src/Lib/Adelic/TraceFormula/KernelBound.lean
- src/Lib/Adelic/TraceFormula/IsotropicStabiliser.lean
- src/Lib/Adelic/TraceFormula/FibreIntegral.lean

## [ ] Q151: New/Congruences/LocalLoss + New/Congruences/Selmer (4 files, 1998 lines, below 30 files) — needs Q026, Q038, Q062, Q072, Q133
- src/New/Congruences/Selmer/AuxiliaryPrimes.lean
- src/New/Congruences/Selmer/StickelbergerSystems.lean
- src/New/Congruences/Selmer/RootsOfUnity.lean
- src/New/Congruences/LocalLoss/Basic.lean

## [ ] Q152: New/Appendix/DiscreteSeries (6 files, 2943 lines, below 30 files) — needs Q007, Q034, Q046
- src/New/Appendix/DiscreteSeries/SteepParameters.lean
- src/New/Appendix/DiscreteSeries/MinorSecondOrder.lean
- src/New/Appendix/DiscreteSeries/OneMinor.lean
- src/New/Appendix/DiscreteSeries/Positions.lean
- src/New/Appendix/DiscreteSeries/Localization.lean
- src/New/Appendix/DiscreteSeries/GaussianShape.lean

## [ ] Q153: Lib/Weil/Periods (6 files, 2780 lines, below 30 files) — needs Q048, Q059, Q085, Q150
- src/Lib/Weil/Periods/ConstantTerm.lean
- src/Lib/Weil/Periods/PointLattice.lean
- src/Lib/Weil/Periods/RealAndFinitePoints.lean
- src/Lib/Weil/Periods/StringPowers.lean
- src/Lib/Weil/Periods/GradedLattice.lean
- src/Lib/Weil/Periods/Unfolding.lean

## [ ] Q154: Lib/SiegelWeil + Lib/SiegelWeil/Formula + Lib/SiegelWeil/Tower (3 files, 1129 lines, below 30 files) — needs Q085, Q089, Q091, Q100, Q106, Q149
- src/Lib/SiegelWeil/Formula/StrongApproximation.lean
- src/Lib/SiegelWeil/Tower/FunctionalEquation.lean
- src/Lib/SiegelWeil/Reproduction.lean

## [ ] Q155: New/UpperBound/Divisibility (3 files, 1456 lines, below 29 files) — needs Q127
- src/New/UpperBound/Divisibility/JetExponent.lean
- src/New/UpperBound/Divisibility/MarkedPrimes.lean
- src/New/UpperBound/Divisibility/SetupAtLevel.lean

## [ ] Q156: New/Determinant/Exchange (3 files, 2661 lines, below 29 files) — needs Q099, Q106, Q113, Q154
- src/New/Determinant/Exchange/LargeTriple.lean
- src/New/Determinant/Exchange/RemovingPlanes.lean
- src/New/Determinant/Exchange/RealVectors.lean

## [ ] Q157: New/Derivatives/Sharpness + New/Derivatives/Vacuum (4 files, 1869 lines, below 29 files) — needs Q108, Q111, Q127
- src/New/Derivatives/Vacuum/Divisibility.lean
- src/New/Derivatives/Sharpness/OneCurve.lean
- src/New/Derivatives/Sharpness/LeastValuation.lean
- src/New/Derivatives/Sharpness/Couplings.lean

## [ ] Q158: Lib/Weil/DualPair + Lib/Weil/MixedModel (2 files, 670 lines, below 29 files) — needs Q059, Q069, Q077, Q106
- src/Lib/Weil/DualPair/TwoEdges.lean
- src/Lib/Weil/MixedModel/TargetZeroTerm.lean

## [ ] Q159: Lib/GaloisRep/BaseChange + Lib/GaloisRep/LocalGlobal (3 files, 1620 lines, below 29 files) — needs Q057, Q075, Q126, Q145
- src/Lib/GaloisRep/LocalGlobal/LocalFormTypes.lean
- src/Lib/GaloisRep/BaseChange/IwahoriEigenforms.lean
- src/Lib/GaloisRep/BaseChange/ShintaniLift.lean

## [ ] Q160: Lib/ClassField/Avatar + Lib/ClassField/GaloisCohomology + Lib/ClassField/GreenbergWiles + Lib/ClassField/LocalDuality (4 files, 2327 lines, below 29 files) — needs Q027, Q030, Q038, Q055, Q137, Q141, Q147
- src/Lib/ClassField/Avatar/LocalGlobalCompatibility.lean
- src/Lib/ClassField/LocalDuality/CrystallineDuality.lean
- src/Lib/ClassField/GaloisCohomology/TameSelmerCocycles.lean
- src/Lib/ClassField/GreenbergWiles/SplitPrimeReciprocity.lean

## [ ] Q161: New/UpperBound/Seesaw (5 files, 3235 lines, below 28 files) — needs Q051, Q079, Q085, Q086, Q102, Q153, Q158
- src/New/UpperBound/Seesaw/EdgePairEvaluation.lean
- src/New/UpperBound/Seesaw/LevelIdeles.lean
- src/New/UpperBound/Seesaw/StandardLines.lean
- src/New/UpperBound/Seesaw/NeighbourLattice.lean
- src/New/UpperBound/Seesaw/Sandwich.lean

## [ ] Q162: New/UpperBound/Kernels + New/UpperBound/Size (4 files, 1529 lines, below 28 files) — needs Q059, Q088, Q090, Q146, Q157
- src/New/UpperBound/Kernels/ThetaLiftGauge.lean
- src/New/UpperBound/Kernels/DefiniteKernelSize.lean
- src/New/UpperBound/Size/ClassCount.lean
- src/New/UpperBound/Size/Estimates.lean

## [ ] Q163: Lib/PadicHodge/Kisin (3 files, 2286 lines, below 28 files) — needs Q050, Q055, Q060, Q061, Q160
- src/Lib/PadicHodge/Kisin/KummerChartDeRham.lean
- src/Lib/PadicHodge/Kisin/Modules.lean
- src/Lib/PadicHodge/Kisin/FrameTheorem.lean

## [ ] Q164: Lib/GaloisRep/LocalGlobal + Lib/GaloisRep/Main (2 files, 1530 lines, below 28 files) — needs Q126, Q133, Q159, Q160
- src/Lib/GaloisRep/Main/AllRanks.lean
- src/Lib/GaloisRep/LocalGlobal/IwahoriCompatibility.lean

## [ ] Q165: New/Spanning/RemainingTerms (6 files, 3209 lines, below 26 files) — needs Q019, Q095, Q098
- src/New/Spanning/RemainingTerms/Data.lean
- src/New/Spanning/RemainingTerms/FrameCount.lean
- src/New/Spanning/RemainingTerms/OrthogonalLifts.lean
- src/New/Spanning/RemainingTerms/LinkLattice.lean
- src/New/Spanning/RemainingTerms/FrameParts.lean
- src/New/Spanning/RemainingTerms/ColumnLattice.lean

## [ ] Q166: New/Spanning/Frames (4 files, 3020 lines, below 26 files) — needs Q087, Q119, Q138, Q148
- src/New/Spanning/Frames/StandardLevel.lean
- src/New/Spanning/Frames/BesselVector.lean
- src/New/Spanning/Frames/TopCorrelation.lean
- src/New/Spanning/Frames/FiniteDepth.lean

## [ ] Q167: New/Determinant/Exchange (4 files, 2815 lines, below 26 files) — needs Q059, Q076, Q106, Q117, Q150, Q154, Q156, Q158
- src/New/Determinant/Exchange/ConeImage.lean
- src/New/Determinant/Exchange/VanishingDescends.lean
- src/New/Determinant/Exchange/TheoremForPartners.lean
- src/New/Determinant/Exchange/OneSquare.lean

## [ ] Q168: New/Congruences/Lifting (3 files, 3209 lines, below 25 files) — needs Q163
- src/New/Congruences/Lifting/ExponentLattices.lean
- src/New/Congruences/Lifting/HodgeExpansion.lean
- src/New/Congruences/Lifting/CupProductBound.lean

## [ ] Q169: New/Appendix/DiscreteSeries (3 files, 2045 lines, below 25 files) — needs Q040, Q042, Q152
- src/New/Appendix/DiscreteSeries/StationaryPosition.lean
- src/New/Appendix/DiscreteSeries/Periods.lean
- src/New/Appendix/DiscreteSeries/PositionGroup.lean

## [ ] Q170: New/Spanning/Unfolding (2 files, 1530 lines, below 23 files) — needs Q116
- src/New/Spanning/Unfolding/TermStructure.lean
- src/New/Spanning/Unfolding/ReducedGroups.lean

## [ ] Q171: New/Spanning/Bessel (6 files, 3229 lines, below 22 files) — needs Q048, Q078, Q082, Q097, Q149, Q169
- src/New/Spanning/Bessel/GramSection.lean
- src/New/Spanning/Bessel/MeanValue.lean
- src/New/Spanning/Bessel/Average.lean
- src/New/Spanning/Bessel/SobolevBound.lean
- src/New/Spanning/Bessel/LargeFunction.lean
- src/New/Spanning/Bessel/SchurBound.lean

## [ ] Q172: Lib/GaloisRep + Lib/GaloisRep/LocalGlobal (2 files, 1367 lines, below 22 files) — needs Q159, Q164
- src/Lib/GaloisRep/LocalGlobal/LabelCompatibility.lean
- src/Lib/GaloisRep/TaylorWiles.lean

## [ ] Q173: New/Congruences/Lifting (5 files, 3202 lines, below 21 files) — needs Q168
- src/New/Congruences/Lifting/SidePoints.lean
- src/New/Congruences/Lifting/SafeMoves.lean
- src/New/Congruences/Lifting/LongGap.lean
- src/New/Congruences/Lifting/DeepPoints.lean
- src/New/Congruences/Lifting/TameCharts.lean

## [ ] Q174: New/Congruences/GaloisRepresentations (3 files, 2208 lines, below 21 files) — needs Q086, Q102, Q133, Q146, Q151, Q172
- src/New/Congruences/GaloisRepresentations/SelmerHypotheses.lean
- src/New/Congruences/GaloisRepresentations/AttachedRepresentations.lean
- src/New/Congruences/GaloisRepresentations/RowsAndColumnsFromLabels.lean

## [ ] Q175: Lib/Adelic/TraceFormula (8 files, 3328 lines, below 21 files) — needs Q024, Q048, Q052, Q073, Q075, Q150
- src/Lib/Adelic/TraceFormula/CoprimeFactors.lean
- src/Lib/Adelic/TraceFormula/Convergence.lean
- src/Lib/Adelic/TraceFormula/ReduciblePolynomials.lean
- src/Lib/Adelic/TraceFormula/OrbitalUnfolding.lean
- src/Lib/Adelic/TraceFormula/LineCount.lean
- src/Lib/Adelic/TraceFormula/OffPlace.lean
- src/Lib/Adelic/TraceFormula/LineDeterminant.lean
- src/Lib/Adelic/TraceFormula/CuspidalType.lean

## [ ] Q176: New/UpperBound/Divisibility + New/UpperBound/ElementaryDivisors + New/UpperBound/Objects (5 files, 1822 lines, below 20 files) — needs Q019, Q086, Q155, Q161, Q162
- src/New/UpperBound/Objects/RowChain.lean
- src/New/UpperBound/Objects/PoincareMap.lean
- src/New/UpperBound/Objects/CharactersAtLevel.lean
- src/New/UpperBound/Divisibility/ChainValuation.lean
- src/New/UpperBound/ElementaryDivisors/TwistingData.lean

## [ ] Q177: New/Spanning/RemainingTerms (5 files, 3076 lines, below 20 files) — needs Q098, Q116, Q165, Q170
- src/New/Spanning/RemainingTerms/OneRealPlace.lean
- src/New/Spanning/RemainingTerms/SchurTest.lean
- src/New/Spanning/RemainingTerms/SchurOrbit.lean
- src/New/Spanning/RemainingTerms/LinkVectors.lean
- src/New/Spanning/RemainingTerms/Denominators.lean

## [ ] Q178: New/Spanning/MainTerm (5 files, 3248 lines, below 20 files) — needs Q012, Q087, Q090, Q116, Q166
- src/New/Spanning/MainTerm/Frequencies.lean
- src/New/Spanning/MainTerm/GlobalSieve.lean
- src/New/Spanning/MainTerm/FillingLevel.lean
- src/New/Spanning/MainTerm/KloostermanSum.lean
- src/New/Spanning/MainTerm/GlobalToLocal.lean

## [ ] Q179: New/Spanning/Bessel + New/Spanning/Frames (4 files, 2805 lines, below 19 files) — needs Q006, Q014, Q082, Q097, Q098, Q119, Q149, Q171
- src/New/Spanning/Bessel/OpenCellBound.lean
- src/New/Spanning/Bessel/OpenCellPairing.lean
- src/New/Spanning/Bessel/CutTailBound.lean
- src/New/Spanning/Frames/RealPlaceGauge.lean

## [ ] Q180: New/Determinant/AuxiliaryForms (2 files, 1531 lines, below 19 files) — needs Q084, Q086, Q125, Q152, Q169, Q175, Q176
- src/New/Determinant/AuxiliaryForms/DeepLevelPoincarePeriod.lean
- src/New/Determinant/AuxiliaryForms/DeepLevelVanishing.lean

## [ ] Q181: New/Determinant/Chain (4 files, 2397 lines, below 18 files) — needs Q099, Q102, Q125, Q146, Q156, Q167, Q176
- src/New/Determinant/Chain/Moduli.lean
- src/New/Determinant/Chain/TriangleNorms.lean
- src/New/Determinant/Chain/TriangleLifts.lean
- src/New/Determinant/Chain/ChainNorms.lean

## [ ] Q182: New/Spanning/RemainingTerms (4 files, 2936 lines, below 17 files) — needs Q116, Q165, Q170, Q177, Q179
- src/New/Spanning/RemainingTerms/Size.lean
- src/New/Spanning/RemainingTerms/FramesOverLattice.lean
- src/New/Spanning/RemainingTerms/Cut.lean
- src/New/Spanning/RemainingTerms/LatticesOfCorank.lean

## [ ] Q183: New/Spanning/Frames (4 files, 2776 lines, below 17 files) — needs Q010b, Q082, Q138, Q166, Q179
- src/New/Spanning/Frames/RealShells.lean
- src/New/Spanning/Frames/FiberMeasures.lean
- src/New/Spanning/Frames/TopFloor.lean
- src/New/Spanning/Frames/RealBandLimits.lean

## [ ] Q184: New/OneLift/ComparisonOperator (3 files, 2462 lines, below 17 files) — needs Q102, Q121, Q125, Q146, Q149, Q162
- src/New/OneLift/ComparisonOperator/FirstFactors.lean
- src/New/OneLift/ComparisonOperator/ThetaKernelEstimates.lean
- src/New/OneLift/ComparisonOperator/GluedForms.lean

## [ ] Q185: Lib/ClassField/GreenbergWiles (4 files, 2380 lines, below 17 files) — needs Q026, Q160
- src/Lib/ClassField/GreenbergWiles/SelmerRelations.lean
- src/Lib/ClassField/GreenbergWiles/CocycleCounts.lean
- src/Lib/ClassField/GreenbergWiles/Relations.lean
- src/Lib/ClassField/GreenbergWiles/RelationsModL.lean

## [ ] Q186: New/Spanning/RemainingTerms (3 files, 1974 lines, below 16 files) — needs Q177, Q182
- src/New/Spanning/RemainingTerms/Gain.lean
- src/New/Spanning/RemainingTerms/Count.lean
- src/New/Spanning/RemainingTerms/Sum.lean

## [ ] Q187: New/Spanning/Frames (2 files, 1629 lines, below 16 files) — needs Q116, Q138, Q166, Q178
- src/New/Spanning/Frames/FiniteShells.lean
- src/New/Spanning/Frames/FixedLines.lean

## [ ] Q188: New/Congruences/Selmer (5 files, 3043 lines, below 16 files) — needs Q137, Q151, Q160, Q185
- src/New/Congruences/Selmer/SelmerData.lean
- src/New/Congruences/Selmer/OneSystem.lean
- src/New/Congruences/Selmer/Count.lean
- src/New/Congruences/Selmer/Mirror.lean
- src/New/Congruences/Selmer/Untied.lean

## [ ] Q189: New/Congruences/Lifting (3 files, 2685 lines, below 16 files) — needs Q173
- src/New/Congruences/Lifting/FewLowJumps.lean
- src/New/Congruences/Lifting/CutExponentBounds.lean
- src/New/Congruences/Lifting/CupOrthogonalityBounds.lean

## [ ] Q190: Lib/Adelic/TraceFormula (4 files, 2066 lines, below 16 files) — needs Q028, Q044, Q052, Q057, Q109, Q150, Q175
- src/Lib/Adelic/TraceFormula/LineStabiliser.lean
- src/Lib/Adelic/TraceFormula/TraceComparison.lean
- src/Lib/Adelic/TraceFormula/LevelCut.lean
- src/Lib/Adelic/TraceFormula/CuspidalComparison.lean

## [ ] Q191: New/Spanning/Unfolding (3 files, 2157 lines, below 15 files) — needs Q085, Q086, Q116, Q171, Q186
- src/New/Spanning/Unfolding/PoincareSeries.lean
- src/New/Spanning/Unfolding/SquareExpansion.lean
- src/New/Spanning/Unfolding/BesselFormula.lean

## [ ] Q192: New/Spanning/MainTerm (4 files, 2264 lines, below 15 files) — needs Q079, Q148, Q170, Q178, Q182, Q183, Q187 and running Primes.lean
- src/New/Spanning/MainTerm/SiegelTopBound.lean
- src/New/Spanning/MainTerm/FiniteSieveSystem.lean
- src/New/Spanning/MainTerm/EnergyEstimate.lean
- src/New/Spanning/MainTerm/BadTypes.lean

## [ ] Q193: New/Spanning/Bessel + New/Spanning/SecondMoment + New/Spanning/Unfolding (4 files, 1906 lines, below 15 files) — needs Q003, Q086, Q088, Q109, Q116, Q148, Q161, Q170, Q171, Q179, Q180, Q183, Q191
- src/New/Spanning/Bessel/FillingData.lean
- src/New/Spanning/Unfolding/FrameMass.lean
- src/New/Spanning/SecondMoment/PositiveType.lean
- src/New/Spanning/Unfolding/FillingAdmissible.lean

## [ ] Q194: Lib/GLn/SchurModule (1 files, 330 lines, below 15 files) — needs Q036
- src/Lib/GLn/SchurModule/Polarisation.lean

## [ ] Q195: New/Determinant/AuxiliaryForms + New/Determinant/Exchange (2 files, 1751 lines, below 14 files) — needs Q121, Q125, Q146, Q161, Q167, Q181, Q194
- src/New/Determinant/Exchange/ExplicitMatching.lean
- src/New/Determinant/AuxiliaryForms/GridFirstColumns.lean

## [ ] Q196: New/Congruences/LocalLoss (4 files, 1867 lines, below 14 files) — needs Q151, Q174, Q189
- src/New/Congruences/LocalLoss/CrystallineCocycles.lean
- src/New/Congruences/LocalLoss/LocalLattices.lean
- src/New/Congruences/LocalLoss/TateDualBound.lean
- src/New/Congruences/LocalLoss/CrystallineDefect.lean

## [ ] Q197: New/UpperBound/ElementaryDivisors (4 files, 3396 lines, below 13 files) — needs Q019, Q176
- src/New/UpperBound/ElementaryDivisors/RootLemma.lean
- src/New/UpperBound/ElementaryDivisors/InvariantAverage.lean
- src/New/UpperBound/ElementaryDivisors/PieriCone.lean
- src/New/UpperBound/ElementaryDivisors/FrobeniusFactors.lean

## [ ] Q198: New/Spanning/Multiplicities + New/Spanning/SecondMoment + New/Spanning/Unfolding (4 files, 2737 lines, below 13 files) — needs Q042, Q117, Q175, Q190, Q191, Q192, Q193
- src/New/Spanning/Multiplicities/EqualMultiplicities.lean
- src/New/Spanning/Unfolding/MomentBounds.lean
- src/New/Spanning/SecondMoment/FewTranslates.lean
- src/New/Spanning/Unfolding/Moments.lean

## [ ] Q199: New/OneLift/FalseLifts (3 files, 2741 lines, below 13 files) — needs Q086, Q089, Q093, Q097, Q121
- src/New/OneLift/FalseLifts/BottomOfTower.lean
- src/New/OneLift/FalseLifts/HyperbolicPlaneStep.lean
- src/New/OneLift/FalseLifts/PeriodsOfFalseLifts.lean

## [ ] Q200: New/OneLift/ComparisonOperator (2 files, 1939 lines, below 13 files) — needs Q097, Q154, Q184, Q195
- src/New/OneLift/ComparisonOperator/ThreeExchanges.lean
- src/New/OneLift/ComparisonOperator/ProductsSpan.lean

## [ ] Q201: New/Congruences/FirstOrder (5 files, 2911 lines, below 13 files) — needs Q141, Q151, Q160
- src/New/Congruences/FirstOrder/FittingBlock.lean
- src/New/Congruences/FirstOrder/EvenClasses.lean
- src/New/Congruences/FirstOrder/TateTwistCocycles.lean
- src/New/Congruences/FirstOrder/RibetMethod.lean
- src/New/Congruences/FirstOrder/RibetMatrices.lean

## [ ] Q202: Lib/Cyclotomic + Lib/Cyclotomic/Kolyvagin (4 files, 3303 lines, below 13 files) — needs Q026, Q027, Q030, Q137, Q160
- src/Lib/Cyclotomic/Stickelberger.lean
- src/Lib/Cyclotomic/Kolyvagin/DerivativeCocycles.lean
- src/Lib/Cyclotomic/Kolyvagin/ReciprocityComponentBounds.lean
- src/Lib/Cyclotomic/OddSha.lean

## [ ] Q203: New/OneLift/HeckeValues (3 files, 1219 lines, below 12 files) — needs Q146, Q162, Q176, Q184
- src/New/OneLift/HeckeValues/AlgebraicPartIntegrality.lean
- src/New/OneLift/HeckeValues/PeriodAtOne.lean
- src/New/OneLift/HeckeValues/AlgebraicPartSize.lean

## [ ] Q205: New/Spanning/SecondMoment + New/Spanning/Unfolding (2 files, 1125 lines, below 11 files) — needs Q125, Q153, Q176, Q191, Q192, Q193, Q198, Q204
- src/New/Spanning/Unfolding/SeriesPeriod.lean
- src/New/Spanning/SecondMoment/SpanningTheorem.lean

## [ ] Q206: New/UpperBound/ElementaryDivisors (4 files, 3225 lines, below 10 files) — needs Q023, Q049, Q176, Q197
- src/New/UpperBound/ElementaryDivisors/Edges.lean
- src/New/UpperBound/ElementaryDivisors/Depth.lean
- src/New/UpperBound/ElementaryDivisors/DefectCount.lean
- src/New/UpperBound/ElementaryDivisors/AveragingMap.lean

## [ ] Q207: New/Determinant/AuxiliaryForms + New/Determinant/Chain (2 files, 1532 lines, below 10 files) — needs Q125, Q167, Q181, Q198
- src/New/Determinant/Chain/NormOfChain.lean
- src/New/Determinant/AuxiliaryForms/Turns.lean

## [ ] Q208: Lib/LocalGL (1 files, 628 lines, below 10 files) — needs Q030, Q126
- src/Lib/LocalGL/SphericalChainLemma.lean

## [ ] Q209: New/UpperBound/Divisibility (4 files, 2321 lines, below 9 files) — needs Q086, Q155, Q176
- src/New/UpperBound/Divisibility/ChainDatumExpansion.lean
- src/New/UpperBound/Divisibility/ValuationAtNonSplitPrimes.lean
- src/New/UpperBound/Divisibility/ValuationAtLevel.lean
- src/New/UpperBound/Divisibility/ColengthAtLevel.lean

## [ ] Q210: New/Congruences/Selmer (6 files, 3174 lines, below 9 files) — needs Q133, Q146, Q151, Q174, Q188, Q196, Q200, Q203
- src/New/Congruences/Selmer/StickelbergerLine.lean
- src/New/Congruences/Selmer/Descent.lean
- src/New/Congruences/Selmer/Line.lean
- src/New/Congruences/Selmer/ClassSums.lean
- src/New/Congruences/Selmer/MainSummands.lean
- src/New/Congruences/Selmer/LValueSystems.lean

## [ ] Q211: New/Congruences/FirstOrder (4 files, 3352 lines, below 9 files) — needs Q024, Q164, Q172, Q174, Q196, Q201, Q202, Q208
- src/New/Congruences/FirstOrder/OnePrime.lean
- src/New/Congruences/FirstOrder/TraceRelations.lean
- src/New/Congruences/FirstOrder/TiedTraces.lean
- src/New/Congruences/FirstOrder/RibetLemma.lean

## [ ] Q212: New/UpperBound/Seesaw (6 files, 3304 lines, below 8 files) — needs Q079, Q085, Q116, Q153, Q161, Q176
- src/New/UpperBound/Seesaw/NeighbourVacuum.lean
- src/New/UpperBound/Seesaw/GluedLevel.lean
- src/New/UpperBound/Seesaw/Frequency.lean
- src/New/UpperBound/Seesaw/UnfoldingStages.lean
- src/New/UpperBound/Seesaw/IntegralAsCosetSum.lean
- src/New/UpperBound/Seesaw/AdmissibleEvaluation.lean

## [ ] Q213: New/UpperBound/Divisibility + New/UpperBound/ElementaryDivisors (2 files, 2120 lines, below 8 files) — needs Q155, Q206
- src/New/UpperBound/ElementaryDivisors/ElementaryDivisorTheorem.lean
- src/New/UpperBound/Divisibility/HeckeEdges.lean

## [ ] Q214: New/Derivatives/Sharpness (2 files, 1139 lines, below 8 files) — needs Q108, Q127, Q157
- src/New/Derivatives/Sharpness/Cases.lean
- src/New/Derivatives/Sharpness/BoundAttained.lean

## [ ] Q215: New/Congruences/FirstOrder (5 files, 3207 lines, below 8 files) — needs Q030, Q172, Q174, Q185, Q201, Q202, Q208, Q211
- src/New/Congruences/FirstOrder/KummerMaps.lean
- src/New/Congruences/FirstOrder/TrianglePrimes.lean
- src/New/Congruences/FirstOrder/RibetElement.lean
- src/New/Congruences/FirstOrder/HeckeStrings.lean
- src/New/Congruences/FirstOrder/AuxiliaryPrimeTie.lean

## [ ] Q216: New/Congruences/GaloisRepresentations + New/Congruences/Selmer (3 files, 1573 lines, below 7 files) — needs Q151, Q172, Q174, Q199, Q201, Q210
- src/New/Congruences/Selmer/GeneralTheorem.lean
- src/New/Congruences/Selmer/TwistingTheorem.lean
- src/New/Congruences/GaloisRepresentations/BaseLevelOfLabel.lean

## [ ] Q217: Lib/Weil/Periods (1 files, 226 lines, below 7 files) — needs Q153
- src/Lib/Weil/Periods/LatticeBounds.lean

## [ ] Q218: New/UpperBound/Seesaw + New/UpperBound/Size (3 files, 1516 lines, below 6 files) — needs Q088, Q161, Q162, Q176, Q193, Q209, Q212, Q217
- src/New/UpperBound/Size/ArchimedeanSize.lean
- src/New/UpperBound/Seesaw/GoodDatum.lean
- src/New/UpperBound/Seesaw/Cut.lean

## [ ] Q219: New/UpperBound/Divisibility + New/UpperBound/Seesaw (3 files, 1613 lines, below 6 files) — needs Q097, Q162, Q176, Q209, Q213, Q218
- src/New/UpperBound/Divisibility/MarkOperator.lean
- src/New/UpperBound/Divisibility/LocalDivisibility.lean
- src/New/UpperBound/Seesaw/SeesawIdentity.lean

## [ ] Q220: New/OneLift/ComparisonOperator + New/OneLift/HeckeValues (2 files, 2185 lines, below 6 files) — needs Q146, Q174, Q184, Q199, Q200, Q203, Q205, Q207, Q214
- src/New/OneLift/HeckeValues/TwistedValueHeights.lean
- src/New/OneLift/ComparisonOperator/GluingMaps.lean

## [ ] Q221: New/Determinant/AuxiliaryForms (4 files, 3085 lines, below 6 files) — needs Q125, Q180, Q181, Q184, Q195, Q207
- src/New/Determinant/AuxiliaryForms/LastPath.lean
- src/New/Determinant/AuxiliaryForms/FirstPath.lean
- src/New/Determinant/AuxiliaryForms/DiagonalTurns.lean
- src/New/Determinant/AuxiliaryForms/SpanningForms.lean

## [ ] Q222: New/Congruences/FirstOrder + New/Congruences/GaloisRepresentations (2 files, 1899 lines, below 6 files) — needs Q102, Q174, Q205, Q215, Q216
- src/New/Congruences/GaloisRepresentations/RowsFromEigensystems.lean
- src/New/Congruences/FirstOrder/DenominatorBound.lean

## [ ] Q223: New/OneLift (1 files, 782 lines, below 5 files) — needs Q220
- src/New/OneLift/LiftVolumeHeight.lean

## [ ] Q224: New/Congruences (1 files, 536 lines, below 5 files) — needs Q146, Q207, Q216, Q222
- src/New/Congruences/FitTwistsExist.lean

## [ ] Q225: New/Determinant/Twist (1 files, 251 lines, below 4 files) — needs Q218, Q221, Q223, Q224
- src/New/Determinant/Twist/LongForms.lean

# Finished

## [x] Q007: Lib/Adelic/Adeles + Lib/Adelic/Unitary + Lib/Adelic/Witt (3 files, 1990 lines, below 586 files) — needs Q004, Q005, Q006
- src/Lib/Adelic/Adeles/IdeleModulus.lean
- src/Lib/Adelic/Witt/WittTheorem.lean
- src/Lib/Adelic/Unitary/ComponentsAndBlockSums.lean

## [x] Q008: Lib/Shimura/ComplexTheta (2 files, 1528 lines, below 524 files) — needs Q003
- src/Lib/Shimura/ComplexTheta/AppellHumbertData.lean
- src/Lib/Shimura/ComplexTheta/DimensionFormula.lean

## [x] Q004: Lib/ClassField/GaloisCohomology + Lib/ClassField/Places (6 files, 2717 lines, below 660 files) — needs Q002, Q003
- src/Lib/ClassField/Places/GaloisDefs.lean
- src/Lib/ClassField/Places/Ideles.lean
- src/Lib/ClassField/GaloisCohomology/ContinuousCocycles.lean
- src/Lib/ClassField/Places/ProfiniteGalois.lean
- src/Lib/ClassField/Places/DecompositionCyclotomic.lean
- src/Lib/ClassField/Places/ValuationSubrings.lean

## [x] Q204: Lib/Adelic/QuotientMeasure (1 files, 98 lines, below 12 files) — needs Q001 — pull request #1
- src/Lib/Adelic/QuotientMeasure/MovingTheQuotient.lean

## [x] Q029: Lib/Cyclotomic (1 files, 462 lines, below 298 files) — needs nothing — pull request #2
- src/Lib/Cyclotomic/Voronoi.lean

## [x] Q005: Lib/GaloisRep/BaseChange + Lib/GaloisRep/Hilbert90 (3 files, 1472 lines, below 595 files) — needs Q003
- src/Lib/GaloisRep/BaseChange/Defs.lean
- src/Lib/GaloisRep/Hilbert90/TameActions.lean
- src/Lib/GaloisRep/Hilbert90/UnitaryGroups.lean

## [x] Q092: Lib/Cohomology + Lib/Cohomology/Etale + Lib/Cohomology/Hodge (4 files, 1815 lines, below 69 files) — needs Q010b
- src/Lib/Cohomology/Hodge/CupProduct.lean
- src/Lib/Cohomology/Hodge/Site.lean
- src/Lib/Cohomology/Etale/RelativeChains.lean
- src/Lib/Cohomology/LerayHirsch.lean

## [x] Q003: Lib/Adelic/Adeles + Lib/Adelic/Unitary (3 files, 1854 lines, below 668 files) — needs Q001, Q002
- src/Lib/Adelic/Adeles/AdditiveCharacter.lean
- src/Lib/Adelic/Unitary/Defs.lean
- src/Lib/Adelic/Adeles/StrongApproximation.lean

## [x] Q080: New/Spanning/MainTerm (1 files, 331 lines, below 105 files) — needs nothing
- src/New/Spanning/MainTerm/SieveSystem.lean

## [x] Q032: Lib/DiscreteSeries/FlenstedJensen + Lib/DiscreteSeries/Holomorphic (2 files, 1573 lines, below 281 files) — needs nothing
- src/Lib/DiscreteSeries/Holomorphic/HighestVectorExtension.lean
- src/Lib/DiscreteSeries/FlenstedJensen/FlagDensities.lean

## [x] Q002: Lib/Adelic/Adeles + Lib/Adelic/Hecke (3 files, 2461 lines, below 680 files) — needs Q001
- src/Lib/Adelic/Hecke/Basic.lean
- src/Lib/Adelic/Hecke/ClassSums.lean
- src/Lib/Adelic/Adeles/Basic.lean

## [x] Q010b: Lib/Cohomology/Etale interface repair (same 3 files as Q010: restore missing exports) — needs Q010
- src/Lib/Cohomology/Etale/Basic.lean
- src/Lib/Cohomology/Etale/BijectiveComparisons.lean
- src/Lib/Cohomology/Etale/DenseSubfunctors.lean

## [x] Q019: Lib/GLn/SchurModule (4 files, 3016 lines, below 387 files) — needs nothing
- src/Lib/GLn/SchurModule/Basic.lean
- src/Lib/GLn/SchurModule/MinorBasis.lean
- src/Lib/GLn/SchurModule/SchurMatrix.lean
- src/Lib/GLn/SchurModule/TensorModel.lean

## [x] Q010: Lib/Cohomology/Etale (3 files, 2777 lines, below 484 files) — needs nothing
- src/Lib/Cohomology/Etale/Basic.lean
- src/Lib/Cohomology/Etale/BijectiveComparisons.lean
- src/Lib/Cohomology/Etale/DenseSubfunctors.lean

## [x] Q006: Lib/Weil/Construction + Lib/Weil/DualPair (3 files, 1677 lines, below 587 files) — needs nothing
- src/Lib/Weil/DualPair/Kronecker.lean
- src/Lib/Weil/Construction/HeisenbergModel.lean
- src/Lib/Weil/Construction/WeilOperators.lean

## [x] Q001: Lib/Adelic/QuotientMeasure (3 files, 1932 lines, below 689 files) — needs nothing
- src/Lib/Adelic/QuotientMeasure/Basic.lean
- src/Lib/Adelic/QuotientMeasure/IwasawaUnfolding.lean
- src/Lib/Adelic/QuotientMeasure/UnfoldingInStages.lean

## [x] C014: Lib/Analytic (5 files) — QuadraticTwist and Primes are skeletons (30 and 7 sorries), see GAPS.md
- src/Lib/Analytic/Landau.lean
- src/Lib/Analytic/QuadraticTwist.lean
- src/Lib/Analytic/Primes.lean
- src/Lib/Analytic/DirichletTheta.lean
- src/Lib/Analytic/EntireLFunction.lean

## [x] C014: Lib/Analytic (2 files done earlier)
- src/Lib/Analytic/ZeroSymmetry.lean
- src/Lib/Analytic/PolyaVinogradov.lean

## [x] C013b: Lib/General/NumberTheory (5 of 6 files) — LatticeCovolumes moved into the Q chunks
- src/Lib/General/NumberTheory/CMFields.lean
- src/Lib/General/NumberTheory/EmbeddingsAndDifferent.lean
- src/Lib/General/NumberTheory/FrobeniusOrbits.lean
- src/Lib/General/NumberTheory/ImaginaryQuadraticField.lean
- src/Lib/General/NumberTheory/SUnitsAndClassNumber.lean

## [x] C001: New (1 files, 65 lines)
- src/New/Main.lean

## [x] C002: Top (2 files, 38 lines)
- src/Main.lean
- src/Statements.lean

## [x] C003: New/Reduction (5 files, 1305 lines)
- src/New/Reduction/IntegralTargetForms.lean
- src/New/Reduction/MainInequality.lean
- src/New/Reduction/OneSidedBound.lean
- src/New/Reduction/PrimeSums.lean
- src/New/Reduction/ShortAndEnough.lean

## [x] C004: New/Reduction/Data (6 files, 3059 lines)
- src/New/Reduction/Data/AdmissibleData.lean
- src/New/Reduction/Data/Existence.lean
- src/New/Reduction/Data/FieldsAndPlaces.lean
- src/New/Reduction/Data/LevelAndTwists.lean
- src/New/Reduction/Data/Magnitudes.lean
- src/New/Reduction/Data/Sizes.lean

## [x] C005: New/Reduction/Lattices + New/Reduction/Zeros (6 files, 1789 lines)
- src/New/Reduction/Lattices/Colength.lean
- src/New/Reduction/Lattices/Heights.lean
- src/New/Reduction/Lattices/TwistedLattice.lean
- src/New/Reduction/Zeros/Criterion.lean
- src/New/Reduction/Zeros/PrimeError.lean
- src/New/Reduction/Zeros/PrimeNumberTheorem.lean

## [x] C006: Lib/General (2 files, 594 lines)
- src/Lib/General/Combinatorics.lean
- src/Lib/General/Topology.lean

## [x] C007: Lib/General/Algebra (14 files, 5933 lines) — 6 files too close to the original, see C007R
- src/Lib/General/Algebra/AbsIntegrallyClosed.lean
- src/Lib/General/Algebra/AdicCompletion.lean
- src/Lib/General/Algebra/BlockFittingBound.lean
- src/Lib/General/Algebra/CartanMap.lean
- src/Lib/General/Algebra/CohomologyBaseChange.lean
- src/Lib/General/Algebra/FittingIdealsAndLengths.lean
- src/Lib/General/Algebra/IntegralPowerSeries.lean
- src/Lib/General/Algebra/LevelModulus.lean
- src/Lib/General/Algebra/LongExactSequences.lean
- src/Lib/General/Algebra/MultivariatePolynomials.lean
- src/Lib/General/Algebra/PerfectAlgebras.lean
- src/Lib/General/Algebra/ResidueSums.lean
- src/Lib/General/Algebra/SeriesBounds.lean
- src/Lib/General/Algebra/SeriesCongruences.lean

## [x] C008: Lib/General/Algebra + Lib/General/Analysis (7 files, 2337 lines)
- src/Lib/General/Algebra/SharpMinors.lean
- src/Lib/General/Analysis/FiniteFourier.lean
- src/Lib/General/Analysis/FourierTransforms.lean
- src/Lib/General/Analysis/GaussianIntegral.lean
- src/Lib/General/Analysis/HolomorphicIntegrals.lean
- src/Lib/General/Analysis/MeanValueAndTaylor.lean
- src/Lib/General/Analysis/PackingAndSobolev.lean

## [x] C009a: Lib/General/Geometry (4 files, 2707 lines)
- src/Lib/General/Geometry/LineBundles.lean
- src/Lib/General/Geometry/ProjectiveSpace.lean
- src/Lib/General/Geometry/DenseComplexPoints.lean
- src/Lib/General/Geometry/SerreTheorem.lean

## [x] C007R: Lib/General/Algebra (6 files, 2498 lines) — REDO done
- src/Lib/General/Algebra/AdicCompletion.lean
- src/Lib/General/Algebra/IntegralPowerSeries.lean
- src/Lib/General/Algebra/SeriesBounds.lean
- src/Lib/General/Algebra/SeriesCongruences.lean
- src/Lib/General/Algebra/BlockFittingBound.lean
- src/Lib/General/Algebra/MultivariatePolynomials.lean

## [x] C005R: New/Reduction/Zeros + ShortAndEnough (4 files) — REDO done
- src/New/Reduction/Zeros/PrimeError.lean
- src/New/Reduction/Zeros/PrimeNumberTheorem.lean
- src/New/Reduction/Zeros/Criterion.lean
- src/New/Reduction/ShortAndEnough.lean

## [x] C009b: Lib/General/Geometry (4 files, 2944 lines)
- src/Lib/General/Geometry/EtaleCharts.lean
- src/Lib/General/Geometry/PointsOfProperSchemes.lean
- src/Lib/General/Geometry/GeometricPoints.lean
- src/Lib/General/Geometry/GaloisCovers.lean

## [x] C010: Lib/General/Geometry + Lib/General/Groups (6 files, 2535 lines)
- src/Lib/General/Geometry/SmoothnessCriterion.lean
- src/Lib/General/Groups/BesselGroups.lean
- src/Lib/General/Groups/CharacterTheory.lean
- src/Lib/General/Groups/CongruenceSubgroups.lean
- src/Lib/General/Groups/IndexOfProduct.lean
- src/Lib/General/Groups/ProfiniteCharacters.lean

## [x] C011a: Lib/General/LinearAlgebra (7 files, 2379 lines)
- src/Lib/General/LinearAlgebra/HermiteForm.lean
- src/Lib/General/LinearAlgebra/GramDeterminant.lean
- src/Lib/General/LinearAlgebra/HermitianMatrices.lean
- src/Lib/General/LinearAlgebra/Eigenvalues.lean
- src/Lib/General/LinearAlgebra/MatrixNormBounds.lean
- src/Lib/General/LinearAlgebra/MatricesNearIdentity.lean
- src/Lib/General/LinearAlgebra/PolarDecomposition.lean

## [x] C011b: Lib/General/LinearAlgebra (7 files, 2810 lines)
- src/Lib/General/LinearAlgebra/BlockEmbeddings.lean
- src/Lib/General/LinearAlgebra/IdempotentRadical.lean
- src/Lib/General/LinearAlgebra/IntegralLattices.lean
- src/Lib/General/LinearAlgebra/MatrixPolynomials.lean
- src/Lib/General/LinearAlgebra/MinorProducts.lean
- src/Lib/General/LinearAlgebra/PartnerAlgebra.lean
- src/Lib/General/LinearAlgebra/TensorChains.lean

## [x] C012: Lib/General/Measure (6 files, 2277 lines)
- src/Lib/General/Measure/FibreMeasure.lean
- src/Lib/General/Measure/HaarModulus.lean
- src/Lib/General/Measure/HaarNormalisation.lean
- src/Lib/General/Measure/IdempotentKernel.lean
- src/Lib/General/Measure/IntegralOperators.lean
- src/Lib/General/Measure/QuadricDisintegration.lean

## [x] C013a: Lib/General/NumberTheory (5 files, 1357 lines)
- src/Lib/General/NumberTheory/CoefficientRings.lean
- src/Lib/General/NumberTheory/PadicLimitsValuation.lean
- src/Lib/General/NumberTheory/GaussValuation.lean
- src/Lib/General/NumberTheory/CoefficientInclusion.lean
- src/Lib/General/NumberTheory/LargeResidueField.lean

## [x] C015: Lib/Analytic/PrimeNumberTheorem (3 files, 971 lines)
- src/Lib/Analytic/PrimeNumberTheorem/LFunctionGrowth.lean
- src/Lib/Analytic/PrimeNumberTheorem/Tauberian.lean
- src/Lib/Analytic/PrimeNumberTheorem/ZeroFreeRegion.lean

## [x] C109: Lib (2 files, 94 lines)
- src/Lib/Base.lean
- src/Lib/Speed.lean

## [x] Q014: Lib/CM/Sigma (2 files, 1911 lines, below 463 files) — needs Q004, Q008
- src/Lib/CM/Sigma/Basic.lean
- src/Lib/CM/Sigma/ThetaSections.lean

## [x] Q009: Lib/ClassField/GaloisCohomology + Lib/ClassField/Places (3 files, 1849 lines, below 508 files) — needs Q002, Q004
- src/Lib/ClassField/Places/LocalFields.lean
- src/Lib/ClassField/GaloisCohomology/ShapiroCorestriction.lean
- src/Lib/ClassField/GaloisCohomology/KummerCyclicClasses.lean
