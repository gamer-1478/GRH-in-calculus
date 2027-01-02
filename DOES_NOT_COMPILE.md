# Files that do not compile yet

Last full check: 2027-01-02, Lean 4.35, pinned Mathlib. Status is one of:
- **fails**: Lean rejected the file itself. The line and message of the last error are noted.
- **blocked**: the file was not compiled because a file it imports fails, or imports a module that has not been written yet.
  It may compile as soon as those are fixed, or it may have errors of its own.
- **not built**: the check did not finish (noted why).

When a file compiles, move its row to [COMPILES.md](COMPILES.md).

## Fails on its own errors (17)

| File | Sorries | Last error |
|---|---|---|
| `Lib/Adelic/Adeles/Basic.lean` | 0 | line 1413 (4 errors): Unknown identifier `𝓞` |
| `Lib/Adelic/Hecke/Basic.lean` | 0 | line 448 (1 errors): Application type mismatch: The argument |
| `Lib/Analytic/ZeroSymmetry.lean` | 0 | line 65 (2 errors): unsolved goals |
| `Lib/GLn/SchurModule/Basic.lean` | 0 | line 871 (18 errors): typeclass instance problem is stuck |
| `Lib/General/Algebra/AbsIntegrallyClosed.lean` | 0 | line 102 (2 errors): unsolved goals |
| `Lib/General/Algebra/AdicCompletion.lean` | 0 | line 838 (15 errors): unsolved goals |
| `Lib/General/Algebra/CartanMap.lean` | 4 | line 107 (19 errors): Invalid field `FiniteKilledFixedInj`: The environment does not contain `New.DiscreteModule.MatRep.FiniteKilledFixedInj`, |
| `Lib/General/Algebra/LongExactSequences.lean` | 4 | line 112 (16 errors): failed to synthesize instance of type class |
| `Lib/General/Analysis/FiniteFourier.lean` | 0 | line 219 (8 errors): unsolved goals |
| `Lib/General/Analysis/GaussianIntegral.lean` | 0 | line 357 (10 errors): No goals to be solved |
| `Lib/General/Combinatorics.lean` | 0 | line 644 (8 errors): No goals to be solved |
| `Lib/General/Geometry/LineBundles.lean` | 1 | line 803 (8 errors): Type mismatch: After simplification, term |
| `Lib/General/Groups/CongruenceSubgroups.lean` | 0 | line 409 (11 errors): Tactic `rewrite` failed: Did not find an occurrence of the pattern |
| `Lib/General/Groups/IndexOfProduct.lean` | 0 | line 31 (1 errors): Application type mismatch: The argument |
| `Lib/General/Measure/FibreMeasure.lean` | 0 | line 108 (1 errors): Tactic `rewrite` failed: Did not find an occurrence of the pattern |
| `Lib/General/Measure/IdempotentKernel.lean` | 0 | line 21 (1 errors): unsolved goals |
| `Lib/General/Topology.lean` | 0 | line 44 (2 errors): expected token |

## Imported but not written yet (24)

These modules are imported by files in `rewrite/src` but have no file. Every file that imports one (directly or through
another file) cannot compile until its chunk is written.

- `Lib/Adelic/Adeles/IdeleModulus.lean`
- `Lib/Adelic/Unitary/ComponentsAndBlockSums.lean`
- `Lib/Adelic/Witt/WittTheorem.lean`
- `Lib/CM/FormalGroup/IntegralParameter.lean`
- `Lib/CM/Sigma/Basic.lean`
- `Lib/ClassField/GaloisCohomology/ContinuousCocycles.lean`
- `Lib/ClassField/Places/DecompositionCyclotomic.lean`
- `Lib/ClassField/Places/Ideles.lean`
- `Lib/DiscreteSeries/FlenstedJensen/Defs.lean`
- `Lib/DiscreteSeries/Holomorphic/MaximalCompactMinors.lean`
- `Lib/GLn/SchurModule/GramMatrix.lean`
- `Lib/GaloisRep/BaseChange/Defs.lean`
- `Lib/GaloisRep/Main/SelmerModules.lean`
- `Lib/Shimura/ComplexTheta/AppellHumbertData.lean`
- `Lib/Weil/Construction/WeilData.lean`
- `Lib/Weil/DualPair/Defs.lean`
- `Lib/Weil/Unramified/HeckeGL.lean`
- `New/Derivatives/Vacuum/IntegralVacuum.lean`
- `New/Determinant/Chain/NormOfChain.lean`
- `New/Determinant/Twist/LongForms.lean`
- `New/Spanning/SecondMoment/SpanningTheorem.lean`
- `New/UpperBound/Divisibility/LocalDivisibility.lean`
- `New/UpperBound/Seesaw/SeesawIdentity.lean`
- `New/UpperBound/Size/ArchimedeanSize.lean`

## Blocked or not built (105)

| File | Sorries | Status | Blocked by |
|---|---|---|---|
| `Lib/Adelic/Adeles/AdditiveCharacter.lean` | 0 | blocked | `Lib.Adelic.Adeles.Basic`, `Lib.General.Groups.CongruenceSubgroups`, `Lib.General.Measure.IdempotentKernel` |
| `Lib/Adelic/Adeles/StrongApproximation.lean` | 0 | blocked | `Lib.Adelic.Adeles.Basic`, `Lib.Adelic.Hecke.Basic`, `Lib.General.Groups.CongruenceSubgroups`, `Lib.General.Measure.IdempotentKernel`, `Lib.General.Topology` |
| `Lib/Adelic/Hecke/ClassSums.lean` | 0 | blocked | `Lib.Adelic.Hecke.Basic`, `Lib.General.Measure.IdempotentKernel` |
| `Lib/Adelic/QuotientMeasure/Basic.lean` | 0 | blocked | `Lib.General.Measure.IdempotentKernel` |
| `Lib/Adelic/QuotientMeasure/IwasawaUnfolding.lean` | 0 | blocked | `Lib.General.Measure.IdempotentKernel` |
| `Lib/Adelic/QuotientMeasure/UnfoldingInStages.lean` | 0 | blocked | `Lib.General.Measure.IdempotentKernel` |
| `Lib/Adelic/Unitary/Defs.lean` | 0 | blocked | `Lib.Adelic.Adeles.Basic`, `Lib.Adelic.Hecke.Basic`, `Lib.General.Groups.CongruenceSubgroups`, `Lib.General.Measure.IdempotentKernel`, `Lib.General.Topology` |
| `Lib/Analytic/DirichletTheta.lean` | 1 | blocked | `Lib.Analytic.ZeroSymmetry` |
| `Lib/Analytic/EntireLFunction.lean` | 0 | blocked | `Lib.Adelic.Adeles.Basic`, `Lib.General.Groups.CongruenceSubgroups`, `Lib.General.Measure.IdempotentKernel` |
| `Lib/Analytic/Landau.lean` | 0 | blocked | `Lib.Adelic.Adeles.Basic`, `Lib.General.Groups.CongruenceSubgroups`, `Lib.General.Measure.IdempotentKernel` |
| `Lib/Analytic/PolyaVinogradov.lean` | 0 | blocked | `Lib.Analytic.ZeroSymmetry` |
| `Lib/Analytic/PrimeNumberTheorem/LFunctionGrowth.lean` | 0 | blocked | `Lib.Adelic.Adeles.Basic`, `Lib.General.Groups.CongruenceSubgroups`, `Lib.General.Measure.IdempotentKernel` |
| `Lib/Analytic/PrimeNumberTheorem/Tauberian.lean` | 0 | blocked | `Lib.Adelic.Adeles.Basic`, `Lib.General.Groups.CongruenceSubgroups`, `Lib.General.Measure.IdempotentKernel` |
| `Lib/Analytic/PrimeNumberTheorem/ZeroFreeRegion.lean` | 0 | blocked | `Lib.Adelic.Adeles.Basic`, `Lib.General.Groups.CongruenceSubgroups`, `Lib.General.Measure.IdempotentKernel` |
| `Lib/Analytic/Primes.lean` | 7 | blocked | `Lib.Adelic.Adeles.Basic`, `Lib.General.Groups.CongruenceSubgroups`, `Lib.General.Measure.IdempotentKernel` |
| `Lib/Analytic/QuadraticTwist.lean` | 30 | blocked | `Lib.Adelic.Adeles.Basic`, `Lib.Analytic.ZeroSymmetry`, `Lib.General.Groups.CongruenceSubgroups`, `Lib.General.Measure.IdempotentKernel` |
| `Lib/Cohomology/Etale/Basic.lean` | 52 | blocked | `Lib.General.Algebra.AbsIntegrallyClosed`, `Lib.General.Algebra.LongExactSequences`, `Lib.General.Geometry.LineBundles` |
| `Lib/Cohomology/Etale/BijectiveComparisons.lean` | 14 | blocked | `Lib.General.Algebra.AbsIntegrallyClosed`, `Lib.General.Algebra.LongExactSequences`, `Lib.General.Geometry.LineBundles` |
| `Lib/Cohomology/Etale/DenseSubfunctors.lean` | 12 | blocked | `Lib.General.Algebra.AbsIntegrallyClosed`, `Lib.General.Algebra.LongExactSequences`, `Lib.General.Geometry.LineBundles` |
| `Lib/Cohomology/Etale/RelativeChains.lean` | 0 | blocked | `Lib.General.Algebra.AbsIntegrallyClosed`, `Lib.General.Algebra.LongExactSequences`, `Lib.General.Geometry.LineBundles` |
| `Lib/Cohomology/Hodge/CupProduct.lean` | 0 | blocked | `Lib.General.Algebra.AbsIntegrallyClosed`, `Lib.General.Algebra.LongExactSequences`, `Lib.General.Geometry.LineBundles` |
| `Lib/Cohomology/Hodge/Site.lean` | 0 | blocked | `Lib.General.Algebra.AbsIntegrallyClosed`, `Lib.General.Algebra.LongExactSequences`, `Lib.General.Geometry.LineBundles` |
| `Lib/Cohomology/LerayHirsch.lean` | 0 | blocked | `Lib.General.Algebra.AbsIntegrallyClosed`, `Lib.General.Algebra.LongExactSequences`, `Lib.General.Geometry.LineBundles` |
| `Lib/DiscreteSeries/FlenstedJensen/FlagDensities.lean` | 0 | blocked | `Lib.General.Analysis.GaussianIntegral`, `Lib.General.Groups.CongruenceSubgroups`, missing `Lib.CM.Sigma.Basic`, missing `Lib.DiscreteSeries.Holomorphic.MaximalCompactMinors`, missing `Lib.Weil.Construction.WeilData` |
| `Lib/DiscreteSeries/Holomorphic/HighestVectorExtension.lean` | 0 | blocked | `Lib.General.Analysis.GaussianIntegral`, `Lib.General.Groups.CongruenceSubgroups`, missing `Lib.CM.Sigma.Basic`, missing `Lib.DiscreteSeries.Holomorphic.MaximalCompactMinors`, missing `Lib.Weil.Construction.WeilData` |
| `Lib/GLn/SchurModule/MinorBasis.lean` | 0 | blocked | `Lib.GLn.SchurModule.Basic` |
| `Lib/GLn/SchurModule/SchurMatrix.lean` | 0 | blocked | `Lib.GLn.SchurModule.Basic`, `Lib.General.Groups.CongruenceSubgroups` |
| `Lib/GLn/SchurModule/TensorModel.lean` | 0 | blocked | `Lib.Adelic.Hecke.Basic`, `Lib.GLn.SchurModule.Basic`, `Lib.General.Analysis.GaussianIntegral`, `Lib.General.Groups.CongruenceSubgroups`, `Lib.General.Topology`, missing `Lib.DiscreteSeries.FlenstedJensen.Defs` |
| `Lib/General/Algebra/BlockFittingBound.lean` | 0 | blocked | missing `Lib.Adelic.Witt.WittTheorem` |
| `Lib/General/Algebra/CohomologyBaseChange.lean` | 2 | blocked | `Lib.General.Algebra.LongExactSequences` |
| `Lib/General/Algebra/FittingIdealsAndLengths.lean` | 9 | blocked | missing `Lib.Adelic.Witt.WittTheorem` |
| `Lib/General/Algebra/IntegralPowerSeries.lean` | 0 | blocked | `Lib.GLn.SchurModule.Basic`, `Lib.General.Algebra.AdicCompletion`, missing `Lib.CM.Sigma.Basic` |
| `Lib/General/Algebra/LevelModulus.lean` | 4 | blocked | `Lib.Adelic.Adeles.Basic`, `Lib.General.Algebra.AdicCompletion`, `Lib.General.Groups.CongruenceSubgroups`, `Lib.General.Measure.IdempotentKernel`, missing `Lib.ClassField.Places.DecompositionCyclotomic`, missing `New.Derivatives.Vacuum.IntegralVacuum` |
| `Lib/General/Algebra/MultivariatePolynomials.lean` | 1 | blocked | `Lib.General.Algebra.AbsIntegrallyClosed` |
| `Lib/General/Algebra/PerfectAlgebras.lean` | 14 | blocked | `Lib.General.Algebra.AbsIntegrallyClosed`, `Lib.General.Algebra.AdicCompletion` |
| `Lib/General/Algebra/ResidueSums.lean` | 1 | blocked | missing `Lib.DiscreteSeries.FlenstedJensen.Defs` |
| `Lib/General/Algebra/SeriesBounds.lean` | 0 | blocked | `Lib.General.Algebra.AbsIntegrallyClosed`, missing `Lib.CM.FormalGroup.IntegralParameter` |
| `Lib/General/Algebra/SeriesCongruences.lean` | 0 | blocked | `Lib.General.Algebra.AdicCompletion` |
| `Lib/General/Algebra/SharpMinors.lean` | 0 | blocked | missing `Lib.Adelic.Witt.WittTheorem` |
| `Lib/General/Analysis/FourierTransforms.lean` | 1 | blocked | `Lib.General.Measure.IdempotentKernel` |
| `Lib/General/Analysis/HolomorphicIntegrals.lean` | 1 | blocked | `Lib.Adelic.Hecke.Basic`, `Lib.General.Analysis.GaussianIntegral`, `Lib.General.Groups.CongruenceSubgroups`, `Lib.General.Topology` |
| `Lib/General/Analysis/MeanValueAndTaylor.lean` | 0 | blocked | missing `Lib.CM.Sigma.Basic` |
| `Lib/General/Analysis/PackingAndSobolev.lean` | 0 | blocked | `Lib.General.Measure.IdempotentKernel` |
| `Lib/General/Geometry/DenseComplexPoints.lean` | 2 | blocked | `Lib.General.Geometry.LineBundles` |
| `Lib/General/Geometry/EtaleCharts.lean` | 1 | blocked | `Lib.General.Geometry.LineBundles` |
| `Lib/General/Geometry/GaloisCovers.lean` | 1 | blocked | `Lib.General.Geometry.LineBundles` |
| `Lib/General/Geometry/GeometricPoints.lean` | 1 | blocked | `Lib.General.Geometry.LineBundles` |
| `Lib/General/Geometry/PointsOfProperSchemes.lean` | 0 | blocked | `Lib.General.Geometry.LineBundles` |
| `Lib/General/Geometry/ProjectiveSpace.lean` | 2 | blocked | `Lib.General.Geometry.LineBundles` |
| `Lib/General/Geometry/SerreTheorem.lean` | 1 | blocked | `Lib.General.Algebra.AbsIntegrallyClosed`, `Lib.General.Geometry.LineBundles` |
| `Lib/General/Geometry/SmoothnessCriterion.lean` | 1 | blocked | `Lib.Adelic.Hecke.Basic`, `Lib.General.Analysis.GaussianIntegral`, `Lib.General.Geometry.LineBundles`, `Lib.General.Groups.CongruenceSubgroups`, `Lib.General.Topology` |
| `Lib/General/Groups/BesselGroups.lean` | 0 | blocked | `Lib.General.Groups.CongruenceSubgroups` |
| `Lib/General/Groups/CharacterTheory.lean` | 0 | blocked | `Lib.Adelic.Adeles.Basic`, `Lib.Adelic.Hecke.Basic`, `Lib.General.Groups.CongruenceSubgroups`, `Lib.General.Measure.IdempotentKernel`, `Lib.General.Topology` |
| `Lib/General/Groups/ProfiniteCharacters.lean` | 0 | blocked | `Lib.General.Topology`, missing `Lib.ClassField.GaloisCohomology.ContinuousCocycles` |
| `Lib/General/LinearAlgebra/BlockEmbeddings.lean` | 0 | blocked | missing `Lib.Weil.DualPair.Defs`, missing `Lib.Weil.Unramified.HeckeGL` |
| `Lib/General/LinearAlgebra/Eigenvalues.lean` | 0 | blocked | `Lib.General.Groups.CongruenceSubgroups` |
| `Lib/General/LinearAlgebra/GramDeterminant.lean` | 0 | blocked | `Lib.Adelic.Hecke.Basic`, `Lib.General.Analysis.GaussianIntegral`, `Lib.General.Groups.CongruenceSubgroups`, `Lib.General.Topology`, missing `Lib.DiscreteSeries.FlenstedJensen.Defs` |
| `Lib/General/LinearAlgebra/HermiteForm.lean` | 0 | blocked | missing `Lib.Adelic.Witt.WittTheorem` |
| `Lib/General/LinearAlgebra/HermitianMatrices.lean` | 0 | blocked | `Lib.General.Analysis.GaussianIntegral`, `Lib.General.Groups.CongruenceSubgroups` |
| `Lib/General/LinearAlgebra/IdempotentRadical.lean` | 0 | blocked | missing `Lib.GaloisRep.BaseChange.Defs` |
| `Lib/General/LinearAlgebra/IntegralLattices.lean` | 0 | blocked | `Lib.Adelic.Hecke.Basic`, `Lib.General.Groups.CongruenceSubgroups` |
| `Lib/General/LinearAlgebra/MatricesNearIdentity.lean` | 0 | blocked | missing `Lib.DiscreteSeries.FlenstedJensen.Defs`, missing `Lib.Shimura.ComplexTheta.AppellHumbertData` |
| `Lib/General/LinearAlgebra/MatrixNormBounds.lean` | 0 | blocked | missing `Lib.GLn.SchurModule.GramMatrix` |
| `Lib/General/LinearAlgebra/MatrixPolynomials.lean` | 0 | blocked | missing `Lib.GaloisRep.BaseChange.Defs` |
| `Lib/General/LinearAlgebra/MinorProducts.lean` | 0 | blocked | `Lib.Adelic.Hecke.Basic`, `Lib.General.Analysis.GaussianIntegral`, `Lib.General.Groups.CongruenceSubgroups`, `Lib.General.Topology`, missing `Lib.DiscreteSeries.FlenstedJensen.Defs` |
| `Lib/General/LinearAlgebra/PartnerAlgebra.lean` | 0 | blocked | missing `Lib.Adelic.Unitary.ComponentsAndBlockSums`, missing `Lib.Adelic.Witt.WittTheorem` |
| `Lib/General/LinearAlgebra/PolarDecomposition.lean` | 0 | blocked | `Lib.General.Analysis.GaussianIntegral`, `Lib.General.Groups.CongruenceSubgroups`, missing `Lib.DiscreteSeries.Holomorphic.MaximalCompactMinors`, missing `Lib.Weil.Construction.WeilData` |
| `Lib/General/LinearAlgebra/TensorChains.lean` | 0 | not built | build ran out of memory (over 13 GB after 17 min) and was stopped |
| `Lib/General/Measure/HaarModulus.lean` | 0 | blocked | `Lib.Adelic.Hecke.Basic`, `Lib.General.Groups.CongruenceSubgroups` |
| `Lib/General/Measure/HaarNormalisation.lean` | 0 | blocked | `Lib.Adelic.Hecke.Basic` |
| `Lib/General/Measure/IntegralOperators.lean` | 0 | blocked | `Lib.General.Measure.IdempotentKernel` |
| `Lib/General/Measure/QuadricDisintegration.lean` | 0 | blocked | missing `Lib.Adelic.Witt.WittTheorem` |
| `Lib/General/NumberTheory/CMFields.lean` | 0 | blocked | missing `Lib.Adelic.Adeles.IdeleModulus` |
| `Lib/General/NumberTheory/CoefficientInclusion.lean` | 0 | blocked | `Lib.General.Algebra.AdicCompletion`, `Lib.General.Geometry.LineBundles`, missing `Lib.Adelic.Witt.WittTheorem`, missing `Lib.GaloisRep.Main.SelmerModules` |
| `Lib/General/NumberTheory/CoefficientRings.lean` | 0 | blocked | `Lib.General.Algebra.AdicCompletion`, missing `Lib.Adelic.Witt.WittTheorem` |
| `Lib/General/NumberTheory/EmbeddingsAndDifferent.lean` | 0 | blocked | `Lib.Adelic.Adeles.Basic`, `Lib.General.Groups.CongruenceSubgroups`, `Lib.General.Measure.IdempotentKernel` |
| `Lib/General/NumberTheory/FrobeniusOrbits.lean` | 0 | blocked | `Lib.Adelic.Adeles.Basic` |
| `Lib/General/NumberTheory/GaussValuation.lean` | 0 | blocked | `Lib.General.Algebra.AdicCompletion`, `Lib.General.Geometry.LineBundles`, missing `Lib.Adelic.Witt.WittTheorem`, missing `Lib.GaloisRep.Main.SelmerModules` |
| `Lib/General/NumberTheory/ImaginaryQuadraticField.lean` | 0 | blocked | `Lib.Adelic.Adeles.Basic`, `Lib.General.Groups.CongruenceSubgroups`, `Lib.General.Measure.IdempotentKernel` |
| `Lib/General/NumberTheory/LargeResidueField.lean` | 0 | blocked | `Lib.General.Algebra.AdicCompletion`, `Lib.General.Geometry.LineBundles`, missing `Lib.Adelic.Witt.WittTheorem`, missing `Lib.GaloisRep.Main.SelmerModules` |
| `Lib/General/NumberTheory/PadicLimitsValuation.lean` | 0 | blocked | `Lib.General.Algebra.AdicCompletion`, `Lib.General.Geometry.LineBundles`, missing `Lib.Adelic.Witt.WittTheorem`, missing `Lib.GaloisRep.Main.SelmerModules` |
| `Lib/General/NumberTheory/SUnitsAndClassNumber.lean` | 0 | blocked | missing `Lib.CM.Sigma.Basic`, missing `Lib.ClassField.Places.Ideles` |
| `Lib/Weil/Construction/HeisenbergModel.lean` | 2 | blocked | `Lib.Adelic.Hecke.Basic`, `Lib.General.Analysis.GaussianIntegral`, `Lib.General.Groups.CongruenceSubgroups`, `Lib.General.Topology` |
| `Lib/Weil/Construction/WeilOperators.lean` | 0 | blocked | `Lib.Adelic.Hecke.Basic`, `Lib.General.Analysis.GaussianIntegral`, `Lib.General.Groups.CongruenceSubgroups`, `Lib.General.Topology` |
| `Lib/Weil/DualPair/Kronecker.lean` | 0 | blocked | `Lib.General.Groups.CongruenceSubgroups` |
| `Main.lean` | 0 | blocked | `Lib.Adelic.Adeles.Basic`, `Lib.Adelic.Hecke.Basic`, `Lib.Analytic.ZeroSymmetry`, `Lib.General.Algebra.AdicCompletion`, `Lib.General.Analysis.GaussianIntegral`, `Lib.General.Geometry.LineBundles`, `Lib.General.Groups.CongruenceSubgroups`, `Lib.General.Measure.IdempotentKernel`, `Lib.General.Topology`, missing `Lib.Adelic.Witt.WittTheorem`, missing `Lib.ClassField.Places.DecompositionCyclotomic`, missing `Lib.DiscreteSeries.FlenstedJensen.Defs`, missing `Lib.GaloisRep.Main.SelmerModules`, missing `New.Derivatives.Vacuum.IntegralVacuum`, missing `New.Determinant.Chain.NormOfChain`, missing `New.Determinant.Twist.LongForms`, missing `New.Spanning.SecondMoment.SpanningTheorem`, missing `New.UpperBound.Divisibility.LocalDivisibility`, missing `New.UpperBound.Seesaw.SeesawIdentity`, missing `New.UpperBound.Size.ArchimedeanSize` |
| `New/Main.lean` | 2 | blocked | `Lib.Adelic.Adeles.Basic`, `Lib.Adelic.Hecke.Basic`, `Lib.Analytic.ZeroSymmetry`, `Lib.General.Algebra.AdicCompletion`, `Lib.General.Analysis.GaussianIntegral`, `Lib.General.Geometry.LineBundles`, `Lib.General.Groups.CongruenceSubgroups`, `Lib.General.Measure.IdempotentKernel`, `Lib.General.Topology`, missing `Lib.Adelic.Witt.WittTheorem`, missing `Lib.ClassField.Places.DecompositionCyclotomic`, missing `Lib.DiscreteSeries.FlenstedJensen.Defs`, missing `Lib.GaloisRep.Main.SelmerModules`, missing `New.Derivatives.Vacuum.IntegralVacuum`, missing `New.Determinant.Chain.NormOfChain`, missing `New.Determinant.Twist.LongForms`, missing `New.Spanning.SecondMoment.SpanningTheorem`, missing `New.UpperBound.Divisibility.LocalDivisibility`, missing `New.UpperBound.Seesaw.SeesawIdentity`, missing `New.UpperBound.Size.ArchimedeanSize` |
| `New/Reduction/Data/AdmissibleData.lean` | 2 | blocked | `Lib.Adelic.Adeles.Basic`, `Lib.General.Groups.CongruenceSubgroups`, `Lib.General.Measure.IdempotentKernel`, missing `Lib.ClassField.Places.DecompositionCyclotomic`, missing `New.Derivatives.Vacuum.IntegralVacuum` |
| `New/Reduction/Data/Existence.lean` | 16 | blocked | `Lib.Adelic.Adeles.Basic`, `Lib.General.Groups.CongruenceSubgroups`, `Lib.General.Measure.IdempotentKernel`, missing `Lib.ClassField.Places.DecompositionCyclotomic`, missing `New.Derivatives.Vacuum.IntegralVacuum` |
| `New/Reduction/Data/FieldsAndPlaces.lean` | 26 | blocked | `Lib.Adelic.Adeles.Basic`, `Lib.General.Groups.CongruenceSubgroups`, `Lib.General.Measure.IdempotentKernel`, missing `Lib.ClassField.Places.DecompositionCyclotomic` |
| `New/Reduction/Data/LevelAndTwists.lean` | 10 | blocked | `Lib.Adelic.Adeles.Basic`, `Lib.General.Groups.CongruenceSubgroups`, `Lib.General.Measure.IdempotentKernel`, missing `Lib.ClassField.Places.DecompositionCyclotomic`, missing `New.Derivatives.Vacuum.IntegralVacuum` |
| `New/Reduction/Data/Magnitudes.lean` | 15 | blocked | `Lib.Adelic.Adeles.Basic`, `Lib.General.Groups.CongruenceSubgroups`, `Lib.General.Measure.IdempotentKernel`, missing `Lib.ClassField.Places.DecompositionCyclotomic`, missing `New.Derivatives.Vacuum.IntegralVacuum` |
| `New/Reduction/Data/Sizes.lean` | 6 | blocked | `Lib.Adelic.Adeles.Basic`, `Lib.General.Groups.CongruenceSubgroups`, `Lib.General.Measure.IdempotentKernel`, missing `Lib.ClassField.Places.DecompositionCyclotomic`, missing `New.Derivatives.Vacuum.IntegralVacuum` |
| `New/Reduction/IntegralTargetForms.lean` | 2 | blocked | `Lib.Adelic.Hecke.Basic`, `Lib.General.Algebra.AdicCompletion`, `Lib.General.Analysis.GaussianIntegral`, `Lib.General.Geometry.LineBundles`, `Lib.General.Groups.CongruenceSubgroups`, `Lib.General.Topology`, missing `Lib.Adelic.Witt.WittTheorem`, missing `Lib.DiscreteSeries.FlenstedJensen.Defs`, missing `Lib.GaloisRep.Main.SelmerModules`, missing `New.Determinant.Chain.NormOfChain` |
| `New/Reduction/Lattices/Colength.lean` | 0 | blocked | missing `Lib.Adelic.Witt.WittTheorem` |
| `New/Reduction/Lattices/Heights.lean` | 0 | blocked | `Lib.General.Algebra.AdicCompletion`, `Lib.General.Geometry.LineBundles`, missing `Lib.Adelic.Witt.WittTheorem`, missing `Lib.GaloisRep.Main.SelmerModules` |
| `New/Reduction/Lattices/TwistedLattice.lean` | 0 | blocked | `Lib.Adelic.Hecke.Basic`, `Lib.General.Algebra.AdicCompletion`, `Lib.General.Analysis.GaussianIntegral`, `Lib.General.Geometry.LineBundles`, `Lib.General.Groups.CongruenceSubgroups`, `Lib.General.Topology`, missing `Lib.Adelic.Witt.WittTheorem`, missing `Lib.DiscreteSeries.FlenstedJensen.Defs`, missing `Lib.GaloisRep.Main.SelmerModules` |
| `New/Reduction/MainInequality.lean` | 2 | blocked | `Lib.Adelic.Adeles.Basic`, `Lib.Adelic.Hecke.Basic`, `Lib.General.Algebra.AdicCompletion`, `Lib.General.Analysis.GaussianIntegral`, `Lib.General.Geometry.LineBundles`, `Lib.General.Groups.CongruenceSubgroups`, `Lib.General.Measure.IdempotentKernel`, `Lib.General.Topology`, missing `Lib.Adelic.Witt.WittTheorem`, missing `Lib.ClassField.Places.DecompositionCyclotomic`, missing `Lib.DiscreteSeries.FlenstedJensen.Defs`, missing `Lib.GaloisRep.Main.SelmerModules`, missing `New.Derivatives.Vacuum.IntegralVacuum`, missing `New.Determinant.Chain.NormOfChain`, missing `New.Determinant.Twist.LongForms`, missing `New.Spanning.SecondMoment.SpanningTheorem`, missing `New.UpperBound.Divisibility.LocalDivisibility`, missing `New.UpperBound.Seesaw.SeesawIdentity`, missing `New.UpperBound.Size.ArchimedeanSize` |
| `New/Reduction/OneSidedBound.lean` | 0 | blocked | `Lib.Adelic.Adeles.Basic`, `Lib.Adelic.Hecke.Basic`, `Lib.Analytic.ZeroSymmetry`, `Lib.General.Algebra.AdicCompletion`, `Lib.General.Analysis.GaussianIntegral`, `Lib.General.Geometry.LineBundles`, `Lib.General.Groups.CongruenceSubgroups`, `Lib.General.Measure.IdempotentKernel`, `Lib.General.Topology`, missing `Lib.Adelic.Witt.WittTheorem`, missing `Lib.ClassField.Places.DecompositionCyclotomic`, missing `Lib.DiscreteSeries.FlenstedJensen.Defs`, missing `Lib.GaloisRep.Main.SelmerModules`, missing `New.Derivatives.Vacuum.IntegralVacuum`, missing `New.Determinant.Chain.NormOfChain`, missing `New.Determinant.Twist.LongForms`, missing `New.Spanning.SecondMoment.SpanningTheorem`, missing `New.UpperBound.Divisibility.LocalDivisibility`, missing `New.UpperBound.Seesaw.SeesawIdentity`, missing `New.UpperBound.Size.ArchimedeanSize` |
| `New/Reduction/PrimeSums.lean` | 2 | blocked | `Lib.Adelic.Adeles.Basic`, `Lib.General.Groups.CongruenceSubgroups`, `Lib.General.Measure.IdempotentKernel`, missing `Lib.ClassField.Places.DecompositionCyclotomic`, missing `New.Derivatives.Vacuum.IntegralVacuum` |
| `New/Reduction/ShortAndEnough.lean` | 0 | blocked | `Lib.Adelic.Adeles.Basic`, `Lib.Adelic.Hecke.Basic`, `Lib.General.Algebra.AdicCompletion`, `Lib.General.Analysis.GaussianIntegral`, `Lib.General.Geometry.LineBundles`, `Lib.General.Groups.CongruenceSubgroups`, `Lib.General.Measure.IdempotentKernel`, `Lib.General.Topology`, missing `Lib.Adelic.Witt.WittTheorem`, missing `Lib.ClassField.Places.DecompositionCyclotomic`, missing `Lib.DiscreteSeries.FlenstedJensen.Defs`, missing `Lib.GaloisRep.Main.SelmerModules`, missing `New.Derivatives.Vacuum.IntegralVacuum`, missing `New.Determinant.Chain.NormOfChain`, missing `New.Spanning.SecondMoment.SpanningTheorem`, missing `New.UpperBound.Divisibility.LocalDivisibility`, missing `New.UpperBound.Seesaw.SeesawIdentity`, missing `New.UpperBound.Size.ArchimedeanSize` |
| `New/Reduction/Zeros/Criterion.lean` | 0 | blocked | `Lib.Adelic.Adeles.Basic`, `Lib.Analytic.ZeroSymmetry`, `Lib.General.Groups.CongruenceSubgroups`, `Lib.General.Measure.IdempotentKernel` |
| `New/Reduction/Zeros/PrimeError.lean` | 0 | blocked | `Lib.Adelic.Adeles.Basic`, `Lib.General.Groups.CongruenceSubgroups`, `Lib.General.Measure.IdempotentKernel` |
| `New/Reduction/Zeros/PrimeNumberTheorem.lean` | 0 | blocked | `Lib.Adelic.Adeles.Basic`, `Lib.General.Groups.CongruenceSubgroups`, `Lib.General.Measure.IdempotentKernel` |
| `New/Spanning/MainTerm/SieveSystem.lean` | 0 | blocked | `Lib.General.Groups.CongruenceSubgroups`, `Lib.General.Measure.IdempotentKernel` |

## Sorry fills waiting on a check

The fills of PR #3 (`Lib/Analytic/Landau.lean` 1 → 0, `Lib/Analytic/EntireLFunction.lean` 1 → 0,
`Lib/Analytic/DirichletTheta.lean` 6 → 1) are in blocked files above, so Lean has not reached them yet.
