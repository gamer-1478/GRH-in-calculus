# Files that compile

Files in `rewrite/src` that Lean 4.35 with the pinned Mathlib accepted in a real `lake build`, with the date of the check
and the sorry count at that time. A file goes here only after its module built (its `.olean` was written).

Last full check: 2027-01-02. 80 of 147 files compile. See [DOES_NOT_COMPILE.md](DOES_NOT_COMPILE.md) for the rest.

Last commit of main checked: `396e47a` (2027-01-02), built together with the T5 fixes in this change. Files changed
after it are not checked yet; list them with `git diff --stat 396e47a origin/main -- rewrite/src`.

| File | Checked on | Sorries |
|---|---|---|
| `Lib/Adelic/Adeles/AdditiveCharacter.lean` | 2027-01-02 | 0 |
| `Lib/Adelic/Adeles/Basic.lean` | 2027-01-02 | 0 |
| `Lib/Adelic/Adeles/StrongApproximation.lean` | 2027-01-02 | 0 |
| `Lib/Adelic/Hecke/Basic.lean` | 2027-01-02 | 0 |
| `Lib/Adelic/Hecke/ClassSums.lean` | 2027-01-02 | 0 |
| `Lib/Adelic/QuotientMeasure/Basic.lean` | 2027-01-02 | 0 |
| `Lib/Adelic/QuotientMeasure/IwasawaUnfolding.lean` | 2027-01-02 | 0 |
| `Lib/Adelic/QuotientMeasure/MovingTheQuotient.lean` | 2027-01-02 | 0 |
| `Lib/Adelic/QuotientMeasure/UnfoldingInStages.lean` | 2027-01-02 | 0 |
| `Lib/Adelic/Unitary/Defs.lean` | 2027-01-02 | 0 |
| `Lib/Analytic/DirichletTheta.lean` | 2027-01-02 | 0 |
| `Lib/Analytic/EntireLFunction.lean` | 2027-01-02 | 0 |
| `Lib/Analytic/Landau.lean` | 2027-01-02 | 0 |
| `Lib/Analytic/PolyaVinogradov.lean` | 2027-01-02 | 0 |
| `Lib/Analytic/PrimeNumberTheorem/LFunctionGrowth.lean` | 2027-01-02 | 0 |
| `Lib/Analytic/PrimeNumberTheorem/Tauberian.lean` | 2027-01-02 | 0 |
| `Lib/Analytic/QuadraticTwist.lean` | 2027-01-02 | 30 |
| `Lib/Analytic/ZeroSymmetry.lean` | 2027-01-02 | 0 |
| `Lib/Base.lean` | 2027-01-02 | 0 |
| `Lib/ClassField/GaloisCohomology/ContinuousCocycles.lean` | 2027-01-02 | 0 |
| `Lib/ClassField/Places/GaloisDefs.lean` | 2027-01-02 | 0 |
| `Lib/Cohomology/Etale/Basic.lean` | 2027-01-02 | 52 |
| `Lib/Cyclotomic/Voronoi.lean` | 2027-01-02 | 0 |
| `Lib/GLn/SchurModule/Basic.lean` | 2027-01-02 | 0 |
| `Lib/GLn/SchurModule/MinorBasis.lean` | 2027-01-02 | 0 |
| `Lib/GLn/SchurModule/SchurMatrix.lean` | 2027-01-02 | 0 |
| `Lib/GaloisRep/BaseChange/Defs.lean` | 2027-01-02 | 0 |
| `Lib/GaloisRep/Hilbert90/TameActions.lean` | 2027-01-02 | 0 |
| `Lib/General/Algebra/AbsIntegrallyClosed.lean` | 2027-01-02 | 0 |
| `Lib/General/Algebra/AdicCompletion.lean` | 2027-01-02 | 0 |
| `Lib/General/Algebra/CartanMap.lean` | 2027-01-02 | 4 |
| `Lib/General/Algebra/CohomologyBaseChange.lean` | 2027-01-02 | 2 |
| `Lib/General/Algebra/LongExactSequences.lean` | 2027-01-02 | 4 |
| `Lib/General/Algebra/MultivariatePolynomials.lean` | 2027-01-02 | 1 |
| `Lib/General/Algebra/PerfectAlgebras.lean` | 2027-01-02 | 14 |
| `Lib/General/Algebra/SeriesCongruences.lean` | 2027-01-02 | 0 |
| `Lib/General/Analysis/FiniteFourier.lean` | 2027-01-02 | 0 |
| `Lib/General/Analysis/FourierTransforms.lean` | 2027-01-02 | 1 |
| `Lib/General/Analysis/GaussianIntegral.lean` | 2027-01-02 | 0 |
| `Lib/General/Analysis/GaussianSummation.lean` | 2027-01-02 | 0 |
| `Lib/General/Analysis/HolomorphicIntegrals.lean` | 2027-01-02 | 1 |
| `Lib/General/Analysis/PackingAndSobolev.lean` | 2027-01-02 | 0 |
| `Lib/General/Combinatorics.lean` | 2027-01-02 | 0 |
| `Lib/General/Geometry/DenseComplexPoints.lean` | 2027-01-02 | 2 |
| `Lib/General/Geometry/EtaleCharts.lean` | 2027-01-02 | 1 |
| `Lib/General/Geometry/GaloisCovers.lean` | 2027-01-02 | 1 |
| `Lib/General/Geometry/GeometricPoints.lean` | 2027-01-02 | 1 |
| `Lib/General/Geometry/LineBundles.lean` | 2027-01-02 | 1 |
| `Lib/General/Geometry/PointsOfProperSchemes.lean` | 2027-01-02 | 0 |
| `Lib/General/Geometry/ProjectiveSpace.lean` | 2027-01-02 | 2 |
| `Lib/General/Geometry/SerreTheorem.lean` | 2027-01-02 | 1 |
| `Lib/General/Geometry/SmoothnessCriterion.lean` | 2027-01-02 | 1 |
| `Lib/General/Groups/BesselGroups.lean` | 2027-01-02 | 0 |
| `Lib/General/Groups/CharacterTheory.lean` | 2027-01-02 | 0 |
| `Lib/General/Groups/CongruenceSubgroups.lean` | 2027-01-02 | 0 |
| `Lib/General/Groups/IndexOfProduct.lean` | 2027-01-02 | 0 |
| `Lib/General/LinearAlgebra/Eigenvalues.lean` | 2027-01-02 | 0 |
| `Lib/General/LinearAlgebra/HermitianMatrices.lean` | 2027-01-02 | 0 |
| `Lib/General/LinearAlgebra/IdempotentRadical.lean` | 2027-01-02 | 0 |
| `Lib/General/LinearAlgebra/IntegralLattices.lean` | 2027-01-02 | 0 |
| `Lib/General/LinearAlgebra/MatrixPolynomials.lean` | 2027-01-02 | 0 |
| `Lib/General/Measure/FibreMeasure.lean` | 2027-01-02 | 0 |
| `Lib/General/Measure/HaarModulus.lean` | 2027-01-02 | 0 |
| `Lib/General/Measure/HaarNormalisation.lean` | 2027-01-02 | 0 |
| `Lib/General/Measure/IdempotentKernel.lean` | 2027-01-02 | 0 |
| `Lib/General/Measure/IntegralOperators.lean` | 2027-01-02 | 0 |
| `Lib/General/NumberTheory/EmbeddingsAndDifferent.lean` | 2027-01-02 | 0 |
| `Lib/General/NumberTheory/FrobeniusOrbits.lean` | 2027-01-02 | 0 |
| `Lib/General/NumberTheory/ImaginaryQuadraticField.lean` | 2027-01-02 | 0 |
| `Lib/General/Topology.lean` | 2027-01-02 | 0 |
| `Lib/Shimura/ComplexTheta/AppellHumbertData.lean` | 2027-01-02 | 0 |
| `Lib/Shimura/ComplexTheta/DimensionFormula.lean` | 2027-01-02 | 0 |
| `Lib/Speed.lean` | 2027-01-02 | 0 |
| `Lib/Weil/Construction/HeisenbergModel.lean` | 2027-01-02 | 2 |
| `Lib/Weil/Construction/WeilOperators.lean` | 2027-01-02 | 0 |
| `Lib/Weil/DualPair/Kronecker.lean` | 2027-01-02 | 0 |
| `New/Reduction/Zeros/Criterion.lean` | 2027-01-02 | 0 |
| `New/Reduction/Zeros/PrimeError.lean` | 2027-01-02 | 0 |
| `New/Spanning/MainTerm/SieveSystem.lean` | 2027-01-02 | 0 |
| `Statements.lean` | 2027-01-02 | 0 |
