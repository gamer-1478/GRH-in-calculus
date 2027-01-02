# Files that do not compile yet

Last full check: 2027-01-02, Lean 4.35, pinned Mathlib. Status is one of:
- **fails**: Lean rejected the file itself. The line and message of the last error are noted.
- **blocked**: the file was not compiled because a file it imports fails, or imports a module that has not been written yet.
  It may compile as soon as those are fixed, or it may have errors of its own.
- **not built**: the check did not finish (noted why).

When a file compiles, move its row to [COMPILES.md](COMPILES.md).

## Fails on its own errors (6)

| File | Sorries | Last error |
|---|---|---|
| `Lib/Analytic/PrimeNumberTheorem/ZeroFreeRegion.lean` | 0 | line 368 (13 errors): Tactic `rewrite` failed: Did not find an occurrence of the pattern |
| `Lib/CM/Sigma/Basic.lean` | 0 | line 1928 (10 errors): Invalid `⟨...⟩` notation: The expected type |
| `Lib/ClassField/Places/ProfiniteGalois.lean` | 0 | line 113 (3 errors): unexpected token ']'; expected '⁄' |
| `Lib/Cohomology/Etale/BijectiveComparisons.lean` | 14 | line 799 (11 errors): Tactic `rewrite` failed: Did not find an occurrence of the pattern |
| `Lib/GaloisRep/Hilbert90/UnitaryGroups.lean` | 0 | line 538 (1 errors): Tactic `rewrite` failed: motive is not type correct: |
| `Lib/General/Groups/ProfiniteCharacters.lean` | 0 | line 479 (10 errors): Tactic `rewrite` failed: Did not find an occurrence of the pattern |

## Imported but not written yet (15)

These modules are imported by files in `rewrite/src` but have no file. Every file that imports one (directly or through
another file) cannot compile until its chunk is written.

- `Lib/CM/FormalGroup/IntegralParameter.lean`
- `Lib/DiscreteSeries/FlenstedJensen/Defs.lean`
- `Lib/DiscreteSeries/Holomorphic/MaximalCompactMinors.lean`
- `Lib/GLn/SchurModule/GramMatrix.lean`
- `Lib/GaloisRep/Main/SelmerModules.lean`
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

## Blocked or not built (61)

| File | Sorries | Status | Blocked by |
|---|---|---|---|
| `Lib/Adelic/Adeles/IdeleModulus.lean` | 0 | blocked | `Lib.General.Groups.ProfiniteCharacters` |
| `Lib/Adelic/Unitary/ComponentsAndBlockSums.lean` | 0 | blocked | `Lib.GaloisRep.Hilbert90.UnitaryGroups`, `Lib.General.Groups.ProfiniteCharacters` |
| `Lib/Adelic/Witt/WittTheorem.lean` | 0 | blocked | `Lib.GaloisRep.Hilbert90.UnitaryGroups`, `Lib.General.Groups.ProfiniteCharacters` |
| `Lib/Analytic/Primes.lean` | 7 | blocked | `Lib.Analytic.PrimeNumberTheorem.ZeroFreeRegion` |
| `Lib/CM/Sigma/ThetaSections.lean` | 0 | blocked | `Lib.CM.Sigma.Basic`, `Lib.General.Groups.ProfiniteCharacters` |
| `Lib/ClassField/GaloisCohomology/KummerCyclicClasses.lean` | 0 | blocked | `Lib.ClassField.Places.ProfiniteGalois`, `Lib.General.Groups.ProfiniteCharacters` |
| `Lib/ClassField/GaloisCohomology/ShapiroCorestriction.lean` | 0 | blocked | `Lib.General.Groups.ProfiniteCharacters` |
| `Lib/ClassField/Places/DecompositionCyclotomic.lean` | 0 | blocked | `Lib.ClassField.Places.ProfiniteGalois` |
| `Lib/ClassField/Places/Ideles.lean` | 0 | blocked | `Lib.General.Groups.ProfiniteCharacters` |
| `Lib/ClassField/Places/LocalFields.lean` | 0 | blocked | `Lib.ClassField.Places.ProfiniteGalois`, `Lib.General.Groups.ProfiniteCharacters` |
| `Lib/ClassField/Places/ValuationSubrings.lean` | 0 | blocked | `Lib.ClassField.Places.ProfiniteGalois` |
| `Lib/Cohomology/Etale/DenseSubfunctors.lean` | 12 | blocked | `Lib.Cohomology.Etale.BijectiveComparisons` |
| `Lib/Cohomology/Etale/RelativeChains.lean` | 0 | blocked | `Lib.Cohomology.Etale.BijectiveComparisons` |
| `Lib/Cohomology/Hodge/CupProduct.lean` | 0 | blocked | `Lib.Cohomology.Etale.BijectiveComparisons` |
| `Lib/Cohomology/Hodge/Site.lean` | 0 | blocked | `Lib.Cohomology.Etale.BijectiveComparisons` |
| `Lib/Cohomology/LerayHirsch.lean` | 0 | blocked | `Lib.Cohomology.Etale.BijectiveComparisons` |
| `Lib/DiscreteSeries/FlenstedJensen/FlagDensities.lean` | 0 | blocked | `Lib.CM.Sigma.Basic`, missing `Lib.DiscreteSeries.Holomorphic.MaximalCompactMinors`, missing `Lib.Weil.Construction.WeilData` |
| `Lib/DiscreteSeries/Holomorphic/HighestVectorExtension.lean` | 0 | blocked | `Lib.CM.Sigma.Basic`, missing `Lib.DiscreteSeries.Holomorphic.MaximalCompactMinors`, missing `Lib.Weil.Construction.WeilData` |
| `Lib/GLn/SchurModule/TensorModel.lean` | 0 | blocked | missing `Lib.DiscreteSeries.FlenstedJensen.Defs` |
| `Lib/General/Algebra/BlockFittingBound.lean` | 0 | blocked | `Lib.GaloisRep.Hilbert90.UnitaryGroups`, `Lib.General.Groups.ProfiniteCharacters` |
| `Lib/General/Algebra/FittingIdealsAndLengths.lean` | 9 | blocked | `Lib.GaloisRep.Hilbert90.UnitaryGroups`, `Lib.General.Groups.ProfiniteCharacters` |
| `Lib/General/Algebra/IntegralPowerSeries.lean` | 0 | blocked | `Lib.CM.Sigma.Basic` |
| `Lib/General/Algebra/LevelModulus.lean` | 4 | blocked | `Lib.ClassField.Places.ProfiniteGalois`, missing `New.Derivatives.Vacuum.IntegralVacuum` |
| `Lib/General/Algebra/ResidueSums.lean` | 1 | blocked | missing `Lib.DiscreteSeries.FlenstedJensen.Defs` |
| `Lib/General/Algebra/SeriesBounds.lean` | 0 | blocked | missing `Lib.CM.FormalGroup.IntegralParameter` |
| `Lib/General/Algebra/SharpMinors.lean` | 0 | blocked | `Lib.GaloisRep.Hilbert90.UnitaryGroups`, `Lib.General.Groups.ProfiniteCharacters` |
| `Lib/General/Analysis/MeanValueAndTaylor.lean` | 0 | blocked | `Lib.CM.Sigma.Basic` |
| `Lib/General/LinearAlgebra/BlockEmbeddings.lean` | 0 | blocked | missing `Lib.Weil.DualPair.Defs`, missing `Lib.Weil.Unramified.HeckeGL` |
| `Lib/General/LinearAlgebra/GramDeterminant.lean` | 0 | blocked | missing `Lib.DiscreteSeries.FlenstedJensen.Defs` |
| `Lib/General/LinearAlgebra/HermiteForm.lean` | 0 | blocked | `Lib.GaloisRep.Hilbert90.UnitaryGroups`, `Lib.General.Groups.ProfiniteCharacters` |
| `Lib/General/LinearAlgebra/MatricesNearIdentity.lean` | 0 | blocked | missing `Lib.DiscreteSeries.FlenstedJensen.Defs` |
| `Lib/General/LinearAlgebra/MatrixNormBounds.lean` | 0 | blocked | missing `Lib.GLn.SchurModule.GramMatrix` |
| `Lib/General/LinearAlgebra/MinorProducts.lean` | 0 | blocked | missing `Lib.DiscreteSeries.FlenstedJensen.Defs` |
| `Lib/General/LinearAlgebra/PartnerAlgebra.lean` | 0 | blocked | `Lib.GaloisRep.Hilbert90.UnitaryGroups`, `Lib.General.Groups.ProfiniteCharacters` |
| `Lib/General/LinearAlgebra/PolarDecomposition.lean` | 0 | blocked | missing `Lib.DiscreteSeries.Holomorphic.MaximalCompactMinors`, missing `Lib.Weil.Construction.WeilData` |
| `Lib/General/LinearAlgebra/TensorChains.lean` | 0 | not built | build ran out of memory (over 13 GB after 17 min) and was stopped |
| `Lib/General/Measure/QuadricDisintegration.lean` | 0 | blocked | `Lib.GaloisRep.Hilbert90.UnitaryGroups`, `Lib.General.Groups.ProfiniteCharacters` |
| `Lib/General/NumberTheory/CMFields.lean` | 0 | blocked | `Lib.General.Groups.ProfiniteCharacters` |
| `Lib/General/NumberTheory/CoefficientInclusion.lean` | 0 | blocked | `Lib.GaloisRep.Hilbert90.UnitaryGroups`, `Lib.General.Groups.ProfiniteCharacters`, missing `Lib.GaloisRep.Main.SelmerModules` |
| `Lib/General/NumberTheory/CoefficientRings.lean` | 0 | blocked | `Lib.GaloisRep.Hilbert90.UnitaryGroups`, `Lib.General.Groups.ProfiniteCharacters` |
| `Lib/General/NumberTheory/GaussValuation.lean` | 0 | blocked | `Lib.GaloisRep.Hilbert90.UnitaryGroups`, `Lib.General.Groups.ProfiniteCharacters`, missing `Lib.GaloisRep.Main.SelmerModules` |
| `Lib/General/NumberTheory/LargeResidueField.lean` | 0 | blocked | `Lib.GaloisRep.Hilbert90.UnitaryGroups`, `Lib.General.Groups.ProfiniteCharacters`, missing `Lib.GaloisRep.Main.SelmerModules` |
| `Lib/General/NumberTheory/PadicLimitsValuation.lean` | 0 | blocked | `Lib.GaloisRep.Hilbert90.UnitaryGroups`, `Lib.General.Groups.ProfiniteCharacters`, missing `Lib.GaloisRep.Main.SelmerModules` |
| `Lib/General/NumberTheory/SUnitsAndClassNumber.lean` | 0 | blocked | `Lib.CM.Sigma.Basic`, `Lib.General.Groups.ProfiniteCharacters` |
| `Main.lean` | 0 | blocked | `Lib.Analytic.PrimeNumberTheorem.ZeroFreeRegion`, `Lib.ClassField.Places.ProfiniteGalois`, `Lib.GaloisRep.Hilbert90.UnitaryGroups`, `Lib.General.Groups.ProfiniteCharacters`, missing `Lib.DiscreteSeries.FlenstedJensen.Defs`, missing `Lib.GaloisRep.Main.SelmerModules`, missing `New.Derivatives.Vacuum.IntegralVacuum`, missing `New.Determinant.Chain.NormOfChain`, missing `New.Determinant.Twist.LongForms`, missing `New.Spanning.SecondMoment.SpanningTheorem`, missing `New.UpperBound.Divisibility.LocalDivisibility`, missing `New.UpperBound.Seesaw.SeesawIdentity`, missing `New.UpperBound.Size.ArchimedeanSize` |
| `New/Main.lean` | 2 | blocked | `Lib.Analytic.PrimeNumberTheorem.ZeroFreeRegion`, `Lib.ClassField.Places.ProfiniteGalois`, `Lib.GaloisRep.Hilbert90.UnitaryGroups`, `Lib.General.Groups.ProfiniteCharacters`, missing `Lib.DiscreteSeries.FlenstedJensen.Defs`, missing `Lib.GaloisRep.Main.SelmerModules`, missing `New.Derivatives.Vacuum.IntegralVacuum`, missing `New.Determinant.Chain.NormOfChain`, missing `New.Determinant.Twist.LongForms`, missing `New.Spanning.SecondMoment.SpanningTheorem`, missing `New.UpperBound.Divisibility.LocalDivisibility`, missing `New.UpperBound.Seesaw.SeesawIdentity`, missing `New.UpperBound.Size.ArchimedeanSize` |
| `New/Reduction/Data/AdmissibleData.lean` | 2 | blocked | `Lib.ClassField.Places.ProfiniteGalois`, missing `New.Derivatives.Vacuum.IntegralVacuum` |
| `New/Reduction/Data/Existence.lean` | 16 | blocked | `Lib.Analytic.PrimeNumberTheorem.ZeroFreeRegion`, `Lib.ClassField.Places.ProfiniteGalois`, missing `New.Derivatives.Vacuum.IntegralVacuum` |
| `New/Reduction/Data/FieldsAndPlaces.lean` | 26 | blocked | `Lib.ClassField.Places.ProfiniteGalois` |
| `New/Reduction/Data/LevelAndTwists.lean` | 10 | blocked | `Lib.ClassField.Places.ProfiniteGalois`, missing `New.Derivatives.Vacuum.IntegralVacuum` |
| `New/Reduction/Data/Magnitudes.lean` | 15 | blocked | `Lib.ClassField.Places.ProfiniteGalois`, missing `New.Derivatives.Vacuum.IntegralVacuum` |
| `New/Reduction/Data/Sizes.lean` | 6 | blocked | `Lib.ClassField.Places.ProfiniteGalois`, missing `New.Derivatives.Vacuum.IntegralVacuum` |
| `New/Reduction/IntegralTargetForms.lean` | 2 | blocked | `Lib.GaloisRep.Hilbert90.UnitaryGroups`, `Lib.General.Groups.ProfiniteCharacters`, missing `Lib.DiscreteSeries.FlenstedJensen.Defs`, missing `Lib.GaloisRep.Main.SelmerModules`, missing `New.Determinant.Chain.NormOfChain` |
| `New/Reduction/Lattices/Colength.lean` | 0 | blocked | `Lib.GaloisRep.Hilbert90.UnitaryGroups`, `Lib.General.Groups.ProfiniteCharacters` |
| `New/Reduction/Lattices/Heights.lean` | 0 | blocked | `Lib.GaloisRep.Hilbert90.UnitaryGroups`, `Lib.General.Groups.ProfiniteCharacters`, missing `Lib.GaloisRep.Main.SelmerModules` |
| `New/Reduction/Lattices/TwistedLattice.lean` | 0 | blocked | `Lib.GaloisRep.Hilbert90.UnitaryGroups`, `Lib.General.Groups.ProfiniteCharacters`, missing `Lib.DiscreteSeries.FlenstedJensen.Defs`, missing `Lib.GaloisRep.Main.SelmerModules` |
| `New/Reduction/MainInequality.lean` | 2 | blocked | `Lib.ClassField.Places.ProfiniteGalois`, `Lib.GaloisRep.Hilbert90.UnitaryGroups`, `Lib.General.Groups.ProfiniteCharacters`, missing `Lib.DiscreteSeries.FlenstedJensen.Defs`, missing `Lib.GaloisRep.Main.SelmerModules`, missing `New.Derivatives.Vacuum.IntegralVacuum`, missing `New.Determinant.Chain.NormOfChain`, missing `New.Determinant.Twist.LongForms`, missing `New.Spanning.SecondMoment.SpanningTheorem`, missing `New.UpperBound.Divisibility.LocalDivisibility`, missing `New.UpperBound.Seesaw.SeesawIdentity`, missing `New.UpperBound.Size.ArchimedeanSize` |
| `New/Reduction/OneSidedBound.lean` | 0 | blocked | `Lib.Analytic.PrimeNumberTheorem.ZeroFreeRegion`, `Lib.ClassField.Places.ProfiniteGalois`, `Lib.GaloisRep.Hilbert90.UnitaryGroups`, `Lib.General.Groups.ProfiniteCharacters`, missing `Lib.DiscreteSeries.FlenstedJensen.Defs`, missing `Lib.GaloisRep.Main.SelmerModules`, missing `New.Derivatives.Vacuum.IntegralVacuum`, missing `New.Determinant.Chain.NormOfChain`, missing `New.Determinant.Twist.LongForms`, missing `New.Spanning.SecondMoment.SpanningTheorem`, missing `New.UpperBound.Divisibility.LocalDivisibility`, missing `New.UpperBound.Seesaw.SeesawIdentity`, missing `New.UpperBound.Size.ArchimedeanSize` |
| `New/Reduction/PrimeSums.lean` | 2 | blocked | `Lib.ClassField.Places.ProfiniteGalois`, missing `New.Derivatives.Vacuum.IntegralVacuum` |
| `New/Reduction/ShortAndEnough.lean` | 0 | blocked | `Lib.ClassField.Places.ProfiniteGalois`, `Lib.GaloisRep.Hilbert90.UnitaryGroups`, `Lib.General.Groups.ProfiniteCharacters`, missing `Lib.DiscreteSeries.FlenstedJensen.Defs`, missing `Lib.GaloisRep.Main.SelmerModules`, missing `New.Derivatives.Vacuum.IntegralVacuum`, missing `New.Determinant.Chain.NormOfChain`, missing `New.Spanning.SecondMoment.SpanningTheorem`, missing `New.UpperBound.Divisibility.LocalDivisibility`, missing `New.UpperBound.Seesaw.SeesawIdentity`, missing `New.UpperBound.Size.ArchimedeanSize` |
| `New/Reduction/Zeros/PrimeNumberTheorem.lean` | 0 | blocked | `Lib.Analytic.PrimeNumberTheorem.ZeroFreeRegion` |
