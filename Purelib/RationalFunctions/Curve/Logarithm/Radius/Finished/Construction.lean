module

import Purelib.Geometry.Rational.Plane.Turn.Path.Branch

import Purelib.Approximation.Gaussian.Logarithm.Real.Progressive.Positive.Coherent

import Purelib.Approximation.Gaussian.Logarithm.Chart.Primitive

public import Purelib.Approximation.Gaussian.Logarithm.Chart.Anchor.Unit

public import Purelib.RationalFunctions.Curve.Logarithm.Angular
public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Observation

import Purelib.Approximation.Gaussian.Coherent.Additive

public import Purelib.RationalFunctions.Curve.Logarithm.Admission
public import Purelib.RationalFunctions.Curve.Canonical.Line.Logarithm
import Purelib.Data.Gaussian.Constants
public import Purelib.RationalFunctions.Curve.Conjugate.Coordinates
import Purelib.Integration.Program.Gaussian.Rational
public import Purelib.Integration.Program.Gaussian.Rational.Affine
import Purelib.Integration.Program.Gaussian.Combination
import Purelib.Integration.Program.Comparison
import Purelib.Integration.Path.Primitive
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Algebra.FiniteSum.Rational.Squares
import Purelib.RationalFunctions.Ascending.Rational.Evaluation
import Purelib.Polynomial.Dense.Rational.Bounds.Quotient
import Purelib.Integration.Polynomial.Gaussian.Cell.Primitive
import Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate
import Purelib.Data.List.Path
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Gaussian.Basic
import Purelib.Polynomial.Dense.Gaussian.Components
import Purelib.Polynomial.Dense.Derivative
import Purelib.RationalFunctions.Curve.Differential
import Purelib.Data.Rat.Fraction.Order.Arithmetic

public import Purelib.RationalFunctions.Curve.Logarithm.Radius.Finish

/-!
# Certified radius-source finishes with original factory provenance
-/

public section

namespace Purelib.RationalFunctions.Curve.RationalCurve.Logarithm

open Purelib
open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Rational.Bounds
open Purelib.Polynomial.Dense.Gaussian
open Purelib.Integration.Polynomial.Gaussian.Cell
open Purelib.Integration.Polynomial.Gaussian.Cell.Basic (CellModel)
open Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate (DensePrimitive)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Data.Rat.Geometric.QuarterRadius
open Purelib.Integration.Path.Primitive
open Purelib.Integration.Program
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Riemann.Periods
open Purelib.Data.Rat.Fraction.Order
open Purelib.Algebra.FiniteSum.Rational

namespace Word.Oriented

section WitnessBundles

open Purelib.Approximation.Gaussian.Name
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic
open Purelib.Data.Gaussian.RationalEmbedding.PolynomialEmbedding (coordinate)
open Purelib.Approximation.Gaussian.Logarithm
open Purelib.Approximation.Gaussian.Logarithm.Real
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum
open Purelib.RationalFunctions.Curve.Canonical.Line.Logarithm
open Purelib.Approximation.Gaussian.Logarithm.Real.Progressive
open Purelib.Approximation.Gaussian.Logarithm.Local
open Purelib.Approximation.Rat.Logarithm
open Purelib.Approximation.Gaussian.Arithmetic
open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.Integration.Polynomial.Gaussian
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Approximation.Gaussian.Coherent.Additive (equivalent_neg_of_add_zero coherentNeg_respects)
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product
open Purelib.Data.Rat (Interval)
open Purelib.Integration
open Purelib.Geometry.Rational.Plane
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Rectangle (AxisPartition)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared
open Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared.CoverSources
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)
open Purelib.Polynomial.Ascending.Rational
open Purelib.Polynomial.Ascending.Rational.Basic renaming CoefficientPolynomial → ScalarPolynomial
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Data.Rat.Geometric
open Purelib.Geometry.Projective.Homography
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Purelib.Topology.Chain
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Approximation.Gaussian.Coherent
open Line.Radial (CellPrograms)
open Line.Radial.Diamond (Source)
open Line.Radial.Diamond.Source
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)

namespace RadiusWitness

set_option genInjectivity false in
/-- Retained witness bundle for `UnitProgramData`. -/
structure UnitProgramData where
  /-- Retained witness component `unit`. -/
  unit : DyadicSource 1
  /-- Retained witness component `unitUnitHead`. -/
  head : CoherentNamed
  /-- Retained witness component `unitUnitView`. -/
  view : GeometricApproximation
  /-- Retained witness component `unitUnitOriginal`. -/
  head_eq : head = unit.program.output
  /-- Retained witness component `unitUnitViewOriginal`. -/
  view_eq : view = unit.program.geometric
  /-- Retained witness component `unitUnitCompared`. -/
  compared : NamedEquivalent head.name view.toApproximation.toNamed
  /-- Retained witness component `unitUnitComparedOriginal`. -/
  compared_eq : compared = Comparison.output_equivalent_geometric_ofObservations unit.program head view head_eq
    view_eq

set_option genInjectivity false in
/-- Retained witness bundle for `UnitCalibrationData`. -/
structure UnitCalibrationData (unitProgram : UnitProgramData) where
  /-- Retained witness component `unitCalibrationContext`. -/
  calibrationContext : Dyadic.Name.Calibration.Context unitProgram.unit.program unitProgram.head unitProgram.view
    unitProgram.head_eq unitProgram.view_eq unitProgram.compared unitProgram.compared_eq
  /-- Retained witness component `unitCalibration`. -/
  calibration : Dyadic.Name.Calibration calibrationContext
  /-- Retained witness component `unitPeriodName`. -/
  periodName : CoherentNamed
  /-- Retained witness component `unitPeriodOriginal`. -/
  period_eq : periodName.name = Dyadic.Name.logTwo
  /-- Retained witness component `unitRow`. -/
  row : NamedEquivalent unitProgram.head.name (CoherentNamed.mul (CoherentNamed.Coherence.exact ((1 : Int) :
    Canonical)) periodName).name
  /-- Retained witness component `unitRowOriginal`. -/
  row_eq : row = Dyadic.Name.Calibration.unitReading calibration periodName period_eq

set_option genInjectivity false in
/-- Retained witness bundle for `WordBaseData`. -/
structure WordBaseData where
  /-- Retained witness component `curve`. -/
  curve : RationalCurve
  /-- Retained witness component `start`. -/
  start : Rational
  /-- Retained witness component `stop`. -/
  stop : Rational
  /-- Retained witness component `first`. -/
  first : BranchAt curve
  /-- Retained witness component `targets`. -/
  targets : List (BranchAt curve)
  /-- Retained witness component `prepared`. -/
  prepared : Turning.Prepared curve start stop
  /-- Retained witness component `word`. -/
  word : Oriented prepared.differential first targets
  /-- Retained witness component `positions`. -/
  positions : List (Fin targets.length)
  /-- Retained witness component `positionsOriginal`. -/
  positions_eq : positions = word.positions

set_option genInjectivity false in
/-- Retained witness bundle for `WordDerivativeData`. -/
structure WordDerivativeData (wordBase : WordBaseData) where
  /-- Retained witness component `partials`. -/
  partials : Data.Vector (DensePolynomial Rational) 2
  /-- Retained witness component `partialsOriginal`. -/
  partials_eq : partials = wordBase.prepared.edge.derivatives
  /-- Retained witness component `raw`. -/
  raw : RationalPolynomial
  /-- Retained witness component `rawOriginal`. -/
  raw_eq : raw = wordBase.prepared.turningExpression partials 1
  /-- Retained witness component `defined`. -/
  defined : ∀ time, 0 ≤ time → time ≤ 1 → wordBase.curve.denominatorAt (wordBase.start + (wordBase.stop -
    wordBase.start) * time) ≠ 0
  /-- Retained witness component `singletons`. -/
  singletons : ∀ index : Fin wordBase.targets.length, ∀ stage, ∃ model, ((Cell.Oriented.primitive
    (wordBase.word.step index)).program.model stage).cells = [model]
  /-- Retained witness component `firstOriginal`. -/
  initialTime_eq : wordBase.first.time = wordBase.start
  /-- Retained witness component `lastOriginal`. -/
  terminalTime_eq : (Word.Oriented.terminal wordBase.word).time = wordBase.stop

set_option genInjectivity false in
/-- Retained witness bundle for `WordParamData`. -/
structure WordParamData (wordBase : WordBaseData) where
  /-- Retained witness component `factor`. -/
  factor : Rational
  /-- Retained witness component `factorOriginal`. -/
  factor_eq : factor = (wordBase.stop - wordBase.start)⁻¹
  /-- Retained witness component `spanNonzero`. -/
  spanNonzero : wordBase.stop - wordBase.start ≠ 0
  /-- Retained witness component `parameter`. -/
  parameter : Fin wordBase.targets.length → Rational → Rational
  /-- Retained witness component `tangent`. -/
  tangent : Fin wordBase.targets.length → Rational → Rational
  /-- Retained witness component `parameterOriginal`. -/
  parameter_eq : ∀ index time, 0 ≤ time → time ≤ 1 → parameter index time = factor * (((Cell.Oriented.map
    (wordBase.word.step index)).eval (Gaussian.Cast.Path.ofCoordinate time)).re - wordBase.start)
  /-- Retained witness component `tangentOriginal`. -/
  tangent_eq : ∀ index time, 0 ≤ time → time ≤ 1 → tangent index time = factor * ((Cell.Oriented.map
    (wordBase.word.step index)).derivativeEval (Gaussian.Cast.Path.ofCoordinate time)).re
  /-- Retained witness component `inside`. -/
  inside : ∀ index time, 0 ≤ time → time ≤ 1 → 0 ≤ parameter index time ∧ parameter index time ≤ 1

set_option genInjectivity false in
/-- Retained witness bundle for `WordBoundsData`. -/
structure WordBoundsData (wordBase : WordBaseData) (wordParam : WordParamData wordBase) where
  /-- Retained witness component `tangentBound`. -/
  tangentBound : Fin wordBase.targets.length → Rational
  /-- Retained witness component `displacementBound`. -/
  displacementBound : Fin wordBase.targets.length → Rational
  /-- Retained witness component `remainderBound`. -/
  remainderBound : Fin wordBase.targets.length → Rational
  /-- Retained witness component `tangent_le`. -/
  tangent_le : ∀ index time, 0 ≤ time → time ≤ 1 → wordParam.tangent index time ^ 2 ≤ tangentBound index
  /-- Retained witness component `displacement`. -/
  displacement : ∀ index x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 → (wordParam.parameter index x - wordParam.parameter
    index y) ^ 2 ≤ displacementBound index * (x - y) ^ 2
  /-- Retained witness component `remainder`. -/
  remainder : ∀ index x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 → (wordParam.parameter index x - wordParam.parameter index
    y - wordParam.tangent index y * (x - y)) ^ 2 ≤ remainderBound index * (x - y) ^ 4

set_option genInjectivity false in
/-- Retained witness bundle for `WordIntegralData`. -/
structure WordIntegralData (wordBase : WordBaseData) where
  /-- Retained witness component `path`. -/
  path : PrimitivePath (BranchAt.output wordBase.first) (BranchAt.output (Word.Oriented.terminal wordBase.word))
  /-- Retained witness component `pathOriginal`. -/
  path_eq : path = primitiveTo wordBase.word (Word.Oriented.terminal wordBase.word) rfl
  /-- Retained witness component `integral`. -/
  integral : PrimitivePath.Integral path
  /-- Retained witness component `sourceGeometric`. -/
  sourceGeometric : GeometricApproximation
  /-- Retained witness component `referenceGeometric`. -/
  referenceGeometric : GeometricApproximation
  /-- Retained witness component `projected`. -/
  projected : GeometricApproximation
  /-- Retained witness component `sourceOriginal`. -/
  source_eq : sourceGeometric = RefinementProgram.geometricSum path.programs
  /-- Retained witness component `sourceComparison`. -/
  sourceComparison : Equivalence.NamedEquivalent integral.output.name (PeriodMatrix.geometricNamed
    sourceGeometric).name
  /-- Retained witness component `comparisonOriginal`. -/
  comparison_eq : sourceComparison = integral.geometricComparison sourceGeometric source_eq
  /-- Retained witness component `projectionOriginal`. -/
  projection_eq : projected = (GeometricApproximation.exact Gaussian.Constants.inverseTwoI).mul (sourceGeometric.sub
    sourceGeometric.conj)

set_option genInjectivity false in
/-- Retained witness bundle for `CoverBankData`. -/
structure CoverBankData (wordBase : WordBaseData) (wordDeriv : WordDerivativeData wordBase) (wordIntegral :
    WordIntegralData wordBase) where
  /-- Retained witness component `interval`. -/
  interval : Interval.Bounds
  /-- Retained witness component `cover`. -/
  cover : Turn.Path.Cover wordBase.prepared.edge interval
  /-- Retained witness component `leaves`. -/
  leaves : List (Turn.Path.Cover.Leaf wordBase.prepared.edge)
  /-- Retained witness component `physical`. -/
  physical : Fin leaves.length → Partition.Interval
  /-- Retained witness component `floor`. -/
  floor : Rational
  /-- Retained witness component `upper`. -/
  upper : Rational
  /-- Retained witness component `numeratorFactor`. -/
  numeratorFactor : Rational
  /-- Retained witness component `bank`. -/
  bank : Turning.Prepared.CoverSources wordBase.prepared interval cover leaves physical wordDeriv.raw floor upper
    numeratorFactor
  /-- Retained witness component `referenceGeometricOriginal`. -/
  referenceGeometric_eq : wordIntegral.referenceGeometric = bank.whole.program.geometric

set_option genInjectivity false in
/-- Retained witness bundle for `CoverNormData`. -/
structure CoverNormData (wordBase : WordBaseData) (wordDeriv : WordDerivativeData wordBase) (wordParam :
    WordParamData wordBase) (wordBounds : WordBoundsData wordBase wordParam) (wordIntegral : WordIntegralData
    wordBase) (coverBank : CoverBankData wordBase wordDeriv wordIntegral) where
  /-- Retained witness component `sourceMeaning`. -/
  sourceMeaning : Equivalence.NamedEquivalent wordIntegral.integral.output.name (PeriodMatrix.geometricNamed
    wordIntegral.sourceGeometric).name × Equivalence.NamedEquivalent (PeriodMatrix.geometricNamed
    wordIntegral.projected).name coverBank.bank.output.name
  /-- Retained witness component `sourceMeaningOriginal`. -/
  sourceMeaning_eq : sourceMeaning = imaginary_whole_outputs_ofObservations wordBase.prepared wordBase.word
    wordBase.positions wordBase.positions_eq wordDeriv.partials wordDeriv.partials_eq wordDeriv.raw wordDeriv.raw_eq
    coverBank.floor coverBank.upper ((wordBase.stop - wordBase.start) ^ 2 * coverBank.numeratorFactor)
    coverBank.bank.whole wordDeriv.defined wordDeriv.singletons wordDeriv.initialTime_eq wordDeriv.terminalTime_eq
    wordParam.factor wordParam.factor_eq wordParam.spanNonzero wordParam.parameter wordParam.tangent
    wordParam.parameter_eq wordParam.tangent_eq wordParam.inside wordBounds.tangentBound
    wordBounds.displacementBound wordBounds.remainderBound wordBounds.tangent_le wordBounds.displacement
    wordBounds.remainder wordIntegral.path wordIntegral.path_eq wordIntegral.integral wordIntegral.sourceGeometric
    wordIntegral.referenceGeometric wordIntegral.projected wordIntegral.source_eq wordIntegral.sourceComparison
    wordIntegral.comparison_eq wordIntegral.projection_eq coverBank.bank.output coverBank.bank.output_original
    coverBank.referenceGeometric_eq
  /-- Retained witness component `initial`. -/
  initial_eq : coverBank.interval.lower = wordBase.start
  /-- Retained witness component `terminal`. -/
  terminal_eq : coverBank.interval.upper = wordBase.stop
  /-- Retained witness component `proper`. -/
  proper : wordBase.start < wordBase.stop
  /-- Retained witness component `reciprocal`. -/
  reciprocal : Rational
  /-- Retained witness component `reciprocalOriginal`. -/
  reciprocal_eq : reciprocal = (wordBase.stop - wordBase.start)⁻¹
  /-- Retained witness component `normalized`. -/
  normalized : List Partition.Interval
  /-- Retained witness component `countOriginal`. -/
  count_eq : normalized.length = coverBank.leaves.length
  /-- Retained witness component `normalizedOriginal`. -/
  normalized_eq : ∀ index : Fin normalized.length, normalized[index.val]'index.isLt = Partition.Affine.normalize
    ⟨wordBase.start, wordBase.stop⟩ reciprocal reciprocal_eq (coverBank.physical (Fin.cast count_eq index))

set_option genInjectivity false in
/-- Exact provenance equalities for `CoverOutputData`. -/
structure CoverOutputDataLaws (wordBase : WordBaseData) (wordDeriv : WordDerivativeData wordBase)
    (wordParam : WordParamData wordBase) (wordBounds : WordBoundsData wordBase wordParam)
    (wordIntegral : WordIntegralData wordBase)
    (coverBank : CoverBankData wordBase wordDeriv wordIntegral)
    (coverNorm : CoverNormData wordBase wordDeriv wordParam wordBounds wordIntegral coverBank)
    (coverWord : List RefinementProgram) (leafOutput : CoherentNamed)
    (leafGeometric : GeometricApproximation)
    (coverComparison : Equivalence.NamedEquivalent coverBank.bank.output.name leafOutput.name) : Prop where
  /-- Retained witness component `coverWordOriginal`. -/
  coverWord_eq : coverWord = coverBank.bank.word
  /-- Retained witness component `leafOutputOriginal`. -/
  leafOutput_eq : leafOutput = RefinementProgram.outputSum coverWord
  /-- Retained witness component `leafGeometricOriginal`. -/
  leafGeometric_eq : leafGeometric = RefinementProgram.geometricSum coverWord
  /-- Retained witness component `coverComparisonOriginal`. -/
  coverComparison_eq : coverComparison = coverBank.bank.output_equivalent_ofObservations (positive :=
    Rat.Fraction.Cast.Order.natCast_pos_direct (n := 1) (Nat.zero_lt_succ 0)) wordDeriv.partials
    wordDeriv.partials_eq wordDeriv.raw_eq coverNorm.initial_eq coverNorm.terminal_eq coverNorm.proper
    wordDeriv.defined coverNorm.reciprocal coverNorm.reciprocal_eq coverNorm.normalized coverNorm.count_eq
    coverNorm.normalized_eq coverWord coverWord_eq leafOutput leafOutput_eq wordIntegral.referenceGeometric
    leafGeometric coverBank.referenceGeometric_eq leafGeometric_eq

set_option genInjectivity false in
/-- Retained witness bundle for `CoverOutputData`. -/
structure CoverOutputData (wordBase : WordBaseData) (wordDeriv : WordDerivativeData wordBase) (wordParam :
    WordParamData wordBase) (wordBounds : WordBoundsData wordBase wordParam) (wordIntegral : WordIntegralData
    wordBase) (coverBank : CoverBankData wordBase wordDeriv wordIntegral) (coverNorm : CoverNormData wordBase
    wordDeriv wordParam wordBounds wordIntegral coverBank) where
  /-- Retained witness component `coverWord`. -/
  coverWord : List RefinementProgram
  /-- Retained witness component `leafOutput`. -/
  leafOutput : CoherentNamed
  /-- Retained witness component `leafGeometric`. -/
  leafGeometric : GeometricApproximation
  /-- Retained witness component `coverComparison`. -/
  coverComparison : Equivalence.NamedEquivalent coverBank.bank.output.name leafOutput.name
  /-- Exact provenance equalities for the retained cover outputs and comparison. -/
  laws : CoverOutputDataLaws wordBase wordDeriv wordParam wordBounds wordIntegral coverBank coverNorm
    coverWord leafOutput leafGeometric coverComparison

namespace CoverOutputData

/-- Retained witness component `coverWordOriginal`. -/
theorem coverWord_eq {wordBase : WordBaseData} {wordDeriv : WordDerivativeData wordBase}
    {wordParam : WordParamData wordBase} {wordBounds : WordBoundsData wordBase wordParam}
    {wordIntegral : WordIntegralData wordBase}
    {coverBank : CoverBankData wordBase wordDeriv wordIntegral}
    {coverNorm : CoverNormData wordBase wordDeriv wordParam wordBounds wordIntegral coverBank}
    (data : CoverOutputData wordBase wordDeriv wordParam wordBounds wordIntegral coverBank coverNorm) :
    data.coverWord = coverBank.bank.word :=
  data.laws.coverWord_eq

/-- Retained witness component `leafOutputOriginal`. -/
theorem leafOutput_eq {wordBase : WordBaseData} {wordDeriv : WordDerivativeData wordBase}
    {wordParam : WordParamData wordBase} {wordBounds : WordBoundsData wordBase wordParam}
    {wordIntegral : WordIntegralData wordBase}
    {coverBank : CoverBankData wordBase wordDeriv wordIntegral}
    {coverNorm : CoverNormData wordBase wordDeriv wordParam wordBounds wordIntegral coverBank}
    (data : CoverOutputData wordBase wordDeriv wordParam wordBounds wordIntegral coverBank coverNorm) :
    data.leafOutput = RefinementProgram.outputSum data.coverWord :=
  data.laws.leafOutput_eq

/-- Retained witness component `leafGeometricOriginal`. -/
theorem leafGeometric_eq {wordBase : WordBaseData} {wordDeriv : WordDerivativeData wordBase}
    {wordParam : WordParamData wordBase} {wordBounds : WordBoundsData wordBase wordParam}
    {wordIntegral : WordIntegralData wordBase}
    {coverBank : CoverBankData wordBase wordDeriv wordIntegral}
    {coverNorm : CoverNormData wordBase wordDeriv wordParam wordBounds wordIntegral coverBank}
    (data : CoverOutputData wordBase wordDeriv wordParam wordBounds wordIntegral coverBank coverNorm) :
    data.leafGeometric = RefinementProgram.geometricSum data.coverWord :=
  data.laws.leafGeometric_eq

/-- Retained witness component `coverComparisonOriginal`. -/
theorem coverComparison_eq {wordBase : WordBaseData} {wordDeriv : WordDerivativeData wordBase}
    {wordParam : WordParamData wordBase} {wordBounds : WordBoundsData wordBase wordParam}
    {wordIntegral : WordIntegralData wordBase}
    {coverBank : CoverBankData wordBase wordDeriv wordIntegral}
    {coverNorm : CoverNormData wordBase wordDeriv wordParam wordBounds wordIntegral coverBank}
    (data : CoverOutputData wordBase wordDeriv wordParam wordBounds wordIntegral coverBank coverNorm) :
    data.coverComparison = coverBank.bank.output_equivalent_ofObservations (positive :=
      Rat.Fraction.Cast.Order.natCast_pos_direct (n := 1) (Nat.zero_lt_succ 0)) wordDeriv.partials
      wordDeriv.partials_eq wordDeriv.raw_eq coverNorm.initial_eq coverNorm.terminal_eq coverNorm.proper
      wordDeriv.defined coverNorm.reciprocal coverNorm.reciprocal_eq coverNorm.normalized coverNorm.count_eq
      coverNorm.normalized_eq data.coverWord data.coverWord_eq data.leafOutput data.leafOutput_eq
      wordIntegral.referenceGeometric data.leafGeometric coverBank.referenceGeometric_eq data.leafGeometric_eq :=
  data.laws.coverComparison_eq

end CoverOutputData

set_option genInjectivity false in
/-- Grouped witness bundle `WordCoverBundle`. -/
structure WordCoverBundle where
  /-- Retained `UnitProgramData` sub-bundle. -/
  unitProgram : UnitProgramData
  /-- Retained `UnitCalibrationData` sub-bundle. -/
  unitCalibration : UnitCalibrationData unitProgram
  /-- Retained `WordBaseData` sub-bundle. -/
  wordBase : WordBaseData
  /-- Retained `WordDerivativeData` sub-bundle. -/
  wordDeriv : WordDerivativeData wordBase
  /-- Retained `WordParamData` sub-bundle. -/
  wordParam : WordParamData wordBase
  /-- Retained `WordBoundsData` sub-bundle. -/
  wordBounds : WordBoundsData wordBase wordParam
  /-- Retained `WordIntegralData` sub-bundle. -/
  wordIntegral : WordIntegralData wordBase
  /-- Retained `CoverBankData` sub-bundle. -/
  coverBank : CoverBankData wordBase wordDeriv wordIntegral
  /-- Retained `CoverNormData` sub-bundle. -/
  coverNorm : CoverNormData wordBase wordDeriv wordParam wordBounds wordIntegral coverBank
  /-- Retained `CoverOutputData` sub-bundle. -/
  coverOutput : CoverOutputData wordBase wordDeriv wordParam wordBounds wordIntegral coverBank coverNorm

set_option genInjectivity false in
/-- Retained witness bundle for `StageChartData`. -/
structure StageChartData where
  /-- Retained witness component `stageCount`. -/
  count : Nat
  /-- Retained witness component `stageCurves`. -/
  curves : Fin count → Fin 2 → RationalCurve
  /-- Retained witness component `stageIntervals`. -/
  intervals : Fin count → Fin 2 → Interval.Bounds
  /-- Retained witness component `stagePreparations`. -/
  preparations : ∀ occurrence side, Prepared (curves occurrence side) (intervals occurrence side).lower (intervals
    occurrence side).upper
  /-- Retained witness component `stageImaginary`. -/
  imaginary : Fin count → Bool
  /-- Retained witness component `stagePartials`. -/
  partials : Fin count → Fin 2 → VectorData CoordinatePolynomial 2
  /-- Retained witness component `stagePartials_original`. -/
  partials_eq : ∀ occurrence side, partials occurrence side = (preparations occurrence side).edge.derivatives

set_option genInjectivity false in
/-- Exact provenance equalities for `StageFrameData`. -/
structure StageFrameDataLaws (charts : StageChartData)
    (pivots transverses pivotDerivatives transverseDerivatives :
      Fin charts.count → Fin 2 → CoordinatePolynomial) : Prop where
  /-- Retained witness component `stagePivots_original`. -/
  pivots_eq : ∀ occurrence side, pivots occurrence side = if charts.imaginary occurrence then (charts.preparations
    occurrence side).edge.imagPart else (charts.preparations occurrence side).edge.realPart
  /-- Retained witness component `stageTransverses_original`. -/
  transverses_eq : ∀ occurrence side, transverses occurrence side = if charts.imaginary occurrence then
    -(charts.preparations occurrence side).edge.realPart else (charts.preparations occurrence side).edge.imagPart
  /-- Retained witness component `stagePivotDerivatives_original`. -/
  pivotDerivatives_eq : ∀ occurrence side, pivotDerivatives occurrence side = Dense.Derivative.derivative (pivots
    occurrence side)
  /-- Retained witness component `stageTransverseDerivatives_original`. -/
  transverseDerivatives_eq : ∀ occurrence side, transverseDerivatives occurrence side = Dense.Derivative.derivative
    (transverses occurrence side)

set_option genInjectivity false in
/-- Retained witness bundle for `StageFrameData`. -/
structure StageFrameData (charts : StageChartData) where
  /-- Retained witness component `stagePivots`. -/
  pivots : Fin charts.count → Fin 2 → CoordinatePolynomial
  /-- Retained witness component `stageTransverses`. -/
  transverses : Fin charts.count → Fin 2 → CoordinatePolynomial
  /-- Retained witness component `stagePivotDerivatives`. -/
  pivotDerivatives : Fin charts.count → Fin 2 → CoordinatePolynomial
  /-- Retained witness component `stageTransverseDerivatives`. -/
  transverseDerivatives : Fin charts.count → Fin 2 → CoordinatePolynomial
  /-- Exact provenance equalities for the retained stage frame polynomials and derivatives. -/
  laws : StageFrameDataLaws charts pivots transverses pivotDerivatives transverseDerivatives

namespace StageFrameData

/-- Retained witness component `stagePivots_original`. -/
theorem pivots_eq {charts : StageChartData} (data : StageFrameData charts) :
    ∀ occurrence side, data.pivots occurrence side = if charts.imaginary occurrence then
      (charts.preparations occurrence side).edge.imagPart
    else (charts.preparations occurrence side).edge.realPart :=
  data.laws.pivots_eq

/-- Retained witness component `stageTransverses_original`. -/
theorem transverses_eq {charts : StageChartData} (data : StageFrameData charts) :
    ∀ occurrence side, data.transverses occurrence side = if charts.imaginary occurrence then
      -(charts.preparations occurrence side).edge.realPart
    else (charts.preparations occurrence side).edge.imagPart :=
  data.laws.transverses_eq

/-- Retained witness component `stagePivotDerivatives_original`. -/
theorem pivotDerivatives_eq {charts : StageChartData} (data : StageFrameData charts) :
    ∀ occurrence side, data.pivotDerivatives occurrence side =
      Dense.Derivative.derivative (data.pivots occurrence side) :=
  data.laws.pivotDerivatives_eq

/-- Retained witness component `stageTransverseDerivatives_original`. -/
theorem transverseDerivatives_eq {charts : StageChartData} (data : StageFrameData charts) :
    ∀ occurrence side, data.transverseDerivatives occurrence side =
      Dense.Derivative.derivative (data.transverses occurrence side) :=
  data.laws.transverseDerivatives_eq

end StageFrameData

set_option genInjectivity false in
/-- Retained witness bundle for `StageCellData`. -/
structure StageCellData (charts : StageChartData) (frame : StageFrameData charts) where
  /-- Retained witness component `stageRadii`. -/
  radii : Fin charts.count → Rational
  /-- Retained witness component `stageFactors`. -/
  factors : Fin charts.count → Rational
  /-- Retained witness component `stageFactors_original`. -/
  factors_eq : ∀ occurrence, factors occurrence = 1 / (2 * radii occurrence)
  /-- Retained witness component `stageCells`. -/
  cells : ∀ occurrence, Turn.Path.HalfPlane (charts.preparations occurrence 0).edge (charts.intervals occurrence 0)
  /-- Retained witness component `stageSourcePivots_original`. -/
  cellPivots_eq : ∀ occurrence, frame.pivots occurrence 0 = (cells occurrence).pivot
  /-- Retained witness component `stageSourceTransverses_original`. -/
  cellTransverses_eq : ∀ occurrence, frame.transverses occurrence 0 = (cells occurrence).transverse
  /-- Retained witness component `stageFirstPoints`. -/
  entryPoints : Fin charts.count → Canonical
  /-- Retained witness component `stageLastPoints`. -/
  exitPoints : Fin charts.count → Canonical
  /-- Retained witness component `stageFirstPoints_original`. -/
  entryPoints_eq : ∀ occurrence, entryPoints occurrence = (charts.curves occurrence 0).point (charts.intervals
    occurrence 0).lower
  /-- Retained witness component `stageLastPoints_original`. -/
  exitPoints_eq : ∀ occurrence, exitPoints occurrence = (charts.curves occurrence 0).point (charts.intervals
    occurrence 0).upper

set_option genInjectivity false in
/-- Retained witness bundle for `StageQuotientData`. -/
structure StageQuotientData (charts : StageChartData) (frame : StageFrameData charts) (cells : StageCellData charts
    frame) where
  /-- Retained witness component `stageDefined`. -/
  defined : ∀ occurrence time, (charts.intervals occurrence 0).Contains time → (charts.curves occurrence
    0).denominatorAt time ≠ 0
  /-- Retained witness component `stageChords_original`. -/
  chords_eq : ∀ occurrence, charts.curves occurrence 1 = Line.segment (cells.entryPoints occurrence)
    (cells.exitPoints occurrence)
  /-- Retained witness component `stageChordIntervals_original`. -/
  chordIntervals_eq : ∀ occurrence, charts.intervals occurrence 1 = (⟨0, 1,
    Data.Rat.Fraction.Order.Arithmetic.instZeroLEOneClass.zero_le_one⟩ : Interval.Bounds)
  /-- Retained witness component `stageValues`. -/
  values : ∀ occurrence side, Quotient.Values (frame.transverses occurrence side) (frame.pivots occurrence side)
    (frame.transverseDerivatives occurrence side) (frame.pivotDerivatives occurrence side) (charts.intervals
    occurrence side)
  /-- Retained witness component `stageFloors`. -/
  floors : Fin charts.count → Fin 2 → Rational
  /-- Retained witness component `stageSourceFloors_original`. -/
  cellFloors_eq : ∀ occurrence, floors occurrence 0 = (cells.cells occurrence).pivotCertificate.squaredFloor
  /-- Retained witness component `stageChordFloors_original`. -/
  chordFloors_eq : ∀ occurrence, floors occurrence 1 = min ((if charts.imaginary occurrence then (cells.entryPoints
    occurrence).im else (cells.entryPoints occurrence).re) ^ 2) ((if charts.imaginary occurrence then
    (cells.exitPoints occurrence).im else (cells.exitPoints occurrence).re) ^ 2)
  /-- Retained witness component `stageRadiusBounds`. -/
  radiusBounds : ∀ occurrence, Turn.Path.HalfPlane.ratioRadius (values occurrence 0).numeratorBounds (floors
    occurrence 0) ≤ cells.radii occurrence

set_option genInjectivity false in
/-- Retained witness bundle for `StageProgramData`. -/
structure StageProgramData (charts : StageChartData) where
  /-- Retained witness component `stagePrograms`. -/
  programs : Fin charts.count → Fin 2 → RefinementProgram
  /-- Retained witness component `stageCommon`. -/
  common : Fin charts.count → RefinementProgram
  /-- Retained witness component `stageSourceHeads`. -/
  inputHeads : Fin charts.count → CoherentNamed
  /-- Retained witness component `stageTargetHeads`. -/
  chordHeads : Fin charts.count → CoherentNamed
  /-- Retained witness component `stageSourceHeads_original`. -/
  inputHeads_eq : ∀ occurrence, inputHeads occurrence = (programs occurrence 0).output
  /-- Retained witness component `stageTargetHeads_original`. -/
  chordHeads_eq : ∀ occurrence, chordHeads occurrence = (programs occurrence 1).output

set_option genInjectivity false in
/-- Retained witness bundle for `StageAffineData`. -/
structure StageAffineData (charts : StageChartData) (programs : StageProgramData charts) where
  /-- Retained witness component `stageRaw`. -/
  raw : Fin charts.count → RationalPolynomial
  /-- Retained witness component `stageRawOriginal`. -/
  raw_eq : ∀ index, raw index = (charts.preparations index 0).turningExpression (charts.partials index 0) 1
  /-- Retained witness component `stageLower`. -/
  boundMin : Fin charts.count → Rational
  /-- Retained witness component `stageUpper`. -/
  boundMax : Fin charts.count → Rational
  /-- Retained witness component `stageNumeratorBound`. -/
  numeratorBound : Fin charts.count → Rational
  /-- Retained witness component `stageSources`. -/
  sources : ∀ index, RefinementProgram.AffineSource (raw index) ⟨(charts.intervals index 0).lower, (charts.intervals
    index 0).upper⟩ (boundMin index) (boundMax index) (numeratorBound index)
  /-- Retained witness component `stageSourceProgramsOriginal`. -/
  sourcePrograms_eq : ∀ index, programs.programs index 0 = (sources index).program

set_option genInjectivity false in
/-- Retained witness bundle for `StageChordMetricData`. -/
structure StageChordMetricData (charts : StageChartData) (frame : StageFrameData charts) (cells : StageCellData
    charts frame) where
  /-- Retained witness component `stageChords`. -/
  chords : ∀ index, Prepared (charts.curves index 1) 0 1
  /-- Retained witness component `stageChordPivots`. -/
  pivots : Fin charts.count → CoordinatePolynomial
  /-- Retained witness component `stageChordPivotsOriginal`. -/
  pivots_eq : ∀ index, pivots index = if (cells.cells index).axis then (chords index).edge.imagPart else (chords
    index).edge.realPart
  /-- Retained witness component `stageChordMinimum`. -/
  minimum : Fin charts.count → Rational
  /-- Retained witness component `stageChordCeiling`. -/
  ceiling : Fin charts.count → Rational
  /-- Retained witness component `stageChordMinimumOriginal`. -/
  minimum_eq : ∀ index, minimum index = min ((if (cells.cells index).axis then (cells.entryPoints index).im else
    (cells.entryPoints index).re) ^ 2) ((if (cells.cells index).axis then (cells.exitPoints index).im else
    (cells.exitPoints index).re) ^ 2)
  /-- Retained witness component `stageChordCeilingOriginal`. -/
  ceiling_eq : ∀ index, ceiling index = (cells.entryPoints index).normSq + (cells.exitPoints index).normSq
  /-- Retained witness component `stageChordExpressions`. -/
  expressions : Fin charts.count → RationalPolynomial

set_option genInjectivity false in
/-- Exact provenance equalities for `StageChordSeriesData`. -/
structure StageChordSeriesDataLaws (charts : StageChartData) (frame : StageFrameData charts)
    (cells : StageCellData charts frame) (chordMetric : StageChordMetricData charts frame cells)
    (numeratorBound reciprocal : Fin charts.count → Rational)
    (scaled residual : Fin charts.count → ScalarPolynomial) : Prop where
  /-- Retained witness component `stageChordExpressionsOriginal`. -/
  expressions_eq : ∀ index, chordMetric.expressions index = Line.turningExpression (cells.entryPoints index)
    (cells.exitPoints index) 1 0 1
  /-- Retained witness component `stageChordNumeratorBoundOriginal`. -/
  numeratorBound_eq : ∀ index, numeratorBound index = ((1 - 0) * ((cells.entryPoints index).re * (cells.exitPoints
    index).im - (cells.entryPoints index).im * (cells.exitPoints index).re)) ^ 2
  /-- Retained witness component `stageChordReciprocalOriginal`. -/
  reciprocal_eq : ∀ index, reciprocal index = (chordMetric.ceiling index)⁻¹
  /-- Retained witness component `stageChordScaledOriginal`. -/
  scaled_eq : ∀ index, scaled index = Purelib.Polynomial.Ascending.Rational.Basic.scale (reciprocal index)
    (chordMetric.expressions index).numerator
  /-- Retained witness component `stageChordResidualOriginal`. -/
  residual_eq : ∀ index, residual index = Reciprocal.residual (chordMetric.expressions index).denominator
    (reciprocal index)

set_option genInjectivity false in
/-- Retained witness bundle for `StageChordSeriesData`. -/
structure StageChordSeriesData (charts : StageChartData) (frame : StageFrameData charts) (cells : StageCellData
    charts frame) (chordMetric : StageChordMetricData charts frame cells) where
  /-- Retained witness component `stageChordNumeratorBound`. -/
  numeratorBound : Fin charts.count → Rational
  /-- Retained witness component `stageChordReciprocal`. -/
  reciprocal : Fin charts.count → Rational
  /-- Retained witness component `stageChordScaled`. -/
  scaled : Fin charts.count → ScalarPolynomial
  /-- Retained witness component `stageChordResidual`. -/
  residual : Fin charts.count → ScalarPolynomial
  /-- Exact provenance equalities for the retained stage chord series bounds and polynomials. -/
  laws : StageChordSeriesDataLaws charts frame cells chordMetric numeratorBound reciprocal scaled residual

namespace StageChordSeriesData

/-- Retained witness component `stageChordExpressionsOriginal`. -/
theorem expressions_eq {charts : StageChartData} {frame : StageFrameData charts}
    {cells : StageCellData charts frame} {chordMetric : StageChordMetricData charts frame cells}
    (data : StageChordSeriesData charts frame cells chordMetric) :
    ∀ index, chordMetric.expressions index =
      Line.turningExpression (cells.entryPoints index) (cells.exitPoints index) 1 0 1 :=
  data.laws.expressions_eq

/-- Retained witness component `stageChordNumeratorBoundOriginal`. -/
theorem numeratorBound_eq {charts : StageChartData} {frame : StageFrameData charts}
    {cells : StageCellData charts frame} {chordMetric : StageChordMetricData charts frame cells}
    (data : StageChordSeriesData charts frame cells chordMetric) :
    ∀ index, data.numeratorBound index = ((1 - 0) * ((cells.entryPoints index).re * (cells.exitPoints index).im -
      (cells.entryPoints index).im * (cells.exitPoints index).re)) ^ 2 :=
  data.laws.numeratorBound_eq

/-- Retained witness component `stageChordReciprocalOriginal`. -/
theorem reciprocal_eq {charts : StageChartData} {frame : StageFrameData charts}
    {cells : StageCellData charts frame} {chordMetric : StageChordMetricData charts frame cells}
    (data : StageChordSeriesData charts frame cells chordMetric) :
    ∀ index, data.reciprocal index = (chordMetric.ceiling index)⁻¹ :=
  data.laws.reciprocal_eq

/-- Retained witness component `stageChordScaledOriginal`. -/
theorem scaled_eq {charts : StageChartData} {frame : StageFrameData charts}
    {cells : StageCellData charts frame} {chordMetric : StageChordMetricData charts frame cells}
    (data : StageChordSeriesData charts frame cells chordMetric) :
    ∀ index, data.scaled index =
      Purelib.Polynomial.Ascending.Rational.Basic.scale (data.reciprocal index)
        (chordMetric.expressions index).numerator :=
  data.laws.scaled_eq

/-- Retained witness component `stageChordResidualOriginal`. -/
theorem residual_eq {charts : StageChartData} {frame : StageFrameData charts}
    {cells : StageCellData charts frame} {chordMetric : StageChordMetricData charts frame cells}
    (data : StageChordSeriesData charts frame cells chordMetric) :
    ∀ index, data.residual index =
      Reciprocal.residual (chordMetric.expressions index).denominator (data.reciprocal index) :=
  data.laws.residual_eq

end StageChordSeriesData

set_option genInjectivity false in
/-- Retained witness bundle for `StageCommonData`. -/
structure StageCommonData (charts : StageChartData) (frame : StageFrameData charts) (cells : StageCellData charts
    frame) (quotients : StageQuotientData charts frame cells) (programs : StageProgramData charts) (chordMetric :
    StageChordMetricData charts frame cells) (chordSeries : StageChordSeriesData charts frame cells chordMetric)
    where
  /-- Retained witness component `stageChordBlock`. -/
  chordBlock : Fin charts.count → Nat
  /-- Retained witness component `stageChordBlockOriginal`. -/
  chordBlock_eq : ∀ index, chordBlock index = Contraction.block (chordMetric.minimum index) (chordMetric.ceiling
    index)
  /-- Retained witness component `stageChordConstructorOriginal`. -/
  chordConstructor_eq : ∀ index, segmentProgramOriginal (charts.preparations index 0) (cells.cells index)
    ⟨⟨cells.entryPoints index, cells.exitPoints index, charts.curves index 1, chordMetric.chords index,
      chordMetric.pivots index, chordMetric.minimum index⟩,
      ⟨cells.entryPoints_eq index, cells.exitPoints_eq index, quotients.defined index, quotients.chords_eq index,
      chordMetric.pivots_eq index, chordMetric.minimum_eq index⟩⟩
    ⟨chordMetric.ceiling index, chordMetric.ceiling_eq index, chordMetric.expressions index,
    chordSeries.expressions_eq index, chordSeries.numeratorBound index, chordSeries.numeratorBound_eq index⟩
    ⟨⟨chordSeries.reciprocal index, chordSeries.scaled index, chordSeries.residual index, chordBlock index⟩,
      ⟨chordSeries.reciprocal_eq index, chordSeries.scaled_eq index, chordSeries.residual_eq index,
      chordBlock_eq index⟩⟩
    (programs.programs index 1)
  /-- Retained witness component `stageCommonLower`. -/
  commonMin : Fin charts.count → Rational
  /-- Retained witness component `stageCommonUpper`. -/
  commonMax : Fin charts.count → Rational
  /-- Retained witness component `stageCommonBound`. -/
  commonBound : Fin charts.count → Rational
  /-- Retained witness component `stageCommonSources`. -/
  commonSources : ∀ index, RefinementProgram.AffineSource Circle.kernel ⟨-cells.radii index, cells.radii index⟩
    (commonMin index) (commonMax index) (commonBound index)
  /-- Retained witness component `stageCommonOriginal`. -/
  common_eq : ∀ index, programs.common index = (commonSources index).program.scale (⟨1 / 2, 0⟩ : Canonical)

set_option genInjectivity false in
/-- Grouped witness bundle `StageGeometryBundle`. -/
structure StageGeometryBundle where
  /-- Retained `StageChartData` sub-bundle. -/
  charts : StageChartData
  /-- Retained `StageFrameData` sub-bundle. -/
  frame : StageFrameData charts
  /-- Retained `StageCellData` sub-bundle. -/
  cells : StageCellData charts frame
  /-- Retained `StageQuotientData` sub-bundle. -/
  quotients : StageQuotientData charts frame cells
  /-- Retained `StageProgramData` sub-bundle. -/
  programs : StageProgramData charts
  /-- Retained `StageAffineData` sub-bundle. -/
  affine : StageAffineData charts programs
  /-- Retained `StageChordMetricData` sub-bundle. -/
  chordMetric : StageChordMetricData charts frame cells
  /-- Retained `StageChordSeriesData` sub-bundle. -/
  chordSeries : StageChordSeriesData charts frame cells chordMetric
  /-- Retained `StageCommonData` sub-bundle. -/
  common : StageCommonData charts frame cells quotients programs chordMetric chordSeries

set_option genInjectivity false in
/-- Retained witness bundle for `StageVertexData`. -/
structure StageVertexData (stageGeom : StageGeometryBundle) : Type 1 where
  /-- Retained witness component `stageVertex`. -/
  vertex : Type
  /-- Retained witness component `stagePoint`. -/
  point : vertex → Canonical
  /-- Retained witness component `stageStarts`. -/
  starts : Fin stageGeom.charts.count → vertex
  /-- Retained witness component `stageFinishes`. -/
  finishes : Fin stageGeom.charts.count → vertex
  /-- Retained witness component `stagePointFirstOriginal`. -/
  pointEntry_eq : ∀ index, stageGeom.cells.entryPoints index = point (starts index)
  /-- Retained witness component `stagePointLastOriginal`. -/
  pointExit_eq : ∀ index, stageGeom.cells.exitPoints index = point (finishes index)
  /-- Retained witness component `stageRadialCurves`. -/
  radialCurves : VectorData RationalCurve stageGeom.charts.count
  /-- Retained witness component `stageRadialCurvesOriginal`. -/
  radialCurves_eq : ∀ index, radialCurves index = Line.segment (point (starts index)) (point (finishes index))

set_option genInjectivity false in
/-- Retained witness bundle for `StageRadialBankData`. -/
structure StageRadialBankData (stageGeom : StageGeometryBundle) (vertices : StageVertexData stageGeom) where
  /-- Retained witness component `stageRadialWhole`. -/
  whole : DependentVector fun index : Fin stageGeom.charts.count => Prepared (vertices.radialCurves index) 0 1
  /-- Retained witness component `stageRadialPartitions`. -/
  partitions : DependentVector fun index : Fin stageGeom.charts.count => AxisPartition 0 1 (Line.Radial.cuts
    (vertices.point (vertices.starts index)) (vertices.point (vertices.finishes index)))
  /-- Retained witness component `stageRadialBanks`. -/
  banks : DependentVector fun index : Fin stageGeom.charts.count => Line.Radial.CellPrograms (vertices.radialCurves
    index) (vertices.point (vertices.starts index)) (vertices.point (vertices.finishes index)) 1 (partitions.get
    index)
  /-- Retained witness component `stageRadialPhysical`. -/
  physical : DependentVector fun index : Fin stageGeom.charts.count => DependentVector fun cell : Fin
    (partitions.get index).count => Prepared (vertices.radialCurves index) (Line.Radial.cellAt (partitions.get
    index) cell).lower (Line.Radial.cellAt (partitions.get index) cell).upper
  /-- Retained witness component `stageRadialPhysicalOriginal`. -/
  physical_eq : ∀ index cell, (physical.get index).get cell = Line.Radial.CellPrograms.physical (banks.get index)
    cell
  /-- Retained witness component `stageRadialPrograms`. -/
  programs : DependentVector fun index : Fin stageGeom.charts.count => VectorData RefinementProgram (partitions.get
    index).count
  /-- Retained witness component `stageRadialProgramsOriginal`. -/
  programs_eq : ∀ index cell, (programs.get index) cell = Line.Radial.CellPrograms.program (banks.get index) cell
  /-- Retained witness component `stageChordPrograms`. -/
  chordPrograms : VectorData RefinementProgram stageGeom.charts.count
  /-- Retained witness component `stageChordProgramsOriginal`. -/
  chordPrograms_eq : ∀ index, chordPrograms index = stageGeom.programs.programs index 1

set_option genInjectivity false in
/-- Retained witness bundle for `StageWordOutputData`. -/
structure StageWordOutputData (wordCover : WordCoverBundle) (stageGeom : StageGeometryBundle) (vertices :
    StageVertexData stageGeom) (radialBank : StageRadialBankData stageGeom vertices) where
  /-- Retained witness component `stageWord`. -/
  word : List (Fin stageGeom.charts.count)
  /-- Retained witness component `stageChordOutput`. -/
  chordOutput : CoherentNamed
  /-- Retained witness component `stageRadialOutput`. -/
  radialOutput : CoherentNamed
  /-- Retained witness component `stageSourceOutputOriginal`. -/
  sourceOutput_eq : wordCover.coverOutput.leafOutput = RefinementProgram.outputSum (word.map (fun index =>
    stageGeom.programs.programs index 0))
  /-- Retained witness component `stageChordOutputOriginal`. -/
  chordOutput_eq : chordOutput = RefinementProgram.outputSum (word.map (fun index => stageGeom.programs.programs
    index 1))
  /-- Retained witness component `stageRadialOccurrences`. -/
  radialOccurrences : List (Source.Primitive.CellOccurrence radialBank.partitions)
  /-- Retained witness component `stageRadialInventory`. -/
  radialInventory : radialOccurrences = Source.Primitive.wordCells radialBank.partitions word
  /-- Retained witness component `stageRadialOutputOriginal`. -/
  radialOutput_eq : radialOutput = RefinementProgram.outputSum (radialOccurrences.map (fun occurrence =>
    (radialBank.programs.get occurrence.1) occurrence.2))

set_option genInjectivity false in
/-- Exact provenance equalities for `StageRadialHeadData`. -/
structure StageRadialHeadDataLaws (wordCover : WordCoverBundle) (stageGeom : StageGeometryBundle)
    (vertices : StageVertexData stageGeom) (radialBank : StageRadialBankData stageGeom vertices)
    (wordOutput : StageWordOutputData wordCover stageGeom vertices radialBank)
    (chordHeads : VectorData CoherentNamed stageGeom.charts.count)
    (radialHeads : DependentVector fun index : Fin stageGeom.charts.count =>
      VectorData CoherentNamed (radialBank.partitions.get index).count)
    (radialRows : VectorData (List RefinementProgram) stageGeom.charts.count)
    (chordGeometric radialGeometric : GeometricApproximation) : Prop where
  /-- Retained witness component `stageChordHeadsOriginal`. -/
  chordHeads_eq : ∀ index, chordHeads index = (radialBank.chordPrograms index).output
  /-- Retained witness component `stageRadialHeadsOriginal`. -/
  radialHeads_eq : ∀ index cell, (radialHeads.get index) cell = ((radialBank.programs.get index) cell).output
  /-- Retained witness component `stageRadialRowsOriginal`. -/
  radialRows_eq : ∀ index, radialRows index = List.ofFn (fun cell => (radialBank.programs.get index) cell)
  /-- Retained witness component `stageChordGeometricOriginal`. -/
  chordGeometric_eq : chordGeometric = RefinementProgram.geometricSum (wordOutput.word.map radialBank.chordPrograms)
  /-- Retained witness component `stageRadialGeometricOriginal`. -/
  radialGeometric_eq : radialGeometric = RefinementProgram.geometricSum (wordOutput.radialOccurrences.map (fun
    occurrence => (radialBank.programs.get occurrence.1) occurrence.2))

set_option genInjectivity false in
/-- Retained witness bundle for `StageRadialHeadData`. -/
structure StageRadialHeadData (wordCover : WordCoverBundle) (stageGeom : StageGeometryBundle) (vertices :
    StageVertexData stageGeom) (radialBank : StageRadialBankData stageGeom vertices) (wordOutput :
    StageWordOutputData wordCover stageGeom vertices radialBank) where
  /-- Retained witness component `stageChordHeads`. -/
  chordHeads : VectorData CoherentNamed stageGeom.charts.count
  /-- Retained witness component `stageRadialHeads`. -/
  radialHeads : DependentVector fun index : Fin stageGeom.charts.count => VectorData CoherentNamed
    (radialBank.partitions.get index).count
  /-- Retained witness component `stageRadialRows`. -/
  radialRows : VectorData (List RefinementProgram) stageGeom.charts.count
  /-- Retained witness component `stageChordGeometric`. -/
  chordGeometric : GeometricApproximation
  /-- Retained witness component `stageRadialGeometric`. -/
  radialGeometric : GeometricApproximation
  /-- Exact provenance equalities for the retained stage radial heads, rows, and geometric sums. -/
  laws : StageRadialHeadDataLaws wordCover stageGeom vertices radialBank wordOutput
    chordHeads radialHeads radialRows chordGeometric radialGeometric

namespace StageRadialHeadData

/-- Retained witness component `stageChordHeadsOriginal`. -/
theorem chordHeads_eq {wordCover : WordCoverBundle} {stageGeom : StageGeometryBundle}
    {vertices : StageVertexData stageGeom} {radialBank : StageRadialBankData stageGeom vertices}
    {wordOutput : StageWordOutputData wordCover stageGeom vertices radialBank}
    (data : StageRadialHeadData wordCover stageGeom vertices radialBank wordOutput) :
    ∀ index, data.chordHeads index = (radialBank.chordPrograms index).output :=
  data.laws.chordHeads_eq

/-- Retained witness component `stageRadialHeadsOriginal`. -/
theorem radialHeads_eq {wordCover : WordCoverBundle} {stageGeom : StageGeometryBundle}
    {vertices : StageVertexData stageGeom} {radialBank : StageRadialBankData stageGeom vertices}
    {wordOutput : StageWordOutputData wordCover stageGeom vertices radialBank}
    (data : StageRadialHeadData wordCover stageGeom vertices radialBank wordOutput) :
    ∀ index cell, (data.radialHeads.get index) cell = ((radialBank.programs.get index) cell).output :=
  data.laws.radialHeads_eq

/-- Retained witness component `stageRadialRowsOriginal`. -/
theorem radialRows_eq {wordCover : WordCoverBundle} {stageGeom : StageGeometryBundle}
    {vertices : StageVertexData stageGeom} {radialBank : StageRadialBankData stageGeom vertices}
    {wordOutput : StageWordOutputData wordCover stageGeom vertices radialBank}
    (data : StageRadialHeadData wordCover stageGeom vertices radialBank wordOutput) :
    ∀ index, data.radialRows index = List.ofFn (fun cell => (radialBank.programs.get index) cell) :=
  data.laws.radialRows_eq

/-- Retained witness component `stageChordGeometricOriginal`. -/
theorem chordGeometric_eq {wordCover : WordCoverBundle} {stageGeom : StageGeometryBundle}
    {vertices : StageVertexData stageGeom} {radialBank : StageRadialBankData stageGeom vertices}
    {wordOutput : StageWordOutputData wordCover stageGeom vertices radialBank}
    (data : StageRadialHeadData wordCover stageGeom vertices radialBank wordOutput) :
    data.chordGeometric = RefinementProgram.geometricSum (wordOutput.word.map radialBank.chordPrograms) :=
  data.laws.chordGeometric_eq

/-- Retained witness component `stageRadialGeometricOriginal`. -/
theorem radialGeometric_eq {wordCover : WordCoverBundle} {stageGeom : StageGeometryBundle}
    {vertices : StageVertexData stageGeom} {radialBank : StageRadialBankData stageGeom vertices}
    {wordOutput : StageWordOutputData wordCover stageGeom vertices radialBank}
    (data : StageRadialHeadData wordCover stageGeom vertices radialBank wordOutput) :
    data.radialGeometric = RefinementProgram.geometricSum (wordOutput.radialOccurrences.map (fun occurrence =>
      (radialBank.programs.get occurrence.1) occurrence.2)) :=
  data.laws.radialGeometric_eq

end StageRadialHeadData

set_option genInjectivity false in
/-- Retained witness bundle for `StageComparisonData`. -/
structure StageComparisonData (wordCover : WordCoverBundle) (stageGeom : StageGeometryBundle) (vertices :
    StageVertexData stageGeom) (radialBank : StageRadialBankData stageGeom vertices) (wordOutput :
    StageWordOutputData wordCover stageGeom vertices radialBank) (radialHeads : StageRadialHeadData wordCover
    stageGeom vertices radialBank wordOutput) where
  /-- Retained witness component `stageRadialComparison`. -/
  radialComparison : RefinementProgram.OutputSumComparison (wordOutput.word.map radialBank.chordPrograms)
    (wordOutput.radialOccurrences.map (fun occurrence => (radialBank.programs.get occurrence.1) occurrence.2))
  /-- Retained witness component `stageRadialComparisonOriginal`. -/
  radialComparison_eq : radialComparison = (
    let stageSegments : Fin stageGeom.charts.count → SegmentOccurrence := fun index =>
      ⟨⟨stageGeom.charts.curves index, stageGeom.charts.intervals index, stageGeom.charts.preparations index,
        stageGeom.charts.imaginary index, stageGeom.charts.partials index, stageGeom.charts.partials_eq index,
        stageGeom.frame.pivots index, stageGeom.frame.transverses index, stageGeom.frame.pivotDerivatives index,
        stageGeom.frame.transverseDerivatives index⟩,
      ⟨⟨stageGeom.cells.radii index, stageGeom.cells.factors index, stageGeom.quotients.values index,
          stageGeom.quotients.floors index⟩,
        ⟨stageGeom.frame.pivots_eq index, stageGeom.frame.transverses_eq index,
          stageGeom.frame.pivotDerivatives_eq index, stageGeom.frame.transverseDerivatives_eq index,
          stageGeom.cells.factors_eq index, stageGeom.quotients.radiusBounds index⟩⟩,
      ⟨⟨stageGeom.cells.cells index, stageGeom.cells.entryPoints index, stageGeom.cells.exitPoints index⟩,
        ⟨stageGeom.cells.entryPoints_eq index, stageGeom.cells.exitPoints_eq index, stageGeom.quotients.defined index,
          stageGeom.quotients.chords_eq index, stageGeom.quotients.chordIntervals_eq index,
          stageGeom.quotients.chordFloors_eq index⟩⟩,
      ⟨stageGeom.programs.programs index, stageGeom.programs.common index, stageGeom.programs.inputHeads index,
        stageGeom.programs.chordHeads index, stageGeom.programs.inputHeads_eq index,
        stageGeom.programs.chordHeads_eq index⟩⟩
    let stageSourceBundles : ∀ index, SegmentOccurrenceSourceBundle (stageSegments index).charts
        (stageSegments index).laws (stageSegments index).endpoints (stageSegments index).programs := fun index =>
      ⟨⟨stageGeom.affine.raw index, stageGeom.affine.raw_eq index, stageGeom.affine.boundMin index,
        stageGeom.affine.boundMax index, stageGeom.affine.numeratorBound index, stageGeom.affine.sources index,
        stageGeom.affine.sourcePrograms_eq index⟩,
      ⟨stageGeom.chordMetric.chords index, stageGeom.chordMetric.pivots index, stageGeom.chordMetric.pivots_eq index,
        stageGeom.chordMetric.minimum index, stageGeom.chordMetric.minimum_eq index,
        ⟨stageGeom.chordMetric.ceiling index, stageGeom.chordMetric.ceiling_eq index,
          stageGeom.chordMetric.expressions index, stageGeom.chordSeries.expressions_eq index,
          stageGeom.chordSeries.numeratorBound index, stageGeom.chordSeries.numeratorBound_eq index⟩,
        ⟨⟨stageGeom.chordSeries.reciprocal index, stageGeom.chordSeries.scaled index,
            stageGeom.chordSeries.residual index, stageGeom.common.chordBlock index⟩,
          ⟨stageGeom.chordSeries.reciprocal_eq index, stageGeom.chordSeries.scaled_eq index,
            stageGeom.chordSeries.residual_eq index, stageGeom.common.chordBlock_eq index⟩⟩,
        stageGeom.common.chordConstructor_eq index⟩,
      ⟨stageGeom.common.commonMin index, stageGeom.common.commonMax index, stageGeom.common.commonBound index,
        stageGeom.common.commonSources index, stageGeom.common.common_eq index⟩⟩
    let stageVertices : RadialWordVertices (Vertex := vertices.vertex) stageSegments :=
      ⟨⟨vertices.point, vertices.starts, vertices.finishes, vertices.radialCurves, radialBank.whole,
          radialBank.chordPrograms⟩,
        ⟨vertices.pointEntry_eq, vertices.pointExit_eq, vertices.radialCurves_eq, radialBank.chordPrograms_eq⟩⟩
    let stageRadialBank : RadialCellBank vertices.point vertices.starts vertices.finishes vertices.radialCurves :=
      ⟨radialBank.partitions, radialBank.banks, radialBank.physical, radialBank.physical_eq, radialBank.programs,
        radialBank.programs_eq⟩
    partition_word_compare vertices.radialCurves (fun index => Line.Radial.cuts (vertices.point (vertices.starts
      index)) (vertices.point (vertices.finishes index))) radialBank.partitions (fun index => Line.Radial.cellAt
      (radialBank.partitions.get index)) (fun _ _ => rfl) radialBank.whole radialBank.physical
      radialBank.chordPrograms radialBank.programs 1 (canonicalChordAdmissions stageSegments stageSourceBundles
      stageVertices) (canonicalCellAdmissions stageRadialBank) radialHeads.radialRows radialHeads.radialRows_eq
      wordOutput.word wordOutput.radialOccurrences (wordOutput.radialInventory.trans (Source.Primitive.wordCells_eq _
      _)) radialHeads.chordHeads radialHeads.chordHeads_eq radialHeads.radialHeads radialHeads.radialHeads_eq
      wordOutput.chordOutput wordOutput.radialOutput radialHeads.chordGeometric radialHeads.radialGeometric
      (canonicalChordOutputOriginal stageSegments stageVertices stageRadialBank ⟨wordOutput.word,
        wordCover.coverOutput.leafOutput, wordOutput.chordOutput, wordOutput.radialOutput, wordOutput.sourceOutput_eq,
        wordOutput.chordOutput_eq, wordOutput.radialOccurrences, wordOutput.radialInventory,
        wordOutput.radialOutput_eq⟩) wordOutput.radialOutput_eq radialHeads.chordGeometric_eq
      radialHeads.radialGeometric_eq)
  /-- Retained witness component `stageSourceComparison`. -/
  sourceComparison : RefinementProgram.OutputSumComparison (wordOutput.word.map (fun index =>
    stageGeom.programs.programs index 0)) (wordOutput.word.map (fun index => stageGeom.programs.programs index 1))
  /-- Retained witness component `stageSourceGeometric`. -/
  sourceGeometric : GeometricApproximation
  /-- Retained witness component `stageSourceGeometricOriginal`. -/
  sourceGeometric_eq : sourceGeometric = RefinementProgram.geometricSum (wordOutput.word.map (fun index =>
    stageGeom.programs.programs index 0))
  /-- Retained witness component `stageSourceChordGeometricOriginal`. -/
  sourceChordGeometric_eq : radialHeads.chordGeometric = RefinementProgram.geometricSum (wordOutput.word.map (fun
    index => stageGeom.programs.programs index 1))
  /-- Retained witness component `stageSourceComparisonOriginal`. -/
  sourceComparison_eq : sourceComparison = segment_word_compare_ofSourcesAndWholeObservations (fun index =>
    ⟨⟨stageGeom.charts.curves index, stageGeom.charts.intervals index, stageGeom.charts.preparations index,
    stageGeom.charts.imaginary index, stageGeom.charts.partials index, stageGeom.charts.partials_eq index,
    stageGeom.frame.pivots index, stageGeom.frame.transverses index, stageGeom.frame.pivotDerivatives index,
    stageGeom.frame.transverseDerivatives index⟩,
    ⟨⟨stageGeom.cells.radii index, stageGeom.cells.factors index, stageGeom.quotients.values index,
      stageGeom.quotients.floors index⟩, ⟨stageGeom.frame.pivots_eq index, stageGeom.frame.transverses_eq index,
      stageGeom.frame.pivotDerivatives_eq index, stageGeom.frame.transverseDerivatives_eq index,
      stageGeom.cells.factors_eq index, stageGeom.quotients.radiusBounds index⟩⟩,
    ⟨⟨stageGeom.cells.cells index, stageGeom.cells.entryPoints index, stageGeom.cells.exitPoints index⟩,
      ⟨stageGeom.cells.entryPoints_eq index, stageGeom.cells.exitPoints_eq index, stageGeom.quotients.defined index,
      stageGeom.quotients.chords_eq index, stageGeom.quotients.chordIntervals_eq index,
      stageGeom.quotients.chordFloors_eq index⟩⟩, ⟨stageGeom.programs.programs index, stageGeom.programs.common index,
    stageGeom.programs.inputHeads index, stageGeom.programs.chordHeads index, stageGeom.programs.inputHeads_eq
    index, stageGeom.programs.chordHeads_eq index⟩⟩) (fun index => ⟨stageGeom.cells.cellPivots_eq index,
    stageGeom.cells.cellTransverses_eq index, stageGeom.quotients.cellFloors_eq index⟩) (fun index =>
    ⟨⟨stageGeom.affine.raw index, stageGeom.affine.raw_eq index, stageGeom.affine.boundMin index,
    stageGeom.affine.boundMax index, stageGeom.affine.numeratorBound index, stageGeom.affine.sources index,
    stageGeom.affine.sourcePrograms_eq index⟩, ⟨stageGeom.chordMetric.chords index, stageGeom.chordMetric.pivots
    index, stageGeom.chordMetric.pivots_eq index, stageGeom.chordMetric.minimum index,
    stageGeom.chordMetric.minimum_eq index, ⟨stageGeom.chordMetric.ceiling index, stageGeom.chordMetric.ceiling_eq
    index, stageGeom.chordMetric.expressions index, stageGeom.chordSeries.expressions_eq index,
    stageGeom.chordSeries.numeratorBound index, stageGeom.chordSeries.numeratorBound_eq index⟩,
    ⟨⟨stageGeom.chordSeries.reciprocal index, stageGeom.chordSeries.scaled index, stageGeom.chordSeries.residual
      index, stageGeom.common.chordBlock index⟩, ⟨stageGeom.chordSeries.reciprocal_eq index,
      stageGeom.chordSeries.scaled_eq index, stageGeom.chordSeries.residual_eq index,
      stageGeom.common.chordBlock_eq index⟩⟩, stageGeom.common.chordConstructor_eq index⟩,
    ⟨stageGeom.common.commonMin index,
    stageGeom.common.commonMax index, stageGeom.common.commonBound index, stageGeom.common.commonSources index,
    stageGeom.common.common_eq index⟩⟩) wordOutput.word wordCover.coverOutput.leafOutput wordOutput.chordOutput
    wordOutput.sourceOutput_eq wordOutput.chordOutput_eq sourceGeometric radialHeads.chordGeometric
    sourceGeometric_eq sourceChordGeometric_eq

set_option genInjectivity false in
/-- Retained witness bundle for `StageControllerData`. -/
structure StageControllerData (wordCover : WordCoverBundle) (stageGeom : StageGeometryBundle) (vertices :
    StageVertexData stageGeom) (radialBank : StageRadialBankData stageGeom vertices) (wordOutput :
    StageWordOutputData wordCover stageGeom vertices radialBank) (radialHeads : StageRadialHeadData wordCover
    stageGeom vertices radialBank wordOutput) (comparison : StageComparisonData wordCover stageGeom vertices
    radialBank wordOutput radialHeads) where
  /-- Retained witness component `stageSourceFields`. -/
  sourceFields : comparison.sourceComparison.first = wordCover.coverOutput.leafOutput ∧
    comparison.sourceComparison.last = wordOutput.chordOutput
  /-- Retained witness component `stageSourceController`. -/
  sourceController : Equivalence.NamedEquivalent wordCover.coverOutput.leafOutput.name wordOutput.chordOutput.name
  /-- Retained witness component `stageSourceControllerOriginal`. -/
  sourceController_eq : sourceController = comparison.sourceComparison.onOutputs wordCover.coverOutput.leafOutput
    wordOutput.chordOutput sourceFields.1 sourceFields.2
  /-- Retained witness component `stageRadialFields`. -/
  radialFields : comparison.radialComparison.first = wordOutput.chordOutput ∧ comparison.radialComparison.last =
    wordOutput.radialOutput
  /-- Retained witness component `stageRadialController`. -/
  radialController : Equivalence.NamedEquivalent wordOutput.chordOutput.name wordOutput.radialOutput.name
  /-- Retained witness component `stageRadialControllerOriginal`. -/
  radialController_eq : radialController = comparison.radialComparison.onOutputs wordOutput.chordOutput
    wordOutput.radialOutput radialFields.1 radialFields.2

set_option genInjectivity false in
/-- Grouped witness bundle `StageRadialBundle`. -/
structure StageRadialBundle (wordCover : WordCoverBundle) (stageGeom : StageGeometryBundle) where
  /-- Retained `StageVertexData` sub-bundle. -/
  vertices : StageVertexData stageGeom
  /-- Retained `StageRadialBankData` sub-bundle. -/
  radialBank : StageRadialBankData stageGeom vertices
  /-- Retained `StageWordOutputData` sub-bundle. -/
  wordOutput : StageWordOutputData wordCover stageGeom vertices radialBank
  /-- Retained `StageRadialHeadData` sub-bundle. -/
  radialHeads : StageRadialHeadData wordCover stageGeom vertices radialBank wordOutput
  /-- Retained `StageComparisonData` sub-bundle. -/
  comparison : StageComparisonData wordCover stageGeom vertices radialBank wordOutput radialHeads
  /-- Retained `StageControllerData` sub-bundle. -/
  controllers : StageControllerData wordCover stageGeom vertices radialBank wordOutput radialHeads comparison

set_option genInjectivity false in
/-- Retained witness bundle for `CanonicalScanData`. -/
structure CanonicalScanData (wordCover : WordCoverBundle) where
  /-- Retained witness component `canonicalChords`. -/
  chords : Turning.Prepared.CoverSources.Chords wordCover.coverBank.bank
  /-- Retained witness component `canonicalWhole`. -/
  whole : Turn.Path.Winding.Comparison wordCover.wordBase.prepared.edge 1
  /-- Retained witness component `canonicalIntervalOriginal`. -/
  interval_eq : whole.interval = wordCover.coverBank.interval
  /-- Retained witness component `canonicalCoverOriginal`. -/
  cover_eq : wordCover.coverBank.cover = Eq.ndrec (motive := fun span => Turn.Path.Cover
    wordCover.wordBase.prepared.edge span) whole.traversal.cover interval_eq
  /-- Retained witness component `canonicalDomain`. -/
  domain : ∀ index : Fin wordCover.coverBank.leaves.length, ∀ time,
    (wordCover.coverBank.leaves[index.val]'index.isLt).1.Contains time → wordCover.wordBase.curve.denominatorAt time
    ≠ 0
  /-- Retained witness component `canonicalFirstPoint`. -/
  entryPoint : Canonical
  /-- Retained witness component `canonicalLastPoint`. -/
  exitPoint : Canonical
  /-- Retained witness component `canonicalFirstPointOriginal`. -/
  entryPoint_eq : entryPoint = chords.points 0
  /-- Retained witness component `canonicalLastPointOriginal`. -/
  exitPoint_eq : exitPoint = chords.points (Fin.last chords.word.length)

set_option genInjectivity false in
/-- Retained witness bundle for `CanonicalMatrixData`. -/
structure CanonicalMatrixData (wordCover : WordCoverBundle) (scan : CanonicalScanData wordCover) where
  /-- Retained witness component `canonicalFirstDefined`. -/
  entryDefined : wordCover.wordBase.curve.denominatorAt scan.whole.interval.lower ≠ 0
  /-- Retained witness component `canonicalLastDefined`. -/
  exitDefined : wordCover.wordBase.curve.denominatorAt scan.whole.interval.upper ≠ 0
  /-- Retained witness component `canonicalPartitions`. -/
  partitions : DependentVector fun index : Fin wordCover.coverBank.leaves.length => AxisPartition 0 1
    (Line.Radial.cuts (scan.chords.first index) (scan.chords.last index))
  /-- Retained witness component `canonicalRadial`. -/
  radial : DependentVector fun index : Fin wordCover.coverBank.leaves.length => CellPrograms (scan.chords.curves
    index) (scan.chords.first index) (scan.chords.last index) 1 (partitions.get index)
  /-- Retained witness component `canonicalMatrices`. -/
  matrices : DependentVector fun index : Fin wordCover.coverBank.leaves.length => VectorData (Matrix2 Rational)
    (partitions.get index).count
  /-- Retained witness component `canonicalRestricted`. -/
  restricted : DependentVector fun index : Fin wordCover.coverBank.leaves.length => VectorData (Matrix2 Rational)
    (partitions.get index).count
  /-- Retained witness component `canonicalMinimum`. -/
  minimum : DependentVector fun index : Fin wordCover.coverBank.leaves.length => VectorData Rational (partitions.get
    index).count
  /-- Retained witness component `canonicalMatrixOriginal`. -/
  matrix_eq : ∀ index, matrices.get index = CellPrograms.matrices (radial.get index)
  /-- Retained witness component `canonicalRestrictedOriginal`. -/
  restricted_eq : ∀ index, restricted.get index = CellPrograms.restrictions (radial.get index)
  /-- Retained witness component `canonicalMinimumOriginal`. -/
  minimum_eq : ∀ index, minimum.get index = CellPrograms.minima (radial.get index)

set_option genInjectivity false in
/-- Retained witness bundle for `CanonicalProgramData`. -/
structure CanonicalProgramData (wordCover : WordCoverBundle) (scan : CanonicalScanData wordCover) (matrices :
    CanonicalMatrixData wordCover scan) where
  /-- Retained witness component `canonicalPhysicalRows`. -/
  physicalRows : DependentVector fun index : Fin wordCover.coverBank.leaves.length => DependentVector fun cell : Fin
    (matrices.partitions.get index).count => Prepared (scan.chords.curves index) (Line.Radial.cellAt
    (matrices.partitions.get index) cell).lower (Line.Radial.cellAt (matrices.partitions.get index) cell).upper
  /-- Retained witness component `canonicalPhysicalOriginal`. -/
  physical_eq : ∀ index, physicalRows.get index = CellPrograms.physicals (matrices.radial.get index)
  /-- Retained witness component `canonicalProjectedRows`. -/
  projectedRows : DependentVector fun index : Fin wordCover.coverBank.leaves.length => DependentVector fun cell :
    Fin (matrices.partitions.get index).count => Prepared (Line.Radial.project (scan.chords.curves index)
    ((matrices.matrices.get index) cell)) (Line.Radial.cellAt (matrices.partitions.get index) cell).lower
    (Line.Radial.cellAt (matrices.partitions.get index) cell).upper
  /-- Retained witness component `canonicalPrograms`. -/
  programs : DependentVector fun index : Fin wordCover.coverBank.leaves.length => VectorData RefinementProgram
    (matrices.partitions.get index).count
  /-- Retained witness component `canonicalProgramsOriginal`. -/
  programs_eq : ∀ index, programs.get index = CellPrograms.programs (matrices.radial.get index)
  /-- Retained witness component `canonicalWord`. -/
  word : List (Fin wordCover.coverBank.leaves.length)
  /-- Retained witness component `canonicalWordOriginal`. -/
  word_eq : word = scan.chords.positions
  /-- Retained witness component `canonicalSource`. -/
  source : Source 1
  /-- Retained witness component `canonicalPeriod`. -/
  period : CertifiedProgram.Program periodOperations
  /-- Retained witness component `canonicalPeriodOriginal`. -/
  period_eq : period = source.periodProgram

set_option genInjectivity false in
/-- Retained witness bundle for `CanonicalEndpointData`. -/
structure CanonicalEndpointData (wordCover : WordCoverBundle) (stageGeom : StageGeometryBundle) (stageRadial :
    StageRadialBundle wordCover stageGeom) (scan : CanonicalScanData wordCover) (matrices : CanonicalMatrixData
    wordCover scan) (programs : CanonicalProgramData wordCover scan matrices) where
  /-- Retained witness component `canonicalOccurrences`. -/
  occurrences : List (Primitive.CellOccurrence (point := fun point : Canonical => point) (starts :=
    scan.chords.first) (finishes := scan.chords.last) matrices.partitions)
  /-- Retained witness component `canonicalOccurrencesOriginal`. -/
  occurrences_eq : occurrences = Primitive.wordCells (point := fun point : Canonical => point) (starts :=
    scan.chords.first) (finishes := scan.chords.last) matrices.partitions programs.word
  /-- Retained witness component `canonicalGeometricOriginal`. -/
  geometric_eq : stageRadial.radialHeads.radialGeometric = RefinementProgram.geometricSum (occurrences.map (fun
    occurrence => (programs.programs.get occurrence.1) occurrence.2))
  /-- Retained witness component `canonicalInitial`. -/
  entryPrefix : Endpoint.Prefix programs.source scan.whole.traversal.initial.direction
  /-- Retained witness component `canonicalTerminal`. -/
  exitPrefix : Endpoint.Prefix programs.source scan.whole.traversal.terminal.direction
  /-- Retained witness component `canonicalFirstRaw`. -/
  entryRaw : CoherentNamed × GeometricApproximation
  /-- Retained witness component `canonicalLastRaw`. -/
  exitRaw : CoherentNamed × GeometricApproximation
  /-- Retained witness component `canonicalPeriodFold`. -/
  periodFold : CoherentNamed × GeometricApproximation
  /-- Retained witness component `canonicalFirstFold`. -/
  entryFold : CoherentNamed × GeometricApproximation
  /-- Retained witness component `canonicalLastFold`. -/
  exitFold : CoherentNamed × GeometricApproximation

set_option genInjectivity false in
/-- Retained witness bundle for `CanonicalFoldLawData`. -/
structure CanonicalFoldLawData (wordCover : WordCoverBundle) (stageGeom : StageGeometryBundle) (stageRadial :
    StageRadialBundle wordCover stageGeom) (scan : CanonicalScanData wordCover) (matrices : CanonicalMatrixData
    wordCover scan) (programs : CanonicalProgramData wordCover scan matrices) (endpoints : CanonicalEndpointData
    wordCover stageGeom stageRadial scan matrices programs) where
  /-- Retained witness component `canonicalFirstRawOriginal`. -/
  entryRaw_eq : endpoints.entryRaw.2 = RefinementProgram.geometricSum ((Endpoint.occurrences
    endpoints.entryPrefix.quadrant).map (Endpoint.program programs.source endpoints.entryPrefix.program))
  /-- Retained witness component `canonicalLastRawOriginal`. -/
  exitRaw_eq : endpoints.exitRaw.2 = RefinementProgram.geometricSum ((Endpoint.occurrences
    endpoints.exitPrefix.quadrant).map (Endpoint.program programs.source endpoints.exitPrefix.program))
  /-- Retained witness component `canonicalPeriodGeometricOriginal`. -/
  periodGeometric_eq : endpoints.periodFold.2 = RefinementProgram.geometricSum programs.source.word
  /-- Retained witness component `canonicalFirstFoldOriginal`. -/
  entryFold_eq : endpoints.entryFold = Endpoint.ofFolds endpoints.entryPrefix.quadrant endpoints.entryPrefix.time
    endpoints.entryRaw endpoints.periodFold
  /-- Retained witness component `canonicalLastFoldOriginal`. -/
  exitFold_eq : endpoints.exitFold = Endpoint.ofFolds endpoints.exitPrefix.quadrant endpoints.exitPrefix.time
    endpoints.exitRaw endpoints.periodFold
  /-- Retained witness component `canonicalHeads`. -/
  heads : Primitive.CellOccurrence (point := fun point : Canonical => point) (starts := scan.chords.first) (finishes
    := scan.chords.last) matrices.partitions → CoherentNamed
  /-- Retained witness component `canonicalHeadsOriginal`. -/
  heads_eq : ∀ occurrence, heads occurrence = ((programs.programs.get occurrence.1) occurrence.2).output
  /-- Retained witness component `canonicalQuarters`. -/
  quarters : VectorData CoherentNamed 4
  /-- Retained witness component `canonicalQuartersOriginal`. -/
  quarters_eq : ∀ index, quarters index = (programs.source.programs index).output

set_option genInjectivity false in
/-- Retained witness bundle for `CanonicalOutputData`. -/
structure CanonicalOutputData (wordCover : WordCoverBundle) (stageGeom : StageGeometryBundle) (stageRadial :
    StageRadialBundle wordCover stageGeom) (scan : CanonicalScanData wordCover) (matrices : CanonicalMatrixData
    wordCover scan) (programs : CanonicalProgramData wordCover scan matrices) (endpoints : CanonicalEndpointData
    wordCover stageGeom stageRadial scan matrices programs) where
  /-- Retained witness component `canonicalInitialOutput`. -/
  entryOutput : CoherentNamed
  /-- Retained witness component `canonicalTerminalOutput`. -/
  exitOutput : CoherentNamed
  /-- Retained witness component `canonicalInitialOutputOriginal`. -/
  entryOutput_eq : entryOutput = endpoints.entryPrefix.program.output
  /-- Retained witness component `canonicalTerminalOutputOriginal`. -/
  exitOutput_eq : exitOutput = endpoints.exitPrefix.program.output
  /-- Retained witness component `canonicalSourceOutputOriginal`. -/
  sourceOutput_eq : stageRadial.wordOutput.radialOutput = RefinementProgram.outputSum (endpoints.occurrences.map
    (fun occurrence => (programs.programs.get occurrence.1) occurrence.2))
  /-- Retained witness component `canonicalFirstRawOutput`. -/
  entryRawOutput : endpoints.entryRaw.1 = RefinementProgram.outputSum ((Endpoint.occurrences
    endpoints.entryPrefix.quadrant).map (Endpoint.program programs.source endpoints.entryPrefix.program))
  /-- Retained witness component `canonicalLastRawOutput`. -/
  exitRawOutput : endpoints.exitRaw.1 = RefinementProgram.outputSum ((Endpoint.occurrences
    endpoints.exitPrefix.quadrant).map (Endpoint.program programs.source endpoints.exitPrefix.program))
  /-- Retained witness component `canonicalPeriodOutputOriginal`. -/
  periodOutput_eq : endpoints.periodFold.1 = RefinementProgram.outputSum programs.source.word

set_option genInjectivity false in
/-- Exact provenance equalities for `CanonicalReadingData`. -/
structure CanonicalReadingDataLaws (wordCover : WordCoverBundle) (stageGeom : StageGeometryBundle)
    (stageRadial : StageRadialBundle wordCover stageGeom) (scan : CanonicalScanData wordCover)
    (matrices : CanonicalMatrixData wordCover scan)
    (programs : CanonicalProgramData wordCover scan matrices)
    (endpoints : CanonicalEndpointData wordCover stageGeom stageRadial scan matrices programs)
    (foldLaws : CanonicalFoldLawData wordCover stageGeom stageRadial scan matrices programs endpoints)
    (outputs : CanonicalOutputData wordCover stageGeom stageRadial scan matrices programs endpoints)
    (controller : NamedEquivalent stageRadial.wordOutput.radialOutput.name (CoherentNamed.add (Additive.subtractName
      endpoints.exitFold.1 endpoints.entryFold.1) (CoherentNamed.mul (CoherentNamed.Coherence.exact
      (Primitive.wordCrossings scan.chords.comparisons programs.word : Canonical)) endpoints.periodFold.1)).name)
    (reading : CoherentNamed)
    (scanner : Equivalence.NamedEquivalent stageRadial.wordOutput.radialOutput.name reading.name)
    (coveredPair : Equivalence.NamedEquivalent wordCover.wordIntegral.integral.output.name (PeriodMatrix.geometricNamed
      wordCover.wordIntegral.sourceGeometric).name × Equivalence.NamedEquivalent (PeriodMatrix.geometricNamed
      wordCover.wordIntegral.projected).name wordCover.coverOutput.leafOutput.name)
    (wholeProjected : Equivalence.NamedEquivalent (PeriodMatrix.geometricNamed wordCover.wordIntegral.projected).name
      stageRadial.wordOutput.radialOutput.name) : Prop where
  /-- Retained witness component `canonicalControllerOriginal`. -/
  controller_eq : controller = (
    let canonicalRadialBank : Chords.ChordsRadialBank scan.chords :=
      ⟨⟨matrices.partitions, matrices.radial, matrices.matrices, matrices.restricted, matrices.minimum,
        matrices.matrix_eq, matrices.restricted_eq, matrices.minimum_eq⟩,
      ⟨programs.physicalRows, programs.physical_eq, programs.projectedRows, programs.programs,
        programs.programs_eq⟩⟩
    Primitive.word_output_equivalent_of_prefixes programs.source programs.period programs.period_eq
      (fun point : Canonical => point) scan.chords.first scan.chords.last scan.chords.curves
      scan.chords.curves_original scan.chords.preparations scan.chords.comparisons matrices.partitions
      matrices.matrices matrices.restricted matrices.minimum (Chords.saved_matrices scan.chords canonicalRadialBank)
      (Chords.saved_restricted scan.chords canonicalRadialBank) (Chords.saved_minimum scan.chords canonicalRadialBank)
      programs.physicalRows programs.projectedRows programs.programs (Chords.saved_admitted scan.chords
      canonicalRadialBank) (Chords.saved_path scan.chords scan.entryPoint scan.exitPoint scan.entryPoint_eq
      scan.exitPoint_eq programs.word programs.word_eq) endpoints.occurrences endpoints.occurrences_eq
      stageRadial.radialHeads.radialGeometric endpoints.geometric_eq scan.whole.traversal.initial.direction
      scan.whole.traversal.terminal.direction endpoints.entryPrefix endpoints.exitPrefix (Chords.first_nonzero
      scan.chords scan.whole scan.interval_eq scan.entryPoint scan.entryPoint_eq matrices.entryDefined)
      (Chords.last_nonzero scan.chords scan.whole scan.interval_eq scan.exitPoint scan.exitPoint_eq
      matrices.exitDefined) (Chords.first_phase scan.chords scan.whole scan.interval_eq scan.entryPoint
      scan.entryPoint_eq matrices.entryDefined) (Chords.last_phase scan.chords scan.whole scan.interval_eq
      scan.exitPoint scan.exitPoint_eq matrices.exitDefined) endpoints.entryRaw endpoints.exitRaw endpoints.periodFold
      endpoints.entryFold endpoints.exitFold foldLaws.entryRaw_eq foldLaws.exitRaw_eq foldLaws.periodGeometric_eq
      foldLaws.entryFold_eq foldLaws.exitFold_eq foldLaws.heads foldLaws.heads_eq foldLaws.quarters
      foldLaws.quarters_eq outputs.entryOutput outputs.exitOutput outputs.entryOutput_eq outputs.exitOutput_eq
      stageRadial.wordOutput.radialOutput outputs.sourceOutput_eq outputs.entryRawOutput outputs.exitRawOutput
      outputs.periodOutput_eq)
  /-- Retained witness component `canonicalReadingOriginal`. -/
  reading_eq : reading = (CoherentNamed.add (Additive.subtractName endpoints.exitFold.1 endpoints.entryFold.1)
    (CoherentNamed.mul (CoherentNamed.Coherence.exact (scan.whole.traversal.crossings : Canonical))
    endpoints.periodFold.1))
  /-- Retained witness component `canonicalScannerOriginal`. -/
  scanner_eq : scanner = Eq.mp (congrArg (fun target : CoherentNamed => Equivalence.NamedEquivalent
    stageRadial.wordOutput.radialOutput.name target.name) reading_eq.symm)
    (Chords.output_equivalent_ofPrefixComparison scan.chords ⟨scan.whole, scan.interval_eq, scan.cover_eq,
    scan.domain⟩ ⟨scan.entryPoint, scan.exitPoint, scan.entryPoint_eq, scan.exitPoint_eq, matrices.entryDefined,
    matrices.exitDefined⟩ ⟨⟨matrices.partitions, matrices.radial, matrices.matrices, matrices.restricted,
    matrices.minimum, matrices.matrix_eq, matrices.restricted_eq, matrices.minimum_eq⟩, ⟨programs.physicalRows,
    programs.physical_eq, programs.projectedRows, programs.programs, programs.programs_eq⟩⟩
    ⟨⟨⟨programs.word, programs.source, programs.period, endpoints.occurrences, stageRadial.radialHeads.radialGeometric,
      endpoints.entryPrefix, endpoints.exitPrefix⟩, ⟨programs.word_eq, programs.period_eq, endpoints.occurrences_eq,
      endpoints.geometric_eq⟩⟩,
    ⟨⟨endpoints.entryRaw, endpoints.exitRaw, endpoints.periodFold, endpoints.entryFold, endpoints.exitFold⟩,
      ⟨foldLaws.entryRaw_eq, foldLaws.exitRaw_eq, foldLaws.periodGeometric_eq, foldLaws.entryFold_eq,
      foldLaws.exitFold_eq⟩⟩,
    ⟨⟨foldLaws.heads, foldLaws.quarters, outputs.entryOutput, outputs.exitOutput⟩, ⟨foldLaws.heads_eq,
      foldLaws.quarters_eq, outputs.entryOutput_eq, outputs.exitOutput_eq⟩⟩,
    ⟨stageRadial.wordOutput.radialOutput, outputs.sourceOutput_eq, outputs.entryRawOutput, outputs.exitRawOutput,
    outputs.periodOutput_eq⟩, controller, controller_eq⟩)
  /-- Retained witness component `coveredPairOriginal`. -/
  coveredPair_eq : coveredPair = imaginary_cover_outputs_ofObservations wordCover.coverNorm.sourceMeaning_eq
    wordCover.coverOutput.coverComparison_eq
  /-- Retained witness component `wholeProjectedOriginal`. -/
  wholeProjected_eq : wholeProjected = (coveredPair.2.trans stageRadial.controllers.sourceController).trans
    stageRadial.controllers.radialController

set_option genInjectivity false in
/-- Retained witness bundle for `CanonicalReadingData`. -/
structure CanonicalReadingData (wordCover : WordCoverBundle) (stageGeom : StageGeometryBundle) (stageRadial :
    StageRadialBundle wordCover stageGeom) (scan : CanonicalScanData wordCover) (matrices : CanonicalMatrixData
    wordCover scan) (programs : CanonicalProgramData wordCover scan matrices) (endpoints : CanonicalEndpointData
    wordCover stageGeom stageRadial scan matrices programs) (foldLaws : CanonicalFoldLawData wordCover stageGeom
    stageRadial scan matrices programs endpoints) (outputs : CanonicalOutputData wordCover stageGeom stageRadial
    scan matrices programs endpoints) where
  /-- Retained witness component `canonicalController`. -/
  controller : NamedEquivalent stageRadial.wordOutput.radialOutput.name (CoherentNamed.add (Additive.subtractName
    endpoints.exitFold.1 endpoints.entryFold.1) (CoherentNamed.mul (CoherentNamed.Coherence.exact
    (Primitive.wordCrossings scan.chords.comparisons programs.word : Canonical)) endpoints.periodFold.1)).name
  /-- Retained witness component `canonicalReading`. -/
  reading : CoherentNamed
  /-- Retained witness component `canonicalScanner`. -/
  scanner : Equivalence.NamedEquivalent stageRadial.wordOutput.radialOutput.name reading.name
  /-- Retained witness component `coveredPair`. -/
  coveredPair : Equivalence.NamedEquivalent wordCover.wordIntegral.integral.output.name (PeriodMatrix.geometricNamed
    wordCover.wordIntegral.sourceGeometric).name × Equivalence.NamedEquivalent (PeriodMatrix.geometricNamed
    wordCover.wordIntegral.projected).name wordCover.coverOutput.leafOutput.name
  /-- Retained witness component `wholeProjected`. -/
  wholeProjected : Equivalence.NamedEquivalent (PeriodMatrix.geometricNamed wordCover.wordIntegral.projected).name
    stageRadial.wordOutput.radialOutput.name
  /-- Exact provenance equalities for the retained canonical reading comparisons. -/
  laws : CanonicalReadingDataLaws wordCover stageGeom stageRadial scan matrices programs endpoints foldLaws outputs
    controller reading scanner coveredPair wholeProjected

namespace CanonicalReadingData

/-- Retained witness component `canonicalControllerOriginal`. -/
theorem controller_eq {wordCover : WordCoverBundle} {stageGeom : StageGeometryBundle}
    {stageRadial : StageRadialBundle wordCover stageGeom} {scan : CanonicalScanData wordCover}
    {matrices : CanonicalMatrixData wordCover scan}
    {programs : CanonicalProgramData wordCover scan matrices}
    {endpoints : CanonicalEndpointData wordCover stageGeom stageRadial scan matrices programs}
    {foldLaws : CanonicalFoldLawData wordCover stageGeom stageRadial scan matrices programs endpoints}
    {outputs : CanonicalOutputData wordCover stageGeom stageRadial scan matrices programs endpoints}
    (data : CanonicalReadingData wordCover stageGeom stageRadial scan matrices programs endpoints foldLaws outputs) :
    data.controller = (
      let canonicalRadialBank : Chords.ChordsRadialBank scan.chords :=
        ⟨⟨matrices.partitions, matrices.radial, matrices.matrices, matrices.restricted, matrices.minimum,
          matrices.matrix_eq, matrices.restricted_eq, matrices.minimum_eq⟩,
        ⟨programs.physicalRows, programs.physical_eq, programs.projectedRows, programs.programs,
          programs.programs_eq⟩⟩
      Primitive.word_output_equivalent_of_prefixes programs.source programs.period programs.period_eq
        (fun point : Canonical => point) scan.chords.first scan.chords.last scan.chords.curves
        scan.chords.curves_original scan.chords.preparations scan.chords.comparisons matrices.partitions
        matrices.matrices matrices.restricted matrices.minimum (Chords.saved_matrices scan.chords canonicalRadialBank)
        (Chords.saved_restricted scan.chords canonicalRadialBank) (Chords.saved_minimum scan.chords canonicalRadialBank)
        programs.physicalRows programs.projectedRows programs.programs (Chords.saved_admitted scan.chords
        canonicalRadialBank) (Chords.saved_path scan.chords scan.entryPoint scan.exitPoint scan.entryPoint_eq
        scan.exitPoint_eq programs.word programs.word_eq) endpoints.occurrences endpoints.occurrences_eq
        stageRadial.radialHeads.radialGeometric endpoints.geometric_eq scan.whole.traversal.initial.direction
        scan.whole.traversal.terminal.direction endpoints.entryPrefix endpoints.exitPrefix (Chords.first_nonzero
        scan.chords scan.whole scan.interval_eq scan.entryPoint scan.entryPoint_eq matrices.entryDefined)
        (Chords.last_nonzero scan.chords scan.whole scan.interval_eq scan.exitPoint scan.exitPoint_eq
        matrices.exitDefined) (Chords.first_phase scan.chords scan.whole scan.interval_eq scan.entryPoint
        scan.entryPoint_eq matrices.entryDefined) (Chords.last_phase scan.chords scan.whole scan.interval_eq
        scan.exitPoint scan.exitPoint_eq matrices.exitDefined) endpoints.entryRaw endpoints.exitRaw endpoints.periodFold
        endpoints.entryFold endpoints.exitFold foldLaws.entryRaw_eq foldLaws.exitRaw_eq foldLaws.periodGeometric_eq
        foldLaws.entryFold_eq foldLaws.exitFold_eq foldLaws.heads foldLaws.heads_eq foldLaws.quarters
        foldLaws.quarters_eq outputs.entryOutput outputs.exitOutput outputs.entryOutput_eq outputs.exitOutput_eq
        stageRadial.wordOutput.radialOutput outputs.sourceOutput_eq outputs.entryRawOutput outputs.exitRawOutput
        outputs.periodOutput_eq) :=
  data.laws.controller_eq

/-- Retained witness component `canonicalReadingOriginal`. -/
theorem reading_eq {wordCover : WordCoverBundle} {stageGeom : StageGeometryBundle}
    {stageRadial : StageRadialBundle wordCover stageGeom} {scan : CanonicalScanData wordCover}
    {matrices : CanonicalMatrixData wordCover scan}
    {programs : CanonicalProgramData wordCover scan matrices}
    {endpoints : CanonicalEndpointData wordCover stageGeom stageRadial scan matrices programs}
    {foldLaws : CanonicalFoldLawData wordCover stageGeom stageRadial scan matrices programs endpoints}
    {outputs : CanonicalOutputData wordCover stageGeom stageRadial scan matrices programs endpoints}
    (data : CanonicalReadingData wordCover stageGeom stageRadial scan matrices programs endpoints foldLaws outputs) :
    data.reading = (CoherentNamed.add (Additive.subtractName endpoints.exitFold.1 endpoints.entryFold.1)
      (CoherentNamed.mul (CoherentNamed.Coherence.exact (scan.whole.traversal.crossings : Canonical))
      endpoints.periodFold.1)) :=
  data.laws.reading_eq

/-- Retained witness component `canonicalScannerOriginal`. -/
theorem scanner_eq {wordCover : WordCoverBundle} {stageGeom : StageGeometryBundle}
    {stageRadial : StageRadialBundle wordCover stageGeom} {scan : CanonicalScanData wordCover}
    {matrices : CanonicalMatrixData wordCover scan}
    {programs : CanonicalProgramData wordCover scan matrices}
    {endpoints : CanonicalEndpointData wordCover stageGeom stageRadial scan matrices programs}
    {foldLaws : CanonicalFoldLawData wordCover stageGeom stageRadial scan matrices programs endpoints}
    {outputs : CanonicalOutputData wordCover stageGeom stageRadial scan matrices programs endpoints}
    (data : CanonicalReadingData wordCover stageGeom stageRadial scan matrices programs endpoints foldLaws outputs) :
    data.scanner = Eq.mp (congrArg (fun target : CoherentNamed => Equivalence.NamedEquivalent
      stageRadial.wordOutput.radialOutput.name target.name) data.reading_eq.symm)
      (Chords.output_equivalent_ofPrefixComparison scan.chords ⟨scan.whole, scan.interval_eq, scan.cover_eq,
      scan.domain⟩ ⟨scan.entryPoint, scan.exitPoint, scan.entryPoint_eq, scan.exitPoint_eq, matrices.entryDefined,
      matrices.exitDefined⟩ ⟨⟨matrices.partitions, matrices.radial, matrices.matrices, matrices.restricted,
      matrices.minimum, matrices.matrix_eq, matrices.restricted_eq, matrices.minimum_eq⟩, ⟨programs.physicalRows,
      programs.physical_eq, programs.projectedRows, programs.programs, programs.programs_eq⟩⟩
      ⟨⟨⟨programs.word, programs.source, programs.period, endpoints.occurrences,
        stageRadial.radialHeads.radialGeometric, endpoints.entryPrefix, endpoints.exitPrefix⟩,
        ⟨programs.word_eq, programs.period_eq, endpoints.occurrences_eq, endpoints.geometric_eq⟩⟩,
      ⟨⟨endpoints.entryRaw, endpoints.exitRaw, endpoints.periodFold, endpoints.entryFold, endpoints.exitFold⟩,
        ⟨foldLaws.entryRaw_eq, foldLaws.exitRaw_eq, foldLaws.periodGeometric_eq, foldLaws.entryFold_eq,
        foldLaws.exitFold_eq⟩⟩,
      ⟨⟨foldLaws.heads, foldLaws.quarters, outputs.entryOutput, outputs.exitOutput⟩, ⟨foldLaws.heads_eq,
        foldLaws.quarters_eq, outputs.entryOutput_eq, outputs.exitOutput_eq⟩⟩,
      ⟨stageRadial.wordOutput.radialOutput, outputs.sourceOutput_eq, outputs.entryRawOutput, outputs.exitRawOutput,
      outputs.periodOutput_eq⟩, data.controller, data.controller_eq⟩) :=
  data.laws.scanner_eq

/-- Retained witness component `coveredPairOriginal`. -/
theorem coveredPair_eq {wordCover : WordCoverBundle} {stageGeom : StageGeometryBundle}
    {stageRadial : StageRadialBundle wordCover stageGeom} {scan : CanonicalScanData wordCover}
    {matrices : CanonicalMatrixData wordCover scan}
    {programs : CanonicalProgramData wordCover scan matrices}
    {endpoints : CanonicalEndpointData wordCover stageGeom stageRadial scan matrices programs}
    {foldLaws : CanonicalFoldLawData wordCover stageGeom stageRadial scan matrices programs endpoints}
    {outputs : CanonicalOutputData wordCover stageGeom stageRadial scan matrices programs endpoints}
    (data : CanonicalReadingData wordCover stageGeom stageRadial scan matrices programs endpoints foldLaws outputs) :
    data.coveredPair = imaginary_cover_outputs_ofObservations wordCover.coverNorm.sourceMeaning_eq
      wordCover.coverOutput.coverComparison_eq :=
  data.laws.coveredPair_eq

/-- Retained witness component `wholeProjectedOriginal`. -/
theorem wholeProjected_eq {wordCover : WordCoverBundle} {stageGeom : StageGeometryBundle}
    {stageRadial : StageRadialBundle wordCover stageGeom} {scan : CanonicalScanData wordCover}
    {matrices : CanonicalMatrixData wordCover scan}
    {programs : CanonicalProgramData wordCover scan matrices}
    {endpoints : CanonicalEndpointData wordCover stageGeom stageRadial scan matrices programs}
    {foldLaws : CanonicalFoldLawData wordCover stageGeom stageRadial scan matrices programs endpoints}
    {outputs : CanonicalOutputData wordCover stageGeom stageRadial scan matrices programs endpoints}
    (data : CanonicalReadingData wordCover stageGeom stageRadial scan matrices programs endpoints foldLaws outputs) :
    data.wholeProjected = (data.coveredPair.2.trans stageRadial.controllers.sourceController).trans
      stageRadial.controllers.radialController :=
  data.laws.wholeProjected_eq

end CanonicalReadingData

set_option genInjectivity false in
/-- Grouped witness bundle `CanonicalBundle`. -/
structure CanonicalBundle (wordCover : WordCoverBundle) (stageGeom : StageGeometryBundle) (stageRadial :
    StageRadialBundle wordCover stageGeom) where
  /-- Retained `CanonicalScanData` sub-bundle. -/
  scan : CanonicalScanData wordCover
  /-- Retained `CanonicalMatrixData` sub-bundle. -/
  matrices : CanonicalMatrixData wordCover scan
  /-- Retained `CanonicalProgramData` sub-bundle. -/
  programs : CanonicalProgramData wordCover scan matrices
  /-- Retained `CanonicalEndpointData` sub-bundle. -/
  endpoints : CanonicalEndpointData wordCover stageGeom stageRadial scan matrices programs
  /-- Retained `CanonicalFoldLawData` sub-bundle. -/
  foldLaws : CanonicalFoldLawData wordCover stageGeom stageRadial scan matrices programs endpoints
  /-- Retained `CanonicalOutputData` sub-bundle. -/
  outputs : CanonicalOutputData wordCover stageGeom stageRadial scan matrices programs endpoints
  /-- Retained `CanonicalReadingData` sub-bundle. -/
  reading : CanonicalReadingData wordCover stageGeom stageRadial scan matrices programs endpoints foldLaws outputs

set_option genInjectivity false in
/-- Exact provenance equalities for `RadiusExprData`. -/
structure RadiusExprDataLaws (wordCover : WordCoverBundle)
    (numerator denominator numeratorDeriv denominatorDeriv : DensePolynomial Rational) : Prop where
  /-- Retained witness component `radiusNumeratorOriginal`. -/
  numerator_eq : numerator = Components.realPart wordCover.wordBase.curve.normSq.numerator
  /-- Retained witness component `radiusDenominatorOriginal`. -/
  denominator_eq : denominator = Components.realPart wordCover.wordBase.curve.normSq.denominator
  /-- Retained witness component `radiusNumeratorDerivativeOriginal`. -/
  numeratorDeriv_eq : numeratorDeriv = Dense.Derivative.derivative numerator
  /-- Retained witness component `radiusDenominatorDerivativeOriginal`. -/
  denominatorDeriv_eq : denominatorDeriv = Dense.Derivative.derivative denominator

set_option genInjectivity false in
/-- Retained witness bundle for `RadiusExprData`. -/
structure RadiusExprData (wordCover : WordCoverBundle) where
  /-- Retained witness component `radiusConjugated`. -/
  conjugated : Differential wordCover.wordBase.curve.conjugate
  /-- Retained witness component `radiusRadius`. -/
  radius : Differential wordCover.wordBase.curve.normSq
  /-- Retained witness component `radiusNumerator`. -/
  numerator : DensePolynomial Rational
  /-- Retained witness component `radiusDenominator`. -/
  denominator : DensePolynomial Rational
  /-- Retained witness component `radiusNumeratorDerivative`. -/
  numeratorDeriv : DensePolynomial Rational
  /-- Retained witness component `radiusDenominatorDerivative`. -/
  denominatorDeriv : DensePolynomial Rational
  /-- Exact provenance equalities for the retained radius numerator, denominator, and derivatives. -/
  laws : RadiusExprDataLaws wordCover numerator denominator numeratorDeriv denominatorDeriv

namespace RadiusExprData

/-- Retained witness component `radiusNumeratorOriginal`. -/
theorem numerator_eq {wordCover : WordCoverBundle} (data : RadiusExprData wordCover) :
    data.numerator = Components.realPart wordCover.wordBase.curve.normSq.numerator :=
  data.laws.numerator_eq

/-- Retained witness component `radiusDenominatorOriginal`. -/
theorem denominator_eq {wordCover : WordCoverBundle} (data : RadiusExprData wordCover) :
    data.denominator = Components.realPart wordCover.wordBase.curve.normSq.denominator :=
  data.laws.denominator_eq

/-- Retained witness component `radiusNumeratorDerivativeOriginal`. -/
theorem numeratorDeriv_eq {wordCover : WordCoverBundle} (data : RadiusExprData wordCover) :
    data.numeratorDeriv = Dense.Derivative.derivative data.numerator :=
  data.laws.numeratorDeriv_eq

/-- Retained witness component `radiusDenominatorDerivativeOriginal`. -/
theorem denominatorDeriv_eq {wordCover : WordCoverBundle} (data : RadiusExprData wordCover) :
    data.denominatorDeriv = Dense.Derivative.derivative data.denominator :=
  data.laws.denominatorDeriv_eq

end RadiusExprData

set_option genInjectivity false in
/-- Retained witness bundle for `RadiusRangeData`. -/
structure RadiusRangeData where
  /-- Retained witness component `radiusLowerValue`. -/
  lowBound : Rational
  /-- Retained witness component `radiusUpperValue`. -/
  highBound : Rational
  /-- Retained witness component `radiusFactor`. -/
  factor : Rational
  /-- Retained witness component `radiusOrdered`. -/
  ordered : lowBound < highBound
  /-- Retained witness component `radiusFactorOriginal`. -/
  factor_eq : factor = 1 / (highBound - lowBound)
  /-- Retained witness component `radiusExpression`. -/
  expression : RationalPolynomial
  /-- Retained witness component `radiusReferenceLower`. -/
  refMin : Rational
  /-- Retained witness component `radiusReferenceUpper`. -/
  refMax : Rational
  /-- Retained witness component `radiusReferenceBound`. -/
  referenceBound : Rational
  /-- Retained witness component `radiusReferenceBounds`. -/
  referenceBounds : RefinementProgram.RationalBounds expression refMin refMax referenceBound

set_option genInjectivity false in
/-- Retained witness bundle for `RadiusKernelData`. -/
structure RadiusKernelData (wordCover : WordCoverBundle) (expr : RadiusExprData wordCover) (range : RadiusRangeData)
    where
  /-- Retained witness component `radiusReference`. -/
  reference : RefinementProgram
  /-- Retained witness component `radiusReferenceOriginal`. -/
  reference_eq : reference = RefinementProgram.ofRational range.expression range.refMin range.refMax
    range.referenceBound range.referenceBounds
  /-- Retained witness component `radiusKernel`. -/
  kernel : ∀ time, 0 ≤ time → time ≤ 1 → range.expression.eval (Gaussian.Cast.Path.ofCoordinate time) =
    (⟨(range.highBound - range.lowBound) / (range.lowBound + (range.highBound - range.lowBound) * time), 0⟩ :
    Canonical)
  /-- Retained witness component `radiusSingletons`. -/
  singletons : ∀ index : Fin wordCover.wordBase.targets.length, ∀ stage, ∃ model, ((Cell.Oriented.primitive
    (wordCover.wordBase.word.step index)).program.model stage).cells = [model]
  /-- Retained witness component `radiusInside`. -/
  inside : ∀ index : Fin wordCover.wordBase.targets.length, ∀ time, 0 ≤ time → time ≤ 1 → 0 ≤
    Cell.Oriented.radiusValue expr.numerator expr.denominator range.lowBound range.factor
    (wordCover.wordBase.word.step index) time ∧ Cell.Oriented.radiusValue expr.numerator expr.denominator
    range.lowBound range.factor (wordCover.wordBase.word.step index) time ≤ 1
  /-- Retained witness component `radiusTangentBound`. -/
  tangentBound : Fin wordCover.wordBase.targets.length → Rational
  /-- Retained witness component `radiusDisplacementBound`. -/
  displacementBound : Fin wordCover.wordBase.targets.length → Rational
  /-- Retained witness component `radiusRemainderBound`. -/
  remainderBound : Fin wordCover.wordBase.targets.length → Rational
  /-- Retained witness component `radiusTangent_le`. -/
  tangent_le : ∀ index : Fin wordCover.wordBase.targets.length, ∀ time, 0 ≤ time → time ≤ 1 →
    Cell.Oriented.radiusTangent expr.numerator expr.denominator expr.numeratorDeriv expr.denominatorDeriv
    range.factor (wordCover.wordBase.word.step index) time ^ 2 ≤ tangentBound index

set_option genInjectivity false in
/-- Retained witness bundle for `RadiusEndpointData`. -/
structure RadiusEndpointData (wordCover : WordCoverBundle) (expr : RadiusExprData wordCover) (range :
    RadiusRangeData) (kernel : RadiusKernelData wordCover expr range) where
  /-- Retained witness component `radiusDisplacement`. -/
  displacement : ∀ index : Fin wordCover.wordBase.targets.length, ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
    (Cell.Oriented.radiusValue expr.numerator expr.denominator range.lowBound range.factor
    (wordCover.wordBase.word.step index) x - Cell.Oriented.radiusValue expr.numerator expr.denominator
    range.lowBound range.factor (wordCover.wordBase.word.step index) y) ^ 2 ≤ kernel.displacementBound index * (x -
    y) ^ 2
  /-- Retained witness component `radiusRemainder`. -/
  remainder : ∀ index : Fin wordCover.wordBase.targets.length, ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
    (Cell.Oriented.radiusValue expr.numerator expr.denominator range.lowBound range.factor
    (wordCover.wordBase.word.step index) x - Cell.Oriented.radiusValue expr.numerator expr.denominator
    range.lowBound range.factor (wordCover.wordBase.word.step index) y - Cell.Oriented.radiusTangent expr.numerator
    expr.denominator expr.numeratorDeriv expr.denominatorDeriv range.factor (wordCover.wordBase.word.step index) y *
    (x - y)) ^ 2 ≤ kernel.remainderBound index * (x - y) ^ 4
  /-- Retained witness component `radiusEndpointInterval`. -/
  endpointInterval : Partition.Interval
  /-- Retained witness component `radiusEndpointFirst`. -/
  endpointEntry : endpointInterval.start = Quotient.normalize expr.numerator expr.denominator Primitive.unitInterval
    (-range.lowBound) range.factor wordCover.wordBase.first.time
  /-- Retained witness component `radiusEndpointLast`. -/
  endpointExit : endpointInterval.finish = Quotient.normalize expr.numerator expr.denominator Primitive.unitInterval
    (-range.lowBound) range.factor (Word.Oriented.terminal wordCover.wordBase.word).time
  /-- Retained witness component `radiusEndpointInside`. -/
  endpointInside : ∀ time, 0 ≤ time → time ≤ 1 → 0 ≤ Partition.Affine.sourceParameter endpointInterval time ∧
    Partition.Affine.sourceParameter endpointInterval time ≤ 1
  /-- Retained witness component `radiusEndpointLower`. -/
  endpointMin : Rational
  /-- Retained witness component `radiusEndpointUpper`. -/
  endpointMax : Rational
  /-- Retained witness component `radiusEndpointBound`. -/
  endpointBound : Rational
  /-- Retained witness component `radiusEndpointSource`. -/
  endpointSource : RefinementProgram.AffineSource range.expression endpointInterval endpointMin endpointMax
    endpointBound

set_option genInjectivity false in
/-- Retained witness bundle for `RadiusTraceData`. -/
structure RadiusTraceData (wordCover : WordCoverBundle) (expr : RadiusExprData wordCover) (range : RadiusRangeData)
    (kernel : RadiusKernelData wordCover expr range) (endpoint : RadiusEndpointData wordCover expr range kernel)
    where
  /-- Retained witness component `radiusReferenceCell`. -/
  referenceCell : Nat → CellModel
  /-- Retained witness component `radiusReferenceCellOriginal`. -/
  referenceCell_eq : ∀ stage, (kernel.reference.model stage).cells = [referenceCell stage]
  /-- Retained witness component `radiusActual`. -/
  actual : ∀ stage, DensePrimitive (Primitive.displacedPolynomial (referenceCell stage)) Primitive.unitBox
  /-- Retained witness component `radiusActualOriginal`. -/
  actual_eq : ∀ stage, actual stage = DensePrimitive.ofPolynomial (Primitive.displacedPolynomial (referenceCell
    stage)) Primitive.unitBox
  /-- Retained witness component `radiusEndpointGeometric`. -/
  endpointGeometric : GeometricApproximation
  /-- Retained witness component `radiusTrace`. -/
  trace : GeometricApproximation
  /-- Retained witness component `radiusEndpointOutput`. -/
  endpointOutput : CoherentNamed
  /-- Retained witness component `radiusEndpointOriginal`. -/
  endpoint_eq : endpointGeometric = endpoint.endpointSource.program.geometric
  /-- Retained witness component `radiusEndpointOutputOriginal`. -/
  endpointOutput_eq : endpointOutput = endpoint.endpointSource.program.output
  /-- Retained witness component `radiusEndpointComparison`. -/
  endpointComparison : Equivalence.NamedEquivalent endpointOutput.name (PeriodMatrix.geometricNamed
    endpointGeometric).name

set_option genInjectivity false in
/-- Retained witness bundle for `RadiusPaymentData`. -/
structure RadiusPaymentData (wordCover : WordCoverBundle) (expr : RadiusExprData wordCover) (range :
    RadiusRangeData) (kernel : RadiusKernelData wordCover expr range) (endpoint : RadiusEndpointData wordCover expr
    range kernel) (trace : RadiusTraceData wordCover expr range kernel endpoint) where
  /-- Retained witness component `radiusEndpointComparisonOriginal`. -/
  endpointComparison_eq : trace.endpointComparison = Comparison.output_equivalent_geometric_ofObservations
    endpoint.endpointSource.program trace.endpointOutput trace.endpointGeometric trace.endpointOutput_eq
    trace.endpoint_eq
  /-- Retained witness component `radiusTraceOriginal`. -/
  trace_eq : trace.trace = wordCover.wordIntegral.sourceGeometric.add wordCover.wordIntegral.sourceGeometric.conj
  /-- Retained witness component `radiusPayment`. -/
  payment : Rational
  /-- Retained witness component `radiusPaymentOriginal`. -/
  payment_eq : payment = (wordCover.wordBase.word.positions.length : Rational) * Squares.coordinateSum
    (wordCover.wordBase.word.positions.map (fun index => 4 * (kernel.tangentBound index *
    kernel.reference.errorScale + 4 * (Cell.Oriented.primitive (wordCover.wordBase.word.step
    index)).program.errorScale)))
  /-- Retained witness component `radiusRadiusCompared`. -/
  radiusCompared : Equivalence.NamedEquivalent wordCover.wordIntegral.integral.output.name
    (PeriodMatrix.geometricNamed wordCover.wordIntegral.sourceGeometric).name × Equivalence.NamedEquivalent
    (PeriodMatrix.geometricNamed trace.trace).name trace.endpointOutput.name
  /-- Retained witness component `radiusRadiusComparedOriginal`. -/
  radiusCompared_eq : radiusCompared = radius_interval_outputs_ofObservations wordCover.wordBase.word
    expr.conjugated expr.radius expr.numerator expr.denominator expr.numeratorDeriv expr.denominatorDeriv
    expr.numerator_eq expr.denominator_eq expr.numeratorDeriv_eq expr.denominatorDeriv_eq range.lowBound
    range.highBound range.factor range.ordered range.factor_eq range.expression range.refMin range.refMax
    range.referenceBound range.referenceBounds kernel.reference kernel.reference_eq kernel.kernel kernel.singletons
    kernel.inside kernel.tangentBound kernel.displacementBound kernel.remainderBound kernel.tangent_le
    endpoint.displacement endpoint.remainder endpoint.endpointInterval endpoint.endpointEntry endpoint.endpointExit
    endpoint.endpointInside endpoint.endpointMin endpoint.endpointMax endpoint.endpointBound endpoint.endpointSource
    trace.referenceCell trace.referenceCell_eq trace.actual trace.actual_eq wordCover.wordIntegral.path
    wordCover.wordIntegral.path_eq wordCover.wordIntegral.integral wordCover.wordIntegral.sourceGeometric
    trace.endpointGeometric trace.trace trace.endpointOutput wordCover.wordIntegral.source_eq
    wordCover.wordIntegral.sourceComparison wordCover.wordIntegral.comparison_eq trace.endpoint_eq
    trace.endpointOutput_eq trace.endpointComparison endpointComparison_eq trace_eq payment payment_eq
  /-- Retained witness component `radiusReferenceCoefficient`. -/
  referenceCoefficient : range.expression = intervalCoefficient range.lowBound range.highBound
  /-- Retained witness component `radiusFirstNorm`. -/
  entryNorm : Rational
  /-- Retained witness component `radiusLastNorm`. -/
  exitNorm : Rational

set_option genInjectivity false in
/-- Retained witness bundle for `RadiusNormData`. -/
structure RadiusNormData (wordCover : WordCoverBundle) (expr : RadiusExprData wordCover) (range : RadiusRangeData)
    (kernel : RadiusKernelData wordCover expr range) (endpoint : RadiusEndpointData wordCover expr range kernel)
    (trace : RadiusTraceData wordCover expr range kernel endpoint) (payment : RadiusPaymentData wordCover expr range
    kernel endpoint trace) where
  /-- Retained witness component `radiusFirstNormOriginal`. -/
  entryNorm_eq : payment.entryNorm = Gaussian.Norm.Basic.normSq (wordCover.wordBase.curve.point
    wordCover.wordBase.first.time)
  /-- Retained witness component `radiusLastNormOriginal`. -/
  exitNorm_eq : payment.exitNorm = Gaussian.Norm.Basic.normSq (wordCover.wordBase.curve.point
    (Word.Oriented.terminal wordCover.wordBase.word).time)
  /-- Retained witness component `radiusFirstDefined`. -/
  entryDefined : wordCover.wordBase.curve.denominatorAt wordCover.wordBase.first.time ≠ 0
  /-- Retained witness component `radiusLastDefined`. -/
  exitDefined : wordCover.wordBase.curve.denominatorAt (Word.Oriented.terminal wordCover.wordBase.word).time ≠ 0
  /-- Retained witness component `radiusFirstPositive`. -/
  entryPositive : 0 < payment.entryNorm
  /-- Retained witness component `radiusLastPositive`. -/
  exitPositive : 0 < payment.exitNorm
  /-- Retained witness component `radiusPhysical`. -/
  physical : IntervalSource.Observed payment.entryNorm payment.exitNorm entryPositive exitPositive
  /-- Retained witness component `radiusTraceOutput`. -/
  traceOutput : CoherentNamed
  /-- Retained witness component `radiusDifference`. -/
  difference : CoherentNamed

set_option genInjectivity false in
/-- Exact provenance equalities for `RadiusPairData`. -/
structure RadiusPairDataLaws (wordCover : WordCoverBundle) (stageGeom : StageGeometryBundle)
    (stageRadial : StageRadialBundle wordCover stageGeom)
    (canonical : CanonicalBundle wordCover stageGeom stageRadial) (expr : RadiusExprData wordCover)
    (range : RadiusRangeData) (kernel : RadiusKernelData wordCover expr range)
    (endpoint : RadiusEndpointData wordCover expr range kernel)
    (trace : RadiusTraceData wordCover expr range kernel endpoint)
    (payment : RadiusPaymentData wordCover expr range kernel endpoint trace)
    (norms : RadiusNormData wordCover expr range kernel endpoint trace payment)
    (physicalCompared : NamedEquivalent (IntervalSource.Observed.output norms.physical).name norms.difference.name)
    (endpointCompared : NamedEquivalent trace.endpointOutput.name norms.difference.name)
    (pair : Equivalence.NamedEquivalent wordCover.wordIntegral.integral.output.name (PeriodMatrix.geometricNamed
      wordCover.wordIntegral.sourceGeometric).name × Equivalence.NamedEquivalent norms.traceOutput.name
      norms.difference.name)
    (angularCompared : Equivalence.NamedEquivalent (PeriodMatrix.geometricNamed wordCover.wordIntegral.projected).name
      canonical.reading.reading.name) : Prop where
  /-- Retained witness component `radiusTraceOutputOriginal`. -/
  traceOutput_eq : norms.traceOutput = PeriodMatrix.geometricNamed trace.trace
  /-- Retained witness component `radiusDifferenceOriginal`. -/
  difference_eq : norms.difference = CoherentNamed.add (Positive.Coherent.positiveLog (Named.exact (coordinate
    payment.exitNorm)) (PositiveReal.exact payment.exitNorm norms.exitPositive)) (CoherentNamed.neg
    (Positive.Coherent.positiveLog (Named.exact (coordinate payment.entryNorm)) (PositiveReal.exact
    payment.entryNorm norms.entryPositive)))
  /-- Retained witness component `radiusPhysicalComparedOriginal`. -/
  physicalCompared_eq : HEq physicalCompared (IntervalSource.Observed.positive_interval_output_equivalent
    wordCover.unitCalibration.calibration wordCover.unitCalibration.periodName wordCover.unitCalibration.period_eq
    wordCover.unitCalibration.row wordCover.unitCalibration.row_eq payment.entryNorm payment.exitNorm
    norms.entryPositive norms.exitPositive norms.physical)
  /-- Retained witness component `radiusEndpointComparedOriginal`. -/
  endpointCompared_eq : HEq endpointCompared (radius_positive_endpoint_ofObservations (unitCalibration :=
    wordCover.unitCalibration.calibration) (unitPeriodName := wordCover.unitCalibration.periodName)
    (unitPeriodOriginal := wordCover.unitCalibration.period_eq) (unitRow := wordCover.unitCalibration.row)
    (unitRowOriginal := wordCover.unitCalibration.row_eq) wordCover.wordBase.word expr.numerator expr.denominator
    expr.numerator_eq expr.denominator_eq range.lowBound range.highBound range.factor range.ordered range.factor_eq
    range.expression range.refMin range.refMax range.referenceBound range.referenceBounds
    payment.referenceCoefficient endpoint.endpointInterval endpoint.endpointEntry endpoint.endpointExit
    endpoint.endpointInside endpoint.endpointMin endpoint.endpointMax endpoint.endpointBound endpoint.endpointSource
    trace.endpointGeometric trace.endpointOutput trace.endpoint_eq trace.endpointOutput_eq trace.endpointComparison
    payment.endpointComparison_eq payment.entryNorm payment.exitNorm norms.entryNorm_eq norms.exitNorm_eq
    norms.entryDefined norms.exitDefined norms.entryPositive norms.exitPositive norms.physical norms.difference
    difference_eq physicalCompared physicalCompared_eq)
  /-- Retained witness component `radiusPairOriginal`. -/
  pair_eq : pair = radius_trace_outputs_ofObservations (unit := wordCover.unitProgram.unit) (unitUnitHead :=
    wordCover.unitProgram.head) (unitUnitView := wordCover.unitProgram.view) (unitUnitOriginal :=
    wordCover.unitProgram.head_eq) (unitUnitViewOriginal := wordCover.unitProgram.view_eq) (unitUnitCompared :=
    wordCover.unitProgram.compared) (unitUnitComparedOriginal := wordCover.unitProgram.compared_eq)
    (unitCalibrationContext := wordCover.unitCalibration.calibrationContext) (unitCalibration :=
    wordCover.unitCalibration.calibration) (unitPeriodName := wordCover.unitCalibration.periodName)
    (unitPeriodOriginal := wordCover.unitCalibration.period_eq) (unitRow := wordCover.unitCalibration.row)
    (unitRowOriginal := wordCover.unitCalibration.row_eq) wordCover.wordBase.word expr.conjugated expr.radius
    expr.numerator expr.denominator expr.numeratorDeriv expr.denominatorDeriv expr.numerator_eq expr.denominator_eq
    expr.numeratorDeriv_eq expr.denominatorDeriv_eq range.lowBound range.highBound range.factor range.ordered
    range.factor_eq range.expression range.refMin range.refMax range.referenceBound range.referenceBounds
    kernel.reference kernel.reference_eq kernel.kernel kernel.singletons kernel.inside kernel.tangentBound
    kernel.displacementBound kernel.remainderBound kernel.tangent_le endpoint.displacement endpoint.remainder
    endpoint.endpointInterval endpoint.endpointEntry endpoint.endpointExit endpoint.endpointInside
    endpoint.endpointMin endpoint.endpointMax endpoint.endpointBound endpoint.endpointSource trace.referenceCell
    trace.referenceCell_eq trace.actual trace.actual_eq wordCover.wordIntegral.path wordCover.wordIntegral.path_eq
    wordCover.wordIntegral.integral wordCover.wordIntegral.sourceGeometric trace.endpointGeometric trace.trace
    trace.endpointOutput wordCover.wordIntegral.source_eq wordCover.wordIntegral.sourceComparison
    wordCover.wordIntegral.comparison_eq trace.endpoint_eq trace.endpointOutput_eq trace.endpointComparison
    payment.endpointComparison_eq payment.trace_eq payment.payment payment.payment_eq payment.radiusCompared
    payment.radiusCompared_eq payment.referenceCoefficient payment.entryNorm payment.exitNorm norms.entryNorm_eq
    norms.exitNorm_eq norms.entryDefined norms.exitDefined norms.entryPositive norms.exitPositive norms.physical
    norms.traceOutput norms.difference traceOutput_eq difference_eq physicalCompared physicalCompared_eq
    endpointCompared endpointCompared_eq
  /-- Retained witness component `angularComparedOriginal`. -/
  angularCompared_eq : angularCompared = imaginary_canonical_output_ofObservations (sourceMeaning :=
    wordCover.coverNorm.sourceMeaning) (coverComparison := wordCover.coverOutput.coverComparison) (coveredPair :=
    canonical.reading.coveredPair) (stageSourceComparison := stageRadial.comparison.sourceComparison)
    (stageRadialComparison := stageRadial.comparison.radialComparison) (stageSourceController :=
    stageRadial.controllers.sourceController) (stageRadialController := stageRadial.controllers.radialController)
    (wholeProjected := canonical.reading.wholeProjected) (canonicalScanner := canonical.reading.scanner)
    (canonicalReading := canonical.reading.reading) (canonicalReadingOriginal := canonical.reading.reading_eq)
    (stageRadialFields := stageRadial.controllers.radialFields) (stageSourceFields :=
    stageRadial.controllers.sourceFields) (stageRadialInventory := stageRadial.wordOutput.radialInventory)
    (stageChordProgramsOriginal := stageRadial.radialBank.chordPrograms_eq) (stageRadialProgramsOriginal :=
    stageRadial.radialBank.programs_eq) (stageRadialPhysicalOriginal := stageRadial.radialBank.physical_eq)
    (stageRadialBanks := stageRadial.radialBank.banks) (stageRadialCurvesOriginal :=
    stageRadial.vertices.radialCurves_eq) (stagePointLastOriginal := stageRadial.vertices.pointExit_eq)
    (stagePointFirstOriginal := stageRadial.vertices.pointEntry_eq) (stageSourcePivots_original :=
    stageGeom.cells.cellPivots_eq) (stageSourceTransverses_original := stageGeom.cells.cellTransverses_eq)
    (stageSourceFloors_original := stageGeom.quotients.cellFloors_eq) (sourceMeaningOriginal :=
    wordCover.coverNorm.sourceMeaning_eq) (coverComparisonOriginal := wordCover.coverOutput.coverComparison_eq)
    (stageSourceComparisonOriginal := stageRadial.comparison.sourceComparison_eq) (stageRadialComparisonOriginal :=
    stageRadial.comparison.radialComparison_eq) (stageSourceControllerOriginal :=
    stageRadial.controllers.sourceController_eq) (stageRadialControllerOriginal :=
    stageRadial.controllers.radialController_eq) (canonicalScannerOriginal := canonical.reading.scanner_eq)
    (coveredPairOriginal := canonical.reading.coveredPair_eq) (wholeProjectedOriginal :=
    canonical.reading.wholeProjected_eq)

set_option genInjectivity false in
/-- Retained witness bundle for `RadiusPairData`. -/
structure RadiusPairData (wordCover : WordCoverBundle) (stageGeom : StageGeometryBundle) (stageRadial :
    StageRadialBundle wordCover stageGeom) (canonical : CanonicalBundle wordCover stageGeom stageRadial) (expr :
    RadiusExprData wordCover) (range : RadiusRangeData) (kernel : RadiusKernelData wordCover expr range) (endpoint :
    RadiusEndpointData wordCover expr range kernel) (trace : RadiusTraceData wordCover expr range kernel endpoint)
    (payment : RadiusPaymentData wordCover expr range kernel endpoint trace) (norms : RadiusNormData wordCover expr
    range kernel endpoint trace payment) where
  /-- Retained witness component `radiusPhysicalCompared`. -/
  physicalCompared : NamedEquivalent (IntervalSource.Observed.output norms.physical).name norms.difference.name
  /-- Retained witness component `radiusEndpointCompared`. -/
  endpointCompared : NamedEquivalent trace.endpointOutput.name norms.difference.name
  /-- Retained witness component `radiusPair`. -/
  pair : Equivalence.NamedEquivalent wordCover.wordIntegral.integral.output.name (PeriodMatrix.geometricNamed
    wordCover.wordIntegral.sourceGeometric).name × Equivalence.NamedEquivalent norms.traceOutput.name
    norms.difference.name
  /-- Retained witness component `angularCompared`. -/
  angularCompared : Equivalence.NamedEquivalent (PeriodMatrix.geometricNamed wordCover.wordIntegral.projected).name
    canonical.reading.reading.name
  /-- Exact provenance equalities for the retained radius pair and angular comparisons. -/
  laws : RadiusPairDataLaws wordCover stageGeom stageRadial canonical expr range kernel endpoint trace payment norms
    physicalCompared endpointCompared pair angularCompared

namespace RadiusPairData

/-- Retained witness component `radiusTraceOutputOriginal`. -/
theorem traceOutput_eq {wordCover : WordCoverBundle} {stageGeom : StageGeometryBundle}
    {stageRadial : StageRadialBundle wordCover stageGeom}
    {canonical : CanonicalBundle wordCover stageGeom stageRadial} {expr : RadiusExprData wordCover}
    {range : RadiusRangeData} {kernel : RadiusKernelData wordCover expr range}
    {endpoint : RadiusEndpointData wordCover expr range kernel}
    {trace : RadiusTraceData wordCover expr range kernel endpoint}
    {payment : RadiusPaymentData wordCover expr range kernel endpoint trace}
    {norms : RadiusNormData wordCover expr range kernel endpoint trace payment}
    (data : RadiusPairData wordCover stageGeom stageRadial canonical expr range kernel endpoint trace payment norms) :
    norms.traceOutput = PeriodMatrix.geometricNamed trace.trace :=
  data.laws.traceOutput_eq

/-- Retained witness component `radiusDifferenceOriginal`. -/
theorem difference_eq {wordCover : WordCoverBundle} {stageGeom : StageGeometryBundle}
    {stageRadial : StageRadialBundle wordCover stageGeom}
    {canonical : CanonicalBundle wordCover stageGeom stageRadial} {expr : RadiusExprData wordCover}
    {range : RadiusRangeData} {kernel : RadiusKernelData wordCover expr range}
    {endpoint : RadiusEndpointData wordCover expr range kernel}
    {trace : RadiusTraceData wordCover expr range kernel endpoint}
    {payment : RadiusPaymentData wordCover expr range kernel endpoint trace}
    {norms : RadiusNormData wordCover expr range kernel endpoint trace payment}
    (data : RadiusPairData wordCover stageGeom stageRadial canonical expr range kernel endpoint trace payment norms) :
    norms.difference = CoherentNamed.add (Positive.Coherent.positiveLog (Named.exact (coordinate
      payment.exitNorm)) (PositiveReal.exact payment.exitNorm norms.exitPositive)) (CoherentNamed.neg
      (Positive.Coherent.positiveLog (Named.exact (coordinate payment.entryNorm)) (PositiveReal.exact
      payment.entryNorm norms.entryPositive))) :=
  data.laws.difference_eq

/-- Retained witness component `radiusPhysicalComparedOriginal`. -/
theorem physicalCompared_eq {wordCover : WordCoverBundle} {stageGeom : StageGeometryBundle}
    {stageRadial : StageRadialBundle wordCover stageGeom}
    {canonical : CanonicalBundle wordCover stageGeom stageRadial} {expr : RadiusExprData wordCover}
    {range : RadiusRangeData} {kernel : RadiusKernelData wordCover expr range}
    {endpoint : RadiusEndpointData wordCover expr range kernel}
    {trace : RadiusTraceData wordCover expr range kernel endpoint}
    {payment : RadiusPaymentData wordCover expr range kernel endpoint trace}
    {norms : RadiusNormData wordCover expr range kernel endpoint trace payment}
    (data : RadiusPairData wordCover stageGeom stageRadial canonical expr range kernel endpoint trace payment norms) :
    HEq data.physicalCompared (IntervalSource.Observed.positive_interval_output_equivalent
      wordCover.unitCalibration.calibration wordCover.unitCalibration.periodName wordCover.unitCalibration.period_eq
      wordCover.unitCalibration.row wordCover.unitCalibration.row_eq payment.entryNorm payment.exitNorm
      norms.entryPositive norms.exitPositive norms.physical) :=
  data.laws.physicalCompared_eq

/-- Retained witness component `radiusEndpointComparedOriginal`. -/
theorem endpointCompared_eq {wordCover : WordCoverBundle} {stageGeom : StageGeometryBundle}
    {stageRadial : StageRadialBundle wordCover stageGeom}
    {canonical : CanonicalBundle wordCover stageGeom stageRadial} {expr : RadiusExprData wordCover}
    {range : RadiusRangeData} {kernel : RadiusKernelData wordCover expr range}
    {endpoint : RadiusEndpointData wordCover expr range kernel}
    {trace : RadiusTraceData wordCover expr range kernel endpoint}
    {payment : RadiusPaymentData wordCover expr range kernel endpoint trace}
    {norms : RadiusNormData wordCover expr range kernel endpoint trace payment}
    (data : RadiusPairData wordCover stageGeom stageRadial canonical expr range kernel endpoint trace payment norms) :
    HEq data.endpointCompared (radius_positive_endpoint_ofObservations (unitCalibration :=
      wordCover.unitCalibration.calibration) (unitPeriodName := wordCover.unitCalibration.periodName)
      (unitPeriodOriginal := wordCover.unitCalibration.period_eq) (unitRow := wordCover.unitCalibration.row)
      (unitRowOriginal := wordCover.unitCalibration.row_eq) wordCover.wordBase.word expr.numerator expr.denominator
      expr.numerator_eq expr.denominator_eq range.lowBound range.highBound range.factor range.ordered range.factor_eq
      range.expression range.refMin range.refMax range.referenceBound range.referenceBounds
      payment.referenceCoefficient endpoint.endpointInterval endpoint.endpointEntry endpoint.endpointExit
      endpoint.endpointInside endpoint.endpointMin endpoint.endpointMax endpoint.endpointBound endpoint.endpointSource
      trace.endpointGeometric trace.endpointOutput trace.endpoint_eq trace.endpointOutput_eq trace.endpointComparison
      payment.endpointComparison_eq payment.entryNorm payment.exitNorm norms.entryNorm_eq norms.exitNorm_eq
      norms.entryDefined norms.exitDefined norms.entryPositive norms.exitPositive norms.physical norms.difference
      data.difference_eq data.physicalCompared data.physicalCompared_eq) :=
  data.laws.endpointCompared_eq

/-- Retained witness component `radiusPairOriginal`. -/
theorem pair_eq {wordCover : WordCoverBundle} {stageGeom : StageGeometryBundle}
    {stageRadial : StageRadialBundle wordCover stageGeom}
    {canonical : CanonicalBundle wordCover stageGeom stageRadial} {expr : RadiusExprData wordCover}
    {range : RadiusRangeData} {kernel : RadiusKernelData wordCover expr range}
    {endpoint : RadiusEndpointData wordCover expr range kernel}
    {trace : RadiusTraceData wordCover expr range kernel endpoint}
    {payment : RadiusPaymentData wordCover expr range kernel endpoint trace}
    {norms : RadiusNormData wordCover expr range kernel endpoint trace payment}
    (data : RadiusPairData wordCover stageGeom stageRadial canonical expr range kernel endpoint trace payment norms) :
    data.pair = radius_trace_outputs_ofObservations (unit := wordCover.unitProgram.unit) (unitUnitHead :=
      wordCover.unitProgram.head) (unitUnitView := wordCover.unitProgram.view) (unitUnitOriginal :=
      wordCover.unitProgram.head_eq) (unitUnitViewOriginal := wordCover.unitProgram.view_eq) (unitUnitCompared :=
      wordCover.unitProgram.compared) (unitUnitComparedOriginal := wordCover.unitProgram.compared_eq)
      (unitCalibrationContext := wordCover.unitCalibration.calibrationContext) (unitCalibration :=
      wordCover.unitCalibration.calibration) (unitPeriodName := wordCover.unitCalibration.periodName)
      (unitPeriodOriginal := wordCover.unitCalibration.period_eq) (unitRow := wordCover.unitCalibration.row)
      (unitRowOriginal := wordCover.unitCalibration.row_eq) wordCover.wordBase.word expr.conjugated expr.radius
      expr.numerator expr.denominator expr.numeratorDeriv expr.denominatorDeriv expr.numerator_eq expr.denominator_eq
      expr.numeratorDeriv_eq expr.denominatorDeriv_eq range.lowBound range.highBound range.factor range.ordered
      range.factor_eq range.expression range.refMin range.refMax range.referenceBound range.referenceBounds
      kernel.reference kernel.reference_eq kernel.kernel kernel.singletons kernel.inside kernel.tangentBound
      kernel.displacementBound kernel.remainderBound kernel.tangent_le endpoint.displacement endpoint.remainder
      endpoint.endpointInterval endpoint.endpointEntry endpoint.endpointExit endpoint.endpointInside
      endpoint.endpointMin endpoint.endpointMax endpoint.endpointBound endpoint.endpointSource trace.referenceCell
      trace.referenceCell_eq trace.actual trace.actual_eq wordCover.wordIntegral.path wordCover.wordIntegral.path_eq
      wordCover.wordIntegral.integral wordCover.wordIntegral.sourceGeometric trace.endpointGeometric trace.trace
      trace.endpointOutput wordCover.wordIntegral.source_eq wordCover.wordIntegral.sourceComparison
      wordCover.wordIntegral.comparison_eq trace.endpoint_eq trace.endpointOutput_eq trace.endpointComparison
      payment.endpointComparison_eq payment.trace_eq payment.payment payment.payment_eq payment.radiusCompared
      payment.radiusCompared_eq payment.referenceCoefficient payment.entryNorm payment.exitNorm norms.entryNorm_eq
      norms.exitNorm_eq norms.entryDefined norms.exitDefined norms.entryPositive norms.exitPositive norms.physical
      norms.traceOutput norms.difference data.traceOutput_eq data.difference_eq data.physicalCompared
      data.physicalCompared_eq data.endpointCompared data.endpointCompared_eq :=
  data.laws.pair_eq

/-- Retained witness component `angularComparedOriginal`. -/
theorem angularCompared_eq {wordCover : WordCoverBundle} {stageGeom : StageGeometryBundle}
    {stageRadial : StageRadialBundle wordCover stageGeom}
    {canonical : CanonicalBundle wordCover stageGeom stageRadial} {expr : RadiusExprData wordCover}
    {range : RadiusRangeData} {kernel : RadiusKernelData wordCover expr range}
    {endpoint : RadiusEndpointData wordCover expr range kernel}
    {trace : RadiusTraceData wordCover expr range kernel endpoint}
    {payment : RadiusPaymentData wordCover expr range kernel endpoint trace}
    {norms : RadiusNormData wordCover expr range kernel endpoint trace payment}
    (data : RadiusPairData wordCover stageGeom stageRadial canonical expr range kernel endpoint trace payment norms) :
    data.angularCompared = imaginary_canonical_output_ofObservations (sourceMeaning :=
      wordCover.coverNorm.sourceMeaning) (coverComparison := wordCover.coverOutput.coverComparison) (coveredPair :=
      canonical.reading.coveredPair) (stageSourceComparison := stageRadial.comparison.sourceComparison)
      (stageRadialComparison := stageRadial.comparison.radialComparison) (stageSourceController :=
      stageRadial.controllers.sourceController) (stageRadialController := stageRadial.controllers.radialController)
      (wholeProjected := canonical.reading.wholeProjected) (canonicalScanner := canonical.reading.scanner)
      (canonicalReading := canonical.reading.reading) (canonicalReadingOriginal := canonical.reading.reading_eq)
      (stageRadialFields := stageRadial.controllers.radialFields) (stageSourceFields :=
      stageRadial.controllers.sourceFields) (stageRadialInventory := stageRadial.wordOutput.radialInventory)
      (stageChordProgramsOriginal := stageRadial.radialBank.chordPrograms_eq) (stageRadialProgramsOriginal :=
      stageRadial.radialBank.programs_eq) (stageRadialPhysicalOriginal := stageRadial.radialBank.physical_eq)
      (stageRadialBanks := stageRadial.radialBank.banks) (stageRadialCurvesOriginal :=
      stageRadial.vertices.radialCurves_eq) (stagePointLastOriginal := stageRadial.vertices.pointExit_eq)
      (stagePointFirstOriginal := stageRadial.vertices.pointEntry_eq) (stageSourcePivots_original :=
      stageGeom.cells.cellPivots_eq) (stageSourceTransverses_original := stageGeom.cells.cellTransverses_eq)
      (stageSourceFloors_original := stageGeom.quotients.cellFloors_eq) (sourceMeaningOriginal :=
      wordCover.coverNorm.sourceMeaning_eq) (coverComparisonOriginal := wordCover.coverOutput.coverComparison_eq)
      (stageSourceComparisonOriginal := stageRadial.comparison.sourceComparison_eq) (stageRadialComparisonOriginal :=
      stageRadial.comparison.radialComparison_eq) (stageSourceControllerOriginal :=
      stageRadial.controllers.sourceController_eq) (stageRadialControllerOriginal :=
      stageRadial.controllers.radialController_eq) (canonicalScannerOriginal := canonical.reading.scanner_eq)
      (coveredPairOriginal := canonical.reading.coveredPair_eq) (wholeProjectedOriginal :=
      canonical.reading.wholeProjected_eq) :=
  data.laws.angularCompared_eq

end RadiusPairData

set_option genInjectivity false in
/-- Grouped witness bundle `RadiusBundle`. -/
structure RadiusBundle (wordCover : WordCoverBundle) (stageGeom : StageGeometryBundle) (stageRadial :
    StageRadialBundle wordCover stageGeom) (canonical : CanonicalBundle wordCover stageGeom stageRadial) where
  /-- Retained `RadiusExprData` sub-bundle. -/
  expr : RadiusExprData wordCover
  /-- Retained `RadiusRangeData` sub-bundle. -/
  range : RadiusRangeData
  /-- Retained `RadiusKernelData` sub-bundle. -/
  kernel : RadiusKernelData wordCover expr range
  /-- Retained `RadiusEndpointData` sub-bundle. -/
  endpoint : RadiusEndpointData wordCover expr range kernel
  /-- Retained `RadiusTraceData` sub-bundle. -/
  trace : RadiusTraceData wordCover expr range kernel endpoint
  /-- Retained `RadiusPaymentData` sub-bundle. -/
  payment : RadiusPaymentData wordCover expr range kernel endpoint trace
  /-- Retained `RadiusNormData` sub-bundle. -/
  norms : RadiusNormData wordCover expr range kernel endpoint trace payment
  /-- Retained `RadiusPairData` sub-bundle. -/
  pairs : RadiusPairData wordCover stageGeom stageRadial canonical expr range kernel endpoint trace payment norms

set_option genInjectivity false in
/-- Exact provenance equalities for `ReadingPotentialData`. -/
structure ReadingPotentialDataLaws (wordCover : WordCoverBundle) (stageGeom : StageGeometryBundle)
    (stageRadial : StageRadialBundle wordCover stageGeom)
    (canonical : CanonicalBundle wordCover stageGeom stageRadial)
    (radius : RadiusBundle wordCover stageGeom stageRadial canonical)
    (entryName exitName period entryPotential : CoherentNamed) : Prop where
  /-- Retained witness component `firstNameOriginal`. -/
  entryName_eq : entryName = Positive.Coherent.positiveLog (Named.exact (coordinate radius.payment.entryNorm))
    (PositiveReal.exact radius.payment.entryNorm radius.norms.entryPositive)
  /-- Retained witness component `lastNameOriginal`. -/
  exitName_eq : exitName = Positive.Coherent.positiveLog (Named.exact (coordinate radius.payment.exitNorm))
    (PositiveReal.exact radius.payment.exitNorm radius.norms.exitPositive)
  /-- Retained witness component `periodOriginal`. -/
  period_eq : period = CoherentNamed.mul (CoherentNamed.Coherence.exact Gaussian.Constants.imaginaryUnit)
    canonical.endpoints.periodFold.1
  /-- Retained witness component `firstPotentialOriginal`. -/
  entryPotential_eq : entryPotential = CoherentNamed.add (CoherentNamed.mul (CoherentNamed.Coherence.exact
    Gaussian.Constants.half) entryName) (CoherentNamed.mul (CoherentNamed.Coherence.exact
    Gaussian.Constants.imaginaryUnit) canonical.endpoints.entryFold.1)

set_option genInjectivity false in
/-- Retained witness bundle for `ReadingPotentialData`. -/
structure ReadingPotentialData (wordCover : WordCoverBundle) (stageGeom : StageGeometryBundle) (stageRadial :
    StageRadialBundle wordCover stageGeom) (canonical : CanonicalBundle wordCover stageGeom stageRadial) (radius :
    RadiusBundle wordCover stageGeom stageRadial canonical) where
  /-- Retained witness component `firstName`. -/
  entryName : CoherentNamed
  /-- Retained witness component `lastName`. -/
  exitName : CoherentNamed
  /-- Retained witness component `period`. -/
  period : CoherentNamed
  /-- Retained witness component `firstPotential`. -/
  entryPotential : CoherentNamed
  /-- Retained witness component `lastPotential`. -/
  exitPotential : CoherentNamed
  /-- Retained witness component `reading`. -/
  reading : CoherentNamed
  /-- Exact provenance equalities for the retained reading names, period, and entry potential. -/
  laws : ReadingPotentialDataLaws wordCover stageGeom stageRadial canonical radius
    entryName exitName period entryPotential

namespace ReadingPotentialData

/-- Retained witness component `firstNameOriginal`. -/
theorem entryName_eq {wordCover : WordCoverBundle} {stageGeom : StageGeometryBundle}
    {stageRadial : StageRadialBundle wordCover stageGeom}
    {canonical : CanonicalBundle wordCover stageGeom stageRadial}
    {radius : RadiusBundle wordCover stageGeom stageRadial canonical}
    (data : ReadingPotentialData wordCover stageGeom stageRadial canonical radius) :
    data.entryName = Positive.Coherent.positiveLog (Named.exact (coordinate radius.payment.entryNorm))
      (PositiveReal.exact radius.payment.entryNorm radius.norms.entryPositive) :=
  data.laws.entryName_eq

/-- Retained witness component `lastNameOriginal`. -/
theorem exitName_eq {wordCover : WordCoverBundle} {stageGeom : StageGeometryBundle}
    {stageRadial : StageRadialBundle wordCover stageGeom}
    {canonical : CanonicalBundle wordCover stageGeom stageRadial}
    {radius : RadiusBundle wordCover stageGeom stageRadial canonical}
    (data : ReadingPotentialData wordCover stageGeom stageRadial canonical radius) :
    data.exitName = Positive.Coherent.positiveLog (Named.exact (coordinate radius.payment.exitNorm))
      (PositiveReal.exact radius.payment.exitNorm radius.norms.exitPositive) :=
  data.laws.exitName_eq

/-- Retained witness component `periodOriginal`. -/
theorem period_eq {wordCover : WordCoverBundle} {stageGeom : StageGeometryBundle}
    {stageRadial : StageRadialBundle wordCover stageGeom}
    {canonical : CanonicalBundle wordCover stageGeom stageRadial}
    {radius : RadiusBundle wordCover stageGeom stageRadial canonical}
    (data : ReadingPotentialData wordCover stageGeom stageRadial canonical radius) :
    data.period = CoherentNamed.mul (CoherentNamed.Coherence.exact Gaussian.Constants.imaginaryUnit)
      canonical.endpoints.periodFold.1 :=
  data.laws.period_eq

/-- Retained witness component `firstPotentialOriginal`. -/
theorem entryPotential_eq {wordCover : WordCoverBundle} {stageGeom : StageGeometryBundle}
    {stageRadial : StageRadialBundle wordCover stageGeom}
    {canonical : CanonicalBundle wordCover stageGeom stageRadial}
    {radius : RadiusBundle wordCover stageGeom stageRadial canonical}
    (data : ReadingPotentialData wordCover stageGeom stageRadial canonical radius) :
    data.entryPotential = CoherentNamed.add (CoherentNamed.mul (CoherentNamed.Coherence.exact
      Gaussian.Constants.half) data.entryName) (CoherentNamed.mul (CoherentNamed.Coherence.exact
      Gaussian.Constants.imaginaryUnit) canonical.endpoints.entryFold.1) :=
  data.laws.entryPotential_eq

end ReadingPotentialData

set_option genInjectivity false in
/-- Retained witness bundle for `ReadingGroupingData`. -/
structure ReadingGroupingData (wordCover : WordCoverBundle) (stageGeom : StageGeometryBundle) (stageRadial :
    StageRadialBundle wordCover stageGeom) (canonical : CanonicalBundle wordCover stageGeom stageRadial) (radius :
    RadiusBundle wordCover stageGeom stageRadial canonical) (potentials : ReadingPotentialData wordCover stageGeom
    stageRadial canonical radius) where
  /-- Retained witness component `lastPotentialOriginal`. -/
  exitPotential_eq : potentials.exitPotential = CoherentNamed.add (CoherentNamed.mul (CoherentNamed.Coherence.exact
    Gaussian.Constants.half) potentials.exitName) (CoherentNamed.mul (CoherentNamed.Coherence.exact
    Gaussian.Constants.imaginaryUnit) canonical.endpoints.exitFold.1)
  /-- Retained witness component `readingOriginal`. -/
  reading_eq : potentials.reading = CoherentNamed.add (CoherentNamed.mul (CoherentNamed.Coherence.exact
    Gaussian.Constants.half) radius.norms.difference) (CoherentNamed.mul (CoherentNamed.Coherence.exact
    Gaussian.Constants.imaginaryUnit) canonical.reading.reading)
  /-- Retained witness component `traceCompared`. -/
  traceCompared : Equivalence.NamedEquivalent (PeriodMatrix.geometricNamed radius.trace.trace).name
    radius.norms.difference.name
  /-- Retained witness component `traceComparedOriginal`. -/
  traceCompared_eq : traceCompared = Eq.ndrec (motive := fun value : CoherentNamed => Equivalence.NamedEquivalent
    value.name radius.norms.difference.name) radius.pairs.pair.2 radius.pairs.traceOutput_eq
  /-- Retained witness component `reconstruction`. -/
  reconstruction : Equivalence.NamedEquivalent wordCover.wordIntegral.integral.output.name potentials.reading.name
  /-- Retained witness component `reconstructionOriginal`. -/
  reconstruction_eq : reconstruction = Geometric.Coherent.Comparison.coherentFromParts_ofObservations
    wordCover.wordIntegral.integral.output radius.norms.difference canonical.reading.reading potentials.reading
    wordCover.wordIntegral.sourceGeometric radius.trace.trace wordCover.wordIntegral.projected
    radius.payment.trace_eq wordCover.wordIntegral.projection_eq wordCover.wordIntegral.sourceComparison
    traceCompared radius.pairs.angularCompared reading_eq
  /-- Retained witness component `grouping`. -/
  grouping : Equivalence.NamedEquivalent potentials.reading.name (CoherentNamed.add (Coherent.Additive.subtractName
    potentials.exitPotential potentials.entryPotential) (CoherentNamed.mul (CoherentNamed.Coherence.exact
    (canonical.scan.whole.traversal.crossings : Canonical)) potentials.period)).name
  /-- Retained witness component `groupingOriginal`. -/
  grouping_eq : grouping = canonicalGrouping potentials.entryName potentials.exitName radius.norms.difference
    canonical.endpoints.entryFold.1 canonical.endpoints.exitFold.1 canonical.reading.reading
    canonical.endpoints.periodFold.1 potentials.period potentials.entryPotential potentials.exitPotential
    potentials.reading canonical.scan.whole.traversal.crossings (canonicalRadiusDifference (radiusDifferenceOriginal
    := radius.pairs.difference_eq) potentials.entryName_eq potentials.exitName_eq) canonical.reading.reading_eq
    potentials.period_eq potentials.entryPotential_eq exitPotential_eq reading_eq

set_option genInjectivity false in
/-- Grouped witness bundle `ReadingAssemblyBundle`. -/
structure ReadingAssemblyBundle (wordCover : WordCoverBundle) (stageGeom : StageGeometryBundle) (stageRadial :
    StageRadialBundle wordCover stageGeom) (canonical : CanonicalBundle wordCover stageGeom stageRadial) (radius :
    RadiusBundle wordCover stageGeom stageRadial canonical) where
  /-- Retained `ReadingPotentialData` sub-bundle. -/
  potentials : ReadingPotentialData wordCover stageGeom stageRadial canonical radius
  /-- Retained `ReadingGroupingData` sub-bundle. -/
  grouping : ReadingGroupingData wordCover stageGeom stageRadial canonical radius potentials

set_option genInjectivity false in
/-- Retained witness bundle for `FinishObservationData`. -/
structure FinishObservationData (wordCover : WordCoverBundle) (stageGeom : StageGeometryBundle) (stageRadial :
    StageRadialBundle wordCover stageGeom) (canonical : CanonicalBundle wordCover stageGeom stageRadial) (radius :
    RadiusBundle wordCover stageGeom stageRadial canonical) (assembly : ReadingAssemblyBundle wordCover stageGeom
    stageRadial canonical radius) where
  /-- Retained witness component `sourceReading`. -/
  sourceReading : Endpoint.Reading wordCover.wordIntegral.integral.output assembly.potentials.entryPotential
    assembly.potentials.exitPotential assembly.potentials.period canonical.scan.whole.traversal.crossings
  /-- Retained witness component `sourceReadingOriginal`. -/
  sourceReading_eq : sourceReading = radius_canonical_reading_ofObservations (firstNameOriginal :=
    assembly.potentials.entryName_eq) (lastNameOriginal := assembly.potentials.exitName_eq) (radiusPair :=
    radius.pairs.pair) (radiusPairOriginal := radius.pairs.pair_eq) (angularCompared :=
    radius.pairs.angularCompared) (angularComparedOriginal := radius.pairs.angularCompared_eq) (traceCompared :=
    assembly.grouping.traceCompared) (traceComparedOriginal := assembly.grouping.traceCompared_eq) (reconstruction
    := assembly.grouping.reconstruction) (reconstructionOriginal := assembly.grouping.reconstruction_eq) (grouping
    := assembly.grouping.grouping) (groupingOriginal := assembly.grouping.grouping_eq)
  /-- Retained witness component `unitPhase`. -/
  unitPhase : canonical.scan.whole.traversal.initial.direction.value = ⟨1, 0⟩
  /-- Retained witness component `firstObservation`. -/
  firstObservation : Endpoint.Observation canonical.programs.source canonical.endpoints.periodFold
    canonical.scan.whole.traversal.initial.direction
  /-- Retained witness component `firstObservationOriginal`. -/
  firstObservation_eq : firstObservation = Endpoint.Observation.ofCaches canonical.endpoints.entryPrefix
    canonical.outputs.entryOutput canonical.outputs.entryOutput_eq canonical.endpoints.entryRaw
    canonical.outputs.entryRawOutput canonical.foldLaws.entryRaw_eq canonical.endpoints.entryFold
    canonical.foldLaws.entryFold_eq
  /-- Retained witness component `firstObservationFold`. -/
  firstObservationFold : firstObservation.fold = canonical.endpoints.entryFold
  /-- Retained witness component `rawCompared`. -/
  rawCompared : NamedEquivalent canonical.endpoints.entryRaw.1.name (PeriodMatrix.geometricNamed
    canonical.endpoints.entryRaw.2).name
  /-- Retained witness component `rawComparedOriginal`. -/
  rawCompared_eq : rawCompared = Endpoint.folds_equivalent canonical.programs.source
    canonical.endpoints.entryPrefix.quadrant canonical.endpoints.entryPrefix.program canonical.foldLaws.quarters
    canonical.outputs.entryOutput canonical.foldLaws.quarters_eq canonical.outputs.entryOutput_eq
    canonical.endpoints.entryRaw canonical.outputs.entryRawOutput canonical.foldLaws.entryRaw_eq

set_option genInjectivity false in
/-- Retained witness bundle for `FinishFoldComparedData`. -/
structure FinishFoldComparedData (wordCover : WordCoverBundle) (stageGeom : StageGeometryBundle) (stageRadial :
    StageRadialBundle wordCover stageGeom) (canonical : CanonicalBundle wordCover stageGeom stageRadial) (radius :
    RadiusBundle wordCover stageGeom stageRadial canonical) (assembly : ReadingAssemblyBundle wordCover stageGeom
    stageRadial canonical radius) (obs : FinishObservationData wordCover stageGeom stageRadial canonical radius
    assembly) where
  /-- Retained witness component `periodCompared`. -/
  periodCompared : NamedEquivalent canonical.endpoints.periodFold.1.name (PeriodMatrix.geometricNamed
    canonical.endpoints.periodFold.2).name
  /-- Retained witness component `periodComparedOriginal`. -/
  periodCompared_eq : periodCompared = RefinementProgram.outputSum_equivalent_geometricSum_ofObservations (fun entry
    : Fin 4 => canonical.programs.source.programs entry) canonical.foldLaws.quarters canonical.foldLaws.quarters_eq
    [0, 1, 2, 3] canonical.endpoints.periodFold.1 canonical.endpoints.periodFold.2 canonical.outputs.periodOutput_eq
    canonical.foldLaws.periodGeometric_eq
  /-- Retained witness component `firstCompared`. -/
  firstCompared : NamedEquivalent canonical.endpoints.entryFold.1.name (PeriodMatrix.geometricNamed
    canonical.endpoints.entryFold.2).name
  /-- Retained witness component `firstComparedOriginal`. -/
  firstCompared_eq : firstCompared = Endpoint.equivalent canonical.endpoints.entryPrefix.quadrant
    canonical.endpoints.entryPrefix.time canonical.endpoints.entryRaw canonical.endpoints.periodFold
    canonical.endpoints.entryFold canonical.foldLaws.entryFold_eq obs.rawCompared periodCompared
  /-- Retained witness component `onePositive`. -/
  onePositive : 0 < (1 : Rational)
  /-- Retained witness component `normUnitOriginal`. -/
  normUnit_eq : assembly.potentials.entryName = Positive.Coherent.positiveLog (Named.exact 1) (PositiveReal.exact 1
    onePositive)
  /-- Retained witness component `normZero`. -/
  normZero : NamedEquivalent assembly.potentials.entryName.name (CoherentNamed.Coherence.exact 0).name
  /-- Retained witness component `normZeroOriginal`. -/
  normZero_eq : normZero = Positive.Coherent.one_ofOutput onePositive assembly.potentials.entryName normUnit_eq

set_option genInjectivity false in
/-- Exact provenance equalities for `FinishZeroData`. -/
structure FinishZeroDataLaws (wordCover : WordCoverBundle) (stageGeom : StageGeometryBundle)
    (stageRadial : StageRadialBundle wordCover stageGeom)
    (canonical : CanonicalBundle wordCover stageGeom stageRadial)
    (radius : RadiusBundle wordCover stageGeom stageRadial canonical)
    (assembly : ReadingAssemblyBundle wordCover stageGeom stageRadial canonical radius)
    (obs : FinishObservationData wordCover stageGeom stageRadial canonical radius assembly)
    (foldCompared : FinishFoldComparedData wordCover stageGeom stageRadial canonical radius assembly obs)
    (prefixZero : NamedEquivalent canonical.endpoints.entryFold.1.name (CoherentNamed.Coherence.exact 0).name)
    (seedZero : NamedEquivalent Chart.Anchor.Unit.exactOneAnchor.output.name (CoherentNamed.Coherence.exact 0).name)
    (potentialZero : NamedEquivalent assembly.potentials.entryPotential.name (CoherentNamed.Coherence.exact 0).name)
    (initialCalibration : NamedEquivalent assembly.potentials.entryPotential.name
      Chart.Anchor.Unit.exactOneAnchor.output.name) : Prop where
  /-- Retained witness component `prefixZeroOriginal`. -/
  prefixZero_eq : prefixZero = Eq.ndrec (motive := fun fold : CoherentNamed × GeometricApproximation =>
    NamedEquivalent fold.1.name (CoherentNamed.Coherence.exact 0).name) (Endpoint.Observation.zero_ofComparison
    canonical.programs.source canonical.programs.period canonical.programs.period_eq canonical.endpoints.periodFold
    canonical.foldLaws.periodGeometric_eq canonical.scan.whole.traversal.initial.direction obs.unitPhase
    obs.firstObservation (Eq.ndrec (motive := fun fold : CoherentNamed × GeometricApproximation => NamedEquivalent
    fold.1.name (PeriodMatrix.geometricNamed fold.2).name) foldCompared.firstCompared
    obs.firstObservationFold.symm)) obs.firstObservationFold
  /-- Retained witness component `seedZeroOriginal`. -/
  seedZero_eq : seedZero = (Arithmetic.Add.coherentAdd_zero_right _).trans (Chart.Primitive.localOutput_zero 1
    Chart.Anchor.Unit.exactOneAnchor.chart (of_decide_eq_true rfl))
  /-- Retained witness component `potentialZeroOriginal`. -/
  potentialZero_eq : potentialZero = unitPotentialZero assembly.potentials.entryName canonical.endpoints.entryFold.1
    assembly.potentials.entryPotential assembly.potentials.entryPotential_eq foldCompared.normZero prefixZero
  /-- Retained witness component `initialCalibrationOriginal`. -/
  initialCalibration_eq : initialCalibration = unit_potential_ofObservations canonical.programs.source
    canonical.programs.period canonical.programs.period_eq canonical.endpoints.periodFold
    canonical.outputs.periodOutput_eq canonical.foldLaws.periodGeometric_eq
    canonical.scan.whole.traversal.initial.direction obs.unitPhase canonical.endpoints.entryPrefix
    canonical.outputs.entryOutput canonical.outputs.entryOutput_eq canonical.endpoints.entryRaw
    canonical.outputs.entryRawOutput canonical.foldLaws.entryRaw_eq canonical.endpoints.entryFold
    canonical.foldLaws.entryFold_eq obs.firstObservation obs.firstObservation_eq obs.firstObservationFold
    canonical.foldLaws.quarters canonical.foldLaws.quarters_eq obs.rawCompared obs.rawCompared_eq
    foldCompared.periodCompared foldCompared.periodCompared_eq foldCompared.firstCompared
    foldCompared.firstCompared_eq foldCompared.onePositive assembly.potentials.entryName foldCompared.normUnit_eq
    foldCompared.normZero foldCompared.normZero_eq prefixZero prefixZero_eq seedZero seedZero_eq
    assembly.potentials.entryPotential assembly.potentials.entryPotential_eq potentialZero potentialZero_eq

set_option genInjectivity false in
/-- Retained witness bundle for `FinishZeroData`. -/
structure FinishZeroData (wordCover : WordCoverBundle) (stageGeom : StageGeometryBundle) (stageRadial :
    StageRadialBundle wordCover stageGeom) (canonical : CanonicalBundle wordCover stageGeom stageRadial) (radius :
    RadiusBundle wordCover stageGeom stageRadial canonical) (assembly : ReadingAssemblyBundle wordCover stageGeom
    stageRadial canonical radius) (obs : FinishObservationData wordCover stageGeom stageRadial canonical radius
    assembly) (foldCompared : FinishFoldComparedData wordCover stageGeom stageRadial canonical radius assembly obs)
    where
  /-- Retained witness component `prefixZero`. -/
  prefixZero : NamedEquivalent canonical.endpoints.entryFold.1.name (CoherentNamed.Coherence.exact 0).name
  /-- Retained witness component `seedZero`. -/
  seedZero : NamedEquivalent Chart.Anchor.Unit.exactOneAnchor.output.name (CoherentNamed.Coherence.exact 0).name
  /-- Retained witness component `potentialZero`. -/
  potentialZero : NamedEquivalent assembly.potentials.entryPotential.name (CoherentNamed.Coherence.exact 0).name
  /-- Retained witness component `initialCalibration`. -/
  initialCalibration : NamedEquivalent assembly.potentials.entryPotential.name
    Chart.Anchor.Unit.exactOneAnchor.output.name
  /-- Exact provenance equalities for the retained finish zero comparisons and calibration. -/
  laws : FinishZeroDataLaws wordCover stageGeom stageRadial canonical radius assembly obs foldCompared
    prefixZero seedZero potentialZero initialCalibration

namespace FinishZeroData

/-- Retained witness component `prefixZeroOriginal`. -/
theorem prefixZero_eq {wordCover : WordCoverBundle} {stageGeom : StageGeometryBundle}
    {stageRadial : StageRadialBundle wordCover stageGeom}
    {canonical : CanonicalBundle wordCover stageGeom stageRadial}
    {radius : RadiusBundle wordCover stageGeom stageRadial canonical}
    {assembly : ReadingAssemblyBundle wordCover stageGeom stageRadial canonical radius}
    {obs : FinishObservationData wordCover stageGeom stageRadial canonical radius assembly}
    {foldCompared : FinishFoldComparedData wordCover stageGeom stageRadial canonical radius assembly obs}
    (data : FinishZeroData wordCover stageGeom stageRadial canonical radius assembly obs foldCompared) :
    data.prefixZero = Eq.ndrec (motive := fun fold : CoherentNamed × GeometricApproximation =>
      NamedEquivalent fold.1.name (CoherentNamed.Coherence.exact 0).name) (Endpoint.Observation.zero_ofComparison
      canonical.programs.source canonical.programs.period canonical.programs.period_eq canonical.endpoints.periodFold
      canonical.foldLaws.periodGeometric_eq canonical.scan.whole.traversal.initial.direction obs.unitPhase
      obs.firstObservation (Eq.ndrec (motive := fun fold : CoherentNamed × GeometricApproximation => NamedEquivalent
      fold.1.name (PeriodMatrix.geometricNamed fold.2).name) foldCompared.firstCompared
      obs.firstObservationFold.symm)) obs.firstObservationFold :=
  data.laws.prefixZero_eq

/-- Retained witness component `seedZeroOriginal`. -/
theorem seedZero_eq {wordCover : WordCoverBundle} {stageGeom : StageGeometryBundle}
    {stageRadial : StageRadialBundle wordCover stageGeom}
    {canonical : CanonicalBundle wordCover stageGeom stageRadial}
    {radius : RadiusBundle wordCover stageGeom stageRadial canonical}
    {assembly : ReadingAssemblyBundle wordCover stageGeom stageRadial canonical radius}
    {obs : FinishObservationData wordCover stageGeom stageRadial canonical radius assembly}
    {foldCompared : FinishFoldComparedData wordCover stageGeom stageRadial canonical radius assembly obs}
    (data : FinishZeroData wordCover stageGeom stageRadial canonical radius assembly obs foldCompared) :
    data.seedZero = (Arithmetic.Add.coherentAdd_zero_right _).trans (Chart.Primitive.localOutput_zero 1
      Chart.Anchor.Unit.exactOneAnchor.chart (of_decide_eq_true rfl)) :=
  data.laws.seedZero_eq

/-- Retained witness component `potentialZeroOriginal`. -/
theorem potentialZero_eq {wordCover : WordCoverBundle} {stageGeom : StageGeometryBundle}
    {stageRadial : StageRadialBundle wordCover stageGeom}
    {canonical : CanonicalBundle wordCover stageGeom stageRadial}
    {radius : RadiusBundle wordCover stageGeom stageRadial canonical}
    {assembly : ReadingAssemblyBundle wordCover stageGeom stageRadial canonical radius}
    {obs : FinishObservationData wordCover stageGeom stageRadial canonical radius assembly}
    {foldCompared : FinishFoldComparedData wordCover stageGeom stageRadial canonical radius assembly obs}
    (data : FinishZeroData wordCover stageGeom stageRadial canonical radius assembly obs foldCompared) :
    data.potentialZero = unitPotentialZero assembly.potentials.entryName canonical.endpoints.entryFold.1
      assembly.potentials.entryPotential assembly.potentials.entryPotential_eq foldCompared.normZero data.prefixZero :=
  data.laws.potentialZero_eq

/-- Retained witness component `initialCalibrationOriginal`. -/
theorem initialCalibration_eq {wordCover : WordCoverBundle} {stageGeom : StageGeometryBundle}
    {stageRadial : StageRadialBundle wordCover stageGeom}
    {canonical : CanonicalBundle wordCover stageGeom stageRadial}
    {radius : RadiusBundle wordCover stageGeom stageRadial canonical}
    {assembly : ReadingAssemblyBundle wordCover stageGeom stageRadial canonical radius}
    {obs : FinishObservationData wordCover stageGeom stageRadial canonical radius assembly}
    {foldCompared : FinishFoldComparedData wordCover stageGeom stageRadial canonical radius assembly obs}
    (data : FinishZeroData wordCover stageGeom stageRadial canonical radius assembly obs foldCompared) :
    data.initialCalibration = unit_potential_ofObservations canonical.programs.source
      canonical.programs.period canonical.programs.period_eq canonical.endpoints.periodFold
      canonical.outputs.periodOutput_eq canonical.foldLaws.periodGeometric_eq
      canonical.scan.whole.traversal.initial.direction obs.unitPhase canonical.endpoints.entryPrefix
      canonical.outputs.entryOutput canonical.outputs.entryOutput_eq canonical.endpoints.entryRaw
      canonical.outputs.entryRawOutput canonical.foldLaws.entryRaw_eq canonical.endpoints.entryFold
      canonical.foldLaws.entryFold_eq obs.firstObservation obs.firstObservation_eq obs.firstObservationFold
      canonical.foldLaws.quarters canonical.foldLaws.quarters_eq obs.rawCompared obs.rawCompared_eq
      foldCompared.periodCompared foldCompared.periodCompared_eq foldCompared.firstCompared
      foldCompared.firstCompared_eq foldCompared.onePositive assembly.potentials.entryName foldCompared.normUnit_eq
      foldCompared.normZero foldCompared.normZero_eq data.prefixZero data.prefixZero_eq data.seedZero data.seedZero_eq
      assembly.potentials.entryPotential assembly.potentials.entryPotential_eq data.potentialZero
      data.potentialZero_eq :=
  data.laws.initialCalibration_eq

end FinishZeroData

set_option genInjectivity false in
/-- Retained witness bundle for `FinishCompletionData`. -/
structure FinishCompletionData (wordCover : WordCoverBundle) (stageGeom : StageGeometryBundle) (stageRadial :
    StageRadialBundle wordCover stageGeom) (canonical : CanonicalBundle wordCover stageGeom stageRadial) (radius :
    RadiusBundle wordCover stageGeom stageRadial canonical) (assembly : ReadingAssemblyBundle wordCover stageGeom
    stageRadial canonical radius) (obs : FinishObservationData wordCover stageGeom stageRadial canonical radius
    assembly) (foldCompared : FinishFoldComparedData wordCover stageGeom stageRadial canonical radius assembly obs)
    (zeros : FinishZeroData wordCover stageGeom stageRadial canonical radius assembly obs foldCompared) where
  /-- Retained witness component `seedOriginal`. -/
  seed_eq : BranchAt.output wordCover.wordBase.first = Chart.Anchor.Unit.exactOneAnchor.output
  /-- Retained witness component `branch`. -/
  branch : Turn.Path.Branch canonical.scan.whole.traversal (Turn.Lifted.positiveTurn
    canonical.programs.source.positive canonical.scan.whole.traversal.initial.direction)
  /-- Retained witness component `correction`. -/
  correction : Turn.Lifted.Correction (Turn.Lifted.positiveTurn canonical.programs.source.positive
    canonical.scan.whole.traversal.terminal.direction) branch.final
  /-- Retained witness component `finished`. -/
  finished : Endpoint.Reading (BranchAt.output (Word.Oriented.terminal wordCover.wordBase.word))
    (CoherentNamed.Coherence.exact 0) assembly.potentials.exitPotential assembly.potentials.period
    canonical.scan.whole.traversal.crossings
  /-- Retained witness component `finishedOriginal`. -/
  finished_eq : finished = Endpoint.Reading.finish_ofComparisons wordCover.wordIntegral.integral.output
    assembly.potentials.entryPotential assembly.potentials.exitPotential assembly.potentials.period (BranchAt.output
    wordCover.wordBase.first) (BranchAt.output (Word.Oriented.terminal wordCover.wordBase.word))
    canonical.scan.whole.traversal.crossings obs.sourceReading (wordCover.wordIntegral.integral.comparison.trans
    (Arithmetic.Add.coherentAdd_comm (CoherentNamed.neg (BranchAt.output wordCover.wordBase.first)) (BranchAt.output
    (Word.Oriented.terminal wordCover.wordBase.word)))) (unitSeedCalibration (BranchAt.output
    wordCover.wordBase.first) assembly.potentials.entryPotential seed_eq zeros.initialCalibration)

set_option genInjectivity false in
/-- Grouped witness bundle `FinishCalibrationBundle`. -/
structure FinishCalibrationBundle (wordCover : WordCoverBundle) (stageGeom : StageGeometryBundle) (stageRadial :
    StageRadialBundle wordCover stageGeom) (canonical : CanonicalBundle wordCover stageGeom stageRadial) (radius :
    RadiusBundle wordCover stageGeom stageRadial canonical) (assembly : ReadingAssemblyBundle wordCover stageGeom
    stageRadial canonical radius) where
  /-- Retained `FinishObservationData` sub-bundle. -/
  obs : FinishObservationData wordCover stageGeom stageRadial canonical radius assembly
  /-- Retained `FinishFoldComparedData` sub-bundle. -/
  foldCompared : FinishFoldComparedData wordCover stageGeom stageRadial canonical radius assembly obs
  /-- Retained `FinishZeroData` sub-bundle. -/
  zeros : FinishZeroData wordCover stageGeom stageRadial canonical radius assembly obs foldCompared
  /-- Retained `FinishCompletionData` sub-bundle. -/
  completion : FinishCompletionData wordCover stageGeom stageRadial canonical radius assembly obs foldCompared zeros

end RadiusWitness

end WitnessBundles

variable {curve : RationalCurve} {differential : Differential curve}
    {source : BranchAt curve} {targets : List (BranchAt curve)}

section CanonicalReadings

open Purelib.Approximation.Gaussian.Name
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic
open Purelib.Data.Gaussian.RationalEmbedding.PolynomialEmbedding (coordinate)
open Purelib.Approximation.Gaussian.Logarithm
open Purelib.Approximation.Gaussian.Logarithm.Real
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum
open Purelib.RationalFunctions.Curve.Canonical.Line.Logarithm

variable {unit : DyadicSource 1} {unitUnitHead : CoherentNamed} {unitUnitView : GeometricApproximation}
  {unitUnitOriginal : unitUnitHead = unit.program.output} {unitUnitViewOriginal : unitUnitView =
    unit.program.geometric}
  {unitUnitCompared : NamedEquivalent unitUnitHead.name unitUnitView.toApproximation.toNamed}
  {unitUnitComparedOriginal : unitUnitCompared = Comparison.output_equivalent_geometric_ofObservations
  unit.program unitUnitHead unitUnitView unitUnitOriginal unitUnitViewOriginal}

open Purelib.Approximation.Gaussian.Logarithm.Real.Progressive
open Purelib.Approximation.Gaussian.Logarithm.Local
open Purelib.Approximation.Rat.Logarithm
open Purelib.Approximation.Gaussian.Arithmetic
open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.Integration.Polynomial.Gaussian
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Approximation.Gaussian.Coherent.Additive (equivalent_neg_of_add_zero coherentNeg_respects)
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product

variable {unitCalibrationContext : Dyadic.Name.Calibration.Context unit.program unitUnitHead unitUnitView
  unitUnitOriginal unitUnitViewOriginal unitUnitCompared unitUnitComparedOriginal}
variable (unitCalibration : Dyadic.Name.Calibration unitCalibrationContext)
    (unitPeriodName : CoherentNamed) (unitPeriodOriginal : unitPeriodName.name = Dyadic.Name.logTwo)
    (unitRow : NamedEquivalent unitUnitHead.name
      (CoherentNamed.mul (CoherentNamed.Coherence.exact ((1 : Int) : Canonical)) unitPeriodName).name)
    (unitRowOriginal : unitRow = Dyadic.Name.Calibration.unitReading unitCalibration unitPeriodName unitPeriodOriginal)

open Purelib.Data.Rat (Interval)
open Purelib.Integration
open Purelib.Geometry.Rational.Plane

variable {curve : RationalCurve} {start stop : Rational} {first : BranchAt curve}
  {targets : List (BranchAt curve)}

section CoverOutputs

variable {prepared : Turning.Prepared curve start stop}
    {word : Oriented prepared.differential first targets}
    {positions : List (Fin targets.length)} {positionsOriginal : positions = word.positions}
    {partials : Data.Vector (DensePolynomial Rational) 2}
    {partialsOriginal : partials = prepared.edge.derivatives}
    {raw : RationalPolynomial} {rawOriginal : raw = prepared.turningExpression partials 1}
    {defined : ∀ time, 0 ≤ time → time ≤ 1 → curve.denominatorAt (start + (stop - start) * time) ≠ 0}
    {singletons : ∀ index : Fin targets.length, ∀ stage, ∃ model,
      ((Cell.Oriented.primitive (word.step index)).program.model stage).cells = [model]}
    {firstOriginal : first.time = start} {lastOriginal : (terminal word).time = stop}
    {factor : Rational} {factorOriginal : factor = (stop - start)⁻¹} {spanNonzero : stop - start ≠ 0}
    {parameter tangent : Fin targets.length → Rational → Rational}
    {parameterOriginal : ∀ index time, 0 ≤ time → time ≤ 1 → parameter index time =
      factor * (((Cell.Oriented.map (word.step index)).eval (Gaussian.Cast.Path.ofCoordinate time)).re - start)}
    {tangentOriginal : ∀ index time, 0 ≤ time → time ≤ 1 → tangent index time =
      factor * ((Cell.Oriented.map (word.step index)).derivativeEval (Gaussian.Cast.Path.ofCoordinate time)).re}
    {inside : ∀ index time, 0 ≤ time → time ≤ 1 → 0 ≤ parameter index time ∧ parameter index time ≤ 1}
    {tangentBound displacementBound remainderBound : Fin targets.length → Rational}
    {tangent_le : ∀ index time, 0 ≤ time → time ≤ 1 → tangent index time ^ 2 ≤ tangentBound index}
    {displacement : ∀ index x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      (parameter index x - parameter index y) ^ 2 ≤ displacementBound index * (x - y) ^ 2}
    {remainder : ∀ index x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      (parameter index x - parameter index y - tangent index y * (x - y)) ^ 2 ≤
        remainderBound index * (x - y) ^ 4}
    {path : PrimitivePath (BranchAt.output first) (BranchAt.output (terminal word))}
    {pathOriginal : path = primitiveTo word (terminal word) rfl} {integral : PrimitivePath.Integral path}
    {sourceGeometric referenceGeometric projected : GeometricApproximation}
    {sourceOriginal : sourceGeometric = RefinementProgram.geometricSum path.programs}
    {sourceComparison : Equivalence.NamedEquivalent integral.output.name
      (PeriodMatrix.geometricNamed sourceGeometric).name}
    {comparisonOriginal : sourceComparison = integral.geometricComparison sourceGeometric sourceOriginal}
    {projectionOriginal : projected = (GeometricApproximation.exact Gaussian.Constants.inverseTwoI).mul
      (sourceGeometric.sub sourceGeometric.conj)}

  {interval : Interval.Bounds} {cover : Turn.Path.Cover prepared.edge interval}
  {leaves : List (Turn.Path.Cover.Leaf prepared.edge)}
  {physical : Fin leaves.length → Partition.Interval} {floor upper numeratorFactor : Rational}
  {bank : Turning.Prepared.CoverSources prepared interval cover leaves physical raw floor upper
  numeratorFactor}
  {referenceGeometricOriginal : referenceGeometric = bank.whole.program.geometric}
  {sourceMeaning :
  Equivalence.NamedEquivalent integral.output.name (PeriodMatrix.geometricNamed sourceGeometric).name ×
    Equivalence.NamedEquivalent (PeriodMatrix.geometricNamed projected).name bank.output.name}
  (sourceMeaningOriginal : sourceMeaning = imaginary_whole_outputs_ofObservations prepared word
  positions positionsOriginal partials partialsOriginal raw rawOriginal
  floor upper ((stop - start) ^ 2 * numeratorFactor) bank.whole defined singletons
  firstOriginal lastOriginal factor factorOriginal spanNonzero parameter tangent parameterOriginal tangentOriginal
  inside tangentBound displacementBound remainderBound tangent_le displacement remainder
  path pathOriginal integral sourceGeometric referenceGeometric projected sourceOriginal sourceComparison
  comparisonOriginal projectionOriginal bank.output bank.output_original referenceGeometricOriginal)
  {initial : interval.lower = start} {terminal : interval.upper = stop} {proper : start < stop}
  {reciprocal : Rational} {reciprocalOriginal : reciprocal = (stop - start)⁻¹}
  {normalized : List Partition.Interval} {countOriginal : normalized.length = leaves.length}
  {normalizedOriginal : ∀ index : Fin normalized.length, normalized[index.val]'index.isLt =
  Partition.Affine.normalize ⟨start, stop⟩ reciprocal reciprocalOriginal (physical (Fin.cast countOriginal index))}
  {coverWord : List RefinementProgram} {coverWordOriginal : coverWord = bank.word}
  {leafOutput : CoherentNamed} {leafOutputOriginal : leafOutput = RefinementProgram.outputSum coverWord}
  {leafGeometric : GeometricApproximation}
  {leafGeometricOriginal : leafGeometric = RefinementProgram.geometricSum coverWord}
  {coverComparison : Equivalence.NamedEquivalent bank.output.name leafOutput.name}
  (coverComparisonOriginal : coverComparison = bank.output_equivalent_ofObservations
  (positive := Rat.Fraction.Cast.Order.natCast_pos_direct (n := 1) (Nat.zero_lt_succ 0))
  partials partialsOriginal rawOriginal initial terminal proper defined reciprocal reciprocalOriginal
  normalized countOriginal normalizedOriginal coverWord coverWordOriginal leafOutput leafOutputOriginal
  referenceGeometric leafGeometric referenceGeometricOriginal leafGeometricOriginal)

section CanonicalOutputs

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Rectangle (AxisPartition)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared
open Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared.CoverSources
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)
open Purelib.Polynomial.Ascending.Rational
open Purelib.Polynomial.Ascending.Rational.Basic renaming CoefficientPolynomial → ScalarPolynomial
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Data.Rat.Geometric
open Purelib.Geometry.Projective.Homography
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Purelib.Topology.Chain
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Approximation.Gaussian.Coherent
open Line.Radial (CellPrograms)
open Line.Radial.Diamond (Source)
open Line.Radial.Diamond.Source
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)

variable {stageCount : Nat}
  {stageCurves : Fin stageCount → Fin 2 → RationalCurve}
  {stageIntervals : Fin stageCount → Fin 2 → Interval.Bounds}
  {stagePreparations : ∀ occurrence side,
  Prepared (stageCurves occurrence side) (stageIntervals occurrence side).lower (stageIntervals occurrence
    side).upper}
  {stageImaginary : Fin stageCount → Bool}
  {stagePartials : Fin stageCount → Fin 2 → VectorData CoordinatePolynomial 2}
  {stagePartials_original : ∀ occurrence side,
  stagePartials occurrence side = (stagePreparations occurrence side).edge.derivatives}
  {stagePivots stageTransverses stagePivotDerivatives stageTransverseDerivatives : Fin stageCount → Fin 2 →
  CoordinatePolynomial}
  {stagePivots_original : ∀ occurrence side, stagePivots occurrence side =
  if stageImaginary occurrence then (stagePreparations occurrence side).edge.imagPart else
    (stagePreparations occurrence side).edge.realPart}
  {stageTransverses_original : ∀ occurrence side, stageTransverses occurrence side =
  if stageImaginary occurrence then -(stagePreparations occurrence side).edge.realPart else
    (stagePreparations occurrence side).edge.imagPart}
  {stagePivotDerivatives_original : ∀ occurrence side,
  stagePivotDerivatives occurrence side = Dense.Derivative.derivative (stagePivots occurrence side)}
  {stageTransverseDerivatives_original : ∀ occurrence side,
  stageTransverseDerivatives occurrence side = Dense.Derivative.derivative (stageTransverses occurrence side)}
  {stageRadii stageFactors : Fin stageCount → Rational}
  {stageFactors_original : ∀ occurrence, stageFactors occurrence = 1 / (2 * stageRadii occurrence)}
  {stageCells : ∀ occurrence,
  Turn.Path.HalfPlane (stagePreparations occurrence 0).edge (stageIntervals occurrence 0)}
  {stageSourcePivots_original : ∀ occurrence, stagePivots occurrence 0 = (stageCells occurrence).pivot}
  {stageSourceTransverses_original : ∀ occurrence, stageTransverses occurrence 0 = (stageCells
  occurrence).transverse}
  {stageFirstPoints stageLastPoints : Fin stageCount → Canonical}
  {stageFirstPoints_original : ∀ occurrence,
  stageFirstPoints occurrence = (stageCurves occurrence 0).point (stageIntervals occurrence 0).lower}
  {stageLastPoints_original : ∀ occurrence,
  stageLastPoints occurrence = (stageCurves occurrence 0).point (stageIntervals occurrence 0).upper}
  {stageDefined : ∀ occurrence time,
  (stageIntervals occurrence 0).Contains time → (stageCurves occurrence 0).denominatorAt time ≠ 0}
  {stageChords_original : ∀ occurrence, stageCurves occurrence 1 =
  Line.segment (stageFirstPoints occurrence) (stageLastPoints occurrence)}
  {stageChordIntervals_original : ∀ occurrence,
  stageIntervals occurrence 1 = (⟨0, 1, Data.Rat.Fraction.Order.Arithmetic.instZeroLEOneClass.zero_le_one⟩ :
      Interval.Bounds)}
  {stageValues : ∀ occurrence side, Quotient.Values (stageTransverses occurrence side) (stagePivots occurrence
  side)
  (stageTransverseDerivatives occurrence side) (stagePivotDerivatives occurrence side) (stageIntervals occurrence
    side)}
  {stageFloors : Fin stageCount → Fin 2 → Rational}
  {stageSourceFloors_original : ∀ occurrence, stageFloors occurrence 0 =
  (stageCells occurrence).pivotCertificate.squaredFloor}
  {stageChordFloors_original : ∀ occurrence, stageFloors occurrence 1 =
  min ((if stageImaginary occurrence then (stageFirstPoints occurrence).im else (stageFirstPoints occurrence).re) ^ 2)
    ((if stageImaginary occurrence then (stageLastPoints occurrence).im else (stageLastPoints occurrence).re) ^ 2)}
  {stageRadiusBounds : ∀ occurrence,
  Turn.Path.HalfPlane.ratioRadius (stageValues occurrence 0).numeratorBounds (stageFloors occurrence 0) ≤ stageRadii
    occurrence}
  {stagePrograms : Fin stageCount → Fin 2 → RefinementProgram}
  {stageCommon : Fin stageCount → RefinementProgram}
  {stageSourceHeads stageTargetHeads : Fin stageCount → CoherentNamed}
  {stageSourceGeometric stageTargetGeometric : Fin stageCount → GeometricApproximation}
  {stageSourceHeads_original : ∀ occurrence, stageSourceHeads occurrence = (stagePrograms occurrence 0).output}
  {stageTargetHeads_original : ∀ occurrence, stageTargetHeads occurrence = (stagePrograms occurrence 1).output}
  {stageSourceGeometric_original : ∀ occurrence,
  stageSourceGeometric occurrence = (stagePrograms occurrence 0).geometric}
  {stageTargetGeometric_original : ∀ occurrence,
  stageTargetGeometric occurrence = (stagePrograms occurrence 1).geometric}
  {stageRaw : Fin stageCount → RationalPolynomial}
  {stageRawOriginal : ∀ index, stageRaw index = (stagePreparations index 0).turningExpression (stagePartials
  index 0) 1}
  {stageLower stageUpper stageNumeratorBound : Fin stageCount → Rational}
  {stageSources : ∀ index, RefinementProgram.AffineSource (stageRaw index)
  ⟨(stageIntervals index 0).lower, (stageIntervals index 0).upper⟩ (stageLower index) (stageUpper index)
    (stageNumeratorBound index)}
  {stageSourceProgramsOriginal : ∀ index, stagePrograms index 0 = (stageSources index).program}
  {stageChords : ∀ index, Prepared (stageCurves index 1) 0 1}
  {stageChordPivots : Fin stageCount → CoordinatePolynomial}
  {stageChordPivotsOriginal : ∀ index, stageChordPivots index =
  if (stageCells index).axis then (stageChords index).edge.imagPart else (stageChords index).edge.realPart}
  {stageChordMinimum stageChordCeiling : Fin stageCount → Rational}
  {stageChordMinimumOriginal : ∀ index, stageChordMinimum index =
  min ((if (stageCells index).axis then (stageFirstPoints index).im else (stageFirstPoints index).re) ^ 2)
    ((if (stageCells index).axis then (stageLastPoints index).im else (stageLastPoints index).re) ^ 2)}
  {stageChordCeilingOriginal : ∀ index,
  stageChordCeiling index = (stageFirstPoints index).normSq + (stageLastPoints index).normSq}
  {stageChordExpressions : Fin stageCount → RationalPolynomial}
  {stageChordExpressionsOriginal : ∀ index,
  stageChordExpressions index = Line.turningExpression (stageFirstPoints index) (stageLastPoints index) 1 0 1}
  {stageChordNumeratorBound : Fin stageCount → Rational}
  {stageChordNumeratorBoundOriginal : ∀ index, stageChordNumeratorBound index =
  ((1 - 0) * ((stageFirstPoints index).re * (stageLastPoints index).im -
    (stageFirstPoints index).im * (stageLastPoints index).re)) ^ 2}
  {stageChordReciprocal : Fin stageCount → Rational}
  {stageChordReciprocalOriginal : ∀ index, stageChordReciprocal index = (stageChordCeiling index)⁻¹}
  {stageChordScaled stageChordResidual : Fin stageCount → ScalarPolynomial}
  {stageChordScaledOriginal : ∀ index,
  stageChordScaled index = Basic.scale (stageChordReciprocal index) (stageChordExpressions index).numerator}
  {stageChordResidualOriginal : ∀ index, stageChordResidual index =
  Reciprocal.residual (stageChordExpressions index).denominator (stageChordReciprocal index)}
  {stageChordBlock : Fin stageCount → Nat}
  {stageChordBlockOriginal : ∀ index, stageChordBlock index = Contraction.block (stageChordMinimum index)
  (stageChordCeiling index)}
  {stageChordConstructorOriginal : ∀ index,
    segmentProgramOriginal (stagePreparations index 0) (stageCells index)
      ⟨⟨stageFirstPoints index, stageLastPoints index, stageCurves index 1, stageChords index,
          stageChordPivots index, stageChordMinimum index⟩,
        ⟨stageFirstPoints_original index, stageLastPoints_original index, stageDefined index,
          stageChords_original index, stageChordPivotsOriginal index, stageChordMinimumOriginal index⟩⟩
      ⟨stageChordCeiling index, stageChordCeilingOriginal index, stageChordExpressions index,
        stageChordExpressionsOriginal index, stageChordNumeratorBound index, stageChordNumeratorBoundOriginal index⟩
      ⟨⟨stageChordReciprocal index, stageChordScaled index, stageChordResidual index, stageChordBlock index⟩,
        ⟨stageChordReciprocalOriginal index, stageChordScaledOriginal index, stageChordResidualOriginal index,
          stageChordBlockOriginal index⟩⟩
      (stagePrograms index 1)}
  {stageCommonLower stageCommonUpper stageCommonBound : Fin stageCount → Rational}
  {stageCommonSources : ∀ index, RefinementProgram.AffineSource Circle.kernel
  ⟨-stageRadii index, stageRadii index⟩ (stageCommonLower index) (stageCommonUpper index) (stageCommonBound index)}
  {stageCommonOriginal : ∀ index, stageCommon index = (stageCommonSources index).program.scale (⟨1 / 2, 0⟩ :
  Canonical)}
  {stageVertex : Type}
  {stagePoint : stageVertex → Canonical}
  {stageStarts stageFinishes : Fin stageCount → stageVertex}
  {stagePointFirstOriginal : ∀ index, stageFirstPoints index = stagePoint (stageStarts index)}
  {stagePointLastOriginal : ∀ index, stageLastPoints index = stagePoint (stageFinishes index)}
  {stageRadialCurves : VectorData RationalCurve stageCount}
  {stageRadialCurvesOriginal : ∀ index,
  stageRadialCurves index = Line.segment (stagePoint (stageStarts index)) (stagePoint (stageFinishes index))}
  {stageRadialWhole : DependentVector fun index : Fin stageCount => Prepared (stageRadialCurves index) 0 1}
  {stageRadialScans : DependentVector fun index : Fin stageCount =>
  Turn.Path.Winding.Comparison (stageRadialWhole.get index).edge 1}
  {stageRadialPartitions : DependentVector fun index : Fin stageCount =>
  AxisPartition 0 1 (Line.Radial.cuts (stagePoint (stageStarts index)) (stagePoint (stageFinishes index)))}
  {stageRadialBanks : DependentVector fun index : Fin stageCount =>
  Line.Radial.CellPrograms (stageRadialCurves index) (stagePoint (stageStarts index)) (stagePoint (stageFinishes
    index)) 1
    (stageRadialPartitions.get index)}
  {stageRadialPhysical : DependentVector fun index : Fin stageCount =>
  DependentVector fun cell : Fin (stageRadialPartitions.get index).count =>
    Prepared (stageRadialCurves index) (Line.Radial.cellAt (stageRadialPartitions.get index) cell).lower
      (Line.Radial.cellAt (stageRadialPartitions.get index) cell).upper}
  {stageRadialPhysicalOriginal : ∀ index cell, (stageRadialPhysical.get index).get cell =
  Line.Radial.CellPrograms.physical (stageRadialBanks.get index) cell}
  {stageRadialPrograms : DependentVector fun index : Fin stageCount =>
  VectorData RefinementProgram (stageRadialPartitions.get index).count}
  {stageRadialProgramsOriginal : ∀ index cell, (stageRadialPrograms.get index) cell =
  Line.Radial.CellPrograms.program (stageRadialBanks.get index) cell}
  {stageChordPrograms : VectorData RefinementProgram stageCount}
  {stageChordProgramsOriginal : ∀ index, stageChordPrograms index = stagePrograms index 1}
  {stageWord : List (Fin stageCount)}
  {stageChordOutput stageRadialOutput : CoherentNamed}
  {stageSourceOutputOriginal : leafOutput = RefinementProgram.outputSum
  (stageWord.map (fun index => stagePrograms index 0))}
  {stageChordOutputOriginal : stageChordOutput = RefinementProgram.outputSum
  (stageWord.map (fun index => stagePrograms index 1))}
  {stageRadialOccurrences : List (Source.Primitive.CellOccurrence stageRadialPartitions)}
  {stageRadialInventory : stageRadialOccurrences =
  Source.Primitive.wordCells stageRadialPartitions stageWord}
  {stageRadialOutputOriginal : stageRadialOutput = RefinementProgram.outputSum
  (stageRadialOccurrences.map (fun occurrence => (stageRadialPrograms.get occurrence.1) occurrence.2))}
  {stageChordHeads : VectorData CoherentNamed stageCount}
  {stageChordHeadsOriginal : ∀ index, stageChordHeads index = (stageChordPrograms index).output}
  {stageRadialHeads : DependentVector fun index : Fin stageCount =>
  VectorData CoherentNamed (stageRadialPartitions.get index).count}
  {stageRadialHeadsOriginal : ∀ index cell,
  (stageRadialHeads.get index) cell = ((stageRadialPrograms.get index) cell).output}
  {stageRadialRows : VectorData (List RefinementProgram) stageCount}
  {stageRadialRowsOriginal : ∀ index, stageRadialRows index =
  List.ofFn (fun cell => (stageRadialPrograms.get index) cell)}
  {stageChordGeometric stageRadialGeometric : GeometricApproximation}
  {stageChordGeometricOriginal : stageChordGeometric =
  RefinementProgram.geometricSum (stageWord.map stageChordPrograms)}
  {stageRadialGeometricOriginal : stageRadialGeometric = RefinementProgram.geometricSum
  (stageRadialOccurrences.map (fun occurrence => (stageRadialPrograms.get occurrence.1) occurrence.2))}
  {stageRadialComparison : RefinementProgram.OutputSumComparison (stageWord.map stageChordPrograms)
      (stageRadialOccurrences.map (fun occurrence => (stageRadialPrograms.get occurrence.1) occurrence.2))}
  {stageRadialComparisonOriginal : stageRadialComparison =
    let stageSegments : Fin stageCount → SegmentOccurrence := fun index =>
      ⟨⟨stageCurves index, stageIntervals index, stagePreparations index, stageImaginary index,
          stagePartials index, stagePartials_original index, stagePivots index, stageTransverses index,
          stagePivotDerivatives index, stageTransverseDerivatives index⟩,
        ⟨⟨stageRadii index, stageFactors index, stageValues index, stageFloors index⟩,
          ⟨stagePivots_original index, stageTransverses_original index, stagePivotDerivatives_original index,
            stageTransverseDerivatives_original index, stageFactors_original index, stageRadiusBounds index⟩⟩,
        ⟨⟨stageCells index, stageFirstPoints index, stageLastPoints index⟩,
          ⟨stageFirstPoints_original index, stageLastPoints_original index, stageDefined index,
            stageChords_original index, stageChordIntervals_original index, stageChordFloors_original index⟩⟩,
        ⟨stagePrograms index, stageCommon index, stageSourceHeads index, stageTargetHeads index,
          stageSourceHeads_original index, stageTargetHeads_original index⟩⟩
    let stageSourceBundles : ∀ index, SegmentOccurrenceSourceBundle (stageSegments index).charts
        (stageSegments index).laws (stageSegments index).endpoints (stageSegments index).programs := fun index =>
      ⟨⟨stageRaw index, stageRawOriginal index, stageLower index, stageUpper index, stageNumeratorBound index,
          stageSources index, stageSourceProgramsOriginal index⟩,
        ⟨stageChords index, stageChordPivots index, stageChordPivotsOriginal index, stageChordMinimum index,
          stageChordMinimumOriginal index,
          ⟨stageChordCeiling index, stageChordCeilingOriginal index, stageChordExpressions index,
            stageChordExpressionsOriginal index, stageChordNumeratorBound index,
            stageChordNumeratorBoundOriginal index⟩,
          ⟨⟨stageChordReciprocal index, stageChordScaled index, stageChordResidual index, stageChordBlock index⟩,
            ⟨stageChordReciprocalOriginal index, stageChordScaledOriginal index, stageChordResidualOriginal index,
              stageChordBlockOriginal index⟩⟩,
          stageChordConstructorOriginal index⟩,
        ⟨stageCommonLower index, stageCommonUpper index, stageCommonBound index, stageCommonSources index,
          stageCommonOriginal index⟩⟩
    let stageVertices : RadialWordVertices (Vertex := stageVertex) stageSegments :=
      ⟨⟨stagePoint, stageStarts, stageFinishes, stageRadialCurves, stageRadialWhole, stageChordPrograms⟩,
        ⟨stagePointFirstOriginal, stagePointLastOriginal, stageRadialCurvesOriginal, stageChordProgramsOriginal⟩⟩
    let stageRadialBank : RadialCellBank stagePoint stageStarts stageFinishes stageRadialCurves :=
      ⟨stageRadialPartitions, stageRadialBanks, stageRadialPhysical, stageRadialPhysicalOriginal,
        stageRadialPrograms, stageRadialProgramsOriginal⟩
    partition_word_compare stageRadialCurves
      (fun index => Line.Radial.cuts (stagePoint (stageStarts index)) (stagePoint (stageFinishes index)))
      stageRadialPartitions (fun index => Line.Radial.cellAt (stageRadialPartitions.get index)) (fun _ _ => rfl)
      stageRadialWhole stageRadialPhysical stageChordPrograms stageRadialPrograms 1
      (canonicalChordAdmissions stageSegments stageSourceBundles stageVertices)
      (canonicalCellAdmissions stageRadialBank) stageRadialRows stageRadialRowsOriginal stageWord
      stageRadialOccurrences (stageRadialInventory.trans (Source.Primitive.wordCells_eq _ _))
      stageChordHeads stageChordHeadsOriginal stageRadialHeads stageRadialHeadsOriginal
      stageChordOutput stageRadialOutput stageChordGeometric stageRadialGeometric
      (canonicalChordOutputOriginal stageSegments stageVertices stageRadialBank
        ⟨stageWord, leafOutput, stageChordOutput, stageRadialOutput, stageSourceOutputOriginal,
          stageChordOutputOriginal, stageRadialOccurrences, stageRadialInventory, stageRadialOutputOriginal⟩)
      stageRadialOutputOriginal stageChordGeometricOriginal stageRadialGeometricOriginal}
  {stageSourceComparison : RefinementProgram.OutputSumComparison
  (stageWord.map (fun index => stagePrograms index 0)) (stageWord.map (fun index => stagePrograms index 1))}
  {stageSourceGeometric : GeometricApproximation}
  {stageSourceGeometricOriginal : stageSourceGeometric = RefinementProgram.geometricSum
  (stageWord.map (fun index => stagePrograms index 0))}
  {stageSourceChordGeometricOriginal : stageChordGeometric = RefinementProgram.geometricSum
  (stageWord.map (fun index => stagePrograms index 1))}
  (stageSourceComparisonOriginal : stageSourceComparison =
    segment_word_compare_ofSourcesAndWholeObservations
      (fun index =>
        ⟨⟨stageCurves index, stageIntervals index, stagePreparations index, stageImaginary index,
            stagePartials index, stagePartials_original index, stagePivots index, stageTransverses index,
            stagePivotDerivatives index, stageTransverseDerivatives index⟩,
          ⟨⟨stageRadii index, stageFactors index, stageValues index, stageFloors index⟩,
            ⟨stagePivots_original index, stageTransverses_original index, stagePivotDerivatives_original index,
              stageTransverseDerivatives_original index, stageFactors_original index, stageRadiusBounds index⟩⟩,
          ⟨⟨stageCells index, stageFirstPoints index, stageLastPoints index⟩,
            ⟨stageFirstPoints_original index, stageLastPoints_original index, stageDefined index,
              stageChords_original index, stageChordIntervals_original index, stageChordFloors_original index⟩⟩,
          ⟨stagePrograms index, stageCommon index, stageSourceHeads index, stageTargetHeads index,
            stageSourceHeads_original index, stageTargetHeads_original index⟩⟩)
      (fun index => ⟨stageSourcePivots_original index, stageSourceTransverses_original index,
        stageSourceFloors_original index⟩)
      (fun index =>
        ⟨⟨stageRaw index, stageRawOriginal index, stageLower index, stageUpper index, stageNumeratorBound index,
            stageSources index, stageSourceProgramsOriginal index⟩,
          ⟨stageChords index, stageChordPivots index, stageChordPivotsOriginal index, stageChordMinimum index,
            stageChordMinimumOriginal index,
            ⟨stageChordCeiling index, stageChordCeilingOriginal index, stageChordExpressions index,
              stageChordExpressionsOriginal index, stageChordNumeratorBound index,
              stageChordNumeratorBoundOriginal index⟩,
            ⟨⟨stageChordReciprocal index, stageChordScaled index, stageChordResidual index, stageChordBlock index⟩,
              ⟨stageChordReciprocalOriginal index, stageChordScaledOriginal index, stageChordResidualOriginal index,
                stageChordBlockOriginal index⟩⟩,
            stageChordConstructorOriginal index⟩,
          ⟨stageCommonLower index, stageCommonUpper index, stageCommonBound index, stageCommonSources index,
            stageCommonOriginal index⟩⟩)
      stageWord leafOutput stageChordOutput stageSourceOutputOriginal stageChordOutputOriginal
      stageSourceGeometric stageChordGeometric stageSourceGeometricOriginal
      stageSourceChordGeometricOriginal)
  {stageSourceFields : stageSourceComparison.first = leafOutput ∧
  stageSourceComparison.last = stageChordOutput}
  {stageSourceController : Equivalence.NamedEquivalent leafOutput.name stageChordOutput.name}
  (stageSourceControllerOriginal : stageSourceController = stageSourceComparison.onOutputs
  leafOutput stageChordOutput stageSourceFields.1 stageSourceFields.2)
  {stageRadialFields : stageRadialComparison.first = stageChordOutput ∧
  stageRadialComparison.last = stageRadialOutput}
  {stageRadialController : Equivalence.NamedEquivalent stageChordOutput.name stageRadialOutput.name}
  (stageRadialControllerOriginal : stageRadialController = stageRadialComparison.onOutputs
  stageChordOutput stageRadialOutput stageRadialFields.1 stageRadialFields.2)

  {canonicalChords : Turning.Prepared.CoverSources.Chords bank}
  {canonicalWhole : Turn.Path.Winding.Comparison prepared.edge 1}
  {canonicalIntervalOriginal : canonicalWhole.interval = interval}
  {canonicalCoverOriginal : cover = Eq.ndrec (motive := fun span => Turn.Path.Cover prepared.edge span)
  canonicalWhole.traversal.cover canonicalIntervalOriginal}
  {canonicalDomain : ∀ index : Fin leaves.length, ∀ time,
  (leaves[index.val]'index.isLt).1.Contains time → curve.denominatorAt time ≠ 0}
  {canonicalFirstPoint canonicalLastPoint : Canonical}
  {canonicalFirstPointOriginal : canonicalFirstPoint = canonicalChords.points 0}
  {canonicalLastPointOriginal : canonicalLastPoint = canonicalChords.points (Fin.last
  canonicalChords.word.length)}
  {canonicalFirstDefined : curve.denominatorAt canonicalWhole.interval.lower ≠ 0}
  {canonicalLastDefined : curve.denominatorAt canonicalWhole.interval.upper ≠ 0}
  {canonicalPartitions : DependentVector fun index : Fin leaves.length =>
  AxisPartition 0 1 (Line.Radial.cuts (canonicalChords.first index) (canonicalChords.last index))}
  {canonicalRadial : DependentVector fun index : Fin leaves.length =>
  CellPrograms (canonicalChords.curves index) (canonicalChords.first index) (canonicalChords.last index) 1
    (canonicalPartitions.get index)}
  {canonicalMatrices canonicalRestricted : DependentVector fun index : Fin leaves.length =>
  VectorData (Matrix2 Rational) (canonicalPartitions.get index).count}
  {canonicalMinimum : DependentVector fun index : Fin leaves.length => VectorData Rational
  (canonicalPartitions.get index).count}
  {canonicalMatrixOriginal : ∀ index, canonicalMatrices.get index = CellPrograms.matrices (canonicalRadial.get
  index)}
  {canonicalRestrictedOriginal : ∀ index,
  canonicalRestricted.get index = CellPrograms.restrictions (canonicalRadial.get index)}
  {canonicalMinimumOriginal : ∀ index, canonicalMinimum.get index = CellPrograms.minima (canonicalRadial.get
  index)}
  {canonicalPhysicalRows : DependentVector fun index : Fin leaves.length =>
  DependentVector fun cell : Fin (canonicalPartitions.get index).count =>
    Prepared (canonicalChords.curves index) (Line.Radial.cellAt (canonicalPartitions.get index) cell).lower
      (Line.Radial.cellAt (canonicalPartitions.get index) cell).upper}
  {canonicalPhysicalOriginal : ∀ index,
  canonicalPhysicalRows.get index = CellPrograms.physicals (canonicalRadial.get index)}
  {canonicalProjectedRows : DependentVector fun index : Fin leaves.length =>
  DependentVector fun cell : Fin (canonicalPartitions.get index).count =>
    Prepared (Line.Radial.project (canonicalChords.curves index) ((canonicalMatrices.get index) cell))
      (Line.Radial.cellAt (canonicalPartitions.get index) cell).lower (Line.Radial.cellAt (canonicalPartitions.get
        index) cell).upper}
  {canonicalPrograms : DependentVector fun index : Fin leaves.length =>
  VectorData RefinementProgram (canonicalPartitions.get index).count}
  {canonicalProgramsOriginal : ∀ index, canonicalPrograms.get index = CellPrograms.programs
  (canonicalRadial.get index)}
  {canonicalWord : List (Fin leaves.length)}
  {canonicalWordOriginal : canonicalWord = canonicalChords.positions}
  {canonicalSource : Source 1}
  {canonicalPeriod : CertifiedProgram.Program periodOperations}
  {canonicalPeriodOriginal : canonicalPeriod = canonicalSource.periodProgram}
  {canonicalOccurrences : List (Primitive.CellOccurrence (point := fun point : Canonical => point)
  (starts := canonicalChords.first) (finishes := canonicalChords.last) canonicalPartitions)}
  {canonicalOccurrencesOriginal : canonicalOccurrences = Primitive.wordCells (point := fun point : Canonical =>
  point)
  (starts := canonicalChords.first) (finishes := canonicalChords.last) canonicalPartitions canonicalWord}
  {canonicalGeometricOriginal : stageRadialGeometric = RefinementProgram.geometricSum
  (canonicalOccurrences.map (fun occurrence => (canonicalPrograms.get occurrence.1) occurrence.2))}
  {canonicalInitial : Endpoint.Prefix canonicalSource canonicalWhole.traversal.initial.direction}
  {canonicalTerminal : Endpoint.Prefix canonicalSource canonicalWhole.traversal.terminal.direction}
  {canonicalFirstRaw canonicalLastRaw canonicalPeriodFold canonicalFirstFold canonicalLastFold : CoherentNamed
  × GeometricApproximation}
  {canonicalFirstRawOriginal : canonicalFirstRaw.2 = RefinementProgram.geometricSum
  ((Endpoint.occurrences canonicalInitial.quadrant).map (Endpoint.program canonicalSource canonicalInitial.program))}
  {canonicalLastRawOriginal : canonicalLastRaw.2 = RefinementProgram.geometricSum
  ((Endpoint.occurrences canonicalTerminal.quadrant).map (Endpoint.program canonicalSource
    canonicalTerminal.program))}
  {canonicalPeriodGeometricOriginal : canonicalPeriodFold.2 = RefinementProgram.geometricSum
  canonicalSource.word}
  {canonicalFirstFoldOriginal : canonicalFirstFold = Endpoint.ofFolds canonicalInitial.quadrant
  canonicalInitial.time canonicalFirstRaw canonicalPeriodFold}
  {canonicalLastFoldOriginal : canonicalLastFold = Endpoint.ofFolds canonicalTerminal.quadrant
  canonicalTerminal.time canonicalLastRaw canonicalPeriodFold}
  {canonicalHeads : Primitive.CellOccurrence (point := fun point : Canonical => point)
  (starts := canonicalChords.first) (finishes := canonicalChords.last) canonicalPartitions → CoherentNamed}
  {canonicalHeadsOriginal : ∀ occurrence, canonicalHeads occurrence = ((canonicalPrograms.get occurrence.1)
  occurrence.2).output}
  {canonicalQuarters : VectorData CoherentNamed 4}
  {canonicalQuartersOriginal : ∀ index, canonicalQuarters index = (canonicalSource.programs index).output}
  {canonicalInitialOutput canonicalTerminalOutput : CoherentNamed}
  {canonicalInitialOutputOriginal : canonicalInitialOutput = canonicalInitial.program.output}
  {canonicalTerminalOutputOriginal : canonicalTerminalOutput = canonicalTerminal.program.output}
  {canonicalSourceOutputOriginal : stageRadialOutput = RefinementProgram.outputSum
  (canonicalOccurrences.map (fun occurrence => (canonicalPrograms.get occurrence.1) occurrence.2))}
  {canonicalFirstRawOutput : canonicalFirstRaw.1 = RefinementProgram.outputSum
  ((Endpoint.occurrences canonicalInitial.quadrant).map (Endpoint.program canonicalSource canonicalInitial.program))}
  {canonicalLastRawOutput : canonicalLastRaw.1 = RefinementProgram.outputSum
  ((Endpoint.occurrences canonicalTerminal.quadrant).map (Endpoint.program canonicalSource
    canonicalTerminal.program))}
  {canonicalPeriodOutputOriginal : canonicalPeriodFold.1 = RefinementProgram.outputSum canonicalSource.word}
  {canonicalController : NamedEquivalent stageRadialOutput.name
      (CoherentNamed.add (Additive.subtractName canonicalLastFold.1 canonicalFirstFold.1)
        (CoherentNamed.mul (CoherentNamed.Coherence.exact
          (Primitive.wordCrossings canonicalChords.comparisons canonicalWord : Canonical))
            canonicalPeriodFold.1)).name}
  {canonicalControllerOriginal : canonicalController =
    let canonicalRadialBank : Chords.ChordsRadialBank canonicalChords :=
      ⟨⟨canonicalPartitions, canonicalRadial, canonicalMatrices, canonicalRestricted, canonicalMinimum,
          canonicalMatrixOriginal, canonicalRestrictedOriginal, canonicalMinimumOriginal⟩,
        ⟨canonicalPhysicalRows, canonicalPhysicalOriginal, canonicalProjectedRows, canonicalPrograms,
          canonicalProgramsOriginal⟩⟩
    Primitive.word_output_equivalent_of_prefixes
      canonicalSource canonicalPeriod canonicalPeriodOriginal
      (fun point : Canonical => point) canonicalChords.first canonicalChords.last canonicalChords.curves
      canonicalChords.curves_original canonicalChords.preparations canonicalChords.comparisons
      canonicalPartitions canonicalMatrices canonicalRestricted canonicalMinimum
      (Chords.saved_matrices canonicalChords canonicalRadialBank)
      (Chords.saved_restricted canonicalChords canonicalRadialBank)
      (Chords.saved_minimum canonicalChords canonicalRadialBank)
      canonicalPhysicalRows canonicalProjectedRows canonicalPrograms
      (Chords.saved_admitted canonicalChords canonicalRadialBank)
      (Chords.saved_path canonicalChords canonicalFirstPoint canonicalLastPoint canonicalFirstPointOriginal
        canonicalLastPointOriginal canonicalWord canonicalWordOriginal)
      canonicalOccurrences canonicalOccurrencesOriginal stageRadialGeometric canonicalGeometricOriginal
      canonicalWhole.traversal.initial.direction canonicalWhole.traversal.terminal.direction
      canonicalInitial canonicalTerminal
      (Chords.first_nonzero canonicalChords canonicalWhole canonicalIntervalOriginal canonicalFirstPoint
        canonicalFirstPointOriginal canonicalFirstDefined)
      (Chords.last_nonzero canonicalChords canonicalWhole canonicalIntervalOriginal canonicalLastPoint
        canonicalLastPointOriginal canonicalLastDefined)
      (Chords.first_phase canonicalChords canonicalWhole canonicalIntervalOriginal canonicalFirstPoint
        canonicalFirstPointOriginal canonicalFirstDefined)
      (Chords.last_phase canonicalChords canonicalWhole canonicalIntervalOriginal canonicalLastPoint
        canonicalLastPointOriginal canonicalLastDefined)
      canonicalFirstRaw canonicalLastRaw canonicalPeriodFold canonicalFirstFold canonicalLastFold
      canonicalFirstRawOriginal canonicalLastRawOriginal canonicalPeriodGeometricOriginal
      canonicalFirstFoldOriginal canonicalLastFoldOriginal canonicalHeads canonicalHeadsOriginal
      canonicalQuarters canonicalQuartersOriginal canonicalInitialOutput canonicalTerminalOutput
      canonicalInitialOutputOriginal canonicalTerminalOutputOriginal stageRadialOutput
      canonicalSourceOutputOriginal canonicalFirstRawOutput canonicalLastRawOutput
      canonicalPeriodOutputOriginal}
  {canonicalReading : CoherentNamed}
  {canonicalReadingOriginal : canonicalReading =
  (CoherentNamed.add (Additive.subtractName canonicalLastFold.1 canonicalFirstFold.1)
    (CoherentNamed.mul (CoherentNamed.Coherence.exact
      (canonicalWhole.traversal.crossings : Canonical)) canonicalPeriodFold.1))}
  {canonicalScanner : Equivalence.NamedEquivalent stageRadialOutput.name canonicalReading.name}
  (canonicalScannerOriginal : canonicalScanner = Eq.mp
    (congrArg (fun target : CoherentNamed => Equivalence.NamedEquivalent stageRadialOutput.name target.name)
      canonicalReadingOriginal.symm)
    (Chords.output_equivalent_ofPrefixComparison canonicalChords
      ⟨canonicalWhole, canonicalIntervalOriginal, canonicalCoverOriginal, canonicalDomain⟩
      ⟨canonicalFirstPoint, canonicalLastPoint, canonicalFirstPointOriginal, canonicalLastPointOriginal,
        canonicalFirstDefined, canonicalLastDefined⟩
      ⟨⟨canonicalPartitions, canonicalRadial, canonicalMatrices, canonicalRestricted, canonicalMinimum,
          canonicalMatrixOriginal, canonicalRestrictedOriginal, canonicalMinimumOriginal⟩,
        ⟨canonicalPhysicalRows, canonicalPhysicalOriginal, canonicalProjectedRows, canonicalPrograms,
          canonicalProgramsOriginal⟩⟩
      ⟨⟨⟨canonicalWord, canonicalSource, canonicalPeriod, canonicalOccurrences, stageRadialGeometric,
            canonicalInitial, canonicalTerminal⟩,
          ⟨canonicalWordOriginal, canonicalPeriodOriginal, canonicalOccurrencesOriginal,
            canonicalGeometricOriginal⟩⟩,
        ⟨⟨canonicalFirstRaw, canonicalLastRaw, canonicalPeriodFold, canonicalFirstFold, canonicalLastFold⟩,
          ⟨canonicalFirstRawOriginal, canonicalLastRawOriginal, canonicalPeriodGeometricOriginal,
            canonicalFirstFoldOriginal, canonicalLastFoldOriginal⟩⟩,
        ⟨⟨canonicalHeads, canonicalQuarters, canonicalInitialOutput, canonicalTerminalOutput⟩,
          ⟨canonicalHeadsOriginal, canonicalQuartersOriginal, canonicalInitialOutputOriginal,
            canonicalTerminalOutputOriginal⟩⟩,
        ⟨stageRadialOutput, canonicalSourceOutputOriginal, canonicalFirstRawOutput, canonicalLastRawOutput,
          canonicalPeriodOutputOriginal⟩,
        canonicalController, canonicalControllerOriginal⟩))

  {coveredPair :
  Equivalence.NamedEquivalent integral.output.name (PeriodMatrix.geometricNamed sourceGeometric).name ×
    Equivalence.NamedEquivalent (PeriodMatrix.geometricNamed projected).name leafOutput.name}
  (coveredPairOriginal : coveredPair =
  imaginary_cover_outputs_ofObservations sourceMeaningOriginal coverComparisonOriginal)
  {wholeProjected : Equivalence.NamedEquivalent
  (PeriodMatrix.geometricNamed projected).name stageRadialOutput.name}
  (wholeProjectedOriginal : wholeProjected =
  (coveredPair.2.trans stageSourceController).trans stageRadialController)

  {radiusConjugated : Differential curve.conjugate}
  {radiusRadius : Differential curve.normSq}
  {radiusNumerator radiusDenominator radiusNumeratorDerivative radiusDenominatorDerivative :
  DensePolynomial Rational}
  {radiusNumeratorOriginal : radiusNumerator = Components.realPart curve.normSq.numerator}
  {radiusDenominatorOriginal : radiusDenominator = Components.realPart curve.normSq.denominator}
  {radiusNumeratorDerivativeOriginal : radiusNumeratorDerivative = Dense.Derivative.derivative radiusNumerator}
  {radiusDenominatorDerivativeOriginal : radiusDenominatorDerivative = Dense.Derivative.derivative
  radiusDenominator}
  {radiusLowerValue radiusUpperValue radiusFactor : Rational}
  {radiusOrdered : radiusLowerValue < radiusUpperValue}
  {radiusFactorOriginal : radiusFactor = 1 / (radiusUpperValue - radiusLowerValue)}
  {radiusExpression : RationalPolynomial}
  {radiusReferenceLower radiusReferenceUpper radiusReferenceBound : Rational}
  {radiusReferenceBounds : RefinementProgram.RationalBounds radiusExpression radiusReferenceLower
  radiusReferenceUpper radiusReferenceBound}
  {radiusReference : RefinementProgram}
  {radiusReferenceOriginal : radiusReference = RefinementProgram.ofRational radiusExpression
      radiusReferenceLower radiusReferenceUpper radiusReferenceBound radiusReferenceBounds}
  {radiusKernel : ∀ time, 0 ≤ time → time ≤ 1 → radiusExpression.eval (Gaussian.Cast.Path.ofCoordinate time) =
      (⟨(radiusUpperValue - radiusLowerValue) / (radiusLowerValue + (radiusUpperValue - radiusLowerValue) *
        time), 0⟩ : Canonical)}
  {radiusSingletons : ∀ index : Fin targets.length, ∀ stage, ∃ model,
      ((Cell.Oriented.primitive (word.step index)).program.model stage).cells = [model]}
  {radiusInside : ∀ index : Fin targets.length, ∀ time, 0 ≤ time → time ≤ 1 →
      0 ≤ Cell.Oriented.radiusValue radiusNumerator radiusDenominator radiusLowerValue radiusFactor (word.step
        index) time ∧
        Cell.Oriented.radiusValue radiusNumerator radiusDenominator radiusLowerValue radiusFactor (word.step
          index) time ≤ 1}
  {radiusTangentBound radiusDisplacementBound radiusRemainderBound : Fin targets.length → Rational}
  {radiusTangent_le : ∀ index : Fin targets.length, ∀ time, 0 ≤ time → time ≤ 1 →
      Cell.Oriented.radiusTangent radiusNumerator radiusDenominator radiusNumeratorDerivative
        radiusDenominatorDerivative radiusFactor
        (word.step index) time ^ 2 ≤ radiusTangentBound index}
  {radiusDisplacement : ∀ index : Fin targets.length, ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      (Cell.Oriented.radiusValue radiusNumerator radiusDenominator radiusLowerValue radiusFactor (word.step index) x -
        Cell.Oriented.radiusValue radiusNumerator radiusDenominator radiusLowerValue radiusFactor (word.step
          index) y) ^ 2 ≤
          radiusDisplacementBound index * (x - y) ^ 2}
  {radiusRemainder : ∀ index : Fin targets.length, ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      (Cell.Oriented.radiusValue radiusNumerator radiusDenominator radiusLowerValue radiusFactor (word.step index) x -
        Cell.Oriented.radiusValue radiusNumerator radiusDenominator radiusLowerValue radiusFactor (word.step
          index) y -
          Cell.Oriented.radiusTangent radiusNumerator radiusDenominator radiusNumeratorDerivative
            radiusDenominatorDerivative radiusFactor
            (word.step index) y * (x - y)) ^ 2 ≤ radiusRemainderBound index * (x - y) ^ 4}
  {radiusEndpointInterval : Partition.Interval}
  {radiusEndpointFirst : radiusEndpointInterval.start =
      Quotient.normalize radiusNumerator radiusDenominator Primitive.unitInterval (-radiusLowerValue)
        radiusFactor first.time}
  {radiusEndpointLast : radiusEndpointInterval.finish =
      Quotient.normalize radiusNumerator radiusDenominator Primitive.unitInterval (-radiusLowerValue)
        radiusFactor (Word.Oriented.terminal word).time}
  {radiusEndpointInside : ∀ time, 0 ≤ time → time ≤ 1 →
      0 ≤ Partition.Affine.sourceParameter radiusEndpointInterval time ∧
        Partition.Affine.sourceParameter radiusEndpointInterval time ≤ 1}
  {radiusEndpointLower radiusEndpointUpper radiusEndpointBound : Rational}
  {radiusEndpointSource : RefinementProgram.AffineSource radiusExpression radiusEndpointInterval
      radiusEndpointLower radiusEndpointUpper radiusEndpointBound}
  {radiusReferenceCell : Nat → CellModel}
  {radiusReferenceCellOriginal : ∀ stage, (radiusReference.model stage).cells = [radiusReferenceCell stage]}
  {radiusActual : ∀ stage, DensePrimitive (Primitive.displacedPolynomial (radiusReferenceCell stage))
  Primitive.unitBox}
  {radiusActualOriginal : ∀ stage, radiusActual stage =
      DensePrimitive.ofPolynomial (Primitive.displacedPolynomial (radiusReferenceCell stage)) Primitive.unitBox}
  {radiusEndpointGeometric radiusTrace : GeometricApproximation}
  {radiusEndpointOutput : CoherentNamed}
  {radiusEndpointOriginal : radiusEndpointGeometric = radiusEndpointSource.program.geometric}
  {radiusEndpointOutputOriginal : radiusEndpointOutput = radiusEndpointSource.program.output}
  {radiusEndpointComparison : Equivalence.NamedEquivalent radiusEndpointOutput.name
      (PeriodMatrix.geometricNamed radiusEndpointGeometric).name}
  {radiusEndpointComparisonOriginal : radiusEndpointComparison =
  Comparison.output_equivalent_geometric_ofObservations
      radiusEndpointSource.program radiusEndpointOutput radiusEndpointGeometric radiusEndpointOutputOriginal
        radiusEndpointOriginal}
  {radiusTraceOriginal : radiusTrace = sourceGeometric.add sourceGeometric.conj}
  {radiusPayment : Rational}
  {radiusPaymentOriginal : radiusPayment = (word.positions.length : Rational) * Squares.coordinateSum
      (word.positions.map (fun index => 4 * (radiusTangentBound index * radiusReference.errorScale +
        4 * (Cell.Oriented.primitive (word.step index)).program.errorScale)))}
  {radiusRadiusCompared :
    Equivalence.NamedEquivalent integral.output.name (PeriodMatrix.geometricNamed sourceGeometric).name ×
      Equivalence.NamedEquivalent (PeriodMatrix.geometricNamed radiusTrace).name radiusEndpointOutput.name}
  {radiusRadiusComparedOriginal : radiusRadiusCompared =
      radius_interval_outputs_ofObservations word radiusConjugated radiusRadius radiusNumerator radiusDenominator
      radiusNumeratorDerivative radiusDenominatorDerivative radiusNumeratorOriginal radiusDenominatorOriginal
      radiusNumeratorDerivativeOriginal radiusDenominatorDerivativeOriginal radiusLowerValue radiusUpperValue
        radiusFactor radiusOrdered radiusFactorOriginal
      radiusExpression radiusReferenceLower radiusReferenceUpper radiusReferenceBound radiusReferenceBounds
        radiusReference radiusReferenceOriginal radiusKernel
      radiusSingletons radiusInside radiusTangentBound radiusDisplacementBound radiusRemainderBound
        radiusTangent_le radiusDisplacement radiusRemainder
      radiusEndpointInterval radiusEndpointFirst radiusEndpointLast radiusEndpointInside radiusEndpointLower
        radiusEndpointUpper radiusEndpointBound
    radiusEndpointSource
      radiusReferenceCell radiusReferenceCellOriginal radiusActual radiusActualOriginal path pathOriginal integral
      sourceGeometric radiusEndpointGeometric radiusTrace radiusEndpointOutput sourceOriginal sourceComparison
        comparisonOriginal
      radiusEndpointOriginal radiusEndpointOutputOriginal radiusEndpointComparison
        radiusEndpointComparisonOriginal radiusTraceOriginal
      radiusPayment radiusPaymentOriginal}
  {radiusReferenceCoefficient : radiusExpression = intervalCoefficient radiusLowerValue radiusUpperValue}
  {radiusFirstNorm radiusLastNorm : Rational}
  {radiusFirstNormOriginal : radiusFirstNorm = Gaussian.Norm.Basic.normSq (curve.point first.time)}
  {radiusLastNormOriginal : radiusLastNorm = Gaussian.Norm.Basic.normSq (curve.point
  (Word.Oriented.terminal word).time)}
  {radiusFirstDefined : curve.denominatorAt first.time ≠ 0}
  {radiusLastDefined : curve.denominatorAt (Word.Oriented.terminal word).time ≠ 0}
  {radiusFirstPositive : 0 < radiusFirstNorm}
  {radiusLastPositive : 0 < radiusLastNorm}
  {radiusPhysical : IntervalSource.Observed radiusFirstNorm radiusLastNorm radiusFirstPositive
  radiusLastPositive}
  {radiusTraceOutput radiusDifference : CoherentNamed}
  {radiusTraceOutputOriginal : radiusTraceOutput = PeriodMatrix.geometricNamed radiusTrace}
  {radiusDifferenceOriginal : radiusDifference = CoherentNamed.add
      (Positive.Coherent.positiveLog (Named.exact (coordinate radiusLastNorm)) (PositiveReal.exact radiusLastNorm
        radiusLastPositive))
      (CoherentNamed.neg (Positive.Coherent.positiveLog
        (Named.exact (coordinate radiusFirstNorm)) (PositiveReal.exact radiusFirstNorm radiusFirstPositive)))}
  {radiusPhysicalCompared : NamedEquivalent (IntervalSource.Observed.output radiusPhysical).name
  radiusDifference.name}
  {radiusPhysicalComparedOriginal : HEq radiusPhysicalCompared
      (IntervalSource.Observed.positive_interval_output_equivalent
        unitCalibration unitPeriodName unitPeriodOriginal unitRow unitRowOriginal
        radiusFirstNorm radiusLastNorm radiusFirstPositive radiusLastPositive radiusPhysical)}
  {radiusEndpointCompared : NamedEquivalent radiusEndpointOutput.name radiusDifference.name}
  {radiusEndpointComparedOriginal : HEq radiusEndpointCompared
      (radius_positive_endpoint_ofObservations
        (unitCalibration := unitCalibration) (unitPeriodName := unitPeriodName)
        (unitPeriodOriginal := unitPeriodOriginal) (unitRow := unitRow) (unitRowOriginal := unitRowOriginal)
        word radiusNumerator radiusDenominator radiusNumeratorOriginal radiusDenominatorOriginal radiusLowerValue
          radiusUpperValue radiusFactor radiusOrdered
        radiusFactorOriginal radiusExpression radiusReferenceLower radiusReferenceUpper radiusReferenceBound
          radiusReferenceBounds radiusReferenceCoefficient
        radiusEndpointInterval radiusEndpointFirst radiusEndpointLast radiusEndpointInside radiusEndpointLower
          radiusEndpointUpper radiusEndpointBound
      radiusEndpointSource
        radiusEndpointGeometric radiusEndpointOutput radiusEndpointOriginal radiusEndpointOutputOriginal
          radiusEndpointComparison
      radiusEndpointComparisonOriginal
        radiusFirstNorm radiusLastNorm radiusFirstNormOriginal radiusLastNormOriginal radiusFirstDefined
          radiusLastDefined radiusFirstPositive radiusLastPositive
        radiusPhysical radiusDifference radiusDifferenceOriginal radiusPhysicalCompared
          radiusPhysicalComparedOriginal)}

  {radiusPair :
  Equivalence.NamedEquivalent integral.output.name (PeriodMatrix.geometricNamed sourceGeometric).name ×
    Equivalence.NamedEquivalent radiusTraceOutput.name radiusDifference.name}
  (radiusPairOriginal : radiusPair = radius_trace_outputs_ofObservations
    (unit := unit)
    (unitUnitHead := unitUnitHead)
    (unitUnitView := unitUnitView)
    (unitUnitOriginal := unitUnitOriginal)
    (unitUnitViewOriginal := unitUnitViewOriginal)
    (unitUnitCompared := unitUnitCompared)
    (unitUnitComparedOriginal := unitUnitComparedOriginal)
    (unitCalibrationContext := unitCalibrationContext)
    (unitCalibration := unitCalibration)
    (unitPeriodName := unitPeriodName)
    (unitPeriodOriginal := unitPeriodOriginal)
    (unitRow := unitRow)
    (unitRowOriginal := unitRowOriginal) word radiusConjugated radiusRadius radiusNumerator radiusDenominator
    radiusNumeratorDerivative radiusDenominatorDerivative radiusNumeratorOriginal radiusDenominatorOriginal
    radiusNumeratorDerivativeOriginal radiusDenominatorDerivativeOriginal radiusLowerValue radiusUpperValue
    radiusFactor radiusOrdered radiusFactorOriginal radiusExpression radiusReferenceLower radiusReferenceUpper
    radiusReferenceBound radiusReferenceBounds radiusReference radiusReferenceOriginal radiusKernel
    radiusSingletons radiusInside radiusTangentBound radiusDisplacementBound radiusRemainderBound
    radiusTangent_le radiusDisplacement radiusRemainder radiusEndpointInterval radiusEndpointFirst
    radiusEndpointLast radiusEndpointInside radiusEndpointLower radiusEndpointUpper radiusEndpointBound
    radiusEndpointSource radiusReferenceCell radiusReferenceCellOriginal radiusActual radiusActualOriginal path
    pathOriginal integral sourceGeometric radiusEndpointGeometric radiusTrace radiusEndpointOutput
    sourceOriginal sourceComparison comparisonOriginal radiusEndpointOriginal radiusEndpointOutputOriginal
    radiusEndpointComparison radiusEndpointComparisonOriginal radiusTraceOriginal radiusPayment
    radiusPaymentOriginal radiusRadiusCompared radiusRadiusComparedOriginal radiusReferenceCoefficient
    radiusFirstNorm radiusLastNorm radiusFirstNormOriginal radiusLastNormOriginal radiusFirstDefined
    radiusLastDefined radiusFirstPositive radiusLastPositive radiusPhysical radiusTraceOutput radiusDifference
    radiusTraceOutputOriginal radiusDifferenceOriginal radiusPhysicalCompared radiusPhysicalComparedOriginal
    radiusEndpointCompared radiusEndpointComparedOriginal)
  {angularCompared : Equivalence.NamedEquivalent
  (PeriodMatrix.geometricNamed projected).name canonicalReading.name}
  (angularComparedOriginal : angularCompared = imaginary_canonical_output_ofObservations
      (sourceMeaning := sourceMeaning) (coverComparison := coverComparison) (coveredPair := coveredPair)
      (stageSourceComparison := stageSourceComparison) (stageRadialComparison := stageRadialComparison)
      (stageSourceController := stageSourceController) (stageRadialController := stageRadialController)
      (wholeProjected := wholeProjected) (canonicalScanner := canonicalScanner)
      (canonicalReading := canonicalReading) (canonicalReadingOriginal := canonicalReadingOriginal)
      (stageRadialFields := stageRadialFields)
      (stageSourceFields := stageSourceFields)
      (stageRadialInventory := stageRadialInventory)
      (stageChordProgramsOriginal := stageChordProgramsOriginal)
      (stageRadialProgramsOriginal := stageRadialProgramsOriginal)
      (stageRadialPhysicalOriginal := stageRadialPhysicalOriginal)
      (stageRadialBanks := stageRadialBanks)
      (stageRadialCurvesOriginal := stageRadialCurvesOriginal)
      (stagePointLastOriginal := stagePointLastOriginal)
      (stagePointFirstOriginal := stagePointFirstOriginal)
      (stageSourcePivots_original := stageSourcePivots_original)
      (stageSourceTransverses_original := stageSourceTransverses_original)
      (stageSourceFloors_original := stageSourceFloors_original)
      (sourceMeaningOriginal := sourceMeaningOriginal) (coverComparisonOriginal := coverComparisonOriginal)
      (stageSourceComparisonOriginal := stageSourceComparisonOriginal)
      (stageRadialComparisonOriginal := stageRadialComparisonOriginal)
      (stageSourceControllerOriginal := stageSourceControllerOriginal)
      (stageRadialControllerOriginal := stageRadialControllerOriginal)
      (canonicalScannerOriginal := canonicalScannerOriginal)
      (coveredPairOriginal := coveredPairOriginal) (wholeProjectedOriginal := wholeProjectedOriginal))
  {firstName lastName period firstPotential lastPotential reading : CoherentNamed}
  (firstNameOriginal : firstName = Positive.Coherent.positiveLog
  (Named.exact (coordinate radiusFirstNorm)) (PositiveReal.exact radiusFirstNorm radiusFirstPositive))
  (lastNameOriginal : lastName = Positive.Coherent.positiveLog
  (Named.exact (coordinate radiusLastNorm)) (PositiveReal.exact radiusLastNorm radiusLastPositive))
  (periodOriginal : period = CoherentNamed.mul
  (CoherentNamed.Coherence.exact Gaussian.Constants.imaginaryUnit) canonicalPeriodFold.1)
  (firstPotentialOriginal : firstPotential = CoherentNamed.add
  (CoherentNamed.mul (CoherentNamed.Coherence.exact Gaussian.Constants.half) firstName)
  (CoherentNamed.mul (CoherentNamed.Coherence.exact Gaussian.Constants.imaginaryUnit) canonicalFirstFold.1))
  (lastPotentialOriginal : lastPotential = CoherentNamed.add
  (CoherentNamed.mul (CoherentNamed.Coherence.exact Gaussian.Constants.half) lastName)
  (CoherentNamed.mul (CoherentNamed.Coherence.exact Gaussian.Constants.imaginaryUnit) canonicalLastFold.1))
  (readingOriginal : reading = CoherentNamed.add
  (CoherentNamed.mul (CoherentNamed.Coherence.exact Gaussian.Constants.half) radiusDifference)
  (CoherentNamed.mul (CoherentNamed.Coherence.exact Gaussian.Constants.imaginaryUnit) canonicalReading))

variable {traceCompared : Equivalence.NamedEquivalent
    (PeriodMatrix.geometricNamed radiusTrace).name radiusDifference.name}
  (traceComparedOriginal : traceCompared = Eq.ndrec
  (motive := fun value : CoherentNamed => Equivalence.NamedEquivalent value.name radiusDifference.name)
  radiusPair.2 radiusTraceOutputOriginal)

  {reconstruction : Equivalence.NamedEquivalent integral.output.name reading.name}
  (reconstructionOriginal : reconstruction = Geometric.Coherent.Comparison.coherentFromParts_ofObservations
  integral.output radiusDifference canonicalReading reading sourceGeometric radiusTrace projected
  radiusTraceOriginal projectionOriginal sourceComparison traceCompared angularCompared readingOriginal)
  {grouping : Equivalence.NamedEquivalent reading.name
  (CoherentNamed.add (Coherent.Additive.subtractName lastPotential firstPotential)
    (CoherentNamed.mul (CoherentNamed.Coherence.exact (canonicalWhole.traversal.crossings : Canonical)) period)).name}
  (groupingOriginal : grouping = canonicalGrouping firstName lastName radiusDifference
  canonicalFirstFold.1 canonicalLastFold.1 canonicalReading canonicalPeriodFold.1 period firstPotential
    lastPotential reading
  canonicalWhole.traversal.crossings
  (canonicalRadiusDifference (radiusDifferenceOriginal := radiusDifferenceOriginal)
    firstNameOriginal lastNameOriginal) canonicalReadingOriginal periodOriginal
  firstPotentialOriginal lastPotentialOriginal readingOriginal)

section Finished

set_option genInjectivity false in
/-- Erased witnesses of the exact original radius/source/FTC factory at its retained programme and lift owners.

The sole constructor supplies the original word, Integral, geometry,
independent scan, calibration, observations and completed factory equation.
These witnesses are proofs only: no runtime fields are copied, selected
or extracted. The completed Reading remains the existing data owner.
-/
inductive FinishWitness : (programme potentialEndpoint periodCache : CoherentNamed) →
    {canonicalLift finishedLift : Turn.Lifted (1 : Rational)} →
    (geometricCorrection : Turn.Lifted.Correction canonicalLift finishedLift) →
    Endpoint.Reading programme (CoherentNamed.Coherence.exact 0) potentialEndpoint periodCache
      geometricCorrection.value → Prop where
  /-- Retain all original factory arguments once and the complete supplied comparison equation. -/
  | ofObservations
      {wordCover : RadiusWitness.WordCoverBundle}
      {stageGeom : RadiusWitness.StageGeometryBundle}
      {stageRadial : RadiusWitness.StageRadialBundle wordCover stageGeom}
      {canonical : RadiusWitness.CanonicalBundle wordCover stageGeom stageRadial}
      {radius : RadiusWitness.RadiusBundle wordCover stageGeom stageRadial canonical}
      {assembly : RadiusWitness.ReadingAssemblyBundle wordCover stageGeom stageRadial canonical radius}
      {finish : RadiusWitness.FinishCalibrationBundle wordCover stageGeom stageRadial canonical radius assembly}
      (actual : Endpoint.Reading (BranchAt.output (Word.Oriented.terminal wordCover.wordBase.word))
        (CoherentNamed.Coherence.exact 0) assembly.potentials.exitPotential assembly.potentials.period
        finish.completion.correction.value)
      (actual_eq : HEq actual (@radius_canonical_finish_ofObservations wordCover.unitProgram.unit
        wordCover.unitProgram.head wordCover.unitProgram.view wordCover.unitProgram.head_eq
        wordCover.unitProgram.view_eq wordCover.unitProgram.compared wordCover.unitProgram.compared_eq
        wordCover.unitCalibration.calibrationContext wordCover.unitCalibration.calibration
        wordCover.unitCalibration.periodName wordCover.unitCalibration.period_eq wordCover.unitCalibration.row
        wordCover.unitCalibration.row_eq wordCover.wordBase.curve wordCover.wordBase.start wordCover.wordBase.stop
        wordCover.wordBase.first wordCover.wordBase.targets wordCover.wordBase.prepared wordCover.wordBase.word
        wordCover.wordBase.positions wordCover.wordBase.positions_eq wordCover.wordDeriv.partials
        wordCover.wordDeriv.partials_eq wordCover.wordDeriv.raw wordCover.wordDeriv.raw_eq
        wordCover.wordDeriv.defined wordCover.wordDeriv.singletons wordCover.wordDeriv.initialTime_eq
        wordCover.wordDeriv.terminalTime_eq wordCover.wordParam.factor wordCover.wordParam.factor_eq
        wordCover.wordParam.spanNonzero wordCover.wordParam.parameter wordCover.wordParam.tangent
        wordCover.wordParam.parameter_eq wordCover.wordParam.tangent_eq wordCover.wordParam.inside
        wordCover.wordBounds.tangentBound wordCover.wordBounds.displacementBound wordCover.wordBounds.remainderBound
        wordCover.wordBounds.tangent_le wordCover.wordBounds.displacement wordCover.wordBounds.remainder
        wordCover.wordIntegral.path wordCover.wordIntegral.path_eq wordCover.wordIntegral.integral
        wordCover.wordIntegral.sourceGeometric wordCover.wordIntegral.referenceGeometric
        wordCover.wordIntegral.projected wordCover.wordIntegral.source_eq wordCover.wordIntegral.sourceComparison
        wordCover.wordIntegral.comparison_eq wordCover.wordIntegral.projection_eq wordCover.coverBank.interval
        wordCover.coverBank.cover wordCover.coverBank.leaves wordCover.coverBank.physical wordCover.coverBank.floor
        wordCover.coverBank.upper wordCover.coverBank.numeratorFactor wordCover.coverBank.bank
        wordCover.coverBank.referenceGeometric_eq wordCover.coverNorm.sourceMeaning
        wordCover.coverNorm.sourceMeaning_eq wordCover.coverNorm.initial_eq wordCover.coverNorm.terminal_eq
        wordCover.coverNorm.proper wordCover.coverNorm.reciprocal wordCover.coverNorm.reciprocal_eq
        wordCover.coverNorm.normalized wordCover.coverNorm.count_eq wordCover.coverNorm.normalized_eq
        wordCover.coverOutput.coverWord wordCover.coverOutput.coverWord_eq wordCover.coverOutput.leafOutput
        wordCover.coverOutput.leafOutput_eq wordCover.coverOutput.leafGeometric
        wordCover.coverOutput.leafGeometric_eq wordCover.coverOutput.coverComparison
        wordCover.coverOutput.coverComparison_eq stageGeom.charts.count stageGeom.charts.curves
        stageGeom.charts.intervals stageGeom.charts.preparations stageGeom.charts.imaginary
        stageGeom.charts.partials stageGeom.charts.partials_eq stageGeom.frame.pivots stageGeom.frame.transverses
        stageGeom.frame.pivotDerivatives stageGeom.frame.transverseDerivatives stageGeom.frame.pivots_eq
        stageGeom.frame.transverses_eq stageGeom.frame.pivotDerivatives_eq stageGeom.frame.transverseDerivatives_eq
        stageGeom.cells.radii stageGeom.cells.factors stageGeom.cells.factors_eq stageGeom.cells.cells
        stageGeom.cells.cellPivots_eq stageGeom.cells.cellTransverses_eq stageGeom.cells.entryPoints
        stageGeom.cells.exitPoints stageGeom.cells.entryPoints_eq stageGeom.cells.exitPoints_eq
        stageGeom.quotients.defined stageGeom.quotients.chords_eq stageGeom.quotients.chordIntervals_eq
        stageGeom.quotients.values stageGeom.quotients.floors stageGeom.quotients.cellFloors_eq
        stageGeom.quotients.chordFloors_eq stageGeom.quotients.radiusBounds stageGeom.programs.programs
        stageGeom.programs.common stageGeom.programs.inputHeads stageGeom.programs.chordHeads
        stageGeom.programs.inputHeads_eq stageGeom.programs.chordHeads_eq stageGeom.affine.raw
        stageGeom.affine.raw_eq stageGeom.affine.boundMin stageGeom.affine.boundMax stageGeom.affine.numeratorBound
        stageGeom.affine.sources stageGeom.affine.sourcePrograms_eq stageGeom.chordMetric.chords
        stageGeom.chordMetric.pivots stageGeom.chordMetric.pivots_eq stageGeom.chordMetric.minimum
        stageGeom.chordMetric.ceiling stageGeom.chordMetric.minimum_eq stageGeom.chordMetric.ceiling_eq
        stageGeom.chordMetric.expressions stageGeom.chordSeries.expressions_eq stageGeom.chordSeries.numeratorBound
        stageGeom.chordSeries.numeratorBound_eq stageGeom.chordSeries.reciprocal stageGeom.chordSeries.reciprocal_eq
        stageGeom.chordSeries.scaled stageGeom.chordSeries.residual stageGeom.chordSeries.scaled_eq
        stageGeom.chordSeries.residual_eq stageGeom.common.chordBlock stageGeom.common.chordBlock_eq
        stageGeom.common.chordConstructor_eq stageGeom.common.commonMin stageGeom.common.commonMax
        stageGeom.common.commonBound stageGeom.common.commonSources stageGeom.common.common_eq
        stageRadial.vertices.vertex stageRadial.vertices.point stageRadial.vertices.starts
        stageRadial.vertices.finishes stageRadial.vertices.pointEntry_eq stageRadial.vertices.pointExit_eq
        stageRadial.vertices.radialCurves stageRadial.vertices.radialCurves_eq stageRadial.radialBank.whole
        stageRadial.radialBank.partitions stageRadial.radialBank.banks stageRadial.radialBank.physical
        stageRadial.radialBank.physical_eq stageRadial.radialBank.programs stageRadial.radialBank.programs_eq
        stageRadial.radialBank.chordPrograms stageRadial.radialBank.chordPrograms_eq stageRadial.wordOutput.word
        stageRadial.wordOutput.chordOutput stageRadial.wordOutput.radialOutput
        stageRadial.wordOutput.sourceOutput_eq stageRadial.wordOutput.chordOutput_eq
        stageRadial.wordOutput.radialOccurrences stageRadial.wordOutput.radialInventory
        stageRadial.wordOutput.radialOutput_eq stageRadial.radialHeads.chordHeads
        stageRadial.radialHeads.chordHeads_eq stageRadial.radialHeads.radialHeads
        stageRadial.radialHeads.radialHeads_eq stageRadial.radialHeads.radialRows
        stageRadial.radialHeads.radialRows_eq stageRadial.radialHeads.chordGeometric
        stageRadial.radialHeads.radialGeometric stageRadial.radialHeads.chordGeometric_eq
        stageRadial.radialHeads.radialGeometric_eq stageRadial.comparison.radialComparison
        stageRadial.comparison.radialComparison_eq stageRadial.comparison.sourceComparison
        stageRadial.comparison.sourceGeometric stageRadial.comparison.sourceGeometric_eq
        stageRadial.comparison.sourceChordGeometric_eq stageRadial.comparison.sourceComparison_eq
        stageRadial.controllers.sourceFields stageRadial.controllers.sourceController
        stageRadial.controllers.sourceController_eq stageRadial.controllers.radialFields
        stageRadial.controllers.radialController stageRadial.controllers.radialController_eq canonical.scan.chords
        canonical.scan.whole canonical.scan.interval_eq canonical.scan.cover_eq canonical.scan.domain
        canonical.scan.entryPoint canonical.scan.exitPoint canonical.scan.entryPoint_eq canonical.scan.exitPoint_eq
        canonical.matrices.entryDefined canonical.matrices.exitDefined canonical.matrices.partitions
        canonical.matrices.radial canonical.matrices.matrices canonical.matrices.restricted
        canonical.matrices.minimum canonical.matrices.matrix_eq canonical.matrices.restricted_eq
        canonical.matrices.minimum_eq canonical.programs.physicalRows canonical.programs.physical_eq
        canonical.programs.projectedRows canonical.programs.programs canonical.programs.programs_eq
        canonical.programs.word canonical.programs.word_eq canonical.programs.source canonical.programs.period
        canonical.programs.period_eq canonical.endpoints.occurrences canonical.endpoints.occurrences_eq
        canonical.endpoints.geometric_eq canonical.endpoints.entryPrefix canonical.endpoints.exitPrefix
        canonical.endpoints.entryRaw canonical.endpoints.exitRaw canonical.endpoints.periodFold
        canonical.endpoints.entryFold canonical.endpoints.exitFold canonical.foldLaws.entryRaw_eq
        canonical.foldLaws.exitRaw_eq canonical.foldLaws.periodGeometric_eq canonical.foldLaws.entryFold_eq
        canonical.foldLaws.exitFold_eq canonical.foldLaws.heads canonical.foldLaws.heads_eq
        canonical.foldLaws.quarters canonical.foldLaws.quarters_eq canonical.outputs.entryOutput
        canonical.outputs.exitOutput canonical.outputs.entryOutput_eq canonical.outputs.exitOutput_eq
        canonical.outputs.sourceOutput_eq canonical.outputs.entryRawOutput canonical.outputs.exitRawOutput
        canonical.outputs.periodOutput_eq canonical.reading.controller canonical.reading.controller_eq
        canonical.reading.reading canonical.reading.reading_eq canonical.reading.scanner
        canonical.reading.scanner_eq canonical.reading.coveredPair canonical.reading.coveredPair_eq
        canonical.reading.wholeProjected canonical.reading.wholeProjected_eq radius.expr.conjugated
        radius.expr.radius radius.expr.numerator radius.expr.denominator radius.expr.numeratorDeriv
        radius.expr.denominatorDeriv radius.expr.numerator_eq radius.expr.denominator_eq
        radius.expr.numeratorDeriv_eq radius.expr.denominatorDeriv_eq radius.range.lowBound radius.range.highBound
        radius.range.factor radius.range.ordered radius.range.factor_eq radius.range.expression radius.range.refMin
        radius.range.refMax radius.range.referenceBound radius.range.referenceBounds radius.kernel.reference
        radius.kernel.reference_eq radius.kernel.kernel radius.kernel.singletons radius.kernel.inside
        radius.kernel.tangentBound radius.kernel.displacementBound radius.kernel.remainderBound
        radius.kernel.tangent_le radius.endpoint.displacement radius.endpoint.remainder
        radius.endpoint.endpointInterval radius.endpoint.endpointEntry radius.endpoint.endpointExit
        radius.endpoint.endpointInside radius.endpoint.endpointMin radius.endpoint.endpointMax
        radius.endpoint.endpointBound radius.endpoint.endpointSource radius.trace.referenceCell
        radius.trace.referenceCell_eq radius.trace.actual radius.trace.actual_eq radius.trace.endpointGeometric
        radius.trace.trace radius.trace.endpointOutput radius.trace.endpoint_eq radius.trace.endpointOutput_eq
        radius.trace.endpointComparison radius.payment.endpointComparison_eq radius.payment.trace_eq
        radius.payment.payment radius.payment.payment_eq radius.payment.radiusCompared
        radius.payment.radiusCompared_eq radius.payment.referenceCoefficient radius.payment.entryNorm
        radius.payment.exitNorm radius.norms.entryNorm_eq radius.norms.exitNorm_eq radius.norms.entryDefined
        radius.norms.exitDefined radius.norms.entryPositive radius.norms.exitPositive radius.norms.physical
        radius.norms.traceOutput radius.norms.difference radius.pairs.traceOutput_eq radius.pairs.difference_eq
        radius.pairs.physicalCompared radius.pairs.physicalCompared_eq radius.pairs.endpointCompared
        radius.pairs.endpointCompared_eq radius.pairs.pair radius.pairs.pair_eq radius.pairs.angularCompared
        radius.pairs.angularCompared_eq assembly.potentials.entryName assembly.potentials.exitName
        assembly.potentials.period assembly.potentials.entryPotential assembly.potentials.exitPotential
        assembly.potentials.reading assembly.potentials.entryName_eq assembly.potentials.exitName_eq
        assembly.potentials.period_eq assembly.potentials.entryPotential_eq assembly.grouping.exitPotential_eq
        assembly.grouping.reading_eq assembly.grouping.traceCompared assembly.grouping.traceCompared_eq
        assembly.grouping.reconstruction assembly.grouping.reconstruction_eq assembly.grouping.grouping
        assembly.grouping.grouping_eq finish.obs.sourceReading finish.obs.sourceReading_eq finish.obs.unitPhase
        finish.obs.firstObservation finish.obs.firstObservation_eq finish.obs.firstObservationFold
        finish.obs.rawCompared finish.obs.rawCompared_eq finish.foldCompared.periodCompared
        finish.foldCompared.periodCompared_eq finish.foldCompared.firstCompared finish.foldCompared.firstCompared_eq
        finish.foldCompared.onePositive finish.foldCompared.normUnit_eq finish.foldCompared.normZero
        finish.foldCompared.normZero_eq finish.zeros.prefixZero finish.zeros.prefixZero_eq finish.zeros.seedZero
        finish.zeros.seedZero_eq finish.zeros.potentialZero finish.zeros.potentialZero_eq
        finish.zeros.initialCalibration finish.zeros.initialCalibration_eq finish.completion.seed_eq
        finish.completion.branch finish.completion.correction finish.completion.finished
        finish.completion.finished_eq)) :
      FinishWitness (BranchAt.output (Word.Oriented.terminal wordCover.wordBase.word))
        assembly.potentials.exitPotential assembly.potentials.period finish.completion.correction actual

/-- Exact erased provenance of the original radius/source/FTC finish at its same completed Reading.

The invariant records the actual original source factory and every retained
programme, path, chart, scan, lift and observation owner. Heterogeneous
unit-to-initial paths require their own genuine supplied-chunk construction;
they are not replaced by this single-word predicate.
-/
@[expose] def FinishOriginal (programme potentialEndpoint periodCache : CoherentNamed)
    {canonicalLift finishedLift : Turn.Lifted (1 : Rational)}
    (geometricCorrection : Turn.Lifted.Correction canonicalLift finishedLift)
    (completed : Endpoint.Reading programme (CoherentNamed.Coherence.exact 0) potentialEndpoint periodCache
      geometricCorrection.value) : Prop :=
  FinishWitness programme potentialEndpoint periodCache geometricCorrection completed

/-- A one-runtime certified view of the same original completed Reading and its genuine source-factory provenance.

The subtype stores only the completed comparison. Original programme,
canonical lift, actual continued lift, correction, potential and period
remain indices; its certificate retains the exact original source and
calibration witnesses without copying their runtime fields.
-/
@[expose] def Finished (programme potentialEndpoint periodCache : CoherentNamed)
    {canonicalLift finishedLift : Turn.Lifted (1 : Rational)}
    (geometricCorrection : Turn.Lifted.Correction canonicalLift finishedLift) :=
  {completed : Endpoint.Reading programme (CoherentNamed.Coherence.exact 0) potentialEndpoint periodCache
    geometricCorrection.value //
      FinishOriginal programme potentialEndpoint periodCache geometricCorrection completed}

namespace Finished

variable {programme potentialEndpoint periodCache : CoherentNamed}
  {canonicalLift finishedLift : Turn.Lifted (1 : Rational)}
  {geometricCorrection : Turn.Lifted.Correction canonicalLift finishedLift}

/-- Adopt the same saved complete comparison with its genuine erased original factory certificate. -/
def ofCaches (completed : Endpoint.Reading programme (CoherentNamed.Coherence.exact 0) potentialEndpoint periodCache
    geometricCorrection.value)
    (original : FinishOriginal programme potentialEndpoint periodCache geometricCorrection completed) :
    Finished programme potentialEndpoint periodCache geometricCorrection := ⟨completed, original⟩

/-- Read the same paid source/FTC comparison without extracting provenance witnesses or replaying a factory. -/
@[expose] def comparison (completed : Finished programme potentialEndpoint periodCache geometricCorrection) :
    Endpoint.Reading programme (CoherentNamed.Coherence.exact 0) potentialEndpoint periodCache
      geometricCorrection.value := completed.val

/-- Cache adoption preserves the complete original comparison value for every genuine certificate. -/
theorem ofCaches_comparison
    (completed : Endpoint.Reading programme (CoherentNamed.Coherence.exact 0) potentialEndpoint periodCache
      geometricCorrection.value)
    (original : FinishOriginal programme potentialEndpoint periodCache geometricCorrection completed) :
    (ofCaches completed original).comparison = completed := by
  rfl

/-- The same saved comparison retains the exact original programme, calibration and geometric factory witnesses. -/
theorem original (completed : Finished programme potentialEndpoint periodCache geometricCorrection) :
    FinishOriginal programme potentialEndpoint periodCache geometricCorrection completed.comparison :=
  completed.property

end Finished

section FinishFactories

variable
  (sourceReading :
    Endpoint.Reading integral.output firstPotential lastPotential period
    canonicalWhole.traversal.crossings)
  (sourceReadingOriginal :
    sourceReading = radius_canonical_reading_ofObservations
    (firstNameOriginal := firstNameOriginal) (lastNameOriginal := lastNameOriginal)
    (radiusPair := radiusPair) (radiusPairOriginal := radiusPairOriginal)
    (angularCompared := angularCompared) (angularComparedOriginal := angularComparedOriginal)
    (traceCompared := traceCompared) (traceComparedOriginal := traceComparedOriginal)
    (reconstruction := reconstruction) (reconstructionOriginal := reconstructionOriginal)
    (grouping := grouping) (groupingOriginal := groupingOriginal))
  (unitPhase :
    canonicalWhole.traversal.initial.direction.value = ⟨1, 0⟩)
  (firstObservation :
    Endpoint.Observation canonicalSource canonicalPeriodFold
    canonicalWhole.traversal.initial.direction)
  (firstObservationOriginal :
    firstObservation = Endpoint.Observation.ofCaches canonicalInitial canonicalInitialOutput
    canonicalInitialOutputOriginal canonicalFirstRaw canonicalFirstRawOutput canonicalFirstRawOriginal
    canonicalFirstFold canonicalFirstFoldOriginal)
  (firstObservationFold :
    firstObservation.fold = canonicalFirstFold)
  (rawCompared :
    NamedEquivalent canonicalFirstRaw.1.name (PeriodMatrix.geometricNamed canonicalFirstRaw.2).name)
  (rawComparedOriginal :
    rawCompared = Endpoint.folds_equivalent canonicalSource canonicalInitial.quadrant
    canonicalInitial.program canonicalQuarters canonicalInitialOutput canonicalQuartersOriginal
    canonicalInitialOutputOriginal canonicalFirstRaw canonicalFirstRawOutput canonicalFirstRawOriginal)
  (periodCompared :
    NamedEquivalent canonicalPeriodFold.1.name
    (PeriodMatrix.geometricNamed canonicalPeriodFold.2).name)
  (periodComparedOriginal :
    periodCompared = RefinementProgram.outputSum_equivalent_geometricSum_ofObservations
    (fun entry : Fin 4 => canonicalSource.programs entry) canonicalQuarters canonicalQuartersOriginal [0, 1, 2,
    3]
    canonicalPeriodFold.1 canonicalPeriodFold.2 canonicalPeriodOutputOriginal canonicalPeriodGeometricOriginal)
  (firstCompared :
    NamedEquivalent canonicalFirstFold.1.name
    (PeriodMatrix.geometricNamed canonicalFirstFold.2).name)
  (firstComparedOriginal :
    firstCompared = Endpoint.equivalent canonicalInitial.quadrant canonicalInitial.time
    canonicalFirstRaw canonicalPeriodFold canonicalFirstFold canonicalFirstFoldOriginal rawCompared
    periodCompared)
  (onePositive :
    0 < (1 : Rational))
  (normUnitOriginal :
    firstName = Positive.Coherent.positiveLog (Named.exact 1) (PositiveReal.exact 1 onePositive))
  (normZero :
    NamedEquivalent firstName.name (CoherentNamed.Coherence.exact 0).name)
  (normZeroOriginal :
    normZero = Positive.Coherent.one_ofOutput onePositive firstName normUnitOriginal)
  (prefixZero :
    NamedEquivalent canonicalFirstFold.1.name (CoherentNamed.Coherence.exact 0).name)
  (prefixZeroOriginal :
    prefixZero = Eq.ndrec
    (motive := fun fold : CoherentNamed × GeometricApproximation =>
    NamedEquivalent fold.1.name (CoherentNamed.Coherence.exact 0).name)
    (Endpoint.Observation.zero_ofComparison canonicalSource canonicalPeriod canonicalPeriodOriginal
    canonicalPeriodFold canonicalPeriodGeometricOriginal canonicalWhole.traversal.initial.direction unitPhase
    firstObservation (Eq.ndrec
    (motive := fun fold : CoherentNamed × GeometricApproximation =>
    NamedEquivalent fold.1.name (PeriodMatrix.geometricNamed fold.2).name)
    firstCompared firstObservationFold.symm)) firstObservationFold)
  (seedZero :
    NamedEquivalent Chart.Anchor.Unit.exactOneAnchor.output.name (CoherentNamed.Coherence.exact 0).name)
  (seedZeroOriginal :
    seedZero = (Arithmetic.Add.coherentAdd_zero_right _).trans
    (Chart.Primitive.localOutput_zero 1 Chart.Anchor.Unit.exactOneAnchor.chart (of_decide_eq_true rfl)))
  (potentialZero :
    NamedEquivalent firstPotential.name (CoherentNamed.Coherence.exact 0).name)
  (potentialZeroOriginal :
    potentialZero = unitPotentialZero firstName canonicalFirstFold.1 firstPotential
    firstPotentialOriginal normZero prefixZero)
  (initialCalibration :
    NamedEquivalent firstPotential.name Chart.Anchor.Unit.exactOneAnchor.output.name)
  (initialCalibrationOriginal :
    initialCalibration = unit_potential_ofObservations canonicalSource canonicalPeriod
    canonicalPeriodOriginal canonicalPeriodFold canonicalPeriodOutputOriginal canonicalPeriodGeometricOriginal
    canonicalWhole.traversal.initial.direction unitPhase canonicalInitial canonicalInitialOutput
    canonicalInitialOutputOriginal canonicalFirstRaw canonicalFirstRawOutput canonicalFirstRawOriginal
    canonicalFirstFold canonicalFirstFoldOriginal firstObservation firstObservationOriginal firstObservationFold
    canonicalQuarters canonicalQuartersOriginal rawCompared rawComparedOriginal periodCompared
    periodComparedOriginal
    firstCompared firstComparedOriginal onePositive firstName normUnitOriginal normZero normZeroOriginal
    prefixZero prefixZeroOriginal seedZero seedZeroOriginal firstPotential firstPotentialOriginal
    potentialZero potentialZeroOriginal)
  (seedOriginal :
    BranchAt.output first = Chart.Anchor.Unit.exactOneAnchor.output)
  (branch :
    Turn.Path.Branch canonicalWhole.traversal
    (Turn.Lifted.positiveTurn canonicalSource.positive canonicalWhole.traversal.initial.direction))
  (correction :
    Turn.Lifted.Correction
    (Turn.Lifted.positiveTurn canonicalSource.positive canonicalWhole.traversal.terminal.direction) branch.final)
  (finished :
    Endpoint.Reading (BranchAt.output (Word.Oriented.terminal word)) (CoherentNamed.Coherence.exact 0)
    lastPotential period canonicalWhole.traversal.crossings)
  (finishedOriginal :
    finished = Endpoint.Reading.finish_ofComparisons
    integral.output firstPotential lastPotential period
    (BranchAt.output first) (BranchAt.output (Word.Oriented.terminal word))
    canonicalWhole.traversal.crossings sourceReading
    (integral.comparison.trans (Arithmetic.Add.coherentAdd_comm (CoherentNamed.neg (BranchAt.output first))
    (BranchAt.output (Word.Oriented.terminal word))))
    (unitSeedCalibration (BranchAt.output first) firstPotential seedOriginal initialCalibration))

/-- Adopt the same completed genuine source/FTC factory value with its explicit original erased witnesses.

Only the completed comparison is stored. The original programme, source,
unit calibration, scan, branch and every paid observation/controller are
witnesses of the existing factory equation. This constructor neither
selects a new Reading nor reruns the source or finishing operation.
-/
@[expose] def Finished.ofObservations
    (actual : Endpoint.Reading (BranchAt.output (Word.Oriented.terminal word)) (CoherentNamed.Coherence.exact 0)
      lastPotential period correction.value)
    (actualOriginal :
      HEq actual (@radius_canonical_finish_ofObservations unit unitUnitHead unitUnitView unitUnitOriginal
        unitUnitViewOriginal unitUnitCompared unitUnitComparedOriginal unitCalibrationContext unitCalibration
        unitPeriodName unitPeriodOriginal unitRow unitRowOriginal curve start stop first targets prepared word positions
        positionsOriginal partials partialsOriginal raw rawOriginal defined singletons firstOriginal lastOriginal
        factor factorOriginal spanNonzero parameter tangent parameterOriginal tangentOriginal inside tangentBound
        displacementBound remainderBound tangent_le displacement remainder path pathOriginal integral
        sourceGeometric referenceGeometric projected sourceOriginal sourceComparison comparisonOriginal
        projectionOriginal interval cover leaves physical floor upper numeratorFactor bank
        referenceGeometricOriginal sourceMeaning sourceMeaningOriginal initial terminal proper reciprocal
        reciprocalOriginal normalized countOriginal normalizedOriginal coverWord coverWordOriginal leafOutput
        leafOutputOriginal leafGeometric leafGeometricOriginal coverComparison coverComparisonOriginal stageCount
        stageCurves stageIntervals stagePreparations stageImaginary stagePartials stagePartials_original stagePivots
        stageTransverses stagePivotDerivatives stageTransverseDerivatives stagePivots_original
        stageTransverses_original stagePivotDerivatives_original stageTransverseDerivatives_original stageRadii
        stageFactors stageFactors_original stageCells stageSourcePivots_original stageSourceTransverses_original
        stageFirstPoints stageLastPoints stageFirstPoints_original stageLastPoints_original stageDefined
        stageChords_original stageChordIntervals_original stageValues stageFloors stageSourceFloors_original
        stageChordFloors_original stageRadiusBounds stagePrograms stageCommon stageSourceHeads stageTargetHeads
        stageSourceHeads_original stageTargetHeads_original stageRaw stageRawOriginal stageLower stageUpper
        stageNumeratorBound stageSources stageSourceProgramsOriginal stageChords stageChordPivots
        stageChordPivotsOriginal stageChordMinimum stageChordCeiling stageChordMinimumOriginal
        stageChordCeilingOriginal stageChordExpressions stageChordExpressionsOriginal stageChordNumeratorBound
        stageChordNumeratorBoundOriginal stageChordReciprocal stageChordReciprocalOriginal stageChordScaled
        stageChordResidual stageChordScaledOriginal stageChordResidualOriginal stageChordBlock
        stageChordBlockOriginal stageChordConstructorOriginal stageCommonLower stageCommonUpper stageCommonBound
        stageCommonSources stageCommonOriginal stageVertex stagePoint stageStarts stageFinishes
        stagePointFirstOriginal stagePointLastOriginal stageRadialCurves stageRadialCurvesOriginal stageRadialWhole
        stageRadialPartitions stageRadialBanks stageRadialPhysical stageRadialPhysicalOriginal stageRadialPrograms
        stageRadialProgramsOriginal stageChordPrograms stageChordProgramsOriginal stageWord stageChordOutput
        stageRadialOutput stageSourceOutputOriginal stageChordOutputOriginal stageRadialOccurrences
        stageRadialInventory stageRadialOutputOriginal stageChordHeads stageChordHeadsOriginal stageRadialHeads
        stageRadialHeadsOriginal stageRadialRows stageRadialRowsOriginal stageChordGeometric stageRadialGeometric
        stageChordGeometricOriginal stageRadialGeometricOriginal stageRadialComparison stageRadialComparisonOriginal
        stageSourceComparison stageSourceGeometric stageSourceGeometricOriginal stageSourceChordGeometricOriginal
        stageSourceComparisonOriginal stageSourceFields stageSourceController stageSourceControllerOriginal
        stageRadialFields stageRadialController stageRadialControllerOriginal canonicalChords canonicalWhole
        canonicalIntervalOriginal canonicalCoverOriginal canonicalDomain canonicalFirstPoint canonicalLastPoint
        canonicalFirstPointOriginal canonicalLastPointOriginal canonicalFirstDefined canonicalLastDefined
        canonicalPartitions canonicalRadial canonicalMatrices canonicalRestricted canonicalMinimum
        canonicalMatrixOriginal canonicalRestrictedOriginal canonicalMinimumOriginal canonicalPhysicalRows
        canonicalPhysicalOriginal canonicalProjectedRows canonicalPrograms canonicalProgramsOriginal canonicalWord
        canonicalWordOriginal canonicalSource canonicalPeriod canonicalPeriodOriginal canonicalOccurrences
        canonicalOccurrencesOriginal canonicalGeometricOriginal canonicalInitial canonicalTerminal canonicalFirstRaw
        canonicalLastRaw canonicalPeriodFold canonicalFirstFold canonicalLastFold canonicalFirstRawOriginal
        canonicalLastRawOriginal canonicalPeriodGeometricOriginal canonicalFirstFoldOriginal
        canonicalLastFoldOriginal canonicalHeads canonicalHeadsOriginal canonicalQuarters canonicalQuartersOriginal
        canonicalInitialOutput canonicalTerminalOutput canonicalInitialOutputOriginal
        canonicalTerminalOutputOriginal canonicalSourceOutputOriginal canonicalFirstRawOutput canonicalLastRawOutput
        canonicalPeriodOutputOriginal canonicalController canonicalControllerOriginal canonicalReading
        canonicalReadingOriginal canonicalScanner canonicalScannerOriginal coveredPair coveredPairOriginal
        wholeProjected wholeProjectedOriginal radiusConjugated radiusRadius radiusNumerator radiusDenominator
        radiusNumeratorDerivative radiusDenominatorDerivative radiusNumeratorOriginal radiusDenominatorOriginal
        radiusNumeratorDerivativeOriginal radiusDenominatorDerivativeOriginal radiusLowerValue radiusUpperValue
        radiusFactor radiusOrdered radiusFactorOriginal radiusExpression radiusReferenceLower radiusReferenceUpper
        radiusReferenceBound radiusReferenceBounds radiusReference radiusReferenceOriginal radiusKernel
        radiusSingletons radiusInside radiusTangentBound radiusDisplacementBound radiusRemainderBound
        radiusTangent_le radiusDisplacement radiusRemainder radiusEndpointInterval radiusEndpointFirst
        radiusEndpointLast radiusEndpointInside radiusEndpointLower radiusEndpointUpper radiusEndpointBound
        radiusEndpointSource radiusReferenceCell radiusReferenceCellOriginal radiusActual radiusActualOriginal
        radiusEndpointGeometric radiusTrace radiusEndpointOutput radiusEndpointOriginal radiusEndpointOutputOriginal
        radiusEndpointComparison radiusEndpointComparisonOriginal radiusTraceOriginal radiusPayment
        radiusPaymentOriginal radiusRadiusCompared radiusRadiusComparedOriginal radiusReferenceCoefficient
        radiusFirstNorm radiusLastNorm radiusFirstNormOriginal radiusLastNormOriginal radiusFirstDefined
        radiusLastDefined radiusFirstPositive radiusLastPositive radiusPhysical radiusTraceOutput radiusDifference
        radiusTraceOutputOriginal radiusDifferenceOriginal radiusPhysicalCompared radiusPhysicalComparedOriginal
        radiusEndpointCompared radiusEndpointComparedOriginal radiusPair radiusPairOriginal angularCompared
        angularComparedOriginal firstName lastName period firstPotential lastPotential reading firstNameOriginal
        lastNameOriginal periodOriginal firstPotentialOriginal lastPotentialOriginal readingOriginal traceCompared
        traceComparedOriginal reconstruction reconstructionOriginal grouping groupingOriginal sourceReading
        sourceReadingOriginal unitPhase firstObservation firstObservationOriginal firstObservationFold rawCompared
        rawComparedOriginal periodCompared periodComparedOriginal firstCompared firstComparedOriginal onePositive
        normUnitOriginal normZero normZeroOriginal prefixZero prefixZeroOriginal seedZero seedZeroOriginal
        potentialZero potentialZeroOriginal initialCalibration initialCalibrationOriginal seedOriginal branch
        correction finished finishedOriginal)) :
    Finished (BranchAt.output (Word.Oriented.terminal word)) lastPotential period correction :=
  ⟨actual,
    let wordCover_unitProgram : RadiusWitness.UnitProgramData :=
      ⟨unit, unitUnitHead, unitUnitView, unitUnitOriginal, unitUnitViewOriginal, unitUnitCompared,
        unitUnitComparedOriginal⟩
    let wordCover_unitCalibration : RadiusWitness.UnitCalibrationData wordCover_unitProgram :=
      ⟨unitCalibrationContext, unitCalibration, unitPeriodName, unitPeriodOriginal, unitRow, unitRowOriginal⟩
    let wordCover_wordBase : RadiusWitness.WordBaseData :=
      ⟨curve, start, stop, first, targets, prepared, word, positions, positionsOriginal⟩
    let wordCover_wordDeriv : RadiusWitness.WordDerivativeData wordCover_wordBase :=
      ⟨partials, partialsOriginal, raw, rawOriginal, defined, singletons, firstOriginal, lastOriginal⟩
    let wordCover_wordParam : RadiusWitness.WordParamData wordCover_wordBase :=
      ⟨factor, factorOriginal, spanNonzero, parameter, tangent, parameterOriginal, tangentOriginal, inside⟩
    let wordCover_wordBounds : RadiusWitness.WordBoundsData wordCover_wordBase wordCover_wordParam :=
      ⟨tangentBound, displacementBound, remainderBound, tangent_le, displacement, remainder⟩
    let wordCover_wordIntegral : RadiusWitness.WordIntegralData wordCover_wordBase :=
      ⟨path, pathOriginal, integral, sourceGeometric, referenceGeometric, projected, sourceOriginal,
        sourceComparison, comparisonOriginal, projectionOriginal⟩
    let wordCover_coverBank : RadiusWitness.CoverBankData wordCover_wordBase wordCover_wordDeriv
        wordCover_wordIntegral :=
      ⟨interval, cover, leaves, physical, floor, upper, numeratorFactor, bank, referenceGeometricOriginal⟩
    let wordCover_coverNorm : RadiusWitness.CoverNormData wordCover_wordBase wordCover_wordDeriv wordCover_wordParam
        wordCover_wordBounds wordCover_wordIntegral wordCover_coverBank :=
      ⟨sourceMeaning, sourceMeaningOriginal, initial, terminal, proper, reciprocal, reciprocalOriginal, normalized,
        countOriginal, normalizedOriginal⟩
    let wordCover_coverOutput : RadiusWitness.CoverOutputData wordCover_wordBase wordCover_wordDeriv
        wordCover_wordParam wordCover_wordBounds wordCover_wordIntegral wordCover_coverBank wordCover_coverNorm :=
      ⟨coverWord, leafOutput, leafGeometric, coverComparison,
        ⟨coverWordOriginal, leafOutputOriginal, leafGeometricOriginal, coverComparisonOriginal⟩⟩
    let wordCover : RadiusWitness.WordCoverBundle :=
      ⟨wordCover_unitProgram, wordCover_unitCalibration, wordCover_wordBase, wordCover_wordDeriv,
        wordCover_wordParam, wordCover_wordBounds, wordCover_wordIntegral, wordCover_coverBank, wordCover_coverNorm,
        wordCover_coverOutput⟩
    let stageGeom_charts : RadiusWitness.StageChartData :=
      ⟨stageCount, stageCurves, stageIntervals, stagePreparations, stageImaginary, stagePartials,
        stagePartials_original⟩
    let stageGeom_frame : RadiusWitness.StageFrameData stageGeom_charts :=
      ⟨stagePivots, stageTransverses, stagePivotDerivatives, stageTransverseDerivatives,
        ⟨stagePivots_original, stageTransverses_original, stagePivotDerivatives_original,
          stageTransverseDerivatives_original⟩⟩
    let stageGeom_cells : RadiusWitness.StageCellData stageGeom_charts stageGeom_frame :=
      ⟨stageRadii, stageFactors, stageFactors_original, stageCells, stageSourcePivots_original,
        stageSourceTransverses_original, stageFirstPoints, stageLastPoints, stageFirstPoints_original,
        stageLastPoints_original⟩
    let stageGeom_quotients : RadiusWitness.StageQuotientData stageGeom_charts stageGeom_frame stageGeom_cells :=
      ⟨stageDefined, stageChords_original, stageChordIntervals_original, stageValues, stageFloors,
        stageSourceFloors_original, stageChordFloors_original, stageRadiusBounds⟩
    let stageGeom_programs : RadiusWitness.StageProgramData stageGeom_charts :=
      ⟨stagePrograms, stageCommon, stageSourceHeads, stageTargetHeads, stageSourceHeads_original,
        stageTargetHeads_original⟩
    let stageGeom_affine : RadiusWitness.StageAffineData stageGeom_charts stageGeom_programs :=
      ⟨stageRaw, stageRawOriginal, stageLower, stageUpper, stageNumeratorBound, stageSources,
        stageSourceProgramsOriginal⟩
    let stageGeom_chordMetric : RadiusWitness.StageChordMetricData stageGeom_charts stageGeom_frame stageGeom_cells
        :=
      ⟨stageChords, stageChordPivots, stageChordPivotsOriginal, stageChordMinimum, stageChordCeiling,
        stageChordMinimumOriginal, stageChordCeilingOriginal, stageChordExpressions⟩
    let stageGeom_chordSeries : RadiusWitness.StageChordSeriesData stageGeom_charts stageGeom_frame stageGeom_cells
        stageGeom_chordMetric :=
      ⟨stageChordNumeratorBound, stageChordReciprocal, stageChordScaled, stageChordResidual,
        ⟨stageChordExpressionsOriginal, stageChordNumeratorBoundOriginal, stageChordReciprocalOriginal,
          stageChordScaledOriginal, stageChordResidualOriginal⟩⟩
    let stageGeom_common : RadiusWitness.StageCommonData stageGeom_charts stageGeom_frame stageGeom_cells
        stageGeom_quotients stageGeom_programs stageGeom_chordMetric stageGeom_chordSeries :=
      ⟨stageChordBlock, stageChordBlockOriginal, stageChordConstructorOriginal, stageCommonLower, stageCommonUpper,
        stageCommonBound, stageCommonSources, stageCommonOriginal⟩
    let stageGeom : RadiusWitness.StageGeometryBundle :=
      ⟨stageGeom_charts, stageGeom_frame, stageGeom_cells, stageGeom_quotients, stageGeom_programs,
        stageGeom_affine, stageGeom_chordMetric, stageGeom_chordSeries, stageGeom_common⟩
    let stageRadial_vertices : RadiusWitness.StageVertexData stageGeom :=
      ⟨stageVertex, stagePoint, stageStarts, stageFinishes, stagePointFirstOriginal, stagePointLastOriginal,
        stageRadialCurves, stageRadialCurvesOriginal⟩
    let stageRadial_radialBank : RadiusWitness.StageRadialBankData stageGeom stageRadial_vertices :=
      ⟨stageRadialWhole, stageRadialPartitions, stageRadialBanks, stageRadialPhysical, stageRadialPhysicalOriginal,
        stageRadialPrograms, stageRadialProgramsOriginal, stageChordPrograms, stageChordProgramsOriginal⟩
    let stageRadial_wordOutput : RadiusWitness.StageWordOutputData wordCover stageGeom stageRadial_vertices
        stageRadial_radialBank :=
      ⟨stageWord, stageChordOutput, stageRadialOutput, stageSourceOutputOriginal, stageChordOutputOriginal,
        stageRadialOccurrences, stageRadialInventory, stageRadialOutputOriginal⟩
    let stageRadial_radialHeads : RadiusWitness.StageRadialHeadData wordCover stageGeom stageRadial_vertices
        stageRadial_radialBank stageRadial_wordOutput :=
      ⟨stageChordHeads, stageRadialHeads, stageRadialRows, stageChordGeometric, stageRadialGeometric,
        ⟨stageChordHeadsOriginal, stageRadialHeadsOriginal, stageRadialRowsOriginal,
          stageChordGeometricOriginal, stageRadialGeometricOriginal⟩⟩
    let stageRadial_comparison : RadiusWitness.StageComparisonData wordCover stageGeom stageRadial_vertices
        stageRadial_radialBank stageRadial_wordOutput stageRadial_radialHeads :=
      ⟨stageRadialComparison, stageRadialComparisonOriginal, stageSourceComparison, stageSourceGeometric,
        stageSourceGeometricOriginal, stageSourceChordGeometricOriginal, stageSourceComparisonOriginal⟩
    let stageRadial_controllers : RadiusWitness.StageControllerData wordCover stageGeom stageRadial_vertices
        stageRadial_radialBank stageRadial_wordOutput stageRadial_radialHeads stageRadial_comparison :=
      ⟨stageSourceFields, stageSourceController, stageSourceControllerOriginal, stageRadialFields,
        stageRadialController, stageRadialControllerOriginal⟩
    let stageRadial : RadiusWitness.StageRadialBundle wordCover stageGeom :=
      ⟨stageRadial_vertices, stageRadial_radialBank, stageRadial_wordOutput, stageRadial_radialHeads,
        stageRadial_comparison, stageRadial_controllers⟩
    let canonical_scan : RadiusWitness.CanonicalScanData wordCover :=
      ⟨canonicalChords, canonicalWhole, canonicalIntervalOriginal, canonicalCoverOriginal, canonicalDomain,
        canonicalFirstPoint, canonicalLastPoint, canonicalFirstPointOriginal, canonicalLastPointOriginal⟩
    let canonical_matrices : RadiusWitness.CanonicalMatrixData wordCover canonical_scan :=
      ⟨canonicalFirstDefined, canonicalLastDefined, canonicalPartitions, canonicalRadial, canonicalMatrices,
        canonicalRestricted, canonicalMinimum, canonicalMatrixOriginal, canonicalRestrictedOriginal,
        canonicalMinimumOriginal⟩
    let canonical_programs : RadiusWitness.CanonicalProgramData wordCover canonical_scan canonical_matrices :=
      ⟨canonicalPhysicalRows, canonicalPhysicalOriginal, canonicalProjectedRows, canonicalPrograms,
        canonicalProgramsOriginal, canonicalWord, canonicalWordOriginal, canonicalSource, canonicalPeriod,
        canonicalPeriodOriginal⟩
    let canonical_endpoints : RadiusWitness.CanonicalEndpointData wordCover stageGeom stageRadial canonical_scan
        canonical_matrices canonical_programs :=
      ⟨canonicalOccurrences, canonicalOccurrencesOriginal, canonicalGeometricOriginal, canonicalInitial,
        canonicalTerminal, canonicalFirstRaw, canonicalLastRaw, canonicalPeriodFold, canonicalFirstFold,
        canonicalLastFold⟩
    let canonical_foldLaws : RadiusWitness.CanonicalFoldLawData wordCover stageGeom stageRadial canonical_scan
        canonical_matrices canonical_programs canonical_endpoints :=
      ⟨canonicalFirstRawOriginal, canonicalLastRawOriginal, canonicalPeriodGeometricOriginal,
        canonicalFirstFoldOriginal, canonicalLastFoldOriginal, canonicalHeads, canonicalHeadsOriginal,
        canonicalQuarters, canonicalQuartersOriginal⟩
    let canonical_outputs : RadiusWitness.CanonicalOutputData wordCover stageGeom stageRadial canonical_scan
        canonical_matrices canonical_programs canonical_endpoints :=
      ⟨canonicalInitialOutput, canonicalTerminalOutput, canonicalInitialOutputOriginal,
        canonicalTerminalOutputOriginal, canonicalSourceOutputOriginal, canonicalFirstRawOutput,
        canonicalLastRawOutput, canonicalPeriodOutputOriginal⟩
    let canonical_reading : RadiusWitness.CanonicalReadingData wordCover stageGeom stageRadial canonical_scan
        canonical_matrices canonical_programs canonical_endpoints canonical_foldLaws canonical_outputs :=
      ⟨canonicalController, canonicalReading, canonicalScanner, coveredPair, wholeProjected,
        ⟨canonicalControllerOriginal, canonicalReadingOriginal, canonicalScannerOriginal, coveredPairOriginal,
          wholeProjectedOriginal⟩⟩
    let canonical : RadiusWitness.CanonicalBundle wordCover stageGeom stageRadial :=
      ⟨canonical_scan, canonical_matrices, canonical_programs, canonical_endpoints, canonical_foldLaws,
        canonical_outputs, canonical_reading⟩
    let radius_expr : RadiusWitness.RadiusExprData wordCover :=
      ⟨radiusConjugated, radiusRadius, radiusNumerator, radiusDenominator, radiusNumeratorDerivative,
        radiusDenominatorDerivative, ⟨radiusNumeratorOriginal, radiusDenominatorOriginal,
          radiusNumeratorDerivativeOriginal, radiusDenominatorDerivativeOriginal⟩⟩
    let radius_range : RadiusWitness.RadiusRangeData :=
      ⟨radiusLowerValue, radiusUpperValue, radiusFactor, radiusOrdered, radiusFactorOriginal, radiusExpression,
        radiusReferenceLower, radiusReferenceUpper, radiusReferenceBound, radiusReferenceBounds⟩
    let radius_kernel : RadiusWitness.RadiusKernelData wordCover radius_expr radius_range :=
      ⟨radiusReference, radiusReferenceOriginal, radiusKernel, radiusSingletons, radiusInside, radiusTangentBound,
        radiusDisplacementBound, radiusRemainderBound, radiusTangent_le⟩
    let radius_endpoint : RadiusWitness.RadiusEndpointData wordCover radius_expr radius_range radius_kernel :=
      ⟨radiusDisplacement, radiusRemainder, radiusEndpointInterval, radiusEndpointFirst, radiusEndpointLast,
        radiusEndpointInside, radiusEndpointLower, radiusEndpointUpper, radiusEndpointBound, radiusEndpointSource⟩
    let radius_trace : RadiusWitness.RadiusTraceData wordCover radius_expr radius_range radius_kernel
        radius_endpoint :=
      ⟨radiusReferenceCell, radiusReferenceCellOriginal, radiusActual, radiusActualOriginal,
        radiusEndpointGeometric, radiusTrace, radiusEndpointOutput, radiusEndpointOriginal,
        radiusEndpointOutputOriginal, radiusEndpointComparison⟩
    let radius_payment : RadiusWitness.RadiusPaymentData wordCover radius_expr radius_range radius_kernel
        radius_endpoint radius_trace :=
      ⟨radiusEndpointComparisonOriginal, radiusTraceOriginal, radiusPayment, radiusPaymentOriginal,
        radiusRadiusCompared, radiusRadiusComparedOriginal, radiusReferenceCoefficient, radiusFirstNorm,
        radiusLastNorm⟩
    let radius_norms : RadiusWitness.RadiusNormData wordCover radius_expr radius_range radius_kernel radius_endpoint
        radius_trace radius_payment :=
      ⟨radiusFirstNormOriginal, radiusLastNormOriginal, radiusFirstDefined, radiusLastDefined, radiusFirstPositive,
        radiusLastPositive, radiusPhysical, radiusTraceOutput, radiusDifference⟩
    let radius_pairs : RadiusWitness.RadiusPairData wordCover stageGeom stageRadial canonical radius_expr
        radius_range radius_kernel radius_endpoint radius_trace radius_payment radius_norms :=
      ⟨radiusPhysicalCompared, radiusEndpointCompared, radiusPair, angularCompared,
        ⟨radiusTraceOutputOriginal, radiusDifferenceOriginal, radiusPhysicalComparedOriginal,
          radiusEndpointComparedOriginal, radiusPairOriginal, angularComparedOriginal⟩⟩
    let radius : RadiusWitness.RadiusBundle wordCover stageGeom stageRadial canonical :=
      ⟨radius_expr, radius_range, radius_kernel, radius_endpoint, radius_trace, radius_payment, radius_norms,
        radius_pairs⟩
    let assembly_potentials : RadiusWitness.ReadingPotentialData wordCover stageGeom stageRadial canonical radius :=
      ⟨firstName, lastName, period, firstPotential, lastPotential, reading,
        ⟨firstNameOriginal, lastNameOriginal, periodOriginal, firstPotentialOriginal⟩⟩
    let assembly_grouping : RadiusWitness.ReadingGroupingData wordCover stageGeom stageRadial canonical radius
        assembly_potentials :=
      ⟨lastPotentialOriginal, readingOriginal, traceCompared, traceComparedOriginal, reconstruction,
        reconstructionOriginal, grouping, groupingOriginal⟩
    let assembly : RadiusWitness.ReadingAssemblyBundle wordCover stageGeom stageRadial canonical radius :=
      ⟨assembly_potentials, assembly_grouping⟩
    let finish_obs : RadiusWitness.FinishObservationData wordCover stageGeom stageRadial canonical radius assembly
        :=
      ⟨sourceReading, sourceReadingOriginal, unitPhase, firstObservation, firstObservationOriginal,
        firstObservationFold, rawCompared, rawComparedOriginal⟩
    let finish_foldCompared : RadiusWitness.FinishFoldComparedData wordCover stageGeom stageRadial canonical radius
        assembly finish_obs :=
      ⟨periodCompared, periodComparedOriginal, firstCompared, firstComparedOriginal, onePositive, normUnitOriginal,
        normZero, normZeroOriginal⟩
    let finish_zeros : RadiusWitness.FinishZeroData wordCover stageGeom stageRadial canonical radius assembly
        finish_obs finish_foldCompared :=
      ⟨prefixZero, seedZero, potentialZero, initialCalibration,
        ⟨prefixZeroOriginal, seedZeroOriginal, potentialZeroOriginal, initialCalibrationOriginal⟩⟩
    let finish_completion : RadiusWitness.FinishCompletionData wordCover stageGeom stageRadial canonical radius
        assembly finish_obs finish_foldCompared finish_zeros :=
      ⟨seedOriginal, branch, correction, finished, finishedOriginal⟩
    let finish : RadiusWitness.FinishCalibrationBundle wordCover stageGeom stageRadial canonical radius assembly :=
      ⟨finish_obs, finish_foldCompared, finish_zeros, finish_completion⟩
    @FinishWitness.ofObservations wordCover stageGeom stageRadial canonical radius assembly finish
      actual actualOriginal⟩

end FinishFactories

end Finished

end CanonicalOutputs

end CoverOutputs

end CanonicalReadings

end Word.Oriented

end Purelib.RationalFunctions.Curve.RationalCurve.Logarithm

end
