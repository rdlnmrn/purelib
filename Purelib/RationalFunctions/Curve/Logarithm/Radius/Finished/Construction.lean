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
  unit.program unitUnitHead unitUnitView unitUnitOriginal unitUnitViewOriginal} {unitCount : Nat}

open Purelib.Approximation.Gaussian.Logarithm.Real.Progressive
open Purelib.Approximation.Gaussian.Logarithm.Local
open Purelib.Approximation.Rat.Logarithm
open Purelib.Approximation.Gaussian.Arithmetic
open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.Integration.Polynomial.Gaussian
open Purelib.Data.Gaussian.Norm.Basic (normSq)

variable {unitReference : RefinementProgram}
  {unitLocalProgram : RefinementProgram}
  {unitFirst : Rational → Canonical}
  {unitSecond : Rational → Canonical}
  {unitThird : Rational → Canonical}
  {unitReferenceAdmitted : unitReference.Admits unitFirst}
  {unitUnitAdmitted : unit.program.Admits unitSecond}
  {unitReduced : Canonical}
  {unitReducedOriginal : unitReduced = coordinate (Reduction.reducedArgument 2)}
  {unitBound : Gaussian.Norm.Basic.normSq unitReduced ≤ 1 / 9}
  {unitSourceCoordinate : Spatial.Coordinate 0 unitReduced}
  {unitLocalStages : ∀ depth, Purelib.Approximation.Gaussian.Logarithm.Local.Primitive.Stage
  unitSourceCoordinate depth}
  {unitLocalProgramOriginal : unitLocalProgram =
  Purelib.Approximation.Gaussian.Logarithm.Local.Primitive.program unitLocalStages (of_decide_eq_true
    rfl) unitBound}
  {unitThirdOriginal : ∀ time, 0 ≤ time → time ≤ 1 →
    (unitReduced - 0) * (2 / (1 - (Geometry.Rational.Affine.line 0 (unitReduced - 0) time) ^ 2)) = unitThird time}
  {unitReferenceStages : ∀ depth, RefinementProgram.PrimitiveStage unitReference depth}
  {unitMap : Rational → Rational}
  {unitTangent : Rational → Rational}
  {unitInitial : Rational}
  {unitTerminal : Rational}
  {unitInitial_eq : unitMap 0 = unitInitial}
  {unitTerminal_eq : unitMap 1 = unitTerminal}
  {unitInside : ∀ time, 0 ≤ time → time ≤ 1 → 0 ≤ unitMap time ∧ unitMap time ≤ 1}
  {unitTangentBound : Rational}
  {unitDisplacementBound : Rational}
  {unitRemainderBound : Rational}
  {unitTangentNonnegative : 0 ≤ unitTangentBound}
  {unitRemainderNonnegative : 0 ≤ unitRemainderBound}
  {unitTangent_le : ∀ time, 0 ≤ time → time ≤ 1 → unitTangent time ^ 2 ≤ unitTangentBound}
  {unitDisplacement : ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
    (unitMap x - unitMap y) ^ 2 ≤ unitDisplacementBound * (x - y) ^ 2}
  {unitRemainder : ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
    (unitMap x - unitMap y - unitTangent y * (x - y)) ^ 2 ≤ unitRemainderBound * (x - y) ^ 4}
  {unitIntervalChain : ∀ time, 0 ≤ time → time ≤ 1 →
    unitSecond time = unitFirst (unitInitial + (unitTerminal - unitInitial) * time) * (⟨unitTerminal -
    unitInitial, 0⟩ : Canonical)}
  {unitMappedChain : ∀ time, 0 ≤ time → time ≤ 1 →
    unitThird time = unitFirst (unitMap time) * (⟨unitTangent time, 0⟩ : Canonical)}
  {unitPayment : Rational}
  {unitPaymentOriginal : unitPayment = 8 * ((unitTangentBound + (unitTerminal - unitInitial) ^ 2) *
    unitReference.errorScale + unit.program.errorScale + unitLocalProgram.errorScale)}
  {unitLocalHead : CoherentNamed}
  {unitLocalGeometric : GeometricApproximation}
  {unitLocalHeadOriginal : unitLocalHead = unitLocalProgram.output}
  {unitLocalGeometricOriginal : unitLocalGeometric = unitLocalProgram.geometric}
  {unitLocalCompared : NamedEquivalent unitLocalHead.name unitLocalGeometric.toApproximation.toNamed}
  {unitLocalComparedOriginal : unitLocalCompared = Comparison.output_equivalent_geometric_ofObservations
    unitLocalProgram unitLocalHead unitLocalGeometric unitLocalHeadOriginal unitLocalGeometricOriginal}
  {unitLocalSource : GeometricApproximation}
  {unitLocalSourceOriginal : unitLocalSource =
  Purelib.Approximation.Gaussian.Logarithm.Local.Primitive.source unitReduced unitBound}
  {unitPrimitiveMeaning : NamedEquivalent unitLocalHead.name (PeriodMatrix.geometricNamed
  unitLocalSource).name}
  {unitPrimitiveMeaningOriginal : unitPrimitiveMeaning =
  Purelib.Approximation.Gaussian.Logarithm.Local.Primitive.output_equivalent_source_ofObservations
    unitLocalStages unitBound unitLocalProgram unitLocalProgramOriginal unitLocalSource unitLocalSourceOriginal
    unitLocalHead unitLocalGeometric
    unitLocalHeadOriginal unitLocalGeometricOriginal unitLocalCompared unitLocalComparedOriginal}
  {unitSourceMeaning : NamedEquivalent (PeriodMatrix.geometricNamed unitLocalSource).name Dyadic.Name.logTwo}
  {unitSourceMeaningOriginal : unitSourceMeaning = Local.Name.source_equivalent_ofExact
    (Named.exact (coordinate 2)) (Local.Domain.Chart.exact 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl)) 2
    (fun _candidate possible => possible) unitReduced unitReducedOriginal unitBound unitLocalSource
    unitLocalSourceOriginal}
  {unitUnitMeaning : NamedEquivalent unitUnitHead.name unitLocalHead.name}
  {unitUnitMeaningOriginal : Dyadic.Name.Calibration.UnitOriginal
    (reference := unitReference) (unit := unit.program) (localProgram := unitLocalProgram) (first := unitFirst)
    (second := unitSecond) (third := unitThird) (referenceAdmitted := unitReferenceAdmitted) (unitAdmitted :=
    unitUnitAdmitted)
    (reduced := unitReduced) (bound := unitBound) (sourceCoordinate := unitSourceCoordinate) (localStages :=
    unitLocalStages)
    (localProgramOriginal := unitLocalProgramOriginal) (thirdOriginal := unitThirdOriginal)
    (referenceStages := unitReferenceStages) (map := unitMap) (tangent := unitTangent) (initial := unitInitial)
    (terminal := unitTerminal) (initial_eq := unitInitial_eq) (terminal_eq := unitTerminal_eq) (inside := unitInside)
    (tangentBound := unitTangentBound) (displacementBound := unitDisplacementBound) (remainderBound :=
    unitRemainderBound)
    (tangentNonnegative := unitTangentNonnegative) (remainderNonnegative := unitRemainderNonnegative)
    (tangent_le := unitTangent_le) (displacement := unitDisplacement) (remainder := unitRemainder)
    (intervalChain := unitIntervalChain) (mappedChain := unitMappedChain) (payment := unitPayment)
    (paymentOriginal := unitPaymentOriginal) (unitHead := unitUnitHead) (localHead := unitLocalHead)
    (unitGeometric := unitUnitView) (localGeometric := unitLocalGeometric) (unitHeadOriginal := unitUnitOriginal)
    (localHeadOriginal := unitLocalHeadOriginal) (unitGeometricOriginal := unitUnitViewOriginal)
    (localGeometricOriginal := unitLocalGeometricOriginal) (unitCompared := unitUnitCompared)
    (unitComparedOriginal := unitUnitComparedOriginal) (localCompared := unitLocalCompared)
    (localComparedOriginal := unitLocalComparedOriginal)
    unitUnitMeaning}
  {unitLocalMeaning : NamedEquivalent unitLocalHead.name Dyadic.Name.logTwo}
  {unitLocalMeaningOriginal : Dyadic.Name.Calibration.LocalOriginal
    (localProgram := unitLocalProgram) (reduced := unitReduced) (reducedOriginal := unitReducedOriginal) (bound
    := unitBound)
    (sourceCoordinate := unitSourceCoordinate) (localStages := unitLocalStages)
    (localProgramOriginal := unitLocalProgramOriginal) (localHead := unitLocalHead) (localGeometric :=
    unitLocalGeometric)
    (localHeadOriginal := unitLocalHeadOriginal) (localGeometricOriginal := unitLocalGeometricOriginal)
    (localCompared := unitLocalCompared) (localComparedOriginal := unitLocalComparedOriginal)
    (localSource := unitLocalSource) (localSourceOriginal := unitLocalSourceOriginal)
    (primitiveMeaning := unitPrimitiveMeaning) (primitiveMeaningOriginal := unitPrimitiveMeaningOriginal)
    (sourceMeaning := unitSourceMeaning) (sourceMeaningOriginal := unitSourceMeaningOriginal)
    unitLocalMeaning}

open Purelib.Approximation.Gaussian.Coherent.Additive (equivalent_neg_of_add_zero coherentNeg_respects)
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product

variable (unitCalibration : Dyadic.Name.Calibration
    (reference := unitReference) (unit := unit.program) (localProgram := unitLocalProgram) (first := unitFirst)
    (second := unitSecond) (third := unitThird) (referenceAdmitted := unitReferenceAdmitted) (unitAdmitted :=
    unitUnitAdmitted)
    (reduced := unitReduced) (reducedOriginal := unitReducedOriginal) (bound := unitBound)
    (sourceCoordinate := unitSourceCoordinate) (localStages := unitLocalStages)
    (localProgramOriginal := unitLocalProgramOriginal) (thirdOriginal := unitThirdOriginal)
    (referenceStages := unitReferenceStages) (map := unitMap) (tangent := unitTangent) (initial := unitInitial)
    (terminal := unitTerminal) (initial_eq := unitInitial_eq) (terminal_eq := unitTerminal_eq) (inside := unitInside)
    (tangentBound := unitTangentBound) (displacementBound := unitDisplacementBound) (remainderBound :=
    unitRemainderBound)
    (tangentNonnegative := unitTangentNonnegative) (remainderNonnegative := unitRemainderNonnegative)
    (tangent_le := unitTangent_le) (displacement := unitDisplacement) (remainder := unitRemainder)
    (intervalChain := unitIntervalChain) (mappedChain := unitMappedChain) (payment := unitPayment)
    (paymentOriginal := unitPaymentOriginal) (unitHead := unitUnitHead) (localHead := unitLocalHead)
    (unitGeometric := unitUnitView) (localGeometric := unitLocalGeometric) (unitHeadOriginal := unitUnitOriginal)
    (localHeadOriginal := unitLocalHeadOriginal) (unitGeometricOriginal := unitUnitViewOriginal)
    (localGeometricOriginal := unitLocalGeometricOriginal) (unitCompared := unitUnitCompared)
    (unitComparedOriginal := unitUnitComparedOriginal) (localCompared := unitLocalCompared)
    (localComparedOriginal := unitLocalComparedOriginal) (localSource := unitLocalSource)
    (localSourceOriginal := unitLocalSourceOriginal) (primitiveMeaning := unitPrimitiveMeaning)
    (primitiveMeaningOriginal := unitPrimitiveMeaningOriginal) (sourceMeaning := unitSourceMeaning)
    (sourceMeaningOriginal := unitSourceMeaningOriginal)
    unitUnitMeaning unitUnitMeaningOriginal unitLocalMeaning unitLocalMeaningOriginal)
    (unitPeriodName : CoherentNamed) (unitPeriodOriginal : unitPeriodName.name = Dyadic.Name.logTwo)
    (unitRow : NamedEquivalent unitUnitHead.name
      (CoherentNamed.mul (CoherentNamed.Coherence.exact ((1 : Int) : Canonical)) unitPeriodName).name)
    (unitRowOriginal : unitRow = Dyadic.Name.Calibration.unitReading
      (reference := unitReference) (unit := unit.program) (localProgram := unitLocalProgram) (first := unitFirst)
      (second := unitSecond) (third := unitThird) (referenceAdmitted := unitReferenceAdmitted)
      (unitAdmitted := unitUnitAdmitted) (reduced := unitReduced) (reducedOriginal := unitReducedOriginal)
    (bound := unitBound)
      (sourceCoordinate := unitSourceCoordinate) (localStages := unitLocalStages)
      (localProgramOriginal := unitLocalProgramOriginal) (thirdOriginal := unitThirdOriginal)
      (referenceStages := unitReferenceStages) (map := unitMap) (tangent := unitTangent) (initial := unitInitial)
      (terminal := unitTerminal) (initial_eq := unitInitial_eq) (terminal_eq := unitTerminal_eq) (inside :=
        unitInside)
      (tangentBound := unitTangentBound) (displacementBound := unitDisplacementBound)
      (remainderBound := unitRemainderBound) (tangentNonnegative := unitTangentNonnegative)
      (remainderNonnegative := unitRemainderNonnegative) (tangent_le := unitTangent_le) (displacement :=
    unitDisplacement)
      (remainder := unitRemainder) (intervalChain := unitIntervalChain) (mappedChain := unitMappedChain)
      (payment := unitPayment) (paymentOriginal := unitPaymentOriginal) (unitHead := unitUnitHead) (localHead
    := unitLocalHead)
      (unitGeometric := unitUnitView) (localGeometric := unitLocalGeometric) (unitHeadOriginal := unitUnitOriginal)
      (localHeadOriginal := unitLocalHeadOriginal) (unitGeometricOriginal := unitUnitViewOriginal)
      (localGeometricOriginal := unitLocalGeometricOriginal) (unitCompared := unitUnitCompared)
      (unitComparedOriginal := unitUnitComparedOriginal) (localCompared := unitLocalCompared)
      (localComparedOriginal := unitLocalComparedOriginal) (localSource := unitLocalSource)
      (localSourceOriginal := unitLocalSourceOriginal) (primitiveMeaning := unitPrimitiveMeaning)
      (primitiveMeaningOriginal := unitPrimitiveMeaningOriginal) (sourceMeaning := unitSourceMeaning)
      (sourceMeaningOriginal := unitSourceMeaningOriginal)
      (unitMeaning := unitUnitMeaning) (unitOriginal := unitUnitMeaningOriginal)
      (localMeaning := unitLocalMeaning) (localOriginal := unitLocalMeaningOriginal) unitCalibration
    unitPeriodName unitPeriodOriginal)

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
    {firstOriginal : first.1 = start} {lastOriginal : (terminal word).1 = stop}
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
  segmentProgramOriginal (stagePreparations index 0) (stageCells index) (stageFirstPoints index) (stageLastPoints
    index)
    (stageFirstPoints_original index) (stageLastPoints_original index) (stageDefined index)
    (stageCurves index 1) (stageChords_original index) (stageChords index) (stageChordPivots index)
      (stageChordPivotsOriginal index)
    (stageChordMinimum index) (stageChordCeiling index) (stageChordMinimumOriginal index) (stageChordCeilingOriginal
      index)
    (stageChordExpressions index) (stageChordExpressionsOriginal index) (stageChordNumeratorBound index)
    (stageChordNumeratorBoundOriginal index) (stageChordReciprocal index) (stageChordReciprocalOriginal index)
    (stageChordScaled index) (stageChordResidual index) (stageChordScaledOriginal index) (stageChordResidualOriginal
      index)
    (stageChordBlock index) (stageChordBlockOriginal index) (stagePrograms index 1)}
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
  {stageRadialComparisonOriginal : stageRadialComparison = partition_word_compare stageRadialCurves
    (fun index => Line.Radial.cuts (stagePoint (stageStarts index)) (stagePoint (stageFinishes index)))
    stageRadialPartitions (fun index => Line.Radial.cellAt (stageRadialPartitions.get index)) (fun _ _ => rfl)
    stageRadialWhole stageRadialPhysical stageChordPrograms stageRadialPrograms 1
    (canonicalChordAdmissions (curves := stageCurves) (preparations := stagePreparations) (cells := stageCells)
      (firstPoints :=
      stageFirstPoints) (lastPoints := stageLastPoints) (firstPoints_original := stageFirstPoints_original)
        (lastPoints_original :=
      stageLastPoints_original) (defined := stageDefined) (chords_original := stageChords_original) (programs :=
        stagePrograms) (chords
      := stageChords) (chordPivots := stageChordPivots) (chordPivotsOriginal := stageChordPivotsOriginal)
        (chordMinimum :=
      stageChordMinimum) (chordCeiling := stageChordCeiling) (chordMinimumOriginal := stageChordMinimumOriginal)
      (chordCeilingOriginal := stageChordCeilingOriginal) (chordExpressions := stageChordExpressions)
        (chordExpressionsOriginal
      := stageChordExpressionsOriginal) (chordNumeratorBound := stageChordNumeratorBound) (chordNumeratorBoundOriginal
        :=
      stageChordNumeratorBoundOriginal) (chordReciprocal := stageChordReciprocal) (chordReciprocalOriginal :=
      stageChordReciprocalOriginal) (chordScaled := stageChordScaled) (chordResidual := stageChordResidual)
        (chordScaledOriginal :=
      stageChordScaledOriginal) (chordResidualOriginal := stageChordResidualOriginal) (chordBlock := stageChordBlock)
      (chordBlockOriginal := stageChordBlockOriginal) (chordConstructorOriginal := stageChordConstructorOriginal)
      (pointFirstOriginal := stagePointFirstOriginal) (pointLastOriginal := stagePointLastOriginal) (radialCurves :=
      stageRadialCurves) (radialCurvesOriginal := stageRadialCurvesOriginal) (radialWhole := stageRadialWhole)
        (chordPrograms :=
      stageChordPrograms) (chordProgramsOriginal := stageChordProgramsOriginal))
    (canonicalCellAdmissions (radialPartitions := stageRadialPartitions) (radialBanks := stageRadialBanks)
      (radialPhysical :=
      stageRadialPhysical) (radialPhysicalOriginal := stageRadialPhysicalOriginal) (radialPrograms :=
        stageRadialPrograms)
      (radialProgramsOriginal := stageRadialProgramsOriginal)) stageRadialRows stageRadialRowsOriginal stageWord
      stageRadialOccurrences
    (stageRadialInventory.trans (Source.Primitive.wordCells_eq _ _))
    stageChordHeads stageChordHeadsOriginal stageRadialHeads stageRadialHeadsOriginal stageChordOutput
      stageRadialOutput
    stageChordGeometric stageRadialGeometric (canonicalChordOutputOriginal (chordPrograms := stageChordPrograms)
      (chordProgramsOriginal := stageChordProgramsOriginal) (word := stageWord) (chordOutput := stageChordOutput)
      (chordOutputOriginal := stageChordOutputOriginal)) stageRadialOutputOriginal
    stageChordGeometricOriginal stageRadialGeometricOriginal}
  {stageSourceComparison : RefinementProgram.OutputSumComparison
  (stageWord.map (fun index => stagePrograms index 0)) (stageWord.map (fun index => stagePrograms index 1))}
  {stageSourceGeometric : GeometricApproximation}
  {stageSourceGeometricOriginal : stageSourceGeometric = RefinementProgram.geometricSum
  (stageWord.map (fun index => stagePrograms index 0))}
  {stageSourceChordGeometricOriginal : stageChordGeometric = RefinementProgram.geometricSum
  (stageWord.map (fun index => stagePrograms index 1))}
  (stageSourceComparisonOriginal : stageSourceComparison =
      segment_word_compare_ofSourcesAndWholeObservations stageCurves stageIntervals stagePreparations
      stageImaginary stagePartials stagePartials_original
      stagePivots stageTransverses stagePivotDerivatives stageTransverseDerivatives stagePivots_original
        stageTransverses_original
      stagePivotDerivatives_original stageTransverseDerivatives_original stageRadii stageFactors stageFactors_original
      stageCells stageSourcePivots_original stageSourceTransverses_original stageFirstPoints stageLastPoints
      stageFirstPoints_original stageLastPoints_original stageDefined stageChords_original
        stageChordIntervals_original
      stageValues stageFloors stageSourceFloors_original stageChordFloors_original stageRadiusBounds stagePrograms
        stageCommon
        stageSourceHeads stageTargetHeads stageSourceHeads_original stageTargetHeads_original
        stageRaw stageRawOriginal stageLower stageUpper stageNumeratorBound stageSources stageSourceProgramsOriginal
          stageChords stageChordPivots
      stageChordPivotsOriginal stageChordMinimum stageChordCeiling stageChordMinimumOriginal stageChordCeilingOriginal
        stageChordExpressions
      stageChordExpressionsOriginal stageChordNumeratorBound stageChordNumeratorBoundOriginal stageChordReciprocal
        stageChordReciprocalOriginal
      stageChordScaled stageChordResidual stageChordScaledOriginal stageChordResidualOriginal stageChordBlock
        stageChordBlockOriginal
        stageChordConstructorOriginal
      stageCommonLower stageCommonUpper stageCommonBound stageCommonSources stageCommonOriginal stageWord leafOutput
        stageChordOutput
        stageSourceOutputOriginal stageChordOutputOriginal
      stageSourceGeometric stageChordGeometric
      stageSourceGeometricOriginal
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
  {canonicalControllerOriginal : canonicalController = Primitive.word_output_equivalent_of_prefixes
      canonicalSource canonicalPeriod canonicalPeriodOriginal
      (fun point : Canonical => point) canonicalChords.first canonicalChords.last canonicalChords.curves
        canonicalChords.curves_original
      canonicalChords.preparations canonicalChords.comparisons canonicalPartitions canonicalMatrices
        canonicalRestricted canonicalMinimum
      (Chords.saved_matrices canonicalChords canonicalPartitions canonicalRadial canonicalMatrices
        canonicalMatrixOriginal)
      (Chords.saved_restricted canonicalChords canonicalPartitions canonicalRadial canonicalMatrices
        canonicalRestricted canonicalMatrixOriginal canonicalRestrictedOriginal)
      (Chords.saved_minimum canonicalChords canonicalPartitions canonicalRadial canonicalMinimum
        canonicalMinimumOriginal)
      canonicalPhysicalRows canonicalProjectedRows canonicalPrograms
      (Chords.saved_admitted canonicalChords canonicalPartitions canonicalRadial canonicalPhysicalRows
        canonicalPhysicalOriginal canonicalPrograms canonicalProgramsOriginal)
      (Chords.saved_path canonicalChords canonicalFirstPoint canonicalLastPoint canonicalFirstPointOriginal
        canonicalLastPointOriginal canonicalWord canonicalWordOriginal)
      canonicalOccurrences canonicalOccurrencesOriginal stageRadialGeometric canonicalGeometricOriginal
      canonicalWhole.traversal.initial.direction canonicalWhole.traversal.terminal.direction canonicalInitial
        canonicalTerminal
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
      canonicalFirstFoldOriginal canonicalLastFoldOriginal canonicalHeads canonicalHeadsOriginal canonicalQuarters
        canonicalQuartersOriginal canonicalInitialOutput canonicalTerminalOutput
      canonicalInitialOutputOriginal canonicalTerminalOutputOriginal stageRadialOutput canonicalSourceOutputOriginal
        canonicalFirstRawOutput canonicalLastRawOutput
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
  (Chords.output_equivalent_ofPrefixComparison
    canonicalChords canonicalWhole canonicalIntervalOriginal canonicalCoverOriginal canonicalDomain
      canonicalFirstPoint canonicalLastPoint canonicalFirstPointOriginal canonicalLastPointOriginal
    canonicalFirstDefined canonicalLastDefined canonicalPartitions canonicalRadial canonicalMatrices
      canonicalRestricted canonicalMinimum canonicalMatrixOriginal canonicalRestrictedOriginal
    canonicalMinimumOriginal canonicalPhysicalRows canonicalPhysicalOriginal canonicalProjectedRows canonicalPrograms
      canonicalProgramsOriginal canonicalWord canonicalWordOriginal
    canonicalSource canonicalPeriod canonicalPeriodOriginal canonicalOccurrences canonicalOccurrencesOriginal
      stageRadialGeometric canonicalGeometricOriginal canonicalInitial canonicalTerminal
    canonicalFirstRaw canonicalLastRaw canonicalPeriodFold canonicalFirstFold canonicalLastFold
      canonicalFirstRawOriginal canonicalLastRawOriginal canonicalPeriodGeometricOriginal
    canonicalFirstFoldOriginal canonicalLastFoldOriginal canonicalHeads canonicalHeadsOriginal canonicalQuarters
      canonicalQuartersOriginal canonicalInitialOutput canonicalTerminalOutput
    stageRadialOutput canonicalInitialOutputOriginal canonicalTerminalOutputOriginal canonicalSourceOutputOriginal
      canonicalFirstRawOutput canonicalLastRawOutput
    canonicalPeriodOutputOriginal canonicalController canonicalControllerOriginal))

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
        radiusFactor first.1}
  {radiusEndpointLast : radiusEndpointInterval.finish =
      Quotient.normalize radiusNumerator radiusDenominator Primitive.unitInterval (-radiusLowerValue)
        radiusFactor (Word.Oriented.terminal word).1}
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
  {radiusFirstNormOriginal : radiusFirstNorm = Gaussian.Norm.Basic.normSq (curve.point first.1)}
  {radiusLastNormOriginal : radiusLastNorm = Gaussian.Norm.Basic.normSq (curve.point
  (Word.Oriented.terminal word).1)}
  {radiusFirstDefined : curve.denominatorAt first.1 ≠ 0}
  {radiusLastDefined : curve.denominatorAt (Word.Oriented.terminal word).1 ≠ 0}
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
    (unitReference := unitReference)
    (unitLocalProgram := unitLocalProgram)
    (unitFirst := unitFirst)
    (unitSecond := unitSecond)
    (unitThird := unitThird)
    (unitReferenceAdmitted := unitReferenceAdmitted)
    (unitUnitAdmitted := unitUnitAdmitted)
    (unitReduced := unitReduced)
    (unitReducedOriginal := unitReducedOriginal)
    (unitBound := unitBound)
    (unitSourceCoordinate := unitSourceCoordinate)
    (unitLocalStages := unitLocalStages)
    (unitLocalProgramOriginal := unitLocalProgramOriginal)
    (unitThirdOriginal := unitThirdOriginal)
    (unitReferenceStages := unitReferenceStages)
    (unitMap := unitMap)
    (unitTangent := unitTangent)
    (unitInitial := unitInitial)
    (unitTerminal := unitTerminal)
    (unitInitial_eq := unitInitial_eq)
    (unitTerminal_eq := unitTerminal_eq)
    (unitInside := unitInside)
    (unitTangentBound := unitTangentBound)
    (unitDisplacementBound := unitDisplacementBound)
    (unitRemainderBound := unitRemainderBound)
    (unitTangentNonnegative := unitTangentNonnegative)
    (unitRemainderNonnegative := unitRemainderNonnegative)
    (unitTangent_le := unitTangent_le)
    (unitDisplacement := unitDisplacement)
    (unitRemainder := unitRemainder)
    (unitIntervalChain := unitIntervalChain)
    (unitMappedChain := unitMappedChain)
    (unitPayment := unitPayment)
    (unitPaymentOriginal := unitPaymentOriginal)
    (unitLocalHead := unitLocalHead)
    (unitLocalGeometric := unitLocalGeometric)
    (unitLocalHeadOriginal := unitLocalHeadOriginal)
    (unitLocalGeometricOriginal := unitLocalGeometricOriginal)
    (unitLocalCompared := unitLocalCompared)
    (unitLocalComparedOriginal := unitLocalComparedOriginal)
    (unitLocalSource := unitLocalSource)
    (unitLocalSourceOriginal := unitLocalSourceOriginal)
    (unitPrimitiveMeaning := unitPrimitiveMeaning)
    (unitPrimitiveMeaningOriginal := unitPrimitiveMeaningOriginal)
    (unitSourceMeaning := unitSourceMeaning)
    (unitSourceMeaningOriginal := unitSourceMeaningOriginal)
    (unitUnitMeaning := unitUnitMeaning)
    (unitUnitMeaningOriginal := unitUnitMeaningOriginal)
    (unitLocalMeaning := unitLocalMeaning)
    (unitLocalMeaningOriginal := unitLocalMeaningOriginal)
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
      {unit :
        DyadicSource 1}
      {unitUnitHead :
        CoherentNamed}
      {unitUnitView :
        GeometricApproximation}
      {unitUnitOriginal :
        unitUnitHead = unit.program.output}
      {unitUnitViewOriginal :
        unitUnitView =
        unit.program.geometric}
      {unitUnitCompared :
        NamedEquivalent unitUnitHead.name unitUnitView.toApproximation.toNamed}
      {unitUnitComparedOriginal :
        unitUnitCompared = Comparison.output_equivalent_geometric_ofObservations
        unit.program unitUnitHead unitUnitView unitUnitOriginal unitUnitViewOriginal}
      {unitReference :
        RefinementProgram}
      {unitLocalProgram :
        RefinementProgram}
      {unitFirst :
        Rational → Canonical}
      {unitSecond :
        Rational → Canonical}
      {unitThird :
        Rational → Canonical}
      {unitReferenceAdmitted :
        unitReference.Admits unitFirst}
      {unitUnitAdmitted :
        unit.program.Admits unitSecond}
      {unitReduced :
        Canonical}
      {unitReducedOriginal :
        unitReduced = coordinate (Reduction.reducedArgument 2)}
      {unitBound :
        Gaussian.Norm.Basic.normSq unitReduced ≤ 1 / 9}
      {unitSourceCoordinate :
        Spatial.Coordinate 0 unitReduced}
      {unitLocalStages :
        ∀ depth, Local.Primitive.Stage
        unitSourceCoordinate depth}
      {unitLocalProgramOriginal :
        unitLocalProgram =
        Local.Primitive.program unitLocalStages (of_decide_eq_true
        rfl) unitBound}
      {unitThirdOriginal :
        ∀ time, 0 ≤ time → time ≤ 1 →
        (unitReduced - 0) * (2 / (1 - (Geometry.Rational.Affine.line 0 (unitReduced - 0) time) ^ 2)) = unitThird
        time}
      {unitReferenceStages :
        ∀ depth, RefinementProgram.PrimitiveStage unitReference depth}
      {unitMap :
        Rational → Rational}
      {unitTangent :
        Rational → Rational}
      {unitInitial :
        Rational}
      {unitTerminal :
        Rational}
      {unitInitial_eq :
        unitMap 0 = unitInitial}
      {unitTerminal_eq :
        unitMap 1 = unitTerminal}
      {unitInside :
        ∀ time, 0 ≤ time → time ≤ 1 → 0 ≤ unitMap time ∧ unitMap time ≤ 1}
      {unitTangentBound :
        Rational}
      {unitDisplacementBound :
        Rational}
      {unitRemainderBound :
        Rational}
      {unitTangentNonnegative :
        0 ≤ unitTangentBound}
      {unitRemainderNonnegative :
        0 ≤ unitRemainderBound}
      {unitTangent_le :
        ∀ time, 0 ≤ time → time ≤ 1 → unitTangent time ^ 2 ≤ unitTangentBound}
      {unitDisplacement :
        ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
        (unitMap x - unitMap y) ^ 2 ≤ unitDisplacementBound * (x - y) ^ 2}
      {unitRemainder :
        ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
        (unitMap x - unitMap y - unitTangent y * (x - y)) ^ 2 ≤ unitRemainderBound * (x - y) ^ 4}
      {unitIntervalChain :
        ∀ time, 0 ≤ time → time ≤ 1 →
        unitSecond time = unitFirst (unitInitial + (unitTerminal - unitInitial) * time) * (⟨unitTerminal -
        unitInitial, 0⟩ : Canonical)}
      {unitMappedChain :
        ∀ time, 0 ≤ time → time ≤ 1 →
        unitThird time = unitFirst (unitMap time) * (⟨unitTangent time, 0⟩ : Canonical)}
      {unitPayment :
        Rational}
      {unitPaymentOriginal :
        unitPayment = 8 * ((unitTangentBound + (unitTerminal - unitInitial) ^ 2) *
        unitReference.errorScale + unit.program.errorScale + unitLocalProgram.errorScale)}
      {unitLocalHead :
        CoherentNamed}
      {unitLocalGeometric :
        GeometricApproximation}
      {unitLocalHeadOriginal :
        unitLocalHead = unitLocalProgram.output}
      {unitLocalGeometricOriginal :
        unitLocalGeometric = unitLocalProgram.geometric}
      {unitLocalCompared :
        NamedEquivalent unitLocalHead.name unitLocalGeometric.toApproximation.toNamed}
      {unitLocalComparedOriginal :
        unitLocalCompared = Comparison.output_equivalent_geometric_ofObservations
        unitLocalProgram unitLocalHead unitLocalGeometric unitLocalHeadOriginal unitLocalGeometricOriginal}
      {unitLocalSource :
        GeometricApproximation}
      {unitLocalSourceOriginal :
        unitLocalSource =
        Local.Primitive.source unitReduced unitBound}
      {unitPrimitiveMeaning :
        NamedEquivalent unitLocalHead.name (PeriodMatrix.geometricNamed
        unitLocalSource).name}
      {unitPrimitiveMeaningOriginal :
        unitPrimitiveMeaning =
        Local.Primitive.output_equivalent_source_ofObservations
        unitLocalStages unitBound unitLocalProgram unitLocalProgramOriginal unitLocalSource
        unitLocalSourceOriginal
        unitLocalHead unitLocalGeometric
        unitLocalHeadOriginal unitLocalGeometricOriginal unitLocalCompared unitLocalComparedOriginal}
      {unitSourceMeaning :
        NamedEquivalent (PeriodMatrix.geometricNamed unitLocalSource).name Dyadic.Name.logTwo}
      {unitSourceMeaningOriginal :
        unitSourceMeaning = Local.Name.source_equivalent_ofExact
        (Named.exact (coordinate 2)) (Local.Domain.Chart.exact 2 (of_decide_eq_true rfl) (of_decide_eq_true
        rfl)) 2
        (fun _candidate possible => possible) unitReduced unitReducedOriginal unitBound unitLocalSource
        unitLocalSourceOriginal}
      {unitUnitMeaning :
        NamedEquivalent unitUnitHead.name unitLocalHead.name}
      {unitUnitMeaningOriginal :
        Dyadic.Name.Calibration.UnitOriginal
        (reference := unitReference) (unit := unit.program) (localProgram := unitLocalProgram) (first :=
        unitFirst)
        (second := unitSecond) (third := unitThird) (referenceAdmitted := unitReferenceAdmitted) (unitAdmitted
        :=
        unitUnitAdmitted)
        (reduced := unitReduced) (bound := unitBound) (sourceCoordinate := unitSourceCoordinate) (localStages :=
        unitLocalStages)
        (localProgramOriginal := unitLocalProgramOriginal) (thirdOriginal := unitThirdOriginal)
        (referenceStages := unitReferenceStages) (map := unitMap) (tangent := unitTangent) (initial :=
        unitInitial)
        (terminal := unitTerminal) (initial_eq := unitInitial_eq) (terminal_eq := unitTerminal_eq) (inside :=
        unitInside)
        (tangentBound := unitTangentBound) (displacementBound := unitDisplacementBound) (remainderBound :=
        unitRemainderBound)
        (tangentNonnegative := unitTangentNonnegative) (remainderNonnegative := unitRemainderNonnegative)
        (tangent_le := unitTangent_le) (displacement := unitDisplacement) (remainder := unitRemainder)
        (intervalChain := unitIntervalChain) (mappedChain := unitMappedChain) (payment := unitPayment)
        (paymentOriginal := unitPaymentOriginal) (unitHead := unitUnitHead) (localHead := unitLocalHead)
        (unitGeometric := unitUnitView) (localGeometric := unitLocalGeometric) (unitHeadOriginal :=
        unitUnitOriginal)
        (localHeadOriginal := unitLocalHeadOriginal) (unitGeometricOriginal := unitUnitViewOriginal)
        (localGeometricOriginal := unitLocalGeometricOriginal) (unitCompared := unitUnitCompared)
        (unitComparedOriginal := unitUnitComparedOriginal) (localCompared := unitLocalCompared)
        (localComparedOriginal := unitLocalComparedOriginal)
        unitUnitMeaning}
      {unitLocalMeaning :
        NamedEquivalent unitLocalHead.name Dyadic.Name.logTwo}
      {unitLocalMeaningOriginal :
        Dyadic.Name.Calibration.LocalOriginal
        (localProgram := unitLocalProgram) (reduced := unitReduced) (reducedOriginal := unitReducedOriginal)
        (bound
        := unitBound)
        (sourceCoordinate := unitSourceCoordinate) (localStages := unitLocalStages)
        (localProgramOriginal := unitLocalProgramOriginal) (localHead := unitLocalHead) (localGeometric :=
        unitLocalGeometric)
        (localHeadOriginal := unitLocalHeadOriginal) (localGeometricOriginal := unitLocalGeometricOriginal)
        (localCompared := unitLocalCompared) (localComparedOriginal := unitLocalComparedOriginal)
        (localSource := unitLocalSource) (localSourceOriginal := unitLocalSourceOriginal)
        (primitiveMeaning := unitPrimitiveMeaning) (primitiveMeaningOriginal := unitPrimitiveMeaningOriginal)
        (sourceMeaning := unitSourceMeaning) (sourceMeaningOriginal := unitSourceMeaningOriginal)
        unitLocalMeaning}
      {unitCalibration :
        Dyadic.Name.Calibration
        (reference := unitReference) (unit := unit.program) (localProgram := unitLocalProgram) (first :=
        unitFirst)
        (second := unitSecond) (third := unitThird) (referenceAdmitted := unitReferenceAdmitted) (unitAdmitted
        :=
        unitUnitAdmitted)
        (reduced := unitReduced) (reducedOriginal := unitReducedOriginal) (bound := unitBound)
        (sourceCoordinate := unitSourceCoordinate) (localStages := unitLocalStages)
        (localProgramOriginal := unitLocalProgramOriginal) (thirdOriginal := unitThirdOriginal)
        (referenceStages := unitReferenceStages) (map := unitMap) (tangent := unitTangent) (initial :=
        unitInitial)
        (terminal := unitTerminal) (initial_eq := unitInitial_eq) (terminal_eq := unitTerminal_eq) (inside :=
        unitInside)
        (tangentBound := unitTangentBound) (displacementBound := unitDisplacementBound) (remainderBound :=
        unitRemainderBound)
        (tangentNonnegative := unitTangentNonnegative) (remainderNonnegative := unitRemainderNonnegative)
        (tangent_le := unitTangent_le) (displacement := unitDisplacement) (remainder := unitRemainder)
        (intervalChain := unitIntervalChain) (mappedChain := unitMappedChain) (payment := unitPayment)
        (paymentOriginal := unitPaymentOriginal) (unitHead := unitUnitHead) (localHead := unitLocalHead)
        (unitGeometric := unitUnitView) (localGeometric := unitLocalGeometric) (unitHeadOriginal :=
        unitUnitOriginal)
        (localHeadOriginal := unitLocalHeadOriginal) (unitGeometricOriginal := unitUnitViewOriginal)
        (localGeometricOriginal := unitLocalGeometricOriginal) (unitCompared := unitUnitCompared)
        (unitComparedOriginal := unitUnitComparedOriginal) (localCompared := unitLocalCompared)
        (localComparedOriginal := unitLocalComparedOriginal) (localSource := unitLocalSource)
        (localSourceOriginal := unitLocalSourceOriginal) (primitiveMeaning := unitPrimitiveMeaning)
        (primitiveMeaningOriginal := unitPrimitiveMeaningOriginal) (sourceMeaning := unitSourceMeaning)
        (sourceMeaningOriginal := unitSourceMeaningOriginal)
        unitUnitMeaning unitUnitMeaningOriginal unitLocalMeaning unitLocalMeaningOriginal}
      {unitPeriodName :
        CoherentNamed}
      {unitPeriodOriginal :
        unitPeriodName.name = Dyadic.Name.logTwo}
      {unitRow :
        NamedEquivalent unitUnitHead.name
        (CoherentNamed.mul (CoherentNamed.Coherence.exact ((1 : Int) : Canonical)) unitPeriodName).name}
      {unitRowOriginal :
        unitRow = Dyadic.Name.Calibration.unitReading
        (reference := unitReference) (unit := unit.program) (localProgram := unitLocalProgram) (first :=
        unitFirst)
        (second := unitSecond) (third := unitThird) (referenceAdmitted := unitReferenceAdmitted)
        (unitAdmitted := unitUnitAdmitted) (reduced := unitReduced) (reducedOriginal := unitReducedOriginal)
        (bound := unitBound)
        (sourceCoordinate := unitSourceCoordinate) (localStages := unitLocalStages)
        (localProgramOriginal := unitLocalProgramOriginal) (thirdOriginal := unitThirdOriginal)
        (referenceStages := unitReferenceStages) (map := unitMap) (tangent := unitTangent) (initial :=
        unitInitial)
        (terminal := unitTerminal) (initial_eq := unitInitial_eq) (terminal_eq := unitTerminal_eq) (inside :=
        unitInside)
        (tangentBound := unitTangentBound) (displacementBound := unitDisplacementBound)
        (remainderBound := unitRemainderBound) (tangentNonnegative := unitTangentNonnegative)
        (remainderNonnegative := unitRemainderNonnegative) (tangent_le := unitTangent_le) (displacement :=
        unitDisplacement)
        (remainder := unitRemainder) (intervalChain := unitIntervalChain) (mappedChain := unitMappedChain)
        (payment := unitPayment) (paymentOriginal := unitPaymentOriginal) (unitHead := unitUnitHead) (localHead
        := unitLocalHead)
        (unitGeometric := unitUnitView) (localGeometric := unitLocalGeometric) (unitHeadOriginal :=
        unitUnitOriginal)
        (localHeadOriginal := unitLocalHeadOriginal) (unitGeometricOriginal := unitUnitViewOriginal)
        (localGeometricOriginal := unitLocalGeometricOriginal) (unitCompared := unitUnitCompared)
        (unitComparedOriginal := unitUnitComparedOriginal) (localCompared := unitLocalCompared)
        (localComparedOriginal := unitLocalComparedOriginal) (localSource := unitLocalSource)
        (localSourceOriginal := unitLocalSourceOriginal) (primitiveMeaning := unitPrimitiveMeaning)
        (primitiveMeaningOriginal := unitPrimitiveMeaningOriginal) (sourceMeaning := unitSourceMeaning)
        (sourceMeaningOriginal := unitSourceMeaningOriginal)
        (unitMeaning := unitUnitMeaning) (unitOriginal := unitUnitMeaningOriginal)
        (localMeaning := unitLocalMeaning) (localOriginal := unitLocalMeaningOriginal) unitCalibration
        unitPeriodName unitPeriodOriginal}
      {curve :
        RationalCurve}
      {start :
        Rational}
      {stop :
        Rational}
      {first :
        BranchAt curve}
      {targets :
        List (BranchAt curve)}
      {prepared :
        Turning.Prepared curve start stop}
      {word :
        Oriented prepared.differential first targets}
      {positions :
        List (Fin targets.length)}
      {positionsOriginal :
        positions = word.positions}
      {partials :
        Data.Vector (DensePolynomial Rational) 2}
      {partialsOriginal :
        partials = prepared.edge.derivatives}
      {raw :
        RationalPolynomial}
      {rawOriginal :
        raw = prepared.turningExpression partials 1}
      {defined :
        ∀ time, 0 ≤ time → time ≤ 1 → curve.denominatorAt (start + (stop - start) * time) ≠ 0}
      {singletons :
        ∀ index : Fin targets.length, ∀ stage, ∃ model,
        ((Cell.Oriented.primitive (word.step index)).program.model stage).cells = [model]}
      {firstOriginal :
        first.1 = start}
      {lastOriginal :
        (Word.Oriented.terminal word).1 = stop}
      {factor :
        Rational}
      {factorOriginal :
        factor = (stop - start)⁻¹}
      {spanNonzero :
        stop - start ≠ 0}
      {parameter :
        Fin targets.length → Rational → Rational}
      {tangent :
        Fin targets.length → Rational → Rational}
      {parameterOriginal :
        ∀ index time, 0 ≤ time → time ≤ 1 → parameter index time =
        factor * (((Cell.Oriented.map (word.step index)).eval (Gaussian.Cast.Path.ofCoordinate time)).re -
        start)}
      {tangentOriginal :
        ∀ index time, 0 ≤ time → time ≤ 1 → tangent index time =
        factor * ((Cell.Oriented.map (word.step index)).derivativeEval (Gaussian.Cast.Path.ofCoordinate
        time)).re}
      {inside :
        ∀ index time, 0 ≤ time → time ≤ 1 → 0 ≤ parameter index time ∧ parameter index time ≤ 1}
      {tangentBound :
        Fin targets.length → Rational}
      {displacementBound :
        Fin targets.length → Rational}
      {remainderBound :
        Fin targets.length → Rational}
      {tangent_le :
        ∀ index time, 0 ≤ time → time ≤ 1 → tangent index time ^ 2 ≤ tangentBound index}
      {displacement :
        ∀ index x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
        (parameter index x - parameter index y) ^ 2 ≤ displacementBound index * (x - y) ^ 2}
      {remainder :
        ∀ index x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
        (parameter index x - parameter index y - tangent index y * (x - y)) ^ 2 ≤
        remainderBound index * (x - y) ^ 4}
      {path :
        PrimitivePath (BranchAt.output first) (BranchAt.output (Word.Oriented.terminal word))}
      {pathOriginal :
        path = primitiveTo word (Word.Oriented.terminal word) rfl}
      {integral :
        PrimitivePath.Integral path}
      {sourceGeometric :
        GeometricApproximation}
      {referenceGeometric :
        GeometricApproximation}
      {projected :
        GeometricApproximation}
      {sourceOriginal :
        sourceGeometric = RefinementProgram.geometricSum path.programs}
      {sourceComparison :
        Equivalence.NamedEquivalent integral.output.name
        (PeriodMatrix.geometricNamed sourceGeometric).name}
      {comparisonOriginal :
        sourceComparison = integral.geometricComparison sourceGeometric sourceOriginal}
      {projectionOriginal :
        projected = (GeometricApproximation.exact Gaussian.Constants.inverseTwoI).mul
        (sourceGeometric.sub sourceGeometric.conj)}
      {interval :
        Interval.Bounds}
      {cover :
        Turn.Path.Cover prepared.edge interval}
      {leaves :
        List (Turn.Path.Cover.Leaf prepared.edge)}
      {physical :
        Fin leaves.length → Partition.Interval}
      {floor :
        Rational}
      {upper :
        Rational}
      {numeratorFactor :
        Rational}
      {bank :
        Turning.Prepared.CoverSources prepared interval cover leaves physical raw floor upper
        numeratorFactor}
      {referenceGeometricOriginal :
        referenceGeometric = bank.whole.program.geometric}
      {sourceMeaning :
        Equivalence.NamedEquivalent integral.output.name (PeriodMatrix.geometricNamed sourceGeometric).name ×
        Equivalence.NamedEquivalent (PeriodMatrix.geometricNamed projected).name bank.output.name}
      {sourceMeaningOriginal :
        sourceMeaning = imaginary_whole_outputs_ofObservations prepared word
        positions positionsOriginal partials partialsOriginal raw rawOriginal
        floor upper ((stop - start) ^ 2 * numeratorFactor) bank.whole defined singletons
        firstOriginal lastOriginal factor factorOriginal spanNonzero parameter tangent parameterOriginal
        tangentOriginal
        inside tangentBound displacementBound remainderBound tangent_le displacement remainder
        path pathOriginal integral sourceGeometric referenceGeometric projected sourceOriginal sourceComparison
        comparisonOriginal projectionOriginal bank.output bank.output_original referenceGeometricOriginal}
      {initial :
        interval.lower = start}
      {terminal :
        interval.upper = stop}
      {proper :
        start < stop}
      {reciprocal :
        Rational}
      {reciprocalOriginal :
        reciprocal = (stop - start)⁻¹}
      {normalized :
        List Partition.Interval}
      {countOriginal :
        normalized.length = leaves.length}
      {normalizedOriginal :
        ∀ index : Fin normalized.length, normalized[index.val]'index.isLt =
        Partition.Affine.normalize ⟨start, stop⟩ reciprocal reciprocalOriginal (physical (Fin.cast countOriginal
        index))}
      {coverWord :
        List RefinementProgram}
      {coverWordOriginal :
        coverWord = bank.word}
      {leafOutput :
        CoherentNamed}
      {leafOutputOriginal :
        leafOutput = RefinementProgram.outputSum coverWord}
      {leafGeometric :
        GeometricApproximation}
      {leafGeometricOriginal :
        leafGeometric = RefinementProgram.geometricSum coverWord}
      {coverComparison :
        Equivalence.NamedEquivalent bank.output.name leafOutput.name}
      {coverComparisonOriginal :
        coverComparison = bank.output_equivalent_ofObservations
        (positive := Rat.Fraction.Cast.Order.natCast_pos_direct (n := 1) (Nat.zero_lt_succ 0))
        partials partialsOriginal rawOriginal initial terminal proper defined reciprocal reciprocalOriginal
        normalized countOriginal normalizedOriginal coverWord coverWordOriginal leafOutput leafOutputOriginal
        referenceGeometric leafGeometric referenceGeometricOriginal leafGeometricOriginal}
      {stageCount :
        Nat}
      {stageCurves :
        Fin stageCount → Fin 2 → RationalCurve}
      {stageIntervals :
        Fin stageCount → Fin 2 → Interval.Bounds}
      {stagePreparations :
        ∀ occurrence side,
        Prepared (stageCurves occurrence side) (stageIntervals occurrence side).lower (stageIntervals occurrence
        side).upper}
      {stageImaginary :
        Fin stageCount → Bool}
      {stagePartials :
        Fin stageCount → Fin 2 → VectorData CoordinatePolynomial 2}
      {stagePartials_original :
        ∀ occurrence side,
        stagePartials occurrence side = (stagePreparations occurrence side).edge.derivatives}
      {stagePivots :
        Fin stageCount → Fin 2 →
        CoordinatePolynomial}
      {stageTransverses :
        Fin stageCount → Fin 2 →
        CoordinatePolynomial}
      {stagePivotDerivatives :
        Fin stageCount → Fin 2 →
        CoordinatePolynomial}
      {stageTransverseDerivatives :
        Fin stageCount → Fin 2 →
        CoordinatePolynomial}
      {stagePivots_original :
        ∀ occurrence side, stagePivots occurrence side =
        if stageImaginary occurrence then (stagePreparations occurrence side).edge.imagPart else
        (stagePreparations occurrence side).edge.realPart}
      {stageTransverses_original :
        ∀ occurrence side, stageTransverses occurrence side =
        if stageImaginary occurrence then -(stagePreparations occurrence side).edge.realPart else
        (stagePreparations occurrence side).edge.imagPart}
      {stagePivotDerivatives_original :
        ∀ occurrence side,
        stagePivotDerivatives occurrence side = Dense.Derivative.derivative (stagePivots occurrence side)}
      {stageTransverseDerivatives_original :
        ∀ occurrence side,
        stageTransverseDerivatives occurrence side = Dense.Derivative.derivative (stageTransverses occurrence
        side)}
      {stageRadii :
        Fin stageCount → Rational}
      {stageFactors :
        Fin stageCount → Rational}
      {stageFactors_original :
        ∀ occurrence, stageFactors occurrence = 1 / (2 * stageRadii occurrence)}
      {stageCells :
        ∀ occurrence,
        Turn.Path.HalfPlane (stagePreparations occurrence 0).edge (stageIntervals occurrence 0)}
      {stageSourcePivots_original :
        ∀ occurrence, stagePivots occurrence 0 = (stageCells occurrence).pivot}
      {stageSourceTransverses_original :
        ∀ occurrence, stageTransverses occurrence 0 = (stageCells
        occurrence).transverse}
      {stageFirstPoints :
        Fin stageCount → Canonical}
      {stageLastPoints :
        Fin stageCount → Canonical}
      {stageFirstPoints_original :
        ∀ occurrence,
        stageFirstPoints occurrence = (stageCurves occurrence 0).point (stageIntervals occurrence 0).lower}
      {stageLastPoints_original :
        ∀ occurrence,
        stageLastPoints occurrence = (stageCurves occurrence 0).point (stageIntervals occurrence 0).upper}
      {stageDefined :
        ∀ occurrence time,
        (stageIntervals occurrence 0).Contains time → (stageCurves occurrence 0).denominatorAt time ≠ 0}
      {stageChords_original :
        ∀ occurrence, stageCurves occurrence 1 =
        Line.segment (stageFirstPoints occurrence) (stageLastPoints occurrence)}
      {stageChordIntervals_original :
        ∀ occurrence,
        stageIntervals occurrence 1 = (⟨0, 1, Data.Rat.Fraction.Order.Arithmetic.instZeroLEOneClass.zero_le_one⟩
        :
        Interval.Bounds)}
      {stageValues :
        ∀ occurrence side, Quotient.Values (stageTransverses occurrence side) (stagePivots occurrence
        side)
        (stageTransverseDerivatives occurrence side) (stagePivotDerivatives occurrence side) (stageIntervals
        occurrence
        side)}
      {stageFloors :
        Fin stageCount → Fin 2 → Rational}
      {stageSourceFloors_original :
        ∀ occurrence, stageFloors occurrence 0 =
        (stageCells occurrence).pivotCertificate.squaredFloor}
      {stageChordFloors_original :
        ∀ occurrence, stageFloors occurrence 1 =
        min ((if stageImaginary occurrence then (stageFirstPoints occurrence).im else (stageFirstPoints
        occurrence).re) ^ 2)
        ((if stageImaginary occurrence then (stageLastPoints occurrence).im else (stageLastPoints
        occurrence).re) ^ 2)}
      {stageRadiusBounds :
        ∀ occurrence,
        Turn.Path.HalfPlane.ratioRadius (stageValues occurrence 0).numeratorBounds (stageFloors occurrence 0) ≤
        stageRadii
        occurrence}
      {stagePrograms :
        Fin stageCount → Fin 2 → RefinementProgram}
      {stageCommon :
        Fin stageCount → RefinementProgram}
      {stageSourceHeads :
        Fin stageCount → CoherentNamed}
      {stageTargetHeads :
        Fin stageCount → CoherentNamed}
      {stageSourceHeads_original :
        ∀ occurrence, stageSourceHeads occurrence = (stagePrograms occurrence 0).output}
      {stageTargetHeads_original :
        ∀ occurrence, stageTargetHeads occurrence = (stagePrograms occurrence 1).output}
      {stageRaw :
        Fin stageCount → RationalPolynomial}
      {stageRawOriginal :
        ∀ index, stageRaw index = (stagePreparations index 0).turningExpression (stagePartials
        index 0) 1}
      {stageLower :
        Fin stageCount → Rational}
      {stageUpper :
        Fin stageCount → Rational}
      {stageNumeratorBound :
        Fin stageCount → Rational}
      {stageSources :
        ∀ index, RefinementProgram.AffineSource (stageRaw index)
        ⟨(stageIntervals index 0).lower, (stageIntervals index 0).upper⟩ (stageLower index) (stageUpper index)
        (stageNumeratorBound index)}
      {stageSourceProgramsOriginal :
        ∀ index, stagePrograms index 0 = (stageSources index).program}
      {stageChords :
        ∀ index, Prepared (stageCurves index 1) 0 1}
      {stageChordPivots :
        Fin stageCount → CoordinatePolynomial}
      {stageChordPivotsOriginal :
        ∀ index, stageChordPivots index =
        if (stageCells index).axis then (stageChords index).edge.imagPart else (stageChords index).edge.realPart}
      {stageChordMinimum :
        Fin stageCount → Rational}
      {stageChordCeiling :
        Fin stageCount → Rational}
      {stageChordMinimumOriginal :
        ∀ index, stageChordMinimum index =
        min ((if (stageCells index).axis then (stageFirstPoints index).im else (stageFirstPoints index).re) ^ 2)
        ((if (stageCells index).axis then (stageLastPoints index).im else (stageLastPoints index).re) ^ 2)}
      {stageChordCeilingOriginal :
        ∀ index,
        stageChordCeiling index = (stageFirstPoints index).normSq + (stageLastPoints index).normSq}
      {stageChordExpressions :
        Fin stageCount → RationalPolynomial}
      {stageChordExpressionsOriginal :
        ∀ index,
        stageChordExpressions index = Line.turningExpression (stageFirstPoints index) (stageLastPoints index) 1
        0 1}
      {stageChordNumeratorBound :
        Fin stageCount → Rational}
      {stageChordNumeratorBoundOriginal :
        ∀ index, stageChordNumeratorBound index =
        ((1 - 0) * ((stageFirstPoints index).re * (stageLastPoints index).im -
        (stageFirstPoints index).im * (stageLastPoints index).re)) ^ 2}
      {stageChordReciprocal :
        Fin stageCount → Rational}
      {stageChordReciprocalOriginal :
        ∀ index, stageChordReciprocal index = (stageChordCeiling index)⁻¹}
      {stageChordScaled :
        Fin stageCount → ScalarPolynomial}
      {stageChordResidual :
        Fin stageCount → ScalarPolynomial}
      {stageChordScaledOriginal :
        ∀ index,
        stageChordScaled index = Purelib.Polynomial.Ascending.Rational.Basic.scale (stageChordReciprocal index)
        (stageChordExpressions index).numerator}
      {stageChordResidualOriginal :
        ∀ index, stageChordResidual index =
        Reciprocal.residual (stageChordExpressions index).denominator (stageChordReciprocal index)}
      {stageChordBlock :
        Fin stageCount → Nat}
      {stageChordBlockOriginal :
        ∀ index, stageChordBlock index = Contraction.block (stageChordMinimum index)
        (stageChordCeiling index)}
      {stageChordConstructorOriginal :
        ∀ index,
        segmentProgramOriginal (stagePreparations index 0) (stageCells index) (stageFirstPoints index)
        (stageLastPoints
        index)
        (stageFirstPoints_original index) (stageLastPoints_original index) (stageDefined index)
        (stageCurves index 1) (stageChords_original index) (stageChords index) (stageChordPivots index)
        (stageChordPivotsOriginal index)
        (stageChordMinimum index) (stageChordCeiling index) (stageChordMinimumOriginal index)
        (stageChordCeilingOriginal
        index)
        (stageChordExpressions index) (stageChordExpressionsOriginal index) (stageChordNumeratorBound index)
        (stageChordNumeratorBoundOriginal index) (stageChordReciprocal index) (stageChordReciprocalOriginal
        index)
        (stageChordScaled index) (stageChordResidual index) (stageChordScaledOriginal index)
        (stageChordResidualOriginal
        index)
        (stageChordBlock index) (stageChordBlockOriginal index) (stagePrograms index 1)}
      {stageCommonLower :
        Fin stageCount → Rational}
      {stageCommonUpper :
        Fin stageCount → Rational}
      {stageCommonBound :
        Fin stageCount → Rational}
      {stageCommonSources :
        ∀ index, RefinementProgram.AffineSource Circle.kernel
        ⟨-stageRadii index, stageRadii index⟩ (stageCommonLower index) (stageCommonUpper index)
        (stageCommonBound index)}
      {stageCommonOriginal :
        ∀ index, stageCommon index = (stageCommonSources index).program.scale (⟨1 / 2, 0⟩ :
        Canonical)}
      {stageVertex :
        Type}
      {stagePoint :
        stageVertex → Canonical}
      {stageStarts :
        Fin stageCount → stageVertex}
      {stageFinishes :
        Fin stageCount → stageVertex}
      {stagePointFirstOriginal :
        ∀ index, stageFirstPoints index = stagePoint (stageStarts index)}
      {stagePointLastOriginal :
        ∀ index, stageLastPoints index = stagePoint (stageFinishes index)}
      {stageRadialCurves :
        VectorData RationalCurve stageCount}
      {stageRadialCurvesOriginal :
        ∀ index,
        stageRadialCurves index = Line.segment (stagePoint (stageStarts index)) (stagePoint (stageFinishes
        index))}
      {stageRadialWhole :
        DependentVector fun index : Fin stageCount => Prepared (stageRadialCurves index) 0 1}
      {stageRadialPartitions :
        DependentVector fun index : Fin stageCount =>
        AxisPartition 0 1 (Line.Radial.cuts (stagePoint (stageStarts index)) (stagePoint (stageFinishes index)))}
      {stageRadialBanks :
        DependentVector fun index : Fin stageCount =>
        Line.Radial.CellPrograms (stageRadialCurves index) (stagePoint (stageStarts index)) (stagePoint
        (stageFinishes
        index)) 1
        (stageRadialPartitions.get index)}
      {stageRadialPhysical :
        DependentVector fun index : Fin stageCount =>
        DependentVector fun cell : Fin (stageRadialPartitions.get index).count =>
        Prepared (stageRadialCurves index) (Line.Radial.cellAt (stageRadialPartitions.get index) cell).lower
        (Line.Radial.cellAt (stageRadialPartitions.get index) cell).upper}
      {stageRadialPhysicalOriginal :
        ∀ index cell, (stageRadialPhysical.get index).get cell =
        Line.Radial.CellPrograms.physical (stageRadialBanks.get index) cell}
      {stageRadialPrograms :
        DependentVector fun index : Fin stageCount =>
        VectorData RefinementProgram (stageRadialPartitions.get index).count}
      {stageRadialProgramsOriginal :
        ∀ index cell, (stageRadialPrograms.get index) cell =
        Line.Radial.CellPrograms.program (stageRadialBanks.get index) cell}
      {stageChordPrograms :
        VectorData RefinementProgram stageCount}
      {stageChordProgramsOriginal :
        ∀ index, stageChordPrograms index = stagePrograms index 1}
      {stageWord :
        List (Fin stageCount)}
      {stageChordOutput :
        CoherentNamed}
      {stageRadialOutput :
        CoherentNamed}
      {stageSourceOutputOriginal :
        leafOutput = RefinementProgram.outputSum
        (stageWord.map (fun index => stagePrograms index 0))}
      {stageChordOutputOriginal :
        stageChordOutput = RefinementProgram.outputSum
        (stageWord.map (fun index => stagePrograms index 1))}
      {stageRadialOccurrences :
        List (Source.Primitive.CellOccurrence stageRadialPartitions)}
      {stageRadialInventory :
        stageRadialOccurrences =
        Source.Primitive.wordCells stageRadialPartitions stageWord}
      {stageRadialOutputOriginal :
        stageRadialOutput = RefinementProgram.outputSum
        (stageRadialOccurrences.map (fun occurrence => (stageRadialPrograms.get occurrence.1) occurrence.2))}
      {stageChordHeads :
        VectorData CoherentNamed stageCount}
      {stageChordHeadsOriginal :
        ∀ index, stageChordHeads index = (stageChordPrograms index).output}
      {stageRadialHeads :
        DependentVector fun index : Fin stageCount =>
        VectorData CoherentNamed (stageRadialPartitions.get index).count}
      {stageRadialHeadsOriginal :
        ∀ index cell,
        (stageRadialHeads.get index) cell = ((stageRadialPrograms.get index) cell).output}
      {stageRadialRows :
        VectorData (List RefinementProgram) stageCount}
      {stageRadialRowsOriginal :
        ∀ index, stageRadialRows index =
        List.ofFn (fun cell => (stageRadialPrograms.get index) cell)}
      {stageChordGeometric :
        GeometricApproximation}
      {stageRadialGeometric :
        GeometricApproximation}
      {stageChordGeometricOriginal :
        stageChordGeometric =
        RefinementProgram.geometricSum (stageWord.map stageChordPrograms)}
      {stageRadialGeometricOriginal :
        stageRadialGeometric = RefinementProgram.geometricSum
        (stageRadialOccurrences.map (fun occurrence => (stageRadialPrograms.get occurrence.1) occurrence.2))}
      {stageRadialComparison :
        RefinementProgram.OutputSumComparison (stageWord.map stageChordPrograms)
        (stageRadialOccurrences.map (fun occurrence => (stageRadialPrograms.get occurrence.1) occurrence.2))}
      {stageRadialComparisonOriginal :
        stageRadialComparison = partition_word_compare stageRadialCurves
        (fun index => Line.Radial.cuts (stagePoint (stageStarts index)) (stagePoint (stageFinishes index)))
        stageRadialPartitions (fun index => Line.Radial.cellAt (stageRadialPartitions.get index)) (fun _ _ =>
        rfl)
        stageRadialWhole stageRadialPhysical stageChordPrograms stageRadialPrograms 1
        (canonicalChordAdmissions (curves := stageCurves) (preparations := stagePreparations) (cells :=
        stageCells)
        (firstPoints :=
        stageFirstPoints) (lastPoints := stageLastPoints) (firstPoints_original := stageFirstPoints_original)
        (lastPoints_original :=
        stageLastPoints_original) (defined := stageDefined) (chords_original := stageChords_original) (programs
        :=
        stagePrograms) (chords
        := stageChords) (chordPivots := stageChordPivots) (chordPivotsOriginal := stageChordPivotsOriginal)
        (chordMinimum :=
        stageChordMinimum) (chordCeiling := stageChordCeiling) (chordMinimumOriginal :=
        stageChordMinimumOriginal)
        (chordCeilingOriginal := stageChordCeilingOriginal) (chordExpressions := stageChordExpressions)
        (chordExpressionsOriginal
        := stageChordExpressionsOriginal) (chordNumeratorBound := stageChordNumeratorBound)
        (chordNumeratorBoundOriginal
        :=
        stageChordNumeratorBoundOriginal) (chordReciprocal := stageChordReciprocal) (chordReciprocalOriginal :=
        stageChordReciprocalOriginal) (chordScaled := stageChordScaled) (chordResidual := stageChordResidual)
        (chordScaledOriginal :=
        stageChordScaledOriginal) (chordResidualOriginal := stageChordResidualOriginal) (chordBlock :=
        stageChordBlock)
        (chordBlockOriginal := stageChordBlockOriginal) (chordConstructorOriginal :=
        stageChordConstructorOriginal)
        (pointFirstOriginal := stagePointFirstOriginal) (pointLastOriginal := stagePointLastOriginal)
        (radialCurves :=
        stageRadialCurves) (radialCurvesOriginal := stageRadialCurvesOriginal) (radialWhole := stageRadialWhole)
        (chordPrograms :=
        stageChordPrograms) (chordProgramsOriginal := stageChordProgramsOriginal))
        (canonicalCellAdmissions (radialPartitions := stageRadialPartitions) (radialBanks := stageRadialBanks)
        (radialPhysical :=
        stageRadialPhysical) (radialPhysicalOriginal := stageRadialPhysicalOriginal) (radialPrograms :=
        stageRadialPrograms)
        (radialProgramsOriginal := stageRadialProgramsOriginal)) stageRadialRows stageRadialRowsOriginal
        stageWord
        stageRadialOccurrences
        (stageRadialInventory.trans (Source.Primitive.wordCells_eq _ _))
        stageChordHeads stageChordHeadsOriginal stageRadialHeads stageRadialHeadsOriginal stageChordOutput
        stageRadialOutput
        stageChordGeometric stageRadialGeometric (canonicalChordOutputOriginal (chordPrograms :=
        stageChordPrograms)
        (chordProgramsOriginal := stageChordProgramsOriginal) (word := stageWord) (chordOutput :=
        stageChordOutput)
        (chordOutputOriginal := stageChordOutputOriginal)) stageRadialOutputOriginal
        stageChordGeometricOriginal stageRadialGeometricOriginal}
      {stageSourceComparison :
        RefinementProgram.OutputSumComparison
        (stageWord.map (fun index => stagePrograms index 0)) (stageWord.map (fun index => stagePrograms index
        1))}
      {stageSourceGeometric :
        GeometricApproximation}
      {stageSourceGeometricOriginal :
        stageSourceGeometric = RefinementProgram.geometricSum
        (stageWord.map (fun index => stagePrograms index 0))}
      {stageSourceChordGeometricOriginal :
        stageChordGeometric = RefinementProgram.geometricSum
        (stageWord.map (fun index => stagePrograms index 1))}
      {stageSourceComparisonOriginal :
        stageSourceComparison =
        segment_word_compare_ofSourcesAndWholeObservations stageCurves stageIntervals stagePreparations
        stageImaginary stagePartials stagePartials_original
        stagePivots stageTransverses stagePivotDerivatives stageTransverseDerivatives stagePivots_original
        stageTransverses_original
        stagePivotDerivatives_original stageTransverseDerivatives_original stageRadii stageFactors
        stageFactors_original
        stageCells stageSourcePivots_original stageSourceTransverses_original stageFirstPoints stageLastPoints
        stageFirstPoints_original stageLastPoints_original stageDefined stageChords_original
        stageChordIntervals_original
        stageValues stageFloors stageSourceFloors_original stageChordFloors_original stageRadiusBounds
        stagePrograms
        stageCommon
        stageSourceHeads stageTargetHeads stageSourceHeads_original stageTargetHeads_original
        stageRaw stageRawOriginal stageLower stageUpper stageNumeratorBound stageSources
        stageSourceProgramsOriginal
        stageChords stageChordPivots
        stageChordPivotsOriginal stageChordMinimum stageChordCeiling stageChordMinimumOriginal
        stageChordCeilingOriginal
        stageChordExpressions
        stageChordExpressionsOriginal stageChordNumeratorBound stageChordNumeratorBoundOriginal
        stageChordReciprocal
        stageChordReciprocalOriginal
        stageChordScaled stageChordResidual stageChordScaledOriginal stageChordResidualOriginal stageChordBlock
        stageChordBlockOriginal
        stageChordConstructorOriginal
        stageCommonLower stageCommonUpper stageCommonBound stageCommonSources stageCommonOriginal stageWord
        leafOutput
        stageChordOutput
        stageSourceOutputOriginal stageChordOutputOriginal
        stageSourceGeometric stageChordGeometric
        stageSourceGeometricOriginal
        stageSourceChordGeometricOriginal}
      {stageSourceFields :
        stageSourceComparison.first = leafOutput ∧
        stageSourceComparison.last = stageChordOutput}
      {stageSourceController :
        Equivalence.NamedEquivalent leafOutput.name stageChordOutput.name}
      {stageSourceControllerOriginal :
        stageSourceController = stageSourceComparison.onOutputs
        leafOutput stageChordOutput stageSourceFields.1 stageSourceFields.2}
      {stageRadialFields :
        stageRadialComparison.first = stageChordOutput ∧
        stageRadialComparison.last = stageRadialOutput}
      {stageRadialController :
        Equivalence.NamedEquivalent stageChordOutput.name stageRadialOutput.name}
      {stageRadialControllerOriginal :
        stageRadialController = stageRadialComparison.onOutputs
        stageChordOutput stageRadialOutput stageRadialFields.1 stageRadialFields.2}
      {canonicalChords :
        Turning.Prepared.CoverSources.Chords bank}
      {canonicalWhole :
        Turn.Path.Winding.Comparison prepared.edge 1}
      {canonicalIntervalOriginal :
        canonicalWhole.interval = interval}
      {canonicalCoverOriginal :
        cover = Eq.ndrec (motive := fun span => Turn.Path.Cover prepared.edge span)
        canonicalWhole.traversal.cover canonicalIntervalOriginal}
      {canonicalDomain :
        ∀ index : Fin leaves.length, ∀ time,
        (leaves[index.val]'index.isLt).1.Contains time → curve.denominatorAt time ≠ 0}
      {canonicalFirstPoint :
        Canonical}
      {canonicalLastPoint :
        Canonical}
      {canonicalFirstPointOriginal :
        canonicalFirstPoint = canonicalChords.points 0}
      {canonicalLastPointOriginal :
        canonicalLastPoint = canonicalChords.points (Fin.last
        canonicalChords.word.length)}
      {canonicalFirstDefined :
        curve.denominatorAt canonicalWhole.interval.lower ≠ 0}
      {canonicalLastDefined :
        curve.denominatorAt canonicalWhole.interval.upper ≠ 0}
      {canonicalPartitions :
        DependentVector fun index : Fin leaves.length =>
        AxisPartition 0 1 (Line.Radial.cuts (canonicalChords.first index) (canonicalChords.last index))}
      {canonicalRadial :
        DependentVector fun index : Fin leaves.length =>
        CellPrograms (canonicalChords.curves index) (canonicalChords.first index) (canonicalChords.last index) 1
        (canonicalPartitions.get index)}
      {canonicalMatrices :
        DependentVector fun index : Fin leaves.length =>
        VectorData (Matrix2 Rational) (canonicalPartitions.get index).count}
      {canonicalRestricted :
        DependentVector fun index : Fin leaves.length =>
        VectorData (Matrix2 Rational) (canonicalPartitions.get index).count}
      {canonicalMinimum :
        DependentVector fun index : Fin leaves.length => VectorData Rational
        (canonicalPartitions.get index).count}
      {canonicalMatrixOriginal :
        ∀ index, canonicalMatrices.get index = CellPrograms.matrices (canonicalRadial.get
        index)}
      {canonicalRestrictedOriginal :
        ∀ index,
        canonicalRestricted.get index = CellPrograms.restrictions (canonicalRadial.get index)}
      {canonicalMinimumOriginal :
        ∀ index, canonicalMinimum.get index = CellPrograms.minima (canonicalRadial.get
        index)}
      {canonicalPhysicalRows :
        DependentVector fun index : Fin leaves.length =>
        DependentVector fun cell : Fin (canonicalPartitions.get index).count =>
        Prepared (canonicalChords.curves index) (Line.Radial.cellAt (canonicalPartitions.get index) cell).lower
        (Line.Radial.cellAt (canonicalPartitions.get index) cell).upper}
      {canonicalPhysicalOriginal :
        ∀ index,
        canonicalPhysicalRows.get index = CellPrograms.physicals (canonicalRadial.get index)}
      {canonicalProjectedRows :
        DependentVector fun index : Fin leaves.length =>
        DependentVector fun cell : Fin (canonicalPartitions.get index).count =>
        Prepared (Line.Radial.project (canonicalChords.curves index) ((canonicalMatrices.get index) cell))
        (Line.Radial.cellAt (canonicalPartitions.get index) cell).lower (Line.Radial.cellAt
        (canonicalPartitions.get
        index) cell).upper}
      {canonicalPrograms :
        DependentVector fun index : Fin leaves.length =>
        VectorData RefinementProgram (canonicalPartitions.get index).count}
      {canonicalProgramsOriginal :
        ∀ index, canonicalPrograms.get index = CellPrograms.programs
        (canonicalRadial.get index)}
      {canonicalWord :
        List (Fin leaves.length)}
      {canonicalWordOriginal :
        canonicalWord = canonicalChords.positions}
      {canonicalSource :
        Source 1}
      {canonicalPeriod :
        CertifiedProgram.Program periodOperations}
      {canonicalPeriodOriginal :
        canonicalPeriod = canonicalSource.periodProgram}
      {canonicalOccurrences :
        List (Primitive.CellOccurrence (point := fun point : Canonical => point)
        (starts := canonicalChords.first) (finishes := canonicalChords.last) canonicalPartitions)}
      {canonicalOccurrencesOriginal :
        canonicalOccurrences = Primitive.wordCells (point := fun point : Canonical =>
        point)
        (starts := canonicalChords.first) (finishes := canonicalChords.last) canonicalPartitions canonicalWord}
      {canonicalGeometricOriginal :
        stageRadialGeometric = RefinementProgram.geometricSum
        (canonicalOccurrences.map (fun occurrence => (canonicalPrograms.get occurrence.1) occurrence.2))}
      {canonicalInitial :
        Endpoint.Prefix canonicalSource canonicalWhole.traversal.initial.direction}
      {canonicalTerminal :
        Endpoint.Prefix canonicalSource canonicalWhole.traversal.terminal.direction}
      {canonicalFirstRaw :
        CoherentNamed
        × GeometricApproximation}
      {canonicalLastRaw :
        CoherentNamed
        × GeometricApproximation}
      {canonicalPeriodFold :
        CoherentNamed
        × GeometricApproximation}
      {canonicalFirstFold :
        CoherentNamed
        × GeometricApproximation}
      {canonicalLastFold :
        CoherentNamed
        × GeometricApproximation}
      {canonicalFirstRawOriginal :
        canonicalFirstRaw.2 = RefinementProgram.geometricSum
        ((Endpoint.occurrences canonicalInitial.quadrant).map (Endpoint.program canonicalSource
        canonicalInitial.program))}
      {canonicalLastRawOriginal :
        canonicalLastRaw.2 = RefinementProgram.geometricSum
        ((Endpoint.occurrences canonicalTerminal.quadrant).map (Endpoint.program canonicalSource
        canonicalTerminal.program))}
      {canonicalPeriodGeometricOriginal :
        canonicalPeriodFold.2 = RefinementProgram.geometricSum
        canonicalSource.word}
      {canonicalFirstFoldOriginal :
        canonicalFirstFold = Endpoint.ofFolds canonicalInitial.quadrant
        canonicalInitial.time canonicalFirstRaw canonicalPeriodFold}
      {canonicalLastFoldOriginal :
        canonicalLastFold = Endpoint.ofFolds canonicalTerminal.quadrant
        canonicalTerminal.time canonicalLastRaw canonicalPeriodFold}
      {canonicalHeads :
        Primitive.CellOccurrence (point := fun point : Canonical => point)
        (starts := canonicalChords.first) (finishes := canonicalChords.last) canonicalPartitions → CoherentNamed}
      {canonicalHeadsOriginal :
        ∀ occurrence, canonicalHeads occurrence = ((canonicalPrograms.get occurrence.1)
        occurrence.2).output}
      {canonicalQuarters :
        VectorData CoherentNamed 4}
      {canonicalQuartersOriginal :
        ∀ index, canonicalQuarters index = (canonicalSource.programs index).output}
      {canonicalInitialOutput :
        CoherentNamed}
      {canonicalTerminalOutput :
        CoherentNamed}
      {canonicalInitialOutputOriginal :
        canonicalInitialOutput = canonicalInitial.program.output}
      {canonicalTerminalOutputOriginal :
        canonicalTerminalOutput = canonicalTerminal.program.output}
      {canonicalSourceOutputOriginal :
        stageRadialOutput = RefinementProgram.outputSum
        (canonicalOccurrences.map (fun occurrence => (canonicalPrograms.get occurrence.1) occurrence.2))}
      {canonicalFirstRawOutput :
        canonicalFirstRaw.1 = RefinementProgram.outputSum
        ((Endpoint.occurrences canonicalInitial.quadrant).map (Endpoint.program canonicalSource
        canonicalInitial.program))}
      {canonicalLastRawOutput :
        canonicalLastRaw.1 = RefinementProgram.outputSum
        ((Endpoint.occurrences canonicalTerminal.quadrant).map (Endpoint.program canonicalSource
        canonicalTerminal.program))}
      {canonicalPeriodOutputOriginal :
        canonicalPeriodFold.1 = RefinementProgram.outputSum canonicalSource.word}
      {canonicalController :
        NamedEquivalent stageRadialOutput.name
        (CoherentNamed.add (Additive.subtractName canonicalLastFold.1 canonicalFirstFold.1)
        (CoherentNamed.mul (CoherentNamed.Coherence.exact
        (Primitive.wordCrossings canonicalChords.comparisons canonicalWord : Canonical))
        canonicalPeriodFold.1)).name}
      {canonicalControllerOriginal :
        canonicalController = Primitive.word_output_equivalent_of_prefixes
        canonicalSource canonicalPeriod canonicalPeriodOriginal
        (fun point : Canonical => point) canonicalChords.first canonicalChords.last canonicalChords.curves
        canonicalChords.curves_original
        canonicalChords.preparations canonicalChords.comparisons canonicalPartitions canonicalMatrices
        canonicalRestricted canonicalMinimum
        (Chords.saved_matrices canonicalChords canonicalPartitions canonicalRadial canonicalMatrices
        canonicalMatrixOriginal)
        (Chords.saved_restricted canonicalChords canonicalPartitions canonicalRadial canonicalMatrices
        canonicalRestricted canonicalMatrixOriginal canonicalRestrictedOriginal)
        (Chords.saved_minimum canonicalChords canonicalPartitions canonicalRadial canonicalMinimum
        canonicalMinimumOriginal)
        canonicalPhysicalRows canonicalProjectedRows canonicalPrograms
        (Chords.saved_admitted canonicalChords canonicalPartitions canonicalRadial canonicalPhysicalRows
        canonicalPhysicalOriginal canonicalPrograms canonicalProgramsOriginal)
        (Chords.saved_path canonicalChords canonicalFirstPoint canonicalLastPoint canonicalFirstPointOriginal
        canonicalLastPointOriginal canonicalWord canonicalWordOriginal)
        canonicalOccurrences canonicalOccurrencesOriginal stageRadialGeometric canonicalGeometricOriginal
        canonicalWhole.traversal.initial.direction canonicalWhole.traversal.terminal.direction canonicalInitial
        canonicalTerminal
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
        canonicalQuarters
        canonicalQuartersOriginal canonicalInitialOutput canonicalTerminalOutput
        canonicalInitialOutputOriginal canonicalTerminalOutputOriginal stageRadialOutput
        canonicalSourceOutputOriginal
        canonicalFirstRawOutput canonicalLastRawOutput
        canonicalPeriodOutputOriginal}
      {canonicalReading :
        CoherentNamed}
      {canonicalReadingOriginal :
        canonicalReading =
        (CoherentNamed.add (Additive.subtractName canonicalLastFold.1 canonicalFirstFold.1)
        (CoherentNamed.mul (CoherentNamed.Coherence.exact
        (canonicalWhole.traversal.crossings : Canonical)) canonicalPeriodFold.1))}
      {canonicalScanner :
        Equivalence.NamedEquivalent stageRadialOutput.name canonicalReading.name}
      {canonicalScannerOriginal :
        canonicalScanner = Eq.mp
        (congrArg (fun target : CoherentNamed => Equivalence.NamedEquivalent stageRadialOutput.name target.name)
        canonicalReadingOriginal.symm)
        (Chords.output_equivalent_ofPrefixComparison
        canonicalChords canonicalWhole canonicalIntervalOriginal canonicalCoverOriginal canonicalDomain
        canonicalFirstPoint canonicalLastPoint canonicalFirstPointOriginal canonicalLastPointOriginal
        canonicalFirstDefined canonicalLastDefined canonicalPartitions canonicalRadial canonicalMatrices
        canonicalRestricted canonicalMinimum canonicalMatrixOriginal canonicalRestrictedOriginal
        canonicalMinimumOriginal canonicalPhysicalRows canonicalPhysicalOriginal canonicalProjectedRows
        canonicalPrograms
        canonicalProgramsOriginal canonicalWord canonicalWordOriginal
        canonicalSource canonicalPeriod canonicalPeriodOriginal canonicalOccurrences
        canonicalOccurrencesOriginal
        stageRadialGeometric canonicalGeometricOriginal canonicalInitial canonicalTerminal
        canonicalFirstRaw canonicalLastRaw canonicalPeriodFold canonicalFirstFold canonicalLastFold
        canonicalFirstRawOriginal canonicalLastRawOriginal canonicalPeriodGeometricOriginal
        canonicalFirstFoldOriginal canonicalLastFoldOriginal canonicalHeads canonicalHeadsOriginal
        canonicalQuarters
        canonicalQuartersOriginal canonicalInitialOutput canonicalTerminalOutput
        stageRadialOutput canonicalInitialOutputOriginal canonicalTerminalOutputOriginal
        canonicalSourceOutputOriginal
        canonicalFirstRawOutput canonicalLastRawOutput
        canonicalPeriodOutputOriginal canonicalController canonicalControllerOriginal)}
      {coveredPair :
        Equivalence.NamedEquivalent integral.output.name (PeriodMatrix.geometricNamed sourceGeometric).name ×
        Equivalence.NamedEquivalent (PeriodMatrix.geometricNamed projected).name leafOutput.name}
      {coveredPairOriginal :
        coveredPair =
        imaginary_cover_outputs_ofObservations sourceMeaningOriginal coverComparisonOriginal}
      {wholeProjected :
        Equivalence.NamedEquivalent
        (PeriodMatrix.geometricNamed projected).name stageRadialOutput.name}
      {wholeProjectedOriginal :
        wholeProjected =
        (coveredPair.2.trans stageSourceController).trans stageRadialController}
      {radiusConjugated :
        Differential curve.conjugate}
      {radiusRadius :
        Differential curve.normSq}
      {radiusNumerator :
        DensePolynomial Rational}
      {radiusDenominator :
        DensePolynomial Rational}
      {radiusNumeratorDerivative :
        DensePolynomial Rational}
      {radiusDenominatorDerivative :
        DensePolynomial Rational}
      {radiusNumeratorOriginal :
        radiusNumerator = Components.realPart curve.normSq.numerator}
      {radiusDenominatorOriginal :
        radiusDenominator = Components.realPart curve.normSq.denominator}
      {radiusNumeratorDerivativeOriginal :
        radiusNumeratorDerivative = Dense.Derivative.derivative radiusNumerator}
      {radiusDenominatorDerivativeOriginal :
        radiusDenominatorDerivative = Dense.Derivative.derivative
        radiusDenominator}
      {radiusLowerValue :
        Rational}
      {radiusUpperValue :
        Rational}
      {radiusFactor :
        Rational}
      {radiusOrdered :
        radiusLowerValue < radiusUpperValue}
      {radiusFactorOriginal :
        radiusFactor = 1 / (radiusUpperValue - radiusLowerValue)}
      {radiusExpression :
        RationalPolynomial}
      {radiusReferenceLower :
        Rational}
      {radiusReferenceUpper :
        Rational}
      {radiusReferenceBound :
        Rational}
      {radiusReferenceBounds :
        RefinementProgram.RationalBounds radiusExpression radiusReferenceLower
        radiusReferenceUpper radiusReferenceBound}
      {radiusReference :
        RefinementProgram}
      {radiusReferenceOriginal :
        radiusReference = RefinementProgram.ofRational radiusExpression
        radiusReferenceLower radiusReferenceUpper radiusReferenceBound radiusReferenceBounds}
      {radiusKernel :
        ∀ time, 0 ≤ time → time ≤ 1 → radiusExpression.eval (Gaussian.Cast.Path.ofCoordinate time) =
        (⟨(radiusUpperValue - radiusLowerValue) / (radiusLowerValue + (radiusUpperValue - radiusLowerValue) *
        time), 0⟩ : Canonical)}
      {radiusSingletons :
        ∀ index : Fin targets.length, ∀ stage, ∃ model,
        ((Cell.Oriented.primitive (word.step index)).program.model stage).cells = [model]}
      {radiusInside :
        ∀ index : Fin targets.length, ∀ time, 0 ≤ time → time ≤ 1 →
        0 ≤ Cell.Oriented.radiusValue radiusNumerator radiusDenominator radiusLowerValue radiusFactor (word.step
        index) time ∧
        Cell.Oriented.radiusValue radiusNumerator radiusDenominator radiusLowerValue radiusFactor (word.step
        index) time ≤ 1}
      {radiusTangentBound :
        Fin targets.length → Rational}
      {radiusDisplacementBound :
        Fin targets.length → Rational}
      {radiusRemainderBound :
        Fin targets.length → Rational}
      {radiusTangent_le :
        ∀ index : Fin targets.length, ∀ time, 0 ≤ time → time ≤ 1 →
        Cell.Oriented.radiusTangent radiusNumerator radiusDenominator radiusNumeratorDerivative
        radiusDenominatorDerivative radiusFactor
        (word.step index) time ^ 2 ≤ radiusTangentBound index}
      {radiusDisplacement :
        ∀ index : Fin targets.length, ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
        (Cell.Oriented.radiusValue radiusNumerator radiusDenominator radiusLowerValue radiusFactor (word.step
        index) x -
        Cell.Oriented.radiusValue radiusNumerator radiusDenominator radiusLowerValue radiusFactor (word.step
        index) y) ^ 2 ≤
        radiusDisplacementBound index * (x - y) ^ 2}
      {radiusRemainder :
        ∀ index : Fin targets.length, ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
        (Cell.Oriented.radiusValue radiusNumerator radiusDenominator radiusLowerValue radiusFactor (word.step
        index) x -
        Cell.Oriented.radiusValue radiusNumerator radiusDenominator radiusLowerValue radiusFactor (word.step
        index) y -
        Cell.Oriented.radiusTangent radiusNumerator radiusDenominator radiusNumeratorDerivative
        radiusDenominatorDerivative radiusFactor
        (word.step index) y * (x - y)) ^ 2 ≤ radiusRemainderBound index * (x - y) ^ 4}
      {radiusEndpointInterval :
        Partition.Interval}
      {radiusEndpointFirst :
        radiusEndpointInterval.start =
        Quotient.normalize radiusNumerator radiusDenominator Primitive.unitInterval (-radiusLowerValue)
        radiusFactor first.1}
      {radiusEndpointLast :
        radiusEndpointInterval.finish =
        Quotient.normalize radiusNumerator radiusDenominator Primitive.unitInterval (-radiusLowerValue)
        radiusFactor (Word.Oriented.terminal word).1}
      {radiusEndpointInside :
        ∀ time, 0 ≤ time → time ≤ 1 →
        0 ≤ Partition.Affine.sourceParameter radiusEndpointInterval time ∧
        Partition.Affine.sourceParameter radiusEndpointInterval time ≤ 1}
      {radiusEndpointLower :
        Rational}
      {radiusEndpointUpper :
        Rational}
      {radiusEndpointBound :
        Rational}
      {radiusEndpointSource :
        RefinementProgram.AffineSource radiusExpression radiusEndpointInterval
        radiusEndpointLower radiusEndpointUpper radiusEndpointBound}
      {radiusReferenceCell :
        Nat → CellModel}
      {radiusReferenceCellOriginal :
        ∀ stage, (radiusReference.model stage).cells = [radiusReferenceCell stage]}
      {radiusActual :
        ∀ stage, DensePrimitive (Primitive.displacedPolynomial (radiusReferenceCell stage))
        Primitive.unitBox}
      {radiusActualOriginal :
        ∀ stage, radiusActual stage =
        DensePrimitive.ofPolynomial (Primitive.displacedPolynomial (radiusReferenceCell stage))
        Primitive.unitBox}
      {radiusEndpointGeometric :
        GeometricApproximation}
      {radiusTrace :
        GeometricApproximation}
      {radiusEndpointOutput :
        CoherentNamed}
      {radiusEndpointOriginal :
        radiusEndpointGeometric = radiusEndpointSource.program.geometric}
      {radiusEndpointOutputOriginal :
        radiusEndpointOutput = radiusEndpointSource.program.output}
      {radiusEndpointComparison :
        Equivalence.NamedEquivalent radiusEndpointOutput.name
        (PeriodMatrix.geometricNamed radiusEndpointGeometric).name}
      {radiusEndpointComparisonOriginal :
        radiusEndpointComparison =
        Comparison.output_equivalent_geometric_ofObservations
        radiusEndpointSource.program radiusEndpointOutput radiusEndpointGeometric radiusEndpointOutputOriginal
        radiusEndpointOriginal}
      {radiusTraceOriginal :
        radiusTrace = sourceGeometric.add sourceGeometric.conj}
      {radiusPayment :
        Rational}
      {radiusPaymentOriginal :
        radiusPayment = (word.positions.length : Rational) * Squares.coordinateSum
        (word.positions.map (fun index => 4 * (radiusTangentBound index * radiusReference.errorScale +
        4 * (Cell.Oriented.primitive (word.step index)).program.errorScale)))}
      {radiusRadiusCompared :
        Equivalence.NamedEquivalent integral.output.name (PeriodMatrix.geometricNamed sourceGeometric).name ×
        Equivalence.NamedEquivalent (PeriodMatrix.geometricNamed radiusTrace).name radiusEndpointOutput.name}
      {radiusRadiusComparedOriginal :
        radiusRadiusCompared =
        radius_interval_outputs_ofObservations word radiusConjugated radiusRadius radiusNumerator
        radiusDenominator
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
        radiusReferenceCell radiusReferenceCellOriginal radiusActual radiusActualOriginal path pathOriginal
        integral
        sourceGeometric radiusEndpointGeometric radiusTrace radiusEndpointOutput sourceOriginal sourceComparison
        comparisonOriginal
        radiusEndpointOriginal radiusEndpointOutputOriginal radiusEndpointComparison
        radiusEndpointComparisonOriginal radiusTraceOriginal
        radiusPayment radiusPaymentOriginal}
      {radiusReferenceCoefficient :
        radiusExpression = intervalCoefficient radiusLowerValue radiusUpperValue}
      {radiusFirstNorm :
        Rational}
      {radiusLastNorm :
        Rational}
      {radiusFirstNormOriginal :
        radiusFirstNorm = Gaussian.Norm.Basic.normSq (curve.point first.1)}
      {radiusLastNormOriginal :
        radiusLastNorm = Gaussian.Norm.Basic.normSq (curve.point
        (Word.Oriented.terminal word).1)}
      {radiusFirstDefined :
        curve.denominatorAt first.1 ≠ 0}
      {radiusLastDefined :
        curve.denominatorAt (Word.Oriented.terminal word).1 ≠ 0}
      {radiusFirstPositive :
        0 < radiusFirstNorm}
      {radiusLastPositive :
        0 < radiusLastNorm}
      {radiusPhysical :
        IntervalSource.Observed radiusFirstNorm radiusLastNorm radiusFirstPositive
        radiusLastPositive}
      {radiusTraceOutput :
        CoherentNamed}
      {radiusDifference :
        CoherentNamed}
      {radiusTraceOutputOriginal :
        radiusTraceOutput = PeriodMatrix.geometricNamed radiusTrace}
      {radiusDifferenceOriginal :
        radiusDifference = CoherentNamed.add
        (Positive.Coherent.positiveLog (Named.exact (coordinate radiusLastNorm)) (PositiveReal.exact
        radiusLastNorm
        radiusLastPositive))
        (CoherentNamed.neg (Positive.Coherent.positiveLog
        (Named.exact (coordinate radiusFirstNorm)) (PositiveReal.exact radiusFirstNorm radiusFirstPositive)))}
      {radiusPhysicalCompared :
        NamedEquivalent (IntervalSource.Observed.output radiusPhysical).name
        radiusDifference.name}
      {radiusPhysicalComparedOriginal :
        HEq radiusPhysicalCompared
        (IntervalSource.Observed.positive_interval_output_equivalent
        unitCalibration unitPeriodName unitPeriodOriginal unitRow unitRowOriginal
        radiusFirstNorm radiusLastNorm radiusFirstPositive radiusLastPositive radiusPhysical)}
      {radiusEndpointCompared :
        NamedEquivalent radiusEndpointOutput.name radiusDifference.name}
      {radiusEndpointComparedOriginal :
        HEq radiusEndpointCompared
        (radius_positive_endpoint_ofObservations
        (unitCalibration := unitCalibration) (unitPeriodName := unitPeriodName)
        (unitPeriodOriginal := unitPeriodOriginal) (unitRow := unitRow) (unitRowOriginal := unitRowOriginal)
        word radiusNumerator radiusDenominator radiusNumeratorOriginal radiusDenominatorOriginal
        radiusLowerValue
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
      {radiusPairOriginal :
        radiusPair = radius_trace_outputs_ofObservations
        (unit := unit)
        (unitUnitHead := unitUnitHead)
        (unitUnitView := unitUnitView)
        (unitUnitOriginal := unitUnitOriginal)
        (unitUnitViewOriginal := unitUnitViewOriginal)
        (unitUnitCompared := unitUnitCompared)
        (unitUnitComparedOriginal := unitUnitComparedOriginal)
        (unitReference := unitReference)
        (unitLocalProgram := unitLocalProgram)
        (unitFirst := unitFirst)
        (unitSecond := unitSecond)
        (unitThird := unitThird)
        (unitReferenceAdmitted := unitReferenceAdmitted)
        (unitUnitAdmitted := unitUnitAdmitted)
        (unitReduced := unitReduced)
        (unitReducedOriginal := unitReducedOriginal)
        (unitBound := unitBound)
        (unitSourceCoordinate := unitSourceCoordinate)
        (unitLocalStages := unitLocalStages)
        (unitLocalProgramOriginal := unitLocalProgramOriginal)
        (unitThirdOriginal := unitThirdOriginal)
        (unitReferenceStages := unitReferenceStages)
        (unitMap := unitMap)
        (unitTangent := unitTangent)
        (unitInitial := unitInitial)
        (unitTerminal := unitTerminal)
        (unitInitial_eq := unitInitial_eq)
        (unitTerminal_eq := unitTerminal_eq)
        (unitInside := unitInside)
        (unitTangentBound := unitTangentBound)
        (unitDisplacementBound := unitDisplacementBound)
        (unitRemainderBound := unitRemainderBound)
        (unitTangentNonnegative := unitTangentNonnegative)
        (unitRemainderNonnegative := unitRemainderNonnegative)
        (unitTangent_le := unitTangent_le)
        (unitDisplacement := unitDisplacement)
        (unitRemainder := unitRemainder)
        (unitIntervalChain := unitIntervalChain)
        (unitMappedChain := unitMappedChain)
        (unitPayment := unitPayment)
        (unitPaymentOriginal := unitPaymentOriginal)
        (unitLocalHead := unitLocalHead)
        (unitLocalGeometric := unitLocalGeometric)
        (unitLocalHeadOriginal := unitLocalHeadOriginal)
        (unitLocalGeometricOriginal := unitLocalGeometricOriginal)
        (unitLocalCompared := unitLocalCompared)
        (unitLocalComparedOriginal := unitLocalComparedOriginal)
        (unitLocalSource := unitLocalSource)
        (unitLocalSourceOriginal := unitLocalSourceOriginal)
        (unitPrimitiveMeaning := unitPrimitiveMeaning)
        (unitPrimitiveMeaningOriginal := unitPrimitiveMeaningOriginal)
        (unitSourceMeaning := unitSourceMeaning)
        (unitSourceMeaningOriginal := unitSourceMeaningOriginal)
        (unitUnitMeaning := unitUnitMeaning)
        (unitUnitMeaningOriginal := unitUnitMeaningOriginal)
        (unitLocalMeaning := unitLocalMeaning)
        (unitLocalMeaningOriginal := unitLocalMeaningOriginal)
        (unitCalibration := unitCalibration)
        (unitPeriodName := unitPeriodName)
        (unitPeriodOriginal := unitPeriodOriginal)
        (unitRow := unitRow)
        (unitRowOriginal := unitRowOriginal) word radiusConjugated radiusRadius radiusNumerator
        radiusDenominator
        radiusNumeratorDerivative radiusDenominatorDerivative radiusNumeratorOriginal radiusDenominatorOriginal
        radiusNumeratorDerivativeOriginal radiusDenominatorDerivativeOriginal radiusLowerValue radiusUpperValue
        radiusFactor radiusOrdered radiusFactorOriginal radiusExpression radiusReferenceLower
        radiusReferenceUpper
        radiusReferenceBound radiusReferenceBounds radiusReference radiusReferenceOriginal radiusKernel
        radiusSingletons radiusInside radiusTangentBound radiusDisplacementBound radiusRemainderBound
        radiusTangent_le radiusDisplacement radiusRemainder radiusEndpointInterval radiusEndpointFirst
        radiusEndpointLast radiusEndpointInside radiusEndpointLower radiusEndpointUpper radiusEndpointBound
        radiusEndpointSource radiusReferenceCell radiusReferenceCellOriginal radiusActual radiusActualOriginal
        path
        pathOriginal integral sourceGeometric radiusEndpointGeometric radiusTrace radiusEndpointOutput
        sourceOriginal sourceComparison comparisonOriginal radiusEndpointOriginal radiusEndpointOutputOriginal
        radiusEndpointComparison radiusEndpointComparisonOriginal radiusTraceOriginal radiusPayment
        radiusPaymentOriginal radiusRadiusCompared radiusRadiusComparedOriginal radiusReferenceCoefficient
        radiusFirstNorm radiusLastNorm radiusFirstNormOriginal radiusLastNormOriginal radiusFirstDefined
        radiusLastDefined radiusFirstPositive radiusLastPositive radiusPhysical radiusTraceOutput
        radiusDifference
        radiusTraceOutputOriginal radiusDifferenceOriginal radiusPhysicalCompared radiusPhysicalComparedOriginal
        radiusEndpointCompared radiusEndpointComparedOriginal}
      {angularCompared :
        Equivalence.NamedEquivalent
        (PeriodMatrix.geometricNamed projected).name canonicalReading.name}
      {angularComparedOriginal :
        angularCompared = imaginary_canonical_output_ofObservations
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
        (sourceMeaningOriginal := sourceMeaningOriginal) (coverComparisonOriginal := coverComparisonOriginal)
        (stageSourceComparisonOriginal := stageSourceComparisonOriginal)
        (stageRadialComparisonOriginal := stageRadialComparisonOriginal)
        (stageSourceControllerOriginal := stageSourceControllerOriginal)
        (stageRadialControllerOriginal := stageRadialControllerOriginal)
        (canonicalScannerOriginal := canonicalScannerOriginal)
        (coveredPairOriginal := coveredPairOriginal) (wholeProjectedOriginal := wholeProjectedOriginal)}
      {firstName :
        CoherentNamed}
      {lastName :
        CoherentNamed}
      {period :
        CoherentNamed}
      {firstPotential :
        CoherentNamed}
      {lastPotential :
        CoherentNamed}
      {reading :
        CoherentNamed}
      {firstNameOriginal :
        firstName = Positive.Coherent.positiveLog
        (Named.exact (coordinate radiusFirstNorm)) (PositiveReal.exact radiusFirstNorm radiusFirstPositive)}
      {lastNameOriginal :
        lastName = Positive.Coherent.positiveLog
        (Named.exact (coordinate radiusLastNorm)) (PositiveReal.exact radiusLastNorm radiusLastPositive)}
      {periodOriginal :
        period = CoherentNamed.mul
        (CoherentNamed.Coherence.exact Gaussian.Constants.imaginaryUnit) canonicalPeriodFold.1}
      {firstPotentialOriginal :
        firstPotential = CoherentNamed.add
        (CoherentNamed.mul (CoherentNamed.Coherence.exact Gaussian.Constants.half) firstName)
        (CoherentNamed.mul (CoherentNamed.Coherence.exact Gaussian.Constants.imaginaryUnit)
        canonicalFirstFold.1)}
      {lastPotentialOriginal :
        lastPotential = CoherentNamed.add
        (CoherentNamed.mul (CoherentNamed.Coherence.exact Gaussian.Constants.half) lastName)
        (CoherentNamed.mul (CoherentNamed.Coherence.exact Gaussian.Constants.imaginaryUnit) canonicalLastFold.1)}
      {readingOriginal :
        reading = CoherentNamed.add
        (CoherentNamed.mul (CoherentNamed.Coherence.exact Gaussian.Constants.half) radiusDifference)
        (CoherentNamed.mul (CoherentNamed.Coherence.exact Gaussian.Constants.imaginaryUnit) canonicalReading)}
      {traceCompared :
        Equivalence.NamedEquivalent
        (PeriodMatrix.geometricNamed radiusTrace).name radiusDifference.name}
      {traceComparedOriginal :
        traceCompared = Eq.ndrec
        (motive := fun value : CoherentNamed => Equivalence.NamedEquivalent value.name radiusDifference.name)
        radiusPair.2 radiusTraceOutputOriginal}
      {reconstruction :
        Equivalence.NamedEquivalent integral.output.name reading.name}
      {reconstructionOriginal :
        reconstruction = Geometric.Coherent.Comparison.coherentFromParts_ofObservations
        integral.output radiusDifference canonicalReading reading sourceGeometric radiusTrace projected
        radiusTraceOriginal projectionOriginal sourceComparison traceCompared angularCompared readingOriginal}
      {grouping :
        Equivalence.NamedEquivalent reading.name
        (CoherentNamed.add (Coherent.Additive.subtractName lastPotential firstPotential)
        (CoherentNamed.mul (CoherentNamed.Coherence.exact (canonicalWhole.traversal.crossings : Canonical))
        period)).name}
      {groupingOriginal :
        grouping = canonicalGrouping firstName lastName radiusDifference
        canonicalFirstFold.1 canonicalLastFold.1 canonicalReading canonicalPeriodFold.1 period firstPotential
        lastPotential reading
        canonicalWhole.traversal.crossings
        (canonicalRadiusDifference (radiusDifferenceOriginal := radiusDifferenceOriginal)
        firstNameOriginal lastNameOriginal) canonicalReadingOriginal periodOriginal
        firstPotentialOriginal lastPotentialOriginal readingOriginal}
      {sourceReading :
        Endpoint.Reading integral.output firstPotential lastPotential period
        canonicalWhole.traversal.crossings}
      {sourceReadingOriginal :
        sourceReading = radius_canonical_reading_ofObservations
        (firstNameOriginal := firstNameOriginal) (lastNameOriginal := lastNameOriginal)
        (radiusPair := radiusPair) (radiusPairOriginal := radiusPairOriginal)
        (angularCompared := angularCompared) (angularComparedOriginal := angularComparedOriginal)
        (traceCompared := traceCompared) (traceComparedOriginal := traceComparedOriginal)
        (reconstruction := reconstruction) (reconstructionOriginal := reconstructionOriginal)
        (grouping := grouping) (groupingOriginal := groupingOriginal)}
      {unitPhase :
        canonicalWhole.traversal.initial.direction.value = ⟨1, 0⟩}
      {firstObservation :
        Endpoint.Observation canonicalSource canonicalPeriodFold
        canonicalWhole.traversal.initial.direction}
      {firstObservationOriginal :
        firstObservation = Endpoint.Observation.ofCaches canonicalInitial canonicalInitialOutput
        canonicalInitialOutputOriginal canonicalFirstRaw canonicalFirstRawOutput canonicalFirstRawOriginal
        canonicalFirstFold canonicalFirstFoldOriginal}
      {firstObservationFold :
        firstObservation.fold = canonicalFirstFold}
      {rawCompared :
        NamedEquivalent canonicalFirstRaw.1.name (PeriodMatrix.geometricNamed canonicalFirstRaw.2).name}
      {rawComparedOriginal :
        rawCompared = Endpoint.folds_equivalent canonicalSource canonicalInitial.quadrant
        canonicalInitial.program canonicalQuarters canonicalInitialOutput canonicalQuartersOriginal
        canonicalInitialOutputOriginal canonicalFirstRaw canonicalFirstRawOutput canonicalFirstRawOriginal}
      {periodCompared :
        NamedEquivalent canonicalPeriodFold.1.name
        (PeriodMatrix.geometricNamed canonicalPeriodFold.2).name}
      {periodComparedOriginal :
        periodCompared = RefinementProgram.outputSum_equivalent_geometricSum_ofObservations
        (fun entry : Fin 4 => canonicalSource.programs entry) canonicalQuarters canonicalQuartersOriginal [0, 1,
        2, 3]
        canonicalPeriodFold.1 canonicalPeriodFold.2 canonicalPeriodOutputOriginal
        canonicalPeriodGeometricOriginal}
      {firstCompared :
        NamedEquivalent canonicalFirstFold.1.name
        (PeriodMatrix.geometricNamed canonicalFirstFold.2).name}
      {firstComparedOriginal :
        firstCompared = Endpoint.equivalent canonicalInitial.quadrant canonicalInitial.time
        canonicalFirstRaw canonicalPeriodFold canonicalFirstFold canonicalFirstFoldOriginal rawCompared
        periodCompared}
      {onePositive :
        0 < (1 : Rational)}
      {normUnitOriginal :
        firstName = Positive.Coherent.positiveLog (Named.exact 1) (PositiveReal.exact 1 onePositive)}
      {normZero :
        NamedEquivalent firstName.name (CoherentNamed.Coherence.exact 0).name}
      {normZeroOriginal :
        normZero = Positive.Coherent.one_ofOutput onePositive firstName normUnitOriginal}
      {prefixZero :
        NamedEquivalent canonicalFirstFold.1.name (CoherentNamed.Coherence.exact 0).name}
      {prefixZeroOriginal :
        prefixZero = Eq.ndrec
        (motive := fun fold : CoherentNamed × GeometricApproximation =>
        NamedEquivalent fold.1.name (CoherentNamed.Coherence.exact 0).name)
        (Endpoint.Observation.zero_ofComparison canonicalSource canonicalPeriod canonicalPeriodOriginal
        canonicalPeriodFold canonicalPeriodGeometricOriginal canonicalWhole.traversal.initial.direction
        unitPhase
        firstObservation (Eq.ndrec
        (motive := fun fold : CoherentNamed × GeometricApproximation =>
        NamedEquivalent fold.1.name (PeriodMatrix.geometricNamed fold.2).name)
        firstCompared firstObservationFold.symm)) firstObservationFold}
      {seedZero :
        NamedEquivalent Chart.Anchor.Unit.exactOneAnchor.output.name (CoherentNamed.Coherence.exact 0).name}
      {seedZeroOriginal :
        seedZero = (Arithmetic.Add.coherentAdd_zero_right _).trans
        (Chart.Primitive.localOutput_zero 1 Chart.Anchor.Unit.exactOneAnchor.chart (of_decide_eq_true rfl))}
      {potentialZero :
        NamedEquivalent firstPotential.name (CoherentNamed.Coherence.exact 0).name}
      {potentialZeroOriginal :
        potentialZero = unitPotentialZero firstName canonicalFirstFold.1 firstPotential
        firstPotentialOriginal normZero prefixZero}
      {initialCalibration :
        NamedEquivalent firstPotential.name Chart.Anchor.Unit.exactOneAnchor.output.name}
      {initialCalibrationOriginal :
        initialCalibration = unit_potential_ofObservations canonicalSource canonicalPeriod
        canonicalPeriodOriginal canonicalPeriodFold canonicalPeriodOutputOriginal
        canonicalPeriodGeometricOriginal
        canonicalWhole.traversal.initial.direction unitPhase canonicalInitial canonicalInitialOutput
        canonicalInitialOutputOriginal canonicalFirstRaw canonicalFirstRawOutput canonicalFirstRawOriginal
        canonicalFirstFold canonicalFirstFoldOriginal firstObservation firstObservationOriginal
        firstObservationFold
        canonicalQuarters canonicalQuartersOriginal rawCompared rawComparedOriginal periodCompared
        periodComparedOriginal
        firstCompared firstComparedOriginal onePositive firstName normUnitOriginal normZero normZeroOriginal
        prefixZero prefixZeroOriginal seedZero seedZeroOriginal firstPotential firstPotentialOriginal
        potentialZero potentialZeroOriginal}
      {seedOriginal :
        BranchAt.output first = Chart.Anchor.Unit.exactOneAnchor.output}
      {branch :
        Turn.Path.Branch canonicalWhole.traversal
        (Turn.Lifted.positiveTurn canonicalSource.positive canonicalWhole.traversal.initial.direction)}
      {correction :
        Turn.Lifted.Correction
        (Turn.Lifted.positiveTurn canonicalSource.positive canonicalWhole.traversal.terminal.direction)
        branch.final}
      {finished :
        Endpoint.Reading (BranchAt.output (Word.Oriented.terminal word)) (CoherentNamed.Coherence.exact 0)
        lastPotential period canonicalWhole.traversal.crossings}
      {finishedOriginal :
        finished = Endpoint.Reading.finish_ofComparisons
        integral.output firstPotential lastPotential period
        (BranchAt.output first) (BranchAt.output (Word.Oriented.terminal word))
        canonicalWhole.traversal.crossings sourceReading
        (integral.comparison.trans (Arithmetic.Add.coherentAdd_comm (CoherentNamed.neg (BranchAt.output first))
        (BranchAt.output (Word.Oriented.terminal word))))
        (unitSeedCalibration (BranchAt.output first) firstPotential seedOriginal initialCalibration)}
      (actual : Endpoint.Reading (BranchAt.output (Word.Oriented.terminal word)) (CoherentNamed.Coherence.exact 0)
        lastPotential period correction.value)
      (actualOriginal :
        HEq actual (@radius_canonical_finish_ofObservations unit unitUnitHead unitUnitView unitUnitOriginal
          unitUnitViewOriginal unitUnitCompared unitUnitComparedOriginal unitReference unitLocalProgram unitFirst
          unitSecond unitThird unitReferenceAdmitted unitUnitAdmitted unitReduced unitReducedOriginal unitBound
          unitSourceCoordinate unitLocalStages unitLocalProgramOriginal unitThirdOriginal unitReferenceStages
          unitMap unitTangent unitInitial unitTerminal unitInitial_eq unitTerminal_eq unitInside unitTangentBound
          unitDisplacementBound unitRemainderBound unitTangentNonnegative unitRemainderNonnegative unitTangent_le
          unitDisplacement unitRemainder unitIntervalChain unitMappedChain unitPayment unitPaymentOriginal
          unitLocalHead unitLocalGeometric unitLocalHeadOriginal unitLocalGeometricOriginal unitLocalCompared
          unitLocalComparedOriginal unitLocalSource unitLocalSourceOriginal unitPrimitiveMeaning
          unitPrimitiveMeaningOriginal unitSourceMeaning unitSourceMeaningOriginal unitUnitMeaning
          unitUnitMeaningOriginal unitLocalMeaning unitLocalMeaningOriginal unitCalibration unitPeriodName
          unitPeriodOriginal unitRow unitRowOriginal curve start stop first targets prepared word positions
          positionsOriginal partials partialsOriginal raw rawOriginal defined singletons firstOriginal lastOriginal
          factor factorOriginal spanNonzero parameter tangent parameterOriginal tangentOriginal inside tangentBound
          displacementBound remainderBound tangent_le displacement remainder path pathOriginal integral
          sourceGeometric referenceGeometric projected sourceOriginal sourceComparison comparisonOriginal
          projectionOriginal interval cover leaves physical floor upper numeratorFactor bank
          referenceGeometricOriginal sourceMeaning sourceMeaningOriginal initial terminal proper reciprocal
          reciprocalOriginal normalized countOriginal normalizedOriginal coverWord coverWordOriginal leafOutput
          leafOutputOriginal leafGeometric leafGeometricOriginal coverComparison coverComparisonOriginal stageCount
          stageCurves stageIntervals stagePreparations stageImaginary stagePartials stagePartials_original
          stagePivots stageTransverses stagePivotDerivatives stageTransverseDerivatives stagePivots_original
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
          stagePointFirstOriginal stagePointLastOriginal stageRadialCurves stageRadialCurvesOriginal
          stageRadialWhole stageRadialPartitions stageRadialBanks stageRadialPhysical stageRadialPhysicalOriginal
          stageRadialPrograms stageRadialProgramsOriginal stageChordPrograms stageChordProgramsOriginal stageWord
          stageChordOutput stageRadialOutput stageSourceOutputOriginal stageChordOutputOriginal
          stageRadialOccurrences stageRadialInventory stageRadialOutputOriginal stageChordHeads
          stageChordHeadsOriginal stageRadialHeads stageRadialHeadsOriginal stageRadialRows stageRadialRowsOriginal
          stageChordGeometric stageRadialGeometric stageChordGeometricOriginal stageRadialGeometricOriginal
          stageRadialComparison stageRadialComparisonOriginal stageSourceComparison stageSourceGeometric
          stageSourceGeometricOriginal stageSourceChordGeometricOriginal stageSourceComparisonOriginal
          stageSourceFields stageSourceController stageSourceControllerOriginal stageRadialFields
          stageRadialController stageRadialControllerOriginal canonicalChords canonicalWhole
          canonicalIntervalOriginal canonicalCoverOriginal canonicalDomain canonicalFirstPoint canonicalLastPoint
          canonicalFirstPointOriginal canonicalLastPointOriginal canonicalFirstDefined canonicalLastDefined
          canonicalPartitions canonicalRadial canonicalMatrices canonicalRestricted canonicalMinimum
          canonicalMatrixOriginal canonicalRestrictedOriginal canonicalMinimumOriginal canonicalPhysicalRows
          canonicalPhysicalOriginal canonicalProjectedRows canonicalPrograms canonicalProgramsOriginal canonicalWord
          canonicalWordOriginal canonicalSource canonicalPeriod canonicalPeriodOriginal canonicalOccurrences
          canonicalOccurrencesOriginal canonicalGeometricOriginal canonicalInitial canonicalTerminal
          canonicalFirstRaw canonicalLastRaw canonicalPeriodFold canonicalFirstFold canonicalLastFold
          canonicalFirstRawOriginal canonicalLastRawOriginal canonicalPeriodGeometricOriginal
          canonicalFirstFoldOriginal canonicalLastFoldOriginal canonicalHeads canonicalHeadsOriginal
          canonicalQuarters canonicalQuartersOriginal canonicalInitialOutput canonicalTerminalOutput
          canonicalInitialOutputOriginal canonicalTerminalOutputOriginal canonicalSourceOutputOriginal
          canonicalFirstRawOutput canonicalLastRawOutput canonicalPeriodOutputOriginal canonicalController
          canonicalControllerOriginal canonicalReading canonicalReadingOriginal canonicalScanner
          canonicalScannerOriginal coveredPair coveredPairOriginal wholeProjected wholeProjectedOriginal
          radiusConjugated radiusRadius radiusNumerator radiusDenominator radiusNumeratorDerivative
          radiusDenominatorDerivative radiusNumeratorOriginal radiusDenominatorOriginal
          radiusNumeratorDerivativeOriginal radiusDenominatorDerivativeOriginal radiusLowerValue radiusUpperValue
          radiusFactor radiusOrdered radiusFactorOriginal radiusExpression radiusReferenceLower radiusReferenceUpper
          radiusReferenceBound radiusReferenceBounds radiusReference radiusReferenceOriginal radiusKernel
          radiusSingletons radiusInside radiusTangentBound radiusDisplacementBound radiusRemainderBound
          radiusTangent_le radiusDisplacement radiusRemainder radiusEndpointInterval radiusEndpointFirst
          radiusEndpointLast radiusEndpointInside radiusEndpointLower radiusEndpointUpper radiusEndpointBound
          radiusEndpointSource radiusReferenceCell radiusReferenceCellOriginal radiusActual radiusActualOriginal
          radiusEndpointGeometric radiusTrace radiusEndpointOutput radiusEndpointOriginal
          radiusEndpointOutputOriginal radiusEndpointComparison radiusEndpointComparisonOriginal radiusTraceOriginal
          radiusPayment radiusPaymentOriginal radiusRadiusCompared radiusRadiusComparedOriginal
          radiusReferenceCoefficient radiusFirstNorm radiusLastNorm radiusFirstNormOriginal radiusLastNormOriginal
          radiusFirstDefined radiusLastDefined radiusFirstPositive radiusLastPositive radiusPhysical
          radiusTraceOutput radiusDifference radiusTraceOutputOriginal radiusDifferenceOriginal
          radiusPhysicalCompared radiusPhysicalComparedOriginal radiusEndpointCompared
          radiusEndpointComparedOriginal radiusPair radiusPairOriginal angularCompared angularComparedOriginal
          firstName lastName period firstPotential lastPotential reading firstNameOriginal lastNameOriginal
          periodOriginal firstPotentialOriginal lastPotentialOriginal readingOriginal traceCompared
          traceComparedOriginal reconstruction reconstructionOriginal grouping groupingOriginal sourceReading
          sourceReadingOriginal unitPhase firstObservation firstObservationOriginal firstObservationFold rawCompared
          rawComparedOriginal periodCompared periodComparedOriginal firstCompared firstComparedOriginal onePositive
          normUnitOriginal normZero normZeroOriginal prefixZero prefixZeroOriginal seedZero seedZeroOriginal
          potentialZero potentialZeroOriginal initialCalibration initialCalibrationOriginal seedOriginal branch
          correction finished finishedOriginal)) :
      FinishWitness (BranchAt.output (Word.Oriented.terminal word)) lastPotential period correction actual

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
        unitUnitViewOriginal unitUnitCompared unitUnitComparedOriginal unitReference unitLocalProgram unitFirst
        unitSecond unitThird unitReferenceAdmitted unitUnitAdmitted unitReduced unitReducedOriginal unitBound
        unitSourceCoordinate unitLocalStages unitLocalProgramOriginal unitThirdOriginal unitReferenceStages unitMap
        unitTangent unitInitial unitTerminal unitInitial_eq unitTerminal_eq unitInside unitTangentBound
        unitDisplacementBound unitRemainderBound unitTangentNonnegative unitRemainderNonnegative unitTangent_le
        unitDisplacement unitRemainder unitIntervalChain unitMappedChain unitPayment unitPaymentOriginal
        unitLocalHead unitLocalGeometric unitLocalHeadOriginal unitLocalGeometricOriginal unitLocalCompared
        unitLocalComparedOriginal unitLocalSource unitLocalSourceOriginal unitPrimitiveMeaning
        unitPrimitiveMeaningOriginal unitSourceMeaning unitSourceMeaningOriginal unitUnitMeaning
        unitUnitMeaningOriginal unitLocalMeaning unitLocalMeaningOriginal unitCalibration unitPeriodName
        unitPeriodOriginal unitRow unitRowOriginal curve start stop first targets prepared word positions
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
    @FinishWitness.ofObservations unit unitUnitHead unitUnitView unitUnitOriginal unitUnitViewOriginal
      unitUnitCompared unitUnitComparedOriginal unitReference unitLocalProgram unitFirst unitSecond unitThird
      unitReferenceAdmitted unitUnitAdmitted unitReduced unitReducedOriginal unitBound unitSourceCoordinate
      unitLocalStages unitLocalProgramOriginal unitThirdOriginal unitReferenceStages unitMap unitTangent unitInitial
      unitTerminal unitInitial_eq unitTerminal_eq unitInside unitTangentBound unitDisplacementBound
      unitRemainderBound unitTangentNonnegative unitRemainderNonnegative unitTangent_le unitDisplacement
      unitRemainder unitIntervalChain unitMappedChain unitPayment unitPaymentOriginal unitLocalHead
      unitLocalGeometric unitLocalHeadOriginal unitLocalGeometricOriginal unitLocalCompared
      unitLocalComparedOriginal unitLocalSource unitLocalSourceOriginal unitPrimitiveMeaning
      unitPrimitiveMeaningOriginal unitSourceMeaning unitSourceMeaningOriginal unitUnitMeaning
      unitUnitMeaningOriginal unitLocalMeaning unitLocalMeaningOriginal unitCalibration unitPeriodName
      unitPeriodOriginal unitRow unitRowOriginal curve start stop first targets prepared word positions
      positionsOriginal partials partialsOriginal raw rawOriginal defined singletons firstOriginal lastOriginal
      factor factorOriginal spanNonzero parameter tangent parameterOriginal tangentOriginal inside tangentBound
      displacementBound remainderBound tangent_le displacement remainder path pathOriginal integral sourceGeometric
      referenceGeometric projected sourceOriginal sourceComparison comparisonOriginal projectionOriginal interval
      cover leaves physical floor upper numeratorFactor bank referenceGeometricOriginal sourceMeaning
      sourceMeaningOriginal initial terminal proper reciprocal reciprocalOriginal normalized countOriginal
      normalizedOriginal coverWord coverWordOriginal leafOutput leafOutputOriginal leafGeometric
      leafGeometricOriginal coverComparison coverComparisonOriginal stageCount stageCurves stageIntervals
      stagePreparations stageImaginary stagePartials stagePartials_original stagePivots stageTransverses
      stagePivotDerivatives stageTransverseDerivatives stagePivots_original stageTransverses_original
      stagePivotDerivatives_original stageTransverseDerivatives_original stageRadii stageFactors
      stageFactors_original stageCells stageSourcePivots_original stageSourceTransverses_original stageFirstPoints
      stageLastPoints stageFirstPoints_original stageLastPoints_original stageDefined stageChords_original
      stageChordIntervals_original stageValues stageFloors stageSourceFloors_original stageChordFloors_original
      stageRadiusBounds stagePrograms stageCommon stageSourceHeads stageTargetHeads stageSourceHeads_original
      stageTargetHeads_original stageRaw stageRawOriginal stageLower stageUpper stageNumeratorBound stageSources
      stageSourceProgramsOriginal stageChords stageChordPivots stageChordPivotsOriginal stageChordMinimum
      stageChordCeiling stageChordMinimumOriginal stageChordCeilingOriginal stageChordExpressions
      stageChordExpressionsOriginal stageChordNumeratorBound stageChordNumeratorBoundOriginal stageChordReciprocal
      stageChordReciprocalOriginal stageChordScaled stageChordResidual stageChordScaledOriginal
      stageChordResidualOriginal stageChordBlock stageChordBlockOriginal stageChordConstructorOriginal
      stageCommonLower stageCommonUpper stageCommonBound stageCommonSources stageCommonOriginal stageVertex
      stagePoint stageStarts stageFinishes stagePointFirstOriginal stagePointLastOriginal stageRadialCurves
      stageRadialCurvesOriginal stageRadialWhole stageRadialPartitions stageRadialBanks stageRadialPhysical
      stageRadialPhysicalOriginal stageRadialPrograms stageRadialProgramsOriginal stageChordPrograms
      stageChordProgramsOriginal stageWord stageChordOutput stageRadialOutput stageSourceOutputOriginal
      stageChordOutputOriginal stageRadialOccurrences stageRadialInventory stageRadialOutputOriginal stageChordHeads
      stageChordHeadsOriginal stageRadialHeads stageRadialHeadsOriginal stageRadialRows stageRadialRowsOriginal
      stageChordGeometric stageRadialGeometric stageChordGeometricOriginal stageRadialGeometricOriginal
      stageRadialComparison stageRadialComparisonOriginal stageSourceComparison stageSourceGeometric
      stageSourceGeometricOriginal stageSourceChordGeometricOriginal stageSourceComparisonOriginal stageSourceFields
      stageSourceController stageSourceControllerOriginal stageRadialFields stageRadialController
      stageRadialControllerOriginal canonicalChords canonicalWhole canonicalIntervalOriginal canonicalCoverOriginal
      canonicalDomain canonicalFirstPoint canonicalLastPoint canonicalFirstPointOriginal canonicalLastPointOriginal
      canonicalFirstDefined canonicalLastDefined canonicalPartitions canonicalRadial canonicalMatrices
      canonicalRestricted canonicalMinimum canonicalMatrixOriginal canonicalRestrictedOriginal
      canonicalMinimumOriginal canonicalPhysicalRows canonicalPhysicalOriginal canonicalProjectedRows
      canonicalPrograms canonicalProgramsOriginal canonicalWord canonicalWordOriginal canonicalSource
      canonicalPeriod canonicalPeriodOriginal canonicalOccurrences canonicalOccurrencesOriginal
      canonicalGeometricOriginal canonicalInitial canonicalTerminal canonicalFirstRaw canonicalLastRaw
      canonicalPeriodFold canonicalFirstFold canonicalLastFold canonicalFirstRawOriginal canonicalLastRawOriginal
      canonicalPeriodGeometricOriginal canonicalFirstFoldOriginal canonicalLastFoldOriginal canonicalHeads
      canonicalHeadsOriginal canonicalQuarters canonicalQuartersOriginal canonicalInitialOutput
      canonicalTerminalOutput canonicalInitialOutputOriginal canonicalTerminalOutputOriginal
      canonicalSourceOutputOriginal canonicalFirstRawOutput canonicalLastRawOutput canonicalPeriodOutputOriginal
      canonicalController canonicalControllerOriginal canonicalReading canonicalReadingOriginal canonicalScanner
      canonicalScannerOriginal coveredPair coveredPairOriginal wholeProjected wholeProjectedOriginal
      radiusConjugated radiusRadius radiusNumerator radiusDenominator radiusNumeratorDerivative
      radiusDenominatorDerivative radiusNumeratorOriginal radiusDenominatorOriginal
      radiusNumeratorDerivativeOriginal radiusDenominatorDerivativeOriginal radiusLowerValue radiusUpperValue
      radiusFactor radiusOrdered radiusFactorOriginal radiusExpression radiusReferenceLower radiusReferenceUpper
      radiusReferenceBound radiusReferenceBounds radiusReference radiusReferenceOriginal radiusKernel
      radiusSingletons radiusInside radiusTangentBound radiusDisplacementBound radiusRemainderBound radiusTangent_le
      radiusDisplacement radiusRemainder radiusEndpointInterval radiusEndpointFirst radiusEndpointLast
      radiusEndpointInside radiusEndpointLower radiusEndpointUpper radiusEndpointBound radiusEndpointSource
      radiusReferenceCell radiusReferenceCellOriginal radiusActual radiusActualOriginal radiusEndpointGeometric
      radiusTrace radiusEndpointOutput radiusEndpointOriginal radiusEndpointOutputOriginal radiusEndpointComparison
      radiusEndpointComparisonOriginal radiusTraceOriginal radiusPayment radiusPaymentOriginal radiusRadiusCompared
      radiusRadiusComparedOriginal radiusReferenceCoefficient radiusFirstNorm radiusLastNorm radiusFirstNormOriginal
      radiusLastNormOriginal radiusFirstDefined radiusLastDefined radiusFirstPositive radiusLastPositive
      radiusPhysical radiusTraceOutput radiusDifference radiusTraceOutputOriginal radiusDifferenceOriginal
      radiusPhysicalCompared radiusPhysicalComparedOriginal radiusEndpointCompared radiusEndpointComparedOriginal
      radiusPair radiusPairOriginal angularCompared angularComparedOriginal firstName lastName period firstPotential
      lastPotential reading firstNameOriginal lastNameOriginal periodOriginal firstPotentialOriginal
      lastPotentialOriginal readingOriginal traceCompared traceComparedOriginal reconstruction
      reconstructionOriginal grouping groupingOriginal sourceReading sourceReadingOriginal unitPhase
      firstObservation firstObservationOriginal firstObservationFold rawCompared rawComparedOriginal periodCompared
      periodComparedOriginal firstCompared firstComparedOriginal onePositive normUnitOriginal normZero
      normZeroOriginal prefixZero prefixZeroOriginal seedZero seedZeroOriginal potentialZero potentialZeroOriginal
      initialCalibration initialCalibrationOriginal seedOriginal branch correction finished finishedOriginal actual
      actualOriginal⟩

end FinishFactories

end Finished

end CanonicalOutputs

end CoverOutputs

end CanonicalReadings

end Word.Oriented

end Purelib.RationalFunctions.Curve.RationalCurve.Logarithm

end
