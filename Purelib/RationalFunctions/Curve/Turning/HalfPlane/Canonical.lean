module

import Purelib.Algebra.Quadratic.Pair.Parameter
public import Purelib.Geometry.Triangles.Metric.Sector.Observation.Parameter
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Turning.Composition
public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Turning
import Purelib.Integration.Partition.Interval.Bisection
import Purelib.Integration.Program.Gaussian.Combination
import Purelib.RationalFunctions.Curve.Turning.HalfPlane.Sources.Cover
public import Purelib.RationalFunctions.Curve.Turning.HalfPlane
public import Purelib.RationalFunctions.Curve.Turning.HalfPlane.Sources.Cover.Chords
public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Primitive.Path.Output
public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Program
public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Observation
public import Purelib.RationalFunctions.Curve.Turning.Program
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.List.Map
import Purelib.Data.Vector.Basic
import Purelib.Data.Vector.Dependent
import Purelib.LinearAlgebra.Coordinates2.Matrix
import Purelib.Geometry.Projective.Homography.Parameter
import Purelib.Geometry.Rectangle.Partition.PreparedAxisPartitions
import Purelib.Topology.Chain.PathBoundary
import Purelib.Integration.CertifiedProgram
import Purelib.Geometry.Rational.Plane.Turn.Path.Cover
import Purelib.Integration.Partition.Affine.Normalization
import Purelib.Integration.Partition.Interval

/-!
# Physical source words and their canonical endpoint-period meaning

Genuine physical-source and chord constructor equations supply both local
admissions. Stored radial cell programs supply the remaining admissions.
The operation adopts three already-completed comparisons, retaining their
original heads, whole folds, path, independent scans and endpoint prefixes.
It composes those controllers without repeating any source or comparison
constructor. Its period coefficient is the original ordered scanner fold.
-/

public section

namespace Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared

open Purelib
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational.Plane
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)
open Purelib.Polynomial.Dense.Rational.Bounds
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Purelib.Integration
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Coherent
open Purelib.Geometry.Rectangle (AxisPartition)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Projective.Homography
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Purelib.Topology.Chain
open Line.Radial.Diamond (Source)

section PhysicalWords

open Purelib.Geometry.Rational
open Purelib.Polynomial.Ascending.Rational
open Purelib.Polynomial.Ascending.Rational.Basic renaming CoefficientPolynomial → ScalarPolynomial
open Purelib.Data.Rat.Geometric

variable {count : Nat}
variable (curves : Fin count → Fin 2 → RationalCurve) (intervals : Fin count → Fin 2 → Interval.Bounds)
variable (preparations : ∀ occurrence side,
  Prepared (curves occurrence side) (intervals occurrence side).lower (intervals occurrence side).upper)
variable (imaginary : Fin count → Bool)
variable (partials : Fin count → Fin 2 → VectorData CoordinatePolynomial 2)
variable (partials_original : ∀ occurrence side,
  partials occurrence side = (preparations occurrence side).edge.derivatives)
variable (pivots transverses pivotDerivatives transverseDerivatives : Fin count → Fin 2 → CoordinatePolynomial)
variable (pivots_original : ∀ occurrence side, pivots occurrence side =
  if imaginary occurrence then (preparations occurrence side).edge.imagPart else
    (preparations occurrence side).edge.realPart)
variable (transverses_original : ∀ occurrence side, transverses occurrence side =
  if imaginary occurrence then -(preparations occurrence side).edge.realPart else
    (preparations occurrence side).edge.imagPart)
variable (pivotDerivatives_original : ∀ occurrence side,
  pivotDerivatives occurrence side = Dense.Derivative.derivative (pivots occurrence side))
variable (transverseDerivatives_original : ∀ occurrence side,
  transverseDerivatives occurrence side = Dense.Derivative.derivative (transverses occurrence side))
variable (radii factors : Fin count → Rational)
variable (factors_original : ∀ occurrence, factors occurrence = 1 / (2 * radii occurrence))
variable (cells : ∀ occurrence,
  Turn.Path.HalfPlane (preparations occurrence 0).edge (intervals occurrence 0))
variable (sourcePivots_original : ∀ occurrence, pivots occurrence 0 = (cells occurrence).pivot)
variable (sourceTransverses_original : ∀ occurrence, transverses occurrence 0 = (cells occurrence).transverse)
variable (firstPoints lastPoints : Fin count → Canonical)
variable (firstPoints_original : ∀ occurrence,
  firstPoints occurrence = (curves occurrence 0).point (intervals occurrence 0).lower)
variable (lastPoints_original : ∀ occurrence,
  lastPoints occurrence = (curves occurrence 0).point (intervals occurrence 0).upper)
variable (defined : ∀ occurrence time,
  (intervals occurrence 0).Contains time → (curves occurrence 0).denominatorAt time ≠ 0)
variable (chords_original : ∀ occurrence, curves occurrence 1 =
  Line.segment (firstPoints occurrence) (lastPoints occurrence))
variable (chordIntervals_original : ∀ occurrence,
  intervals occurrence 1 = (⟨0, 1, Data.Rat.Fraction.Order.Arithmetic.instZeroLEOneClass.zero_le_one⟩ :
      Interval.Bounds))
variable (values : ∀ occurrence side, Quotient.Values (transverses occurrence side) (pivots occurrence side)
  (transverseDerivatives occurrence side) (pivotDerivatives occurrence side) (intervals occurrence side))
variable (floors : Fin count → Fin 2 → Rational)
variable (sourceFloors_original : ∀ occurrence, floors occurrence 0 =
  (cells occurrence).pivotCertificate.squaredFloor)
variable (chordFloors_original : ∀ occurrence, floors occurrence 1 =
  min ((if imaginary occurrence then (firstPoints occurrence).im else (firstPoints occurrence).re) ^ 2)
    ((if imaginary occurrence then (lastPoints occurrence).im else (lastPoints occurrence).re) ^ 2))
variable (radiusBounds : ∀ occurrence,
  Turn.Path.HalfPlane.ratioRadius (values occurrence 0).numeratorBounds (floors occurrence 0) ≤ radii occurrence)
variable (programs : Fin count → Fin 2 → RefinementProgram)
variable (common : Fin count → RefinementProgram)
variable (sourceHeads targetHeads : Fin count → CoherentNamed)
variable (sourceGeometric targetGeometric : Fin count → GeometricApproximation)
variable (sourceHeads_original : ∀ occurrence, sourceHeads occurrence = (programs occurrence 0).output)
variable (targetHeads_original : ∀ occurrence, targetHeads occurrence = (programs occurrence 1).output)
variable (sourceGeometric_original : ∀ occurrence,
  sourceGeometric occurrence = (programs occurrence 0).geometric)
variable (targetGeometric_original : ∀ occurrence,
  targetGeometric occurrence = (programs occurrence 1).geometric)

variable (raw : Fin count → RationalPolynomial)
variable (rawOriginal : ∀ index, raw index = (preparations index 0).turningExpression (partials index 0) 1)
variable (lower upper numeratorBound : Fin count → Rational)
variable (sources : ∀ index, RefinementProgram.AffineSource (raw index)
  ⟨(intervals index 0).lower, (intervals index 0).upper⟩ (lower index) (upper index) (numeratorBound index))
variable (sourceProgramsOriginal : ∀ index, programs index 0 = (sources index).program)
variable (chords : ∀ index, Prepared (curves index 1) 0 1)
variable (chordPivots : Fin count → CoordinatePolynomial)
variable (chordPivotsOriginal : ∀ index, chordPivots index =
  if (cells index).axis then (chords index).edge.imagPart else (chords index).edge.realPart)
variable (chordMinimum chordCeiling : Fin count → Rational)
variable (chordMinimumOriginal : ∀ index, chordMinimum index =
  min ((if (cells index).axis then (firstPoints index).im else (firstPoints index).re) ^ 2)
    ((if (cells index).axis then (lastPoints index).im else (lastPoints index).re) ^ 2))
variable (chordCeilingOriginal : ∀ index,
  chordCeiling index = (firstPoints index).normSq + (lastPoints index).normSq)
variable (chordExpressions : Fin count → RationalPolynomial)
variable (chordExpressionsOriginal : ∀ index,
  chordExpressions index = Line.turningExpression (firstPoints index) (lastPoints index) 1 0 1)
variable (chordNumeratorBound : Fin count → Rational)
variable (chordNumeratorBoundOriginal : ∀ index, chordNumeratorBound index =
  ((1 - 0) * ((firstPoints index).re * (lastPoints index).im -
    (firstPoints index).im * (lastPoints index).re)) ^ 2)
variable (chordReciprocal : Fin count → Rational)
variable (chordReciprocalOriginal : ∀ index, chordReciprocal index = (chordCeiling index)⁻¹)
variable (chordScaled chordResidual : Fin count → ScalarPolynomial)
variable (chordScaledOriginal : ∀ index,
  chordScaled index = Basic.scale (chordReciprocal index) (chordExpressions index).numerator)
variable (chordResidualOriginal : ∀ index, chordResidual index =
  Reciprocal.residual (chordExpressions index).denominator (chordReciprocal index))
variable (chordBlock : Fin count → Nat)
variable (chordBlockOriginal : ∀ index, chordBlock index = Contraction.block (chordMinimum index) (chordCeiling index))
variable (chordConstructorOriginal : ∀ index,
  segmentProgramOriginal (preparations index 0) (cells index) (firstPoints index) (lastPoints index)
    (firstPoints_original index) (lastPoints_original index) (defined index)
    (curves index 1) (chords_original index) (chords index) (chordPivots index) (chordPivotsOriginal index)
    (chordMinimum index) (chordCeiling index) (chordMinimumOriginal index) (chordCeilingOriginal index)
    (chordExpressions index) (chordExpressionsOriginal index) (chordNumeratorBound index)
    (chordNumeratorBoundOriginal index) (chordReciprocal index) (chordReciprocalOriginal index)
    (chordScaled index) (chordResidual index) (chordScaledOriginal index) (chordResidualOriginal index)
    (chordBlock index) (chordBlockOriginal index) (programs index 1))
variable (commonLower commonUpper commonBound : Fin count → Rational)
variable (commonSources : ∀ index, RefinementProgram.AffineSource Circle.kernel
  ⟨-radii index, radii index⟩ (commonLower index) (commonUpper index) (commonBound index))
variable (commonOriginal : ∀ index, common index = (commonSources index).program.scale (⟨1 / 2, 0⟩ : Canonical))

variable {Vertex : Type}
variable (point : Vertex → Canonical) (starts finishes : Fin count → Vertex)
variable (pointFirstOriginal : ∀ index, firstPoints index = point (starts index))
variable (pointLastOriginal : ∀ index, lastPoints index = point (finishes index))
variable (radialCurves : VectorData RationalCurve count)
variable (radialCurvesOriginal : ∀ index,
  radialCurves index = Line.segment (point (starts index)) (point (finishes index)))
variable (radialWhole : DependentVector fun index : Fin count => Prepared (radialCurves index) 0 1)
variable (radialScans : DependentVector fun index : Fin count =>
  Turn.Path.Winding.Comparison (radialWhole.get index).edge 1)
variable (radialPartitions : DependentVector fun index : Fin count =>
  AxisPartition 0 1 (Line.Radial.cuts (point (starts index)) (point (finishes index))))
variable (radialBanks : DependentVector fun index : Fin count =>
  Line.Radial.CellPrograms (radialCurves index) (point (starts index)) (point (finishes index)) 1
    (radialPartitions.get index))
variable (radialPhysical : DependentVector fun index : Fin count =>
  DependentVector fun cell : Fin (radialPartitions.get index).count =>
    Prepared (radialCurves index) (Line.Radial.cellAt (radialPartitions.get index) cell).lower
      (Line.Radial.cellAt (radialPartitions.get index) cell).upper)
variable (radialPhysicalOriginal : ∀ index cell, (radialPhysical.get index).get cell =
  Line.Radial.CellPrograms.physical (radialBanks.get index) cell)
variable (radialPrograms : DependentVector fun index : Fin count =>
  VectorData RefinementProgram (radialPartitions.get index).count)
variable (radialProgramsOriginal : ∀ index cell, (radialPrograms.get index) cell =
  Line.Radial.CellPrograms.program (radialBanks.get index) cell)
variable (chordPrograms : VectorData RefinementProgram count)
variable (chordProgramsOriginal : ∀ index, chordPrograms index = programs index 1)

include curves preparations cells firstPoints lastPoints firstPoints_original lastPoints_original defined
      chords_original programs chords chordPivots chordPivotsOriginal chordMinimum chordCeiling chordMinimumOriginal
      chordCeilingOriginal chordExpressions chordExpressionsOriginal chordNumeratorBound chordNumeratorBoundOriginal
      chordReciprocal chordReciprocalOriginal chordScaled chordResidual chordScaledOriginal chordResidualOriginal
      chordBlock chordBlockOriginal chordConstructorOriginal pointFirstOriginal pointLastOriginal radialCurves
      radialCurvesOriginal radialWhole chordPrograms chordProgramsOriginal in
/-- Genuine original chord constructors admit the same independently prepared physical chord bank.

Only scalar curve and endpoint equations transport the coefficients. The
original source, chord preparations and materialized programs stay distinct
retained inputs; no admission or source comparison is assumed.
-/
theorem canonicalChordAdmissions (index : Fin count) :
    (chordPrograms index).Admits ((radialWhole.get index).turningCoefficient 1) := by
  rewrite [chordProgramsOriginal index]
  have actual := halfPlane_segment_program_admitted (preparations index 0) (cells index)
    (firstPoints index) (lastPoints index) (firstPoints_original index) (lastPoints_original index) (defined index)
    (curves index 1) (chords_original index) (chords index) (chordPivots index) (chordPivotsOriginal index)
    (chordMinimum index) (chordCeiling index) (chordMinimumOriginal index) (chordCeilingOriginal index)
    (chordExpressions index) (chordExpressionsOriginal index) (chordNumeratorBound index)
    (chordNumeratorBoundOriginal index) (chordReciprocal index) (chordReciprocalOriginal index)
    (chordScaled index) (chordResidual index) (chordScaledOriginal index) (chordResidualOriginal index)
    (chordBlock index) (chordBlockOriginal index) (programs index 1) (chordConstructorOriginal index)
  have sameCurve : curves index 1 = radialCurves index :=
    (chords_original index).trans ((congrArg₂ Line.segment (pointFirstOriginal index)
      (pointLastOriginal index)).trans (radialCurvesOriginal index).symm)
  exact actual.congr (fun time _ _ => (chords index).turningCoefficient_congr
    (radialWhole.get index) sameCurve rfl rfl 1 time)

include radialPartitions radialBanks radialPhysical radialPhysicalOriginal radialPrograms radialProgramsOriginal in
/-- Each retained radial program admits its same saved physical cell preparation.

The two supplied views are tied entrywise to the original CellPrograms
bank. Transport uses those exact original equations and reads its retained
admission certificate; it constructs no program, preparation or model.
-/
theorem canonicalCellAdmissions (index : Fin count) (cell : Fin (radialPartitions.get index).count) :
    ((radialPrograms.get index) cell).Admits
      (((radialPhysical.get index).get cell).turningCoefficient 1) := by
  rewrite [radialProgramsOriginal index cell, radialPhysicalOriginal index cell]
  exact Line.Radial.CellPrograms.admitted (radialBanks.get index) cell

variable (word : List (Fin count))
variable (sourceOutput chordOutput radialOutput : CoherentNamed)
variable (sourceOutputOriginal : sourceOutput = RefinementProgram.outputSum
  (word.map (fun index => programs index 0)))
variable (chordOutputOriginal : chordOutput = RefinementProgram.outputSum
  (word.map (fun index => programs index 1)))
variable (radialOccurrences : List (Source.Primitive.CellOccurrence radialPartitions))
variable (radialInventory : radialOccurrences =
  Source.Primitive.wordCells radialPartitions word)
variable (radialOutputOriginal : radialOutput = RefinementProgram.outputSum
  (radialOccurrences.map (fun occurrence => (radialPrograms.get occurrence.1) occurrence.2)))
variable (chordHeads : VectorData CoherentNamed count)
variable (chordHeadsOriginal : ∀ index, chordHeads index = (chordPrograms index).output)
variable (radialHeads : DependentVector fun index : Fin count =>
  VectorData CoherentNamed (radialPartitions.get index).count)
variable (radialHeadsOriginal : ∀ index cell,
  (radialHeads.get index) cell = ((radialPrograms.get index) cell).output)
variable (radialRows : VectorData (List RefinementProgram) count)
variable (radialRowsOriginal : ∀ index, radialRows index =
  List.ofFn (fun cell => (radialPrograms.get index) cell))
variable (chordGeometric radialGeometric : GeometricApproximation)
variable (chordGeometricOriginal : chordGeometric =
  RefinementProgram.geometricSum (word.map chordPrograms))
variable (radialGeometricOriginal : radialGeometric = RefinementProgram.geometricSum
  (radialOccurrences.map (fun occurrence => (radialPrograms.get occurrence.1) occurrence.2)))

include chordPrograms chordProgramsOriginal word chordOutput chordOutputOriginal in
/-- The same supplied chord fold retains its genuine whole-program vector provenance. -/
theorem canonicalChordOutputOriginal : chordOutput = RefinementProgram.outputSum (word.map chordPrograms) := by
  apply chordOutputOriginal.trans
  apply congrArg RefinementProgram.outputSum
  apply Data.List.Map.map_congr_left
  intro index _
  exact (chordProgramsOriginal index).symm

variable (canonical : Source 1)
variable (period : CertifiedProgram.Program Source.periodOperations) (periodOriginal : period = canonical.periodProgram)
variable (radialMatrices radialRestricted : DependentVector fun index : Fin count =>
  VectorData (Matrix2 Rational) (radialPartitions.get index).count)
variable (radialMinimum : DependentVector fun index : Fin count =>
  VectorData Rational (radialPartitions.get index).count)
variable (radialMatricesOriginal : ∀ index cell, (radialMatrices.get index) cell = Line.Radial.parameterMatrix
  (Line.Radial.quadrant (point (starts index)) (point (finishes index))
    (Line.Radial.cellAt (radialPartitions.get index) cell)) (point (starts index)) (point (finishes index)))
variable (radialRestrictedOriginal : ∀ index cell, (radialRestricted.get index) cell =
  Parameter.restrict ((radialMatrices.get index) cell) (Line.Radial.cellAt (radialPartitions.get index) cell).lower
    (Line.Radial.cellAt (radialPartitions.get index) cell).upper)
variable (radialMinimumOriginal : ∀ index cell, (radialMinimum.get index) cell = Line.Radial.floor
  (Line.Radial.quadrant (point (starts index)) (point (finishes index))
    (Line.Radial.cellAt (radialPartitions.get index) cell)) (point (starts index)) (point (finishes index))
    (Line.Radial.cellAt (radialPartitions.get index) cell))
variable (radialProjected : DependentVector fun index : Fin count =>
  DependentVector fun cell : Fin (radialPartitions.get index).count =>
    Prepared (Line.Radial.project (radialCurves index) ((radialMatrices.get index) cell))
      (Line.Radial.cellAt (radialPartitions.get index) cell).lower
      (Line.Radial.cellAt (radialPartitions.get index) cell).upper)
variable {firstVertex lastVertex : Vertex}
variable (path : PathBoundary.PathEndpoints starts finishes word firstVertex lastVertex)
variable (firstPhase lastPhase : Turn.Direction 1)
variable (initial : Source.Endpoint.Prefix canonical firstPhase)
variable (terminal : Source.Endpoint.Prefix canonical lastPhase)
variable (firstNonzero : (⟨(point firstVertex).re, (point firstVertex).im⟩ : Pair Rational 1) ≠ 0)
variable (lastNonzero : (⟨(point lastVertex).re, (point lastVertex).im⟩ : Pair Rational 1) ≠ 0)
variable (firstOriginal : firstPhase.value = Turn.Direction.normalizedPair
  ⟨(point firstVertex).re, (point firstVertex).im⟩)
variable (lastOriginal : lastPhase.value = Turn.Direction.normalizedPair
  ⟨(point lastVertex).re, (point lastVertex).im⟩)
variable (firstRaw lastRaw periodFold firstFold lastFold : CoherentNamed × GeometricApproximation)
variable (firstRawOriginal : firstRaw.2 = RefinementProgram.geometricSum
  ((Source.Endpoint.occurrences initial.quadrant).map
    (Source.Endpoint.program canonical initial.program)))
variable (lastRawOriginal : lastRaw.2 = RefinementProgram.geometricSum
  ((Source.Endpoint.occurrences terminal.quadrant).map
    (Source.Endpoint.program canonical terminal.program)))
variable (periodGeometricOriginal : periodFold.2 = RefinementProgram.geometricSum canonical.word)
variable (firstFoldOriginal : firstFold =
  Source.Endpoint.ofFolds initial.quadrant initial.time firstRaw periodFold)
variable (lastFoldOriginal : lastFold =
  Source.Endpoint.ofFolds terminal.quadrant terminal.time lastRaw periodFold)
variable (quarterHeads : VectorData CoherentNamed 4)
variable (quarterHeadsOriginal : ∀ index, quarterHeads index = (canonical.programs index).output)
variable (firstHead lastHead : CoherentNamed)
variable (firstHeadOriginal : firstHead = initial.program.output)
variable (lastHeadOriginal : lastHead = terminal.program.output)
variable (firstRawOutput : firstRaw.1 = RefinementProgram.outputSum
  ((Source.Endpoint.occurrences initial.quadrant).map
    (Source.Endpoint.program canonical initial.program)))
variable (lastRawOutput : lastRaw.1 = RefinementProgram.outputSum
  ((Source.Endpoint.occurrences terminal.quadrant).map
    (Source.Endpoint.program canonical terminal.program)))
variable (periodOutputOriginal : periodFold.1 = RefinementProgram.outputSum canonical.word)

variable
    (sourceComparison : RefinementProgram.OutputSumComparison
      (word.map (fun index => programs index 0)) (word.map (fun index => programs index 1)))
    (sourceComparisonOriginal : sourceComparison = segment_word_compare_ofSources curves intervals preparations
      imaginary partials partials_original
      pivots transverses pivotDerivatives transverseDerivatives pivots_original transverses_original
      pivotDerivatives_original transverseDerivatives_original radii factors factors_original
      cells sourcePivots_original sourceTransverses_original firstPoints lastPoints
      firstPoints_original lastPoints_original defined chords_original chordIntervals_original
      values floors sourceFloors_original chordFloors_original radiusBounds programs common
        sourceHeads targetHeads sourceGeometric targetGeometric sourceHeads_original targetHeads_original
      sourceGeometric_original targetGeometric_original
        raw rawOriginal lower upper numeratorBound sources sourceProgramsOriginal chords chordPivots
      chordPivotsOriginal chordMinimum chordCeiling chordMinimumOriginal chordCeilingOriginal chordExpressions
      chordExpressionsOriginal chordNumeratorBound chordNumeratorBoundOriginal chordReciprocal chordReciprocalOriginal
      chordScaled chordResidual chordScaledOriginal chordResidualOriginal chordBlock chordBlockOriginal
        chordConstructorOriginal
      commonLower commonUpper commonBound commonSources commonOriginal word sourceOutput chordOutput
        sourceOutputOriginal chordOutputOriginal)
    (radialComparison : RefinementProgram.OutputSumComparison (word.map chordPrograms)
      (radialOccurrences.map (fun occurrence => (radialPrograms.get occurrence.1) occurrence.2)))
    (radialComparisonOriginal : radialComparison = partition_word_compare radialCurves
    (fun index => Line.Radial.cuts (point (starts index)) (point (finishes index)))
    radialPartitions (fun index => Line.Radial.cellAt (radialPartitions.get index)) (fun _ _ => rfl)
    radialWhole radialPhysical chordPrograms radialPrograms 1
    (canonicalChordAdmissions (curves := curves) (preparations := preparations) (cells := cells) (firstPoints :=
      firstPoints) (lastPoints := lastPoints) (firstPoints_original := firstPoints_original) (lastPoints_original :=
      lastPoints_original) (defined := defined) (chords_original := chords_original) (programs := programs) (chords
      := chords) (chordPivots := chordPivots) (chordPivotsOriginal := chordPivotsOriginal) (chordMinimum :=
      chordMinimum) (chordCeiling := chordCeiling) (chordMinimumOriginal := chordMinimumOriginal)
      (chordCeilingOriginal := chordCeilingOriginal) (chordExpressions := chordExpressions) (chordExpressionsOriginal
      := chordExpressionsOriginal) (chordNumeratorBound := chordNumeratorBound) (chordNumeratorBoundOriginal :=
      chordNumeratorBoundOriginal) (chordReciprocal := chordReciprocal) (chordReciprocalOriginal :=
      chordReciprocalOriginal) (chordScaled := chordScaled) (chordResidual := chordResidual) (chordScaledOriginal :=
      chordScaledOriginal) (chordResidualOriginal := chordResidualOriginal) (chordBlock := chordBlock)
      (chordBlockOriginal := chordBlockOriginal) (chordConstructorOriginal := chordConstructorOriginal)
      (pointFirstOriginal := pointFirstOriginal) (pointLastOriginal := pointLastOriginal) (radialCurves :=
      radialCurves) (radialCurvesOriginal := radialCurvesOriginal) (radialWhole := radialWhole) (chordPrograms :=
      chordPrograms) (chordProgramsOriginal := chordProgramsOriginal))
    (canonicalCellAdmissions (radialPartitions := radialPartitions) (radialBanks := radialBanks) (radialPhysical :=
      radialPhysical) (radialPhysicalOriginal := radialPhysicalOriginal) (radialPrograms := radialPrograms)
      (radialProgramsOriginal := radialProgramsOriginal)) radialRows radialRowsOriginal word
      radialOccurrences
    (radialInventory.trans (Source.Primitive.wordCells_eq _ _))
    chordHeads chordHeadsOriginal radialHeads radialHeadsOriginal chordOutput radialOutput
    chordGeometric radialGeometric (canonicalChordOutputOriginal (chordPrograms := chordPrograms)
      (chordProgramsOriginal := chordProgramsOriginal) (word := word) (chordOutput := chordOutput)
      (chordOutputOriginal := chordOutputOriginal)) radialOutputOriginal
    chordGeometricOriginal radialGeometricOriginal)
    (canonicalComparison : NamedEquivalent radialOutput.name
      (CoherentNamed.add
        (Additive.subtractName lastFold.1 firstFold.1)
        (CoherentNamed.mul (CoherentNamed.Coherence.exact
          (Source.Primitive.wordCrossings radialScans word : Canonical)) periodFold.1)).name)
    (_canonicalComparisonOriginal : canonicalComparison =
      Source.Primitive.word_output_equivalent_of_prefixes canonical period periodOriginal
    point starts finishes radialCurves radialCurvesOriginal radialWhole radialScans radialPartitions
    radialMatrices radialRestricted radialMinimum radialMatricesOriginal radialRestrictedOriginal radialMinimumOriginal
    radialPhysical radialProjected radialPrograms (canonicalCellAdmissions point starts finishes radialCurves
      radialPartitions radialBanks
    radialPhysical radialPhysicalOriginal radialPrograms radialProgramsOriginal) path
    radialOccurrences radialInventory radialGeometric radialGeometricOriginal firstPhase lastPhase initial terminal
    firstNonzero lastNonzero firstOriginal lastOriginal firstRaw lastRaw periodFold firstFold lastFold
    firstRawOriginal lastRawOriginal periodGeometricOriginal firstFoldOriginal lastFoldOriginal
    (fun occurrence => (radialHeads.get occurrence.1) occurrence.2)
    (fun occurrence => radialHeadsOriginal occurrence.1 occurrence.2) quarterHeads quarterHeadsOriginal
    firstHead lastHead firstHeadOriginal lastHeadOriginal radialOutput radialOutputOriginal
    firstRawOutput lastRawOutput periodOutputOriginal)

/-- Compose the retained canonical word controllers from their exact original source-output readbacks.

The radial reassembly and endpoint/period stages keep their original
constructor provenance and saved observations. Source constructors derive
the two actual output-field equations before entering this private shared
branch; no source comparison, program, head or fold is constructed here.
-/
private def segmentWordCanonical
    (sourceRetained : sourceComparison.first = sourceOutput ∧ sourceComparison.last = chordOutput) :
    NamedEquivalent sourceOutput.name
      (CoherentNamed.add
        (Additive.subtractName lastFold.1 firstFold.1)
        (CoherentNamed.mul (CoherentNamed.Coherence.exact
          (Source.Primitive.wordCrossings radialScans word : Canonical)) periodFold.1)).name := by
  let retainedCanonical := Eq.ndrec (motive := fun _ => NamedEquivalent radialOutput.name
    (CoherentNamed.add
      (Additive.subtractName lastFold.1 firstFold.1)
      (CoherentNamed.mul (CoherentNamed.Coherence.exact
        (Source.Primitive.wordCrossings radialScans word : Canonical)) periodFold.1)).name)
    canonicalComparison _canonicalComparisonOriginal
  have radialRetained := partition_word_compare_original radialCurves
    (fun index => Line.Radial.cuts (point (starts index)) (point (finishes index)))
    radialPartitions (fun index => Line.Radial.cellAt (radialPartitions.get index)) (fun _ _ => rfl)
    radialWhole radialPhysical chordPrograms radialPrograms 1
    (canonicalChordAdmissions (curves := curves) (preparations := preparations) (cells := cells) (firstPoints :=
      firstPoints) (lastPoints := lastPoints) (firstPoints_original := firstPoints_original) (lastPoints_original :=
      lastPoints_original) (defined := defined) (chords_original := chords_original) (programs := programs) (chords
      := chords) (chordPivots := chordPivots) (chordPivotsOriginal := chordPivotsOriginal) (chordMinimum :=
      chordMinimum) (chordCeiling := chordCeiling) (chordMinimumOriginal := chordMinimumOriginal)
      (chordCeilingOriginal := chordCeilingOriginal) (chordExpressions := chordExpressions) (chordExpressionsOriginal
      := chordExpressionsOriginal) (chordNumeratorBound := chordNumeratorBound) (chordNumeratorBoundOriginal :=
      chordNumeratorBoundOriginal) (chordReciprocal := chordReciprocal) (chordReciprocalOriginal :=
      chordReciprocalOriginal) (chordScaled := chordScaled) (chordResidual := chordResidual) (chordScaledOriginal :=
      chordScaledOriginal) (chordResidualOriginal := chordResidualOriginal) (chordBlock := chordBlock)
      (chordBlockOriginal := chordBlockOriginal) (chordConstructorOriginal := chordConstructorOriginal)
      (pointFirstOriginal := pointFirstOriginal) (pointLastOriginal := pointLastOriginal) (radialCurves :=
      radialCurves) (radialCurvesOriginal := radialCurvesOriginal) (radialWhole := radialWhole) (chordPrograms :=
      chordPrograms) (chordProgramsOriginal := chordProgramsOriginal))
    (canonicalCellAdmissions (radialPartitions := radialPartitions) (radialBanks := radialBanks) (radialPhysical :=
      radialPhysical) (radialPhysicalOriginal := radialPhysicalOriginal) (radialPrograms := radialPrograms)
      (radialProgramsOriginal := radialProgramsOriginal)) radialRows radialRowsOriginal word
      radialOccurrences
    (radialInventory.trans (Source.Primitive.wordCells_eq _ _))
    chordHeads chordHeadsOriginal radialHeads radialHeadsOriginal chordOutput radialOutput
    chordGeometric radialGeometric (canonicalChordOutputOriginal (chordPrograms := chordPrograms)
      (chordProgramsOriginal := chordProgramsOriginal) (word := word) (chordOutput := chordOutput)
      (chordOutputOriginal := chordOutputOriginal)) radialOutputOriginal
    chordGeometricOriginal radialGeometricOriginal
  rewrite [← radialComparisonOriginal] at radialRetained
  exact (sourceComparison.onOutputs sourceOutput chordOutput sourceRetained.1 sourceRetained.2).trans
    ((radialComparison.onOutputs chordOutput radialOutput radialRetained.1 radialRetained.2).trans retainedCanonical)

include _canonicalComparisonOriginal in
/-- Compose the actual physical source word, radial reassembly and canonical primitive controllers.

Each completed stage is constrained to its genuine original constructor.
Its exact supplied output fields are read once, and only the stored
controllers are composed. Chord and radial admissions follow from their
retained source constructors and cell certificates. The resulting period
coefficient is the independently scanned ordered chord word; an exhaustive
original physical cover identifies that coefficient with its own scanner.
-/
def segment_word_canonical_ofObservations :
    NamedEquivalent sourceOutput.name
      (CoherentNamed.add
        (Additive.subtractName lastFold.1 firstFold.1)
        (CoherentNamed.mul (CoherentNamed.Coherence.exact
          (Source.Primitive.wordCrossings radialScans word : Canonical)) periodFold.1)).name := by
  have sourceRetained := segment_word_compare_ofSources_original curves intervals preparations imaginary partials
      partials_original
      pivots transverses pivotDerivatives transverseDerivatives pivots_original transverses_original
      pivotDerivatives_original transverseDerivatives_original radii factors factors_original
      cells sourcePivots_original sourceTransverses_original firstPoints lastPoints
      firstPoints_original lastPoints_original defined chords_original chordIntervals_original
      values floors sourceFloors_original chordFloors_original radiusBounds programs common
        sourceHeads targetHeads sourceGeometric targetGeometric sourceHeads_original targetHeads_original
      sourceGeometric_original targetGeometric_original
        raw rawOriginal lower upper numeratorBound sources sourceProgramsOriginal chords chordPivots
      chordPivotsOriginal chordMinimum chordCeiling chordMinimumOriginal chordCeilingOriginal chordExpressions
      chordExpressionsOriginal chordNumeratorBound chordNumeratorBoundOriginal chordReciprocal chordReciprocalOriginal
      chordScaled chordResidual chordScaledOriginal chordResidualOriginal chordBlock chordBlockOriginal
        chordConstructorOriginal
      commonLower commonUpper commonBound commonSources commonOriginal word sourceOutput chordOutput
        sourceOutputOriginal chordOutputOriginal
  rewrite [← sourceComparisonOriginal] at sourceRetained
  exact segmentWordCanonical (sourceComparison := sourceComparison)
    (chordOutputOriginal := chordOutputOriginal)
    (chordProgramsOriginal := chordProgramsOriginal)
    (radialProgramsOriginal := radialProgramsOriginal)
    (radialPhysicalOriginal := radialPhysicalOriginal)
    (radialBanks := radialBanks)
    (pointLastOriginal := pointLastOriginal)
    (pointFirstOriginal := pointFirstOriginal)
    (chordConstructorOriginal := chordConstructorOriginal)
    (chordBlockOriginal := chordBlockOriginal)
    (chordBlock := chordBlock)
    (chordResidualOriginal := chordResidualOriginal)
    (chordScaledOriginal := chordScaledOriginal)
    (chordResidual := chordResidual)
    (chordScaled := chordScaled)
    (chordReciprocalOriginal := chordReciprocalOriginal)
    (chordReciprocal := chordReciprocal)
    (chordNumeratorBoundOriginal := chordNumeratorBoundOriginal)
    (chordNumeratorBound := chordNumeratorBound)
    (chordExpressionsOriginal := chordExpressionsOriginal)
    (chordExpressions := chordExpressions)
    (chordCeilingOriginal := chordCeilingOriginal)
    (chordMinimumOriginal := chordMinimumOriginal)
    (chordCeiling := chordCeiling)
    (chordMinimum := chordMinimum)
    (chordPivotsOriginal := chordPivotsOriginal)
    (chordPivots := chordPivots)
    (chords := chords)
    (chords_original := chords_original)
    (defined := defined)
    (lastPoints_original := lastPoints_original)
    (firstPoints_original := firstPoints_original)
    (lastPoints := lastPoints)
    (firstPoints := firstPoints)
    (cells := cells)
    (preparations := preparations)
    (intervals := intervals)
    (curves := curves)
    (radialComparisonOriginal := radialComparisonOriginal)
    (_canonicalComparisonOriginal := _canonicalComparisonOriginal) (sourceRetained := sourceRetained)

/-- Identify the genuine physical cover's canonical period coefficient with its same original scanner.

The source and chord comparisons retain their original nominal owners.
Every source scan is the specified cast of an actual exhaustive original
compared leaf. Its strict certificate and physical endpoint equations
identify the independently scanned chord. The exact original inventory,
including zero or repeated signed counts, determines the integer before
the retained source controllers are composed.
-/
def cover_segment_canonical_ofObservations {rootCurve : RationalCurve} {rootStart rootStop : Rational}
    (root : Prepared rootCurve rootStart rootStop) (rootScan : Turn.Path.Winding.Comparison root.edge 1)
    (entries : Fin count → Turn.Path.Winding.Resolution.LeafComparison root.edge 1)
    (entriesOriginal : List.ofFn entries = rootScan.resolution.comparedLeaves rootScan.traversal.positive
      rootScan.traversal.initial rootScan.traversal.terminal)
    (scanStarts scanStops : Fin count → Rational)
    (sourceScanPreparations : DependentVector fun index =>
      Prepared (curves index 0) (scanStarts index) (scanStops index))
    (sourceScanEdges : ∀ index, root.edge.restrict (entries index).1.1.lower (entries index).1.1.upper =
      (sourceScanPreparations.get index).edge)
    (sourceScans : DependentVector fun index => Turn.Path.Winding.Comparison
      (sourceScanPreparations.get index).edge 1)
    (sourceScansOriginal : ∀ index, sourceScans.get index = (entries index).2.cast (sourceScanEdges index))
    (sourceScanCells : DependentVector fun index => Turn.Path.HalfPlane
      (sourceScanPreparations.get index).edge (sourceScans.get index).interval)
    (sourceScanDefined : ∀ index time, (sourceScans.get index).interval.Contains time →
      (curves index 0).denominatorAt time ≠ 0)
    (sourceScanFirst : ∀ index, firstPoints index =
      (curves index 0).point (sourceScans.get index).interval.lower)
    (sourceScanLast : ∀ index, lastPoints index =
      (curves index 0).point (sourceScans.get index).interval.upper)
    (wordOriginal : word = List.ofFn (fun index : Fin count => index))
    (scanReading : CoherentNamed)
    (scanReadingOriginal : scanReading = CoherentNamed.add
      (Additive.subtractName lastFold.1 firstFold.1)
      (CoherentNamed.mul (CoherentNamed.Coherence.exact (rootScan.traversal.crossings : Canonical))
        periodFold.1)) : NamedEquivalent sourceOutput.name scanReading.name := by
  have reading := segment_word_canonical_ofObservations (count := count) (curves := curves) (intervals := intervals)
      (preparations := preparations) (imaginary := imaginary) (partials := partials) (partials_original :=
      partials_original) (pivots := pivots) (transverses := transverses) (pivotDerivatives := pivotDerivatives)
      (transverseDerivatives := transverseDerivatives) (pivots_original := pivots_original) (transverses_original :=
      transverses_original) (pivotDerivatives_original := pivotDerivatives_original) (transverseDerivatives_original
      := transverseDerivatives_original) (radii := radii) (factors := factors) (factors_original := factors_original)
      (cells := cells) (sourcePivots_original := sourcePivots_original) (sourceTransverses_original :=
      sourceTransverses_original) (firstPoints := firstPoints) (lastPoints := lastPoints) (firstPoints_original :=
      firstPoints_original) (lastPoints_original := lastPoints_original) (defined := defined) (chords_original :=
      chords_original) (chordIntervals_original := chordIntervals_original) (values := values) (floors := floors)
      (sourceFloors_original := sourceFloors_original) (chordFloors_original := chordFloors_original) (radiusBounds
      := radiusBounds) (programs := programs) (common := common) (sourceHeads := sourceHeads) (targetHeads :=
      targetHeads) (sourceGeometric := sourceGeometric) (targetGeometric := targetGeometric) (sourceHeads_original :=
      sourceHeads_original) (targetHeads_original := targetHeads_original) (sourceGeometric_original :=
      sourceGeometric_original) (targetGeometric_original := targetGeometric_original) (raw := raw) (rawOriginal :=
      rawOriginal) (lower := lower) (upper := upper) (numeratorBound := numeratorBound) (sources := sources)
      (sourceProgramsOriginal := sourceProgramsOriginal) (chords := chords) (chordPivots := chordPivots)
      (chordPivotsOriginal := chordPivotsOriginal) (chordMinimum := chordMinimum) (chordCeiling := chordCeiling)
      (chordMinimumOriginal := chordMinimumOriginal) (chordCeilingOriginal := chordCeilingOriginal) (chordExpressions
      := chordExpressions) (chordExpressionsOriginal := chordExpressionsOriginal) (chordNumeratorBound :=
      chordNumeratorBound) (chordNumeratorBoundOriginal := chordNumeratorBoundOriginal) (chordReciprocal :=
      chordReciprocal) (chordReciprocalOriginal := chordReciprocalOriginal) (chordScaled := chordScaled)
      (chordResidual := chordResidual) (chordScaledOriginal := chordScaledOriginal) (chordResidualOriginal :=
      chordResidualOriginal) (chordBlock := chordBlock) (chordBlockOriginal := chordBlockOriginal)
      (chordConstructorOriginal := chordConstructorOriginal) (commonLower := commonLower) (commonUpper :=
      commonUpper) (commonBound := commonBound) (commonSources := commonSources)
      (commonOriginal := commonOriginal) (Vertex := Vertex) (point := point) (starts := starts)
      (finishes := finishes) (pointFirstOriginal := pointFirstOriginal) (pointLastOriginal := pointLastOriginal)
      (radialCurves := radialCurves) (radialCurvesOriginal := radialCurvesOriginal) (radialWhole := radialWhole)
      (radialScans := radialScans) (radialPartitions := radialPartitions) (radialBanks := radialBanks)
      (radialPhysical := radialPhysical) (radialPhysicalOriginal := radialPhysicalOriginal) (radialPrograms :=
      radialPrograms) (radialProgramsOriginal := radialProgramsOriginal) (chordPrograms := chordPrograms)
      (chordProgramsOriginal := chordProgramsOriginal) (word := word) (sourceOutput := sourceOutput) (chordOutput :=
      chordOutput) (radialOutput := radialOutput) (sourceOutputOriginal := sourceOutputOriginal) (chordOutputOriginal
      := chordOutputOriginal) (radialOccurrences := radialOccurrences) (radialInventory := radialInventory)
      (radialOutputOriginal := radialOutputOriginal) (chordHeads := chordHeads) (chordHeadsOriginal :=
      chordHeadsOriginal) (radialHeads := radialHeads) (radialHeadsOriginal := radialHeadsOriginal) (radialRows :=
      radialRows) (radialRowsOriginal := radialRowsOriginal) (chordGeometric := chordGeometric) (radialGeometric :=
      radialGeometric) (chordGeometricOriginal := chordGeometricOriginal) (radialGeometricOriginal :=
      radialGeometricOriginal) (canonical := canonical) (period := period) (periodOriginal := periodOriginal)
      (radialMatrices := radialMatrices) (radialRestricted := radialRestricted) (radialMinimum := radialMinimum)
      (radialMatricesOriginal := radialMatricesOriginal) (radialRestrictedOriginal := radialRestrictedOriginal)
      (radialMinimumOriginal := radialMinimumOriginal) (radialProjected := radialProjected) (firstVertex :=
      firstVertex) (lastVertex := lastVertex) (path := path) (firstPhase := firstPhase) (lastPhase := lastPhase)
      (initial := initial) (terminal := terminal) (firstNonzero := firstNonzero) (lastNonzero := lastNonzero)
      (firstOriginal := firstOriginal) (lastOriginal := lastOriginal) (firstRaw := firstRaw) (lastRaw := lastRaw)
      (periodFold := periodFold) (firstFold := firstFold) (lastFold := lastFold) (firstRawOriginal :=
      firstRawOriginal) (lastRawOriginal := lastRawOriginal) (periodGeometricOriginal := periodGeometricOriginal)
      (firstFoldOriginal := firstFoldOriginal) (lastFoldOriginal := lastFoldOriginal) (quarterHeads := quarterHeads)
      (quarterHeadsOriginal := quarterHeadsOriginal) (firstHead := firstHead) (lastHead := lastHead)
      (firstHeadOriginal := firstHeadOriginal) (lastHeadOriginal := lastHeadOriginal) (firstRawOutput :=
      firstRawOutput) (lastRawOutput := lastRawOutput) (periodOutputOriginal := periodOutputOriginal)
      (sourceComparison := sourceComparison) (sourceComparisonOriginal := sourceComparisonOriginal) (radialComparison
      := radialComparison) (radialComparisonOriginal := radialComparisonOriginal) (canonicalComparison :=
      canonicalComparison) (_canonicalComparisonOriginal := _canonicalComparisonOriginal)
  have originalCount := cover_segment_crossings root rootScan entries entriesOriginal
    (fun index => curves index 0) scanStarts scanStops sourceScanPreparations sourceScanEdges
    sourceScans sourceScansOriginal sourceScanCells sourceScanDefined firstPoints lastPoints
    sourceScanFirst sourceScanLast (fun index => radialCurves index)
    (fun index => (radialCurvesOriginal index).trans
      (congrArg₂ Line.segment (pointFirstOriginal index).symm (pointLastOriginal index).symm))
    radialWhole radialScans
  have fold (positions : List (Fin count)) :
      positions.foldr (fun index total => (radialScans.get index).traversal.crossings + total) 0 =
        (positions.map (fun index => (radialScans.get index).traversal.crossings)).foldr Int.add 0 := by
    induction positions with
    | nil => rfl
    | cons index remaining retained =>
        change (radialScans.get index).traversal.crossings + _ =
          (radialScans.get index).traversal.crossings + _
        exact congrArg (fun total => (radialScans.get index).traversal.crossings + total) retained
  have coefficient := (Source.Primitive.wordCrossings_eq radialScans word).trans (fold word)
  have displayed : (word.map (fun index => (radialScans.get index).traversal.crossings)).foldr Int.add 0 =
      rootScan.traversal.crossings := by
    rewrite [wordOriginal]
    exact originalCount
  have same := coefficient.trans displayed
  have counted := Eq.ndrec (motive := fun integer : Int => NamedEquivalent sourceOutput.name
    (CoherentNamed.add
      (Additive.subtractName lastFold.1 firstFold.1)
      (CoherentNamed.mul (CoherentNamed.Coherence.exact (integer : Canonical)) periodFold.1)).name) reading same
  exact Eq.ndrec (motive := fun retained : CoherentNamed => NamedEquivalent sourceOutput.name retained.name)
    counted scanReadingOriginal.symm

/-- Adopt the genuine whole-cover and canonical leaf controllers on their same retained intermediate output.

Both completed comparisons retain their original constructors, source
programs, heads, whole observations and independent scanner. The original
physical cover derives admissions and the ordered source fold; the
canonical leaf operation derives its coefficient from that same scanner.
Only the two saved controllers are composed. No source, program, head,
whole fold, scan or admission factory is repeated, and no desired source
relation or integer coefficient is supplied. The physical outer span is
strictly increasing; stationary and descending operations retain their
separate original source and reversal contracts.
-/
def cover_whole_canonical_ofObservations {rootCurve : RationalCurve} {rootStart rootStop : Rational}
    (root : Prepared rootCurve rootStart rootStop) (rootScan : Turn.Path.Winding.Comparison root.edge 1)
    (entries : Fin count → Turn.Path.Winding.Resolution.LeafComparison root.edge 1)
    (entriesOriginal : List.ofFn entries = rootScan.resolution.comparedLeaves rootScan.traversal.positive
      rootScan.traversal.initial rootScan.traversal.terminal)
    (scanStarts scanStops : Fin count → Rational)
    (sourceScanPreparations : DependentVector fun index =>
      Prepared (curves index 0) (scanStarts index) (scanStops index))
    (sourceScanEdges : ∀ index, root.edge.restrict (entries index).1.1.lower (entries index).1.1.upper =
      (sourceScanPreparations.get index).edge)
    (sourceScans : DependentVector fun index => Turn.Path.Winding.Comparison
      (sourceScanPreparations.get index).edge 1)
    (sourceScansOriginal : ∀ index, sourceScans.get index = (entries index).2.cast (sourceScanEdges index))
    (sourceScanCells : DependentVector fun index => Turn.Path.HalfPlane
      (sourceScanPreparations.get index).edge (sourceScans.get index).interval)
    (sourceScanDefined : ∀ index time, (sourceScans.get index).interval.Contains time →
      (curves index 0).denominatorAt time ≠ 0)
    (sourceScanFirst : ∀ index, firstPoints index =
      (curves index 0).point (sourceScans.get index).interval.lower)
    (sourceScanLast : ∀ index, lastPoints index =
      (curves index 0).point (sourceScans.get index).interval.upper)
    (wordOriginal : word = List.ofFn (fun index : Fin count => index))
    (scanReading : CoherentNamed)
    (scanReadingOriginal : scanReading = CoherentNamed.add
      (Additive.subtractName lastFold.1 firstFold.1)
      (CoherentNamed.mul (CoherentNamed.Coherence.exact (rootScan.traversal.crossings : Canonical))
        periodFold.1))
    (wholeProper : rootStart < rootStop)
    (wholeLeaves : List (Turn.Path.Cover.Leaf root.edge))
    (wholeLeavesOriginal : wholeLeaves = rootScan.traversal.cover.leaves)
    (wholePhysical : Fin wholeLeaves.length → Partition.Interval)
    (wholePhysicalOriginal : ∀ index,
      wholePhysical index = (wholeLeaves[index.val]'index.isLt).interval)
    (wholePieces : (index : Fin wholeLeaves.length) →
      Prepared rootCurve (wholePhysical index).start (wholePhysical index).finish)
    (wholePartials : VectorData CoordinatePolynomial 2)
    (wholePartialsOriginal : wholePartials = root.edge.derivatives)
    (wholeRaw : RationalPolynomial) (wholeRawOriginal : wholeRaw = root.turningExpression wholePartials 1)
    (wholeLower wholeUpper wholeBound : Rational)
    (wholeSource : RefinementProgram.AffineSource wholeRaw ⟨rootStart, rootStop⟩ wholeLower wholeUpper wholeBound)
    (wholeDefined : ∀ time, 0 ≤ time → time ≤ 1 →
      rootCurve.denominatorAt (rootStart + (rootStop - rootStart) * time) ≠ 0)
    (wholeLeafLower wholeLeafUpper wholeLeafBound : Fin wholeLeaves.length → Rational)
    (wholeSources : (index : Fin wholeLeaves.length) → RefinementProgram.AffineSource wholeRaw
      (wholePhysical index) (wholeLeafLower index) (wholeLeafUpper index) (wholeLeafBound index))
    (wholeReciprocal : Rational) (wholeReciprocalOriginal : wholeReciprocal = (rootStop - rootStart)⁻¹)
    (wholeItems : List (Fin wholeLeaves.length))
    (wholeItemsOriginal : wholeItems = List.ofFn (fun index => index))
    (wholeNormalized : List Partition.Interval)
    (wholeOccurrences : Fin wholeNormalized.length → Fin wholeLeaves.length)
    (wholeInventory : wholeItems = List.ofFn wholeOccurrences)
    (wholeNormalizedOriginal : ∀ index : Fin wholeNormalized.length,
      wholeNormalized[index.val]'index.isLt = Partition.Affine.normalize ⟨rootStart, rootStop⟩
        wholeReciprocal wholeReciprocalOriginal (wholePhysical (wholeOccurrences index)))
    (wholeWord : List RefinementProgram)
    (wholeWordOriginal : wholeWord = wholeItems.map (fun index => (wholeSources index).program))
    (wholeSourceWordOriginal : wholeWord = word.map (fun index => programs index 0))
    (wholeHeads : Fin wholeLeaves.length → CoherentNamed)
    (wholeHeadsOriginal : ∀ index, wholeHeads index = (wholeSources index).program.output)
    (wholeOutput : CoherentNamed) (wholeOutputOriginal : wholeOutput = wholeSource.program.output)
    (wholeGeometric sourceFoldGeometric : GeometricApproximation)
    (wholeGeometricOriginal : wholeGeometric = wholeSource.program.geometric)
    (sourceFoldGeometricOriginal : sourceFoldGeometric = RefinementProgram.geometricSum wholeWord)
    (wholeMeaning : NamedEquivalent wholeOutput.name sourceOutput.name)
    (wholeMeaningOriginal : wholeMeaning = root.cover_affineSources_output_equivalent_ofObservations
      (positive := Data.Rat.Fraction.Cast.Order.natCast_pos_direct (n := 1) (Nat.zero_lt_succ 0))
      rootScan.interval (rootScan.start_eq.trans root.edge_start) (rootScan.stop_eq.trans root.edge_stop)
      wholeProper rootScan.traversal.cover wholeLeaves wholeLeavesOriginal wholePhysical wholePhysicalOriginal
      wholePieces wholePartials wholePartialsOriginal wholeRaw wholeRawOriginal wholeLower wholeUpper wholeBound
      wholeSource wholeDefined wholeLeafLower wholeLeafUpper wholeLeafBound wholeSources
      wholeReciprocal wholeReciprocalOriginal wholeItems wholeItemsOriginal wholeNormalized wholeOccurrences
      wholeInventory wholeNormalizedOriginal wholeWord wholeWordOriginal wholeHeads wholeHeadsOriginal
      wholeOutput sourceOutput wholeOutputOriginal
      (sourceOutputOriginal.trans (congrArg RefinementProgram.outputSum wholeSourceWordOriginal).symm)
      wholeGeometric sourceFoldGeometric wholeGeometricOriginal sourceFoldGeometricOriginal)
    (leafMeaning : NamedEquivalent sourceOutput.name scanReading.name)
    (leafMeaningOriginal : leafMeaning =
      cover_segment_canonical_ofObservations (count := count) (curves := curves) (intervals := intervals)
      (preparations := preparations) (imaginary := imaginary) (partials := partials) (partials_original :=
      partials_original) (pivots := pivots) (transverses := transverses) (pivotDerivatives := pivotDerivatives)
      (transverseDerivatives := transverseDerivatives) (pivots_original := pivots_original) (transverses_original :=
      transverses_original) (pivotDerivatives_original := pivotDerivatives_original) (transverseDerivatives_original
      := transverseDerivatives_original) (radii := radii) (factors := factors) (factors_original := factors_original)
      (cells := cells) (sourcePivots_original := sourcePivots_original) (sourceTransverses_original :=
      sourceTransverses_original) (firstPoints := firstPoints) (lastPoints := lastPoints) (firstPoints_original :=
      firstPoints_original) (lastPoints_original := lastPoints_original) (defined := defined) (chords_original :=
      chords_original) (chordIntervals_original := chordIntervals_original) (values := values) (floors := floors)
      (sourceFloors_original := sourceFloors_original) (chordFloors_original := chordFloors_original) (radiusBounds
      := radiusBounds) (programs := programs) (common := common) (sourceHeads := sourceHeads) (targetHeads :=
      targetHeads) (sourceGeometric := sourceGeometric) (targetGeometric := targetGeometric) (sourceHeads_original :=
      sourceHeads_original) (targetHeads_original := targetHeads_original) (sourceGeometric_original :=
      sourceGeometric_original) (targetGeometric_original := targetGeometric_original) (raw := raw) (rawOriginal :=
      rawOriginal) (lower := lower) (upper := upper) (numeratorBound := numeratorBound) (sources := sources)
      (sourceProgramsOriginal := sourceProgramsOriginal) (chords := chords) (chordPivots := chordPivots)
      (chordPivotsOriginal := chordPivotsOriginal) (chordMinimum := chordMinimum) (chordCeiling := chordCeiling)
      (chordMinimumOriginal := chordMinimumOriginal) (chordCeilingOriginal := chordCeilingOriginal) (chordExpressions
      := chordExpressions) (chordExpressionsOriginal := chordExpressionsOriginal) (chordNumeratorBound :=
      chordNumeratorBound) (chordNumeratorBoundOriginal := chordNumeratorBoundOriginal) (chordReciprocal :=
      chordReciprocal) (chordReciprocalOriginal := chordReciprocalOriginal) (chordScaled := chordScaled)
      (chordResidual := chordResidual) (chordScaledOriginal := chordScaledOriginal) (chordResidualOriginal :=
      chordResidualOriginal) (chordBlock := chordBlock) (chordBlockOriginal := chordBlockOriginal)
      (chordConstructorOriginal := chordConstructorOriginal) (commonLower := commonLower) (commonUpper :=
      commonUpper) (commonBound := commonBound) (commonSources := commonSources)
      (commonOriginal := commonOriginal) (Vertex := Vertex) (point := point) (starts := starts)
      (finishes := finishes) (pointFirstOriginal := pointFirstOriginal) (pointLastOriginal := pointLastOriginal)
      (radialCurves := radialCurves) (radialCurvesOriginal := radialCurvesOriginal) (radialWhole := radialWhole)
      (radialScans := radialScans) (radialPartitions := radialPartitions) (radialBanks := radialBanks)
      (radialPhysical := radialPhysical) (radialPhysicalOriginal := radialPhysicalOriginal) (radialPrograms :=
      radialPrograms) (radialProgramsOriginal := radialProgramsOriginal) (chordPrograms := chordPrograms)
      (chordProgramsOriginal := chordProgramsOriginal) (word := word) (sourceOutput := sourceOutput) (chordOutput :=
      chordOutput) (radialOutput := radialOutput) (sourceOutputOriginal := sourceOutputOriginal) (chordOutputOriginal
      := chordOutputOriginal) (radialOccurrences := radialOccurrences) (radialInventory := radialInventory)
      (radialOutputOriginal := radialOutputOriginal) (chordHeads := chordHeads) (chordHeadsOriginal :=
      chordHeadsOriginal) (radialHeads := radialHeads) (radialHeadsOriginal := radialHeadsOriginal) (radialRows :=
      radialRows) (radialRowsOriginal := radialRowsOriginal) (chordGeometric := chordGeometric) (radialGeometric :=
      radialGeometric) (chordGeometricOriginal := chordGeometricOriginal) (radialGeometricOriginal :=
      radialGeometricOriginal) (canonical := canonical) (period := period) (periodOriginal := periodOriginal)
      (radialMatrices := radialMatrices) (radialRestricted := radialRestricted) (radialMinimum := radialMinimum)
      (radialMatricesOriginal := radialMatricesOriginal) (radialRestrictedOriginal := radialRestrictedOriginal)
      (radialMinimumOriginal := radialMinimumOriginal) (radialProjected := radialProjected) (firstVertex :=
      firstVertex) (lastVertex := lastVertex) (path := path) (firstPhase := firstPhase) (lastPhase := lastPhase)
      (initial := initial) (terminal := terminal) (firstNonzero := firstNonzero) (lastNonzero := lastNonzero)
      (firstOriginal := firstOriginal) (lastOriginal := lastOriginal) (firstRaw := firstRaw) (lastRaw := lastRaw)
      (periodFold := periodFold) (firstFold := firstFold) (lastFold := lastFold) (firstRawOriginal :=
      firstRawOriginal) (lastRawOriginal := lastRawOriginal) (periodGeometricOriginal := periodGeometricOriginal)
      (firstFoldOriginal := firstFoldOriginal) (lastFoldOriginal := lastFoldOriginal) (quarterHeads := quarterHeads)
      (quarterHeadsOriginal := quarterHeadsOriginal) (firstHead := firstHead) (lastHead := lastHead)
      (firstHeadOriginal := firstHeadOriginal) (lastHeadOriginal := lastHeadOriginal) (firstRawOutput :=
      firstRawOutput) (lastRawOutput := lastRawOutput) (periodOutputOriginal := periodOutputOriginal)
      (sourceComparison := sourceComparison) (sourceComparisonOriginal := sourceComparisonOriginal) (radialComparison
      := radialComparison) (radialComparisonOriginal := radialComparisonOriginal) (canonicalComparison :=
      canonicalComparison) (_canonicalComparisonOriginal := _canonicalComparisonOriginal)
      (root := root)
      (rootScan := rootScan)
      (entries := entries)
      (entriesOriginal := entriesOriginal)
      (scanStarts := scanStarts)
      (scanStops := scanStops)
      (sourceScanPreparations := sourceScanPreparations)
      (sourceScanEdges := sourceScanEdges)
      (sourceScans := sourceScans)
      (sourceScansOriginal := sourceScansOriginal)
      (sourceScanCells := sourceScanCells)
      (sourceScanDefined := sourceScanDefined)
      (sourceScanFirst := sourceScanFirst)
      (sourceScanLast := sourceScanLast)
      (wordOriginal := wordOriginal)
      (scanReading := scanReading)
      (scanReadingOriginal := scanReadingOriginal)) :
    NamedEquivalent wholeOutput.name scanReading.name := by
  let retainedWhole := Eq.ndrec (motive := fun _ => NamedEquivalent wholeOutput.name sourceOutput.name)
    wholeMeaning wholeMeaningOriginal
  let retainedLeaves := Eq.ndrec (motive := fun _ => NamedEquivalent sourceOutput.name scanReading.name)
    leafMeaning leafMeaningOriginal
  exact retainedWhole.trans retainedLeaves

/-- Compose the physical whole source with its genuine whole-geometric chord comparison and canonical scan.

The supplied source comparison is the original whole-sample constructor,
which derives its admissions and local estimates from the retained source,
chord and common-kernel caches. Its two whole geometric observations and
saved output heads are adopted directly. The original exhaustive physical
cover identifies the canonical coefficient with its independent scanner;
only the saved whole, source, radial and canonical controllers are composed.
No per-head geometric observation, source factory, scan or whole fold is
repeated, and no desired source relation or integer is assumed.
-/
def cover_whole_canonical_ofWholeObservations {rootCurve : RationalCurve} {rootStart rootStop : Rational}
    (root : Prepared rootCurve rootStart rootStop) (rootScan : Turn.Path.Winding.Comparison root.edge 1)
    (entries : Fin count → Turn.Path.Winding.Resolution.LeafComparison root.edge 1)
    (entriesOriginal : List.ofFn entries = rootScan.resolution.comparedLeaves rootScan.traversal.positive
      rootScan.traversal.initial rootScan.traversal.terminal)
    (scanStarts scanStops : Fin count → Rational)
    (sourceScanPreparations : DependentVector fun index =>
      Prepared (curves index 0) (scanStarts index) (scanStops index))
    (sourceScanEdges : ∀ index, root.edge.restrict (entries index).1.1.lower (entries index).1.1.upper =
      (sourceScanPreparations.get index).edge)
    (sourceScans : DependentVector fun index => Turn.Path.Winding.Comparison
      (sourceScanPreparations.get index).edge 1)
    (sourceScansOriginal : ∀ index, sourceScans.get index = (entries index).2.cast (sourceScanEdges index))
    (sourceScanCells : DependentVector fun index => Turn.Path.HalfPlane
      (sourceScanPreparations.get index).edge (sourceScans.get index).interval)
    (sourceScanDefined : ∀ index time, (sourceScans.get index).interval.Contains time →
      (curves index 0).denominatorAt time ≠ 0)
    (sourceScanFirst : ∀ index, firstPoints index =
      (curves index 0).point (sourceScans.get index).interval.lower)
    (sourceScanLast : ∀ index, lastPoints index =
      (curves index 0).point (sourceScans.get index).interval.upper)
    (wordOriginal : word = List.ofFn (fun index : Fin count => index))
    (scanReading : CoherentNamed)
    (scanReadingOriginal : scanReading = CoherentNamed.add
      (Additive.subtractName lastFold.1 firstFold.1)
      (CoherentNamed.mul (CoherentNamed.Coherence.exact (rootScan.traversal.crossings : Canonical))
        periodFold.1))
    (wholeProper : rootStart < rootStop)
    (wholeLeaves : List (Turn.Path.Cover.Leaf root.edge))
    (wholeLeavesOriginal : wholeLeaves = rootScan.traversal.cover.leaves)
    (wholePhysical : Fin wholeLeaves.length → Partition.Interval)
    (wholePhysicalOriginal : ∀ index,
      wholePhysical index = (wholeLeaves[index.val]'index.isLt).interval)
    (wholePieces : (index : Fin wholeLeaves.length) →
      Prepared rootCurve (wholePhysical index).start (wholePhysical index).finish)
    (wholePartials : VectorData CoordinatePolynomial 2)
    (wholePartialsOriginal : wholePartials = root.edge.derivatives)
    (wholeRaw : RationalPolynomial) (wholeRawOriginal : wholeRaw = root.turningExpression wholePartials 1)
    (wholeLower wholeUpper wholeBound : Rational)
    (wholeSource : RefinementProgram.AffineSource wholeRaw ⟨rootStart, rootStop⟩ wholeLower wholeUpper wholeBound)
    (wholeDefined : ∀ time, 0 ≤ time → time ≤ 1 →
      rootCurve.denominatorAt (rootStart + (rootStop - rootStart) * time) ≠ 0)
    (wholeLeafLower wholeLeafUpper wholeLeafBound : Fin wholeLeaves.length → Rational)
    (wholeSources : (index : Fin wholeLeaves.length) → RefinementProgram.AffineSource wholeRaw
      (wholePhysical index) (wholeLeafLower index) (wholeLeafUpper index) (wholeLeafBound index))
    (wholeReciprocal : Rational) (wholeReciprocalOriginal : wholeReciprocal = (rootStop - rootStart)⁻¹)
    (wholeItems : List (Fin wholeLeaves.length))
    (wholeItemsOriginal : wholeItems = List.ofFn (fun index => index))
    (wholeNormalized : List Partition.Interval)
    (wholeOccurrences : Fin wholeNormalized.length → Fin wholeLeaves.length)
    (wholeInventory : wholeItems = List.ofFn wholeOccurrences)
    (wholeNormalizedOriginal : ∀ index : Fin wholeNormalized.length,
      wholeNormalized[index.val]'index.isLt = Partition.Affine.normalize ⟨rootStart, rootStop⟩
        wholeReciprocal wholeReciprocalOriginal (wholePhysical (wholeOccurrences index)))
    (wholeWord : List RefinementProgram)
    (wholeWordOriginal : wholeWord = wholeItems.map (fun index => (wholeSources index).program))
    (wholeSourceWordOriginal : wholeWord = word.map (fun index => programs index 0))
    (wholeHeads : Fin wholeLeaves.length → CoherentNamed)
    (wholeHeadsOriginal : ∀ index, wholeHeads index = (wholeSources index).program.output)
    (wholeOutput : CoherentNamed) (wholeOutputOriginal : wholeOutput = wholeSource.program.output)
    (wholeGeometric sourceFoldGeometric : GeometricApproximation)
    (wholeGeometricOriginal : wholeGeometric = wholeSource.program.geometric)
    (sourceFoldGeometricOriginal : sourceFoldGeometric = RefinementProgram.geometricSum wholeWord)
    (wholeMeaning : NamedEquivalent wholeOutput.name sourceOutput.name)
    (wholeMeaningOriginal : wholeMeaning = root.cover_affineSources_output_equivalent_ofObservations
      (positive := Data.Rat.Fraction.Cast.Order.natCast_pos_direct (n := 1) (Nat.zero_lt_succ 0))
      rootScan.interval (rootScan.start_eq.trans root.edge_start) (rootScan.stop_eq.trans root.edge_stop)
      wholeProper rootScan.traversal.cover wholeLeaves wholeLeavesOriginal wholePhysical wholePhysicalOriginal
      wholePieces wholePartials wholePartialsOriginal wholeRaw wholeRawOriginal wholeLower wholeUpper wholeBound
      wholeSource wholeDefined wholeLeafLower wholeLeafUpper wholeLeafBound wholeSources
      wholeReciprocal wholeReciprocalOriginal wholeItems wholeItemsOriginal wholeNormalized wholeOccurrences
      wholeInventory wholeNormalizedOriginal wholeWord wholeWordOriginal wholeHeads wholeHeadsOriginal
      wholeOutput sourceOutput wholeOutputOriginal
      (sourceOutputOriginal.trans (congrArg RefinementProgram.outputSum wholeSourceWordOriginal).symm)
      wholeGeometric sourceFoldGeometric wholeGeometricOriginal sourceFoldGeometricOriginal)
    (sourceChordGeometricOriginal : chordGeometric = RefinementProgram.geometricSum
      (word.map (fun index => programs index 1)))
    (sourceComparisonWholeOriginal : sourceComparison =
      segment_word_compare_ofSourcesAndWholeObservations curves intervals preparations
      imaginary partials partials_original
      pivots transverses pivotDerivatives transverseDerivatives pivots_original transverses_original
      pivotDerivatives_original transverseDerivatives_original radii factors factors_original
      cells sourcePivots_original sourceTransverses_original firstPoints lastPoints
      firstPoints_original lastPoints_original defined chords_original chordIntervals_original
      values floors sourceFloors_original chordFloors_original radiusBounds programs common
        sourceHeads targetHeads sourceHeads_original targetHeads_original
        raw rawOriginal lower upper numeratorBound sources sourceProgramsOriginal chords chordPivots
      chordPivotsOriginal chordMinimum chordCeiling chordMinimumOriginal chordCeilingOriginal chordExpressions
      chordExpressionsOriginal chordNumeratorBound chordNumeratorBoundOriginal chordReciprocal chordReciprocalOriginal
      chordScaled chordResidual chordScaledOriginal chordResidualOriginal chordBlock chordBlockOriginal
        chordConstructorOriginal
      commonLower commonUpper commonBound commonSources commonOriginal word sourceOutput chordOutput
        sourceOutputOriginal chordOutputOriginal
      sourceFoldGeometric chordGeometric
      (sourceFoldGeometricOriginal.trans (congrArg RefinementProgram.geometricSum wholeSourceWordOriginal))
      sourceChordGeometricOriginal) :
    NamedEquivalent wholeOutput.name scanReading.name := by
  have sourceRetained := segment_word_compare_ofSourcesAndWholeObservations_original curves intervals preparations
      imaginary partials partials_original
      pivots transverses pivotDerivatives transverseDerivatives pivots_original transverses_original
      pivotDerivatives_original transverseDerivatives_original radii factors factors_original
      cells sourcePivots_original sourceTransverses_original firstPoints lastPoints
      firstPoints_original lastPoints_original defined chords_original chordIntervals_original
      values floors sourceFloors_original chordFloors_original radiusBounds programs common
        sourceHeads targetHeads sourceHeads_original targetHeads_original
        raw rawOriginal lower upper numeratorBound sources sourceProgramsOriginal chords chordPivots
      chordPivotsOriginal chordMinimum chordCeiling chordMinimumOriginal chordCeilingOriginal chordExpressions
      chordExpressionsOriginal chordNumeratorBound chordNumeratorBoundOriginal chordReciprocal chordReciprocalOriginal
      chordScaled chordResidual chordScaledOriginal chordResidualOriginal chordBlock chordBlockOriginal
        chordConstructorOriginal
      commonLower commonUpper commonBound commonSources commonOriginal word sourceOutput chordOutput
        sourceOutputOriginal chordOutputOriginal
      sourceFoldGeometric chordGeometric
      (sourceFoldGeometricOriginal.trans (congrArg RefinementProgram.geometricSum wholeSourceWordOriginal))
      sourceChordGeometricOriginal
  rewrite [← sourceComparisonWholeOriginal] at sourceRetained
  have reading := segmentWordCanonical (sourceComparison := sourceComparison)
    (chordOutputOriginal := chordOutputOriginal)
    (chordProgramsOriginal := chordProgramsOriginal)
    (radialProgramsOriginal := radialProgramsOriginal)
    (radialPhysicalOriginal := radialPhysicalOriginal)
    (radialBanks := radialBanks)
    (pointLastOriginal := pointLastOriginal)
    (pointFirstOriginal := pointFirstOriginal)
    (chordConstructorOriginal := chordConstructorOriginal)
    (chordBlockOriginal := chordBlockOriginal)
    (chordBlock := chordBlock)
    (chordResidualOriginal := chordResidualOriginal)
    (chordScaledOriginal := chordScaledOriginal)
    (chordResidual := chordResidual)
    (chordScaled := chordScaled)
    (chordReciprocalOriginal := chordReciprocalOriginal)
    (chordReciprocal := chordReciprocal)
    (chordNumeratorBoundOriginal := chordNumeratorBoundOriginal)
    (chordNumeratorBound := chordNumeratorBound)
    (chordExpressionsOriginal := chordExpressionsOriginal)
    (chordExpressions := chordExpressions)
    (chordCeilingOriginal := chordCeilingOriginal)
    (chordMinimumOriginal := chordMinimumOriginal)
    (chordCeiling := chordCeiling)
    (chordMinimum := chordMinimum)
    (chordPivotsOriginal := chordPivotsOriginal)
    (chordPivots := chordPivots)
    (chords := chords)
    (chords_original := chords_original)
    (defined := defined)
    (lastPoints_original := lastPoints_original)
    (firstPoints_original := firstPoints_original)
    (lastPoints := lastPoints)
    (firstPoints := firstPoints)
    (cells := cells)
    (preparations := preparations)
    (intervals := intervals)
    (curves := curves)
    (radialComparisonOriginal := radialComparisonOriginal)
    (_canonicalComparisonOriginal := _canonicalComparisonOriginal) (sourceRetained := sourceRetained)
  have originalCount := cover_segment_crossings root rootScan entries entriesOriginal
    (fun index => curves index 0) scanStarts scanStops sourceScanPreparations sourceScanEdges
    sourceScans sourceScansOriginal sourceScanCells sourceScanDefined firstPoints lastPoints
    sourceScanFirst sourceScanLast (fun index => radialCurves index)
    (fun index => (radialCurvesOriginal index).trans
      (congrArg₂ Line.segment (pointFirstOriginal index).symm (pointLastOriginal index).symm))
    radialWhole radialScans
  have fold (positions : List (Fin count)) :
      positions.foldr (fun index total => (radialScans.get index).traversal.crossings + total) 0 =
        (positions.map (fun index => (radialScans.get index).traversal.crossings)).foldr Int.add 0 := by
    induction positions with
    | nil => rfl
    | cons index remaining retained =>
        change (radialScans.get index).traversal.crossings + _ =
          (radialScans.get index).traversal.crossings + _
        exact congrArg (fun total => (radialScans.get index).traversal.crossings + total) retained
  have coefficient := (Source.Primitive.wordCrossings_eq radialScans word).trans (fold word)
  have displayed : (word.map (fun index => (radialScans.get index).traversal.crossings)).foldr Int.add 0 =
      rootScan.traversal.crossings := by
    rewrite [wordOriginal]
    exact originalCount
  have same := coefficient.trans displayed
  have counted := Eq.ndrec (motive := fun integer : Int => NamedEquivalent sourceOutput.name
    (CoherentNamed.add
      (Additive.subtractName lastFold.1 firstFold.1)
      (CoherentNamed.mul (CoherentNamed.Coherence.exact (integer : Canonical)) periodFold.1)).name) reading same
  have leafReading := Eq.ndrec (motive := fun retained : CoherentNamed => NamedEquivalent sourceOutput.name
      retained.name)
    counted scanReadingOriginal.symm
  let retainedWhole := Eq.ndrec (motive := fun _ => NamedEquivalent wholeOutput.name sourceOutput.name)
    wholeMeaning wholeMeaningOriginal
  exact retainedWhole.trans leafReading

end PhysicalWords

namespace CoverSources.Chords

open Line.Radial (CellPrograms)

open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Integration.Partition.Interval (Chain)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source

variable {rootCurve : RationalCurve} {rootStart rootStop : Rational}
variable {root : Prepared rootCurve rootStart rootStop} {rootInterval : Interval.Bounds}
variable {rootCover : Path.Cover root.edge rootInterval} {leaves : List (Path.Cover.Leaf root.edge)}
variable {physical : Fin leaves.length → Partition.Interval} {raw : RationalPolynomial}
variable {lower upper numeratorBound : Rational}
variable {bank : CoverSources root rootInterval rootCover leaves physical raw lower upper numeratorBound}
variable {parameter : Rational}
variable (actual : Chords bank parameter)

/-- Map only the vertices of the retained chord-index path through its same saved physical point table. -/
private theorem points_path : PathBoundary.PathEndpoints actual.first actual.last actual.positions
    (actual.points 0) (actual.points (Fin.last actual.word.length)) := by
  have mapped {word : List (Fin leaves.length)} {first last : Fin (actual.word.length + 1)}
      (path : PathBoundary.PathEndpoints actual.starts actual.finishes word first last) :
      PathBoundary.PathEndpoints actual.first actual.last word (actual.points first) (actual.points last) := by
    induction path with
    | nil point => exact .nil (actual.points point)
    | @cons edge remaining finish tail previous =>
        exact (PathBoundary.PathEndpoints.cons
          (previous.castStart (actual.last_original edge).symm)).castStart (actual.first_original edge)
  exact mapped actual.path

/-- The first saved physical cut is the same original curve point at the root cover's initial parameter. -/
private theorem points_initial : actual.points 0 = rootCurve.point rootInterval.lower :=
  (actual.points_original _).trans (congrArg rootCurve.point (Chain.endpoint_initial actual.chain))

/-- The last saved physical cut is the same original curve point at the root cover's terminal parameter. -/
private theorem points_terminal : actual.points (Fin.last actual.word.length) = rootCurve.point rootInterval.upper :=
  (actual.points_original _).trans (congrArg rootCurve.point (Chain.endpoint_last actual.word rootInterval.upper))

variable (whole : Path.Winding.Comparison root.edge parameter)
variable (intervalOriginal : whole.interval = rootInterval)
variable (coverOriginal : rootCover = Eq.ndrec (motive := fun span => Path.Cover root.edge span)
  whole.traversal.cover intervalOriginal)
variable (domain : ∀ index : Fin leaves.length, ∀ time,
  (leaves[index.val]'index.isLt).1.Contains time → rootCurve.denominatorAt time ≠ 0)

include intervalOriginal coverOriginal domain in
/-- The original primitive word coefficient equals the same exhaustive physical cover's independent scanner count. -/
theorem canonical_count : Primitive.wordCrossings actual.comparisons actual.positions =
    whole.traversal.crossings := by
  have fold (items : List (Fin leaves.length)) :
      items.foldr (fun index total => (actual.comparisons.get index).traversal.crossings + total) 0 =
        (items.map (fun index => (actual.comparisons.get index).traversal.crossings)).foldr Int.add 0 := by
    induction items with
    | nil => rfl
    | cons index remaining previous =>
        change (actual.comparisons.get index).traversal.crossings + _ =
          (actual.comparisons.get index).traversal.crossings + _
        exact congrArg (fun total => (actual.comparisons.get index).traversal.crossings + total) previous
  exact (Primitive.wordCrossings_eq _ _).trans
    ((fold _).trans (actual.crossings whole intervalOriginal coverOriginal domain))

variable (firstPoint lastPoint : Canonical)
variable (firstPointOriginal : firstPoint = actual.points 0)
variable (lastPointOriginal : lastPoint = actual.points (Fin.last actual.word.length))

include firstPointOriginal lastPointOriginal in
/-- Adopt the two supplied endpoint values in the same mapped original chord-index path. -/
private theorem canonical_path : PathBoundary.PathEndpoints actual.first actual.last actual.positions
    firstPoint lastPoint :=
  ((points_path actual).castStart firstPointOriginal.symm).castFinish lastPointOriginal.symm

include intervalOriginal firstPointOriginal in
/-- The supplied first endpoint is the original independently scanned physical initial point. -/
private theorem initial_point : firstPoint = rootCurve.point whole.interval.lower :=
  firstPointOriginal.trans ((points_initial actual).trans
    (congrArg rootCurve.point (congrArg Interval.Bounds.lower intervalOriginal.symm)))

include intervalOriginal lastPointOriginal in
/-- The supplied final endpoint is the original independently scanned physical terminal point. -/
private theorem terminal_point : lastPoint = rootCurve.point whole.interval.upper :=
  lastPointOriginal.trans ((points_terminal actual).trans
    (congrArg rootCurve.point (congrArg Interval.Bounds.upper intervalOriginal.symm)))

variable (firstDefined : rootCurve.denominatorAt whole.interval.lower ≠ 0)
variable (lastDefined : rootCurve.denominatorAt whole.interval.upper ≠ 0)

include intervalOriginal firstPointOriginal firstDefined in
/-- Positive denominator clearing identifies the saved initial scanner phase at its same original physical cut. -/
theorem first_phase : whole.traversal.initial.direction.value = Direction.normalizedPair
    (⟨firstPoint.re, firstPoint.im⟩ : Pair Rational parameter) := by
  have original := congrArg Direction.value whole.traversal.initial.direction_eq
  change Direction.normalizedPair _ = whole.traversal.initial.direction.value at original
  have endpoint := initial_point actual whole intervalOriginal firstPoint firstPointOriginal
  have value : root.position parameter whole.interval.lower =
      (⟨firstPoint.re, firstPoint.im⟩ : Pair Rational parameter) :=
    Pair.ext (congrArg Canonical.re endpoint).symm (congrArg Canonical.im endpoint).symm
  exact original.symm.trans ((root.normalized_sample parameter _ whole.traversal.initial firstDefined).trans
    (congrArg Direction.normalizedPair value))

include intervalOriginal lastPointOriginal lastDefined in
/-- Positive denominator clearing identifies the saved terminal scanner phase at its same original physical cut. -/
theorem last_phase : whole.traversal.terminal.direction.value = Direction.normalizedPair
    (⟨lastPoint.re, lastPoint.im⟩ : Pair Rational parameter) := by
  have original := congrArg Direction.value whole.traversal.terminal.direction_eq
  change Direction.normalizedPair _ = whole.traversal.terminal.direction.value at original
  have endpoint := terminal_point actual whole intervalOriginal lastPoint lastPointOriginal
  have value : root.position parameter whole.interval.upper =
      (⟨lastPoint.re, lastPoint.im⟩ : Pair Rational parameter) :=
    Pair.ext (congrArg Canonical.re endpoint).symm (congrArg Canonical.im endpoint).symm
  exact original.symm.trans ((root.normalized_sample parameter _ whole.traversal.terminal lastDefined).trans
    (congrArg Direction.normalizedPair value))

include whole intervalOriginal firstPointOriginal firstDefined in
/-- The original root geometry and true quotient domain exclude zero at the supplied initial physical endpoint. -/
theorem first_nonzero : (⟨firstPoint.re, firstPoint.im⟩ : Pair Rational parameter) ≠ 0 := by
  have inside : root.edge.start ≤ whole.interval.lower ∧ whole.interval.lower ≤ root.edge.stop := by
    rewrite [← whole.start_eq, ← whole.stop_eq]
    exact ⟨Data.Rat.Fraction.Order.Basic.le_refl _, whole.interval.valid⟩
  have nonzero := root.point_nonzero_of_comparison parameter whole _ inside firstDefined
  intro zero
  apply nonzero
  have real := congrArg Pair.re zero
  have imaginary := congrArg Pair.im zero
  change firstPoint.re = 0 at real
  change firstPoint.im = 0 at imaginary
  have pointZero : firstPoint = 0 := Data.Gaussian.Basic.ext real imaginary
  exact (initial_point actual whole intervalOriginal firstPoint firstPointOriginal).symm.trans pointZero

include whole intervalOriginal lastPointOriginal lastDefined in
/-- The same original geometry and quotient domain exclude zero at the supplied terminal physical endpoint. -/
theorem last_nonzero : (⟨lastPoint.re, lastPoint.im⟩ : Pair Rational parameter) ≠ 0 := by
  have inside : root.edge.start ≤ whole.interval.upper ∧ whole.interval.upper ≤ root.edge.stop := by
    rewrite [← whole.start_eq, ← whole.stop_eq]
    exact ⟨whole.interval.valid, Data.Rat.Fraction.Order.Basic.le_refl _⟩
  have nonzero := root.point_nonzero_of_comparison parameter whole _ inside lastDefined
  intro zero
  apply nonzero
  have real := congrArg Pair.re zero
  have imaginary := congrArg Pair.im zero
  change lastPoint.re = 0 at real
  change lastPoint.im = 0 at imaginary
  have pointZero : lastPoint = 0 := Data.Gaussian.Basic.ext real imaginary
  exact (terminal_point actual whole intervalOriginal lastPoint lastPointOriginal).symm.trans pointZero

variable (partitions : DependentVector fun index : Fin leaves.length =>
  AxisPartition 0 1 (Line.Radial.cuts (actual.first index) (actual.last index)))
variable (radial : DependentVector fun index : Fin leaves.length =>
  CellPrograms (actual.curves index) (actual.first index) (actual.last index) parameter (partitions.get index))
variable (matrices restricted : DependentVector fun index : Fin leaves.length =>
  VectorData (Matrix2 Rational) (partitions.get index).count)
variable (minimum : DependentVector fun index : Fin leaves.length => VectorData Rational (partitions.get index).count)
variable (matrixOriginal : ∀ index, matrices.get index = CellPrograms.matrices (radial.get index))
variable (restrictedOriginal : ∀ index,
  restricted.get index = CellPrograms.restrictions (radial.get index))
variable (minimumOriginal : ∀ index, minimum.get index = CellPrograms.minima (radial.get index))
variable (physicalRows : DependentVector fun index : Fin leaves.length =>
  DependentVector fun cell : Fin (partitions.get index).count =>
    Prepared (actual.curves index) (Line.Radial.cellAt (partitions.get index) cell).lower
      (Line.Radial.cellAt (partitions.get index) cell).upper)
variable (physicalOriginal : ∀ index,
  physicalRows.get index = CellPrograms.physicals (radial.get index))
variable (projectedRows : DependentVector fun index : Fin leaves.length =>
  DependentVector fun cell : Fin (partitions.get index).count =>
    Prepared (Line.Radial.project (actual.curves index) ((matrices.get index) cell))
      (Line.Radial.cellAt (partitions.get index) cell).lower (Line.Radial.cellAt (partitions.get index) cell).upper)
variable (programs : DependentVector fun index : Fin leaves.length =>
  VectorData RefinementProgram (partitions.get index).count)
variable (programsOriginal : ∀ index, programs.get index = CellPrograms.programs (radial.get index))

include matrixOriginal in
/-- Each supplied matrix table reads the same genuine radial endpoint and quadrant parameters. -/
theorem saved_matrices (index : Fin leaves.length) (cell : Fin (partitions.get index).count) :
    (matrices.get index) cell = Line.Radial.parameterMatrix
      (Line.Radial.quadrant (actual.first index) (actual.last index) (Line.Radial.cellAt (partitions.get index) cell))
      (actual.first index) (actual.last index) := by
  rewrite [matrixOriginal index]
  exact CellPrograms.matrices_original (radial.get index) cell

include matrixOriginal restrictedOriginal in
/-- Each supplied restriction table retains the same original matrix and actual partition-cell endpoints. -/
theorem saved_restricted (index : Fin leaves.length) (cell : Fin (partitions.get index).count) :
    (restricted.get index) cell = Parameter.restrict ((matrices.get index) cell)
      (Line.Radial.cellAt (partitions.get index) cell).lower
      (Line.Radial.cellAt (partitions.get index) cell).upper := by
  rewrite [matrixOriginal index, restrictedOriginal index]
  exact CellPrograms.restrictions_original (radial.get index) cell

include minimumOriginal in
/-- Each supplied floor table is the genuine same-cell radial denominator floor. -/
theorem saved_minimum (index : Fin leaves.length) (cell : Fin (partitions.get index).count) :
    (minimum.get index) cell = Line.Radial.floor
      (Line.Radial.quadrant (actual.first index) (actual.last index) (Line.Radial.cellAt (partitions.get index) cell))
      (actual.first index) (actual.last index) (Line.Radial.cellAt (partitions.get index) cell) := by
  rewrite [minimumOriginal index]
  exact CellPrograms.minima_original (radial.get index) cell

include physicalOriginal programsOriginal in
/-- The supplied programme and physical tables inherit admission from the same retained radial source cells. -/
theorem saved_admitted (index : Fin leaves.length) (cell : Fin (partitions.get index).count) :
    ((programs.get index) cell).Admits (((physicalRows.get index).get cell).turningCoefficient parameter) := by
  rewrite [programsOriginal index, physicalOriginal index]
  exact CellPrograms.programs_admitted (radial.get index) cell

variable (word : List (Fin leaves.length)) (wordOriginal : word = actual.positions)

include firstPointOriginal lastPointOriginal wordOriginal in
/-- Adopt the supplied original occurrence list in the same saved physical-cut path. -/
theorem saved_path : PathBoundary.PathEndpoints actual.first actual.last word firstPoint lastPoint :=
  Eq.ndrec (motive := fun items => PathBoundary.PathEndpoints actual.first actual.last items firstPoint lastPoint)
    (canonical_path actual firstPoint lastPoint firstPointOriginal lastPointOriginal) wordOriginal.symm

variable (canonical : Source parameter) (period : CertifiedProgram.Program periodOperations)
variable (periodOriginal : period = canonical.periodProgram)
variable (occurrences : List (Primitive.CellOccurrence (point := fun point : Canonical => point)
  (starts := actual.first) (finishes := actual.last) partitions))
variable (occurrencesOriginal : occurrences = Primitive.wordCells (point := fun point : Canonical => point)
  (starts := actual.first) (finishes := actual.last) partitions word)
variable (geometric : GeometricApproximation)
variable (geometricOriginal : geometric = RefinementProgram.geometricSum
  (occurrences.map (fun occurrence => (programs.get occurrence.1) occurrence.2)))
variable (initial : Endpoint.Prefix canonical whole.traversal.initial.direction)
variable (terminal : Endpoint.Prefix canonical whole.traversal.terminal.direction)
variable (firstRaw lastRaw periodFold firstFold lastFold : CoherentNamed × GeometricApproximation)
variable (firstRawOriginal : firstRaw.2 = RefinementProgram.geometricSum
  ((Endpoint.occurrences initial.quadrant).map (Endpoint.program canonical initial.program)))
variable (lastRawOriginal : lastRaw.2 = RefinementProgram.geometricSum
  ((Endpoint.occurrences terminal.quadrant).map (Endpoint.program canonical terminal.program)))
variable (periodGeometricOriginal : periodFold.2 = RefinementProgram.geometricSum canonical.word)
variable (firstFoldOriginal : firstFold = Endpoint.ofFolds initial.quadrant initial.time firstRaw periodFold)
variable (lastFoldOriginal : lastFold = Endpoint.ofFolds terminal.quadrant terminal.time lastRaw periodFold)
variable (heads : Primitive.CellOccurrence (point := fun point : Canonical => point)
  (starts := actual.first) (finishes := actual.last) partitions → CoherentNamed)
variable (headsOriginal : ∀ occurrence, heads occurrence = ((programs.get occurrence.1) occurrence.2).output)
variable (quarters : VectorData CoherentNamed 4)
variable (quartersOriginal : ∀ index, quarters index = (canonical.programs index).output)
variable (initialOutput terminalOutput sourceOutput : CoherentNamed)
variable (initialOutputOriginal : initialOutput = initial.program.output)
variable (terminalOutputOriginal : terminalOutput = terminal.program.output)
variable (sourceOutputOriginal : sourceOutput = RefinementProgram.outputSum
  (occurrences.map (fun occurrence => (programs.get occurrence.1) occurrence.2)))
variable (firstRawOutput : firstRaw.1 = RefinementProgram.outputSum
  ((Endpoint.occurrences initial.quadrant).map (Endpoint.program canonical initial.program)))
variable (lastRawOutput : lastRaw.1 = RefinementProgram.outputSum
  ((Endpoint.occurrences terminal.quadrant).map (Endpoint.program canonical terminal.program)))
variable (periodOutputOriginal : periodFold.1 = RefinementProgram.outputSum canonical.word)

variable (controller : NamedEquivalent sourceOutput.name
      (CoherentNamed.add (Additive.subtractName lastFold.1 firstFold.1)
        (CoherentNamed.mul (CoherentNamed.Coherence.exact
          (Primitive.wordCrossings actual.comparisons word : Canonical)) periodFold.1)).name)
    (controllerOriginal : controller = Primitive.word_output_equivalent_of_prefixes
      canonical period periodOriginal
      (fun point : Canonical => point) actual.first actual.last actual.curves actual.curves_original
      actual.preparations actual.comparisons partitions matrices restricted minimum
      (saved_matrices actual partitions radial matrices matrixOriginal)
      (saved_restricted actual partitions radial matrices restricted matrixOriginal restrictedOriginal)
      (saved_minimum actual partitions radial minimum minimumOriginal)
      physicalRows projectedRows programs
      (saved_admitted actual partitions radial physicalRows physicalOriginal programs programsOriginal)
      (saved_path actual firstPoint lastPoint firstPointOriginal lastPointOriginal word wordOriginal)
      occurrences occurrencesOriginal geometric geometricOriginal
      whole.traversal.initial.direction whole.traversal.terminal.direction initial terminal
      (first_nonzero actual whole intervalOriginal firstPoint firstPointOriginal firstDefined)
      (last_nonzero actual whole intervalOriginal lastPoint lastPointOriginal lastDefined)
      (first_phase actual whole intervalOriginal firstPoint firstPointOriginal firstDefined)
      (last_phase actual whole intervalOriginal lastPoint lastPointOriginal lastDefined)
      firstRaw lastRaw periodFold firstFold lastFold firstRawOriginal lastRawOriginal periodGeometricOriginal
      firstFoldOriginal lastFoldOriginal heads headsOriginal quarters quartersOriginal initialOutput terminalOutput
      initialOutputOriginal terminalOutputOriginal sourceOutput sourceOutputOriginal firstRawOutput lastRawOutput
      periodOutputOriginal)

/-- Adopt a genuine completed radial-prefix comparison with its same exhaustive physical cover and independent scan.

The retained chord-index path supplies physical incidence. Original root
samples, true endpoint quotient domains and zero exclusion derive both
canonical prefix phases. Original radial cache readbacks derive admissions,
matrices, restrictions and floors; the actual cover and chord scans derive
the complete signed period count. The supplied comparison is retained by
its exact original constructor equation, preserving every whole/head/fold
observation and controller without replaying a programme or comparison.
-/
def output_equivalent_ofPrefixComparison :
    NamedEquivalent sourceOutput.name
      (CoherentNamed.add (Additive.subtractName lastFold.1 firstFold.1)
        (CoherentNamed.mul (CoherentNamed.Coherence.exact (whole.traversal.crossings : Canonical))
          periodFold.1)).name := by
  let retained := Eq.ndrec (motive := fun _ => NamedEquivalent sourceOutput.name
    (CoherentNamed.add (Additive.subtractName lastFold.1 firstFold.1)
      (CoherentNamed.mul (CoherentNamed.Coherence.exact
        (Primitive.wordCrossings actual.comparisons word : Canonical)) periodFold.1)).name)
    controller controllerOriginal
  have coefficient := (congrArg (Primitive.wordCrossings actual.comparisons) wordOriginal).trans
    (canonical_count actual whole intervalOriginal coverOriginal domain)
  exact Eq.ndrec (motive := fun count : Int => NamedEquivalent sourceOutput.name
    (CoherentNamed.add (Additive.subtractName lastFold.1 firstFold.1)
      (CoherentNamed.mul (CoherentNamed.Coherence.exact (count : Canonical)) periodFold.1)).name) retained coefficient

/-- Scalar count transport agrees with the exact target-name transport on the same comparison value. -/
private theorem count_cast (source : CoherentNamed) (reading : Int → CoherentNamed) {first last : Int}
    (controller : NamedEquivalent source.name (reading first).name) (equal : first = last) :
    Eq.ndrec (motive := fun count => NamedEquivalent source.name (reading count).name) controller equal =
      Eq.mp (congrArg (fun target : CoherentNamed => NamedEquivalent source.name target.name)
        (congrArg reading equal)) controller := by
  cases equal
  rfl

/-- The general cover adopter retains the complete prior target-transport value of its supplied prefix controller.

The scalar equality parameter identifies an already retained old transport;
the operation itself derives its count from original cover geometry. This
law compares complete controller values and does not supply a desired
source or scanner relation to the construction.
-/
theorem output_equivalent_ofPrefixComparison_original
    (countOriginal : Primitive.wordCrossings actual.comparisons word = whole.traversal.crossings) :
  output_equivalent_ofPrefixComparison
    actual whole intervalOriginal coverOriginal domain firstPoint lastPoint firstPointOriginal lastPointOriginal
    firstDefined lastDefined partitions radial matrices restricted minimum matrixOriginal restrictedOriginal
    minimumOriginal physicalRows physicalOriginal projectedRows programs programsOriginal word wordOriginal
    canonical period periodOriginal occurrences occurrencesOriginal geometric geometricOriginal initial terminal
    firstRaw lastRaw periodFold firstFold lastFold firstRawOriginal lastRawOriginal periodGeometricOriginal
    firstFoldOriginal lastFoldOriginal heads headsOriginal quarters quartersOriginal initialOutput terminalOutput
    sourceOutput initialOutputOriginal terminalOutputOriginal sourceOutputOriginal firstRawOutput lastRawOutput
    periodOutputOriginal controller controllerOriginal =
      Eq.mp (congrArg (fun target : CoherentNamed => NamedEquivalent sourceOutput.name target.name)
        (congrArg (fun count : Int => CoherentNamed.add (Additive.subtractName lastFold.1 firstFold.1)
          (CoherentNamed.mul (CoherentNamed.Coherence.exact (count : Canonical)) periodFold.1)) countOriginal))
        controller := by
  cases controllerOriginal
  dsimp only [output_equivalent_ofPrefixComparison]
  exact count_cast sourceOutput (fun count : Int => CoherentNamed.add
    (Additive.subtractName lastFold.1 firstFold.1)
    (CoherentNamed.mul (CoherentNamed.Coherence.exact (count : Canonical)) periodFold.1)) _ countOriginal

open Purelib.Riemann.Periods

/-- Complete original scan provenance retains its actual signed integer through a displayed edge owner. -/
private theorem comparison_count {first last : Polynomial.Dense.Rational.Pair.Path.Basic.PolynomialEdge}
    (source : Path.Winding.Comparison first parameter) (target : Path.Winding.Comparison last parameter)
    (edgeOriginal : first = last) (original : HEq source target) :
    source.traversal.crossings = target.traversal.crossings := by
  cases edgeOriginal
  exact congrArg (fun value => value.traversal.crossings) (eq_of_heq original)

include whole intervalOriginal coverOriginal domain in
/-- The displayed original chord scans have the independent whole scanner's actual retained integer.

Complete comparison provenance retains every resolution, cover and endpoint
cache. The original exhaustive cover supplies the integer; no scalar count
or winding identity is accepted as an input.
-/
theorem canonical_count_ofComparisons {displayCurves : VectorData RationalCurve leaves.length}
    {displayWhole : DependentVector fun index : Fin leaves.length => Prepared (displayCurves index) 0 1}
    (displayScans : DependentVector fun index : Fin leaves.length =>
      Path.Winding.Comparison (displayWhole.get index).edge parameter)
    (edgesOriginal : ∀ index, (actual.preparations.get index).edge = (displayWhole.get index).edge)
    (scanOriginal : ∀ index, HEq (displayScans.get index) (actual.comparisons.get index))
    (items : List (Fin leaves.length)) (itemsOriginal : items = actual.positions) :
    Primitive.wordCrossings displayScans items = whole.traversal.crossings := by
  have same (word : List (Fin leaves.length)) :
      word.foldr (fun index total => (displayScans.get index).traversal.crossings + total) 0 =
        word.foldr (fun index total => (actual.comparisons.get index).traversal.crossings + total) 0 := by
    induction word with
    | nil => rfl
    | cons index remaining retained =>
      change (displayScans.get index).traversal.crossings + _ =
        (actual.comparisons.get index).traversal.crossings + _
      exact congrArg₂ Int.add (comparison_count _ _ (edgesOriginal index).symm (scanOriginal index)) retained
  exact (Primitive.wordCrossings_eq displayScans items).trans ((same items).trans
    ((Primitive.wordCrossings_eq actual.comparisons items).symm.trans
      ((congrArg (Primitive.wordCrossings actual.comparisons) itemsOriginal).trans
        (canonical_count actual whole intervalOriginal coverOriginal domain))))

include whole intervalOriginal coverOriginal domain in
/-- The independently computed whole raw winding retains both endpoint cuts and the genuine displayed chord count. -/
theorem canonical_raw_ofComparisons {displayCurves : VectorData RationalCurve leaves.length}
    {displayWhole : DependentVector fun index : Fin leaves.length => Prepared (displayCurves index) 0 1}
    (displayScans : DependentVector fun index : Fin leaves.length =>
      Path.Winding.Comparison (displayWhole.get index).edge parameter)
    (edgesOriginal : ∀ index, (actual.preparations.get index).edge = (displayWhole.get index).edge)
    (scanOriginal : ∀ index, HEq (displayScans.get index) (actual.comparisons.get index))
    (items : List (Fin leaves.length)) (itemsOriginal : items = actual.positions) :
    root.edge.doubledWinding = Path.Winding.quarterPhase root.edge root.edge.stop -
      Path.Winding.quarterPhase root.edge root.edge.start +
      4 * Primitive.wordCrossings displayScans items := by
  rewrite [canonical_count_ofComparisons actual whole intervalOriginal coverOriginal domain
    displayScans edgesOriginal scanOriginal items itemsOriginal]
  exact whole.raw_eq

include whole intervalOriginal coverOriginal domain in
/-- The original chord count retains the whole displacement winding and its actual endpoint cut carry. -/
theorem canonical_cut_ofComparisons {displayCurves : VectorData RationalCurve leaves.length}
    {displayWhole : DependentVector fun index : Fin leaves.length => Prepared (displayCurves index) 0 1}
    (displayScans : DependentVector fun index : Fin leaves.length =>
      Path.Winding.Comparison (displayWhole.get index).edge parameter)
    (edgesOriginal : ∀ index, (actual.preparations.get index).edge = (displayWhole.get index).edge)
    (scanOriginal : ∀ index, HEq (displayScans.get index) (actual.comparisons.get index))
    (items : List (Fin leaves.length)) (itemsOriginal : items = actual.positions) :
    Primitive.wordCrossings displayScans items = whole.traversal.turn.winding +
      Direction.branchCarry whole.traversal.initial.direction whole.traversal.terminal.direction :=
  (canonical_count_ofComparisons actual whole intervalOriginal coverOriginal domain
    displayScans edgesOriginal scanOriginal items itemsOriginal).trans whole.crossings_eq_winding_add_cut

/-- An original defined physical point identifies its retained sample's normalized ray coordinates. -/
private theorem sample_phase (time : Rational) (sample : Path.Sample root.edge parameter time)
    (point : Canonical) (original : point = rootCurve.point time)
    (defined : rootCurve.denominatorAt time ≠ 0) :
    sample.direction.value = Direction.normalizedPair (⟨point.re, point.im⟩ : Pair Rational parameter) := by
  have physical : root.position parameter time = (⟨point.re, point.im⟩ : Pair Rational parameter) :=
    Pair.ext (congrArg Canonical.re original).symm (congrArg Canonical.im original).symm
  have normalized := congrArg Direction.value sample.direction_eq
  exact normalized.symm.trans ((root.normalized_sample parameter time sample defined).trans
    (congrArg Direction.normalizedPair physical))

/-- The same original sample and actual denominator domain exclude a zero physical endpoint. -/
private theorem sample_point_nonzero (time : Rational) (sample : Path.Sample root.edge parameter time)
    (point : Canonical) (original : point = rootCurve.point time)
    (defined : rootCurve.denominatorAt time ≠ 0) : (⟨point.re, point.im⟩ : Pair Rational parameter) ≠ 0 := by
  intro zero
  apply sample.nonzero
  have physical : root.position parameter time = (⟨point.re, point.im⟩ : Pair Rational parameter) :=
    Pair.ext (congrArg Canonical.re original).symm (congrArg Canonical.im original).symm
  rewrite [root.value_eq parameter time defined, physical, zero]
  apply Pair.ext
  · change _ * (0 : Rational) = 0
    exact Fraction.Field.mul_zero_direct _
  · change _ * (0 : Rational) = 0
    exact Fraction.Field.mul_zero_direct _

include intervalOriginal coverOriginal domain in
/-- Derive the whole-scanner reading from the retained physical cell word and endpoint observations.

Actual radial admissions pay the original finite-sample comparison. Both
supplied endpoint observations and all four completed fold controllers are
consumed directly. Whole sample/domain geometry derives their endpoint
normalizations, while complete chord-scan provenance and the original
cover derive the signed coefficient. Neither a source balance nor a
phase/count/period identity is an input.
-/
def output_equivalent_ofPrefixObservations {Vertex : Type}
    (point : Vertex → Canonical) (starts finishes : Fin leaves.length → Vertex)
    (displayCurves : VectorData RationalCurve leaves.length)
    (displayCurvesOriginal : ∀ index, displayCurves index =
      Line.segment (point (starts index)) (point (finishes index)))
    (displayWhole : DependentVector fun index : Fin leaves.length => Prepared (displayCurves index) 0 1)
    (displayScans : DependentVector fun index : Fin leaves.length =>
      Path.Winding.Comparison (displayWhole.get index).edge parameter)
    (edgesOriginal : ∀ index, (actual.preparations.get index).edge = (displayWhole.get index).edge)
    (scanOriginal : ∀ index, HEq (displayScans.get index) (actual.comparisons.get index))
    (parts : DependentVector fun index : Fin leaves.length =>
      AxisPartition 0 1 (Line.Radial.cuts (point (starts index)) (point (finishes index))))
    (maps restrictions : DependentVector fun index : Fin leaves.length => VectorData (Matrix2 Rational)
      (parts.get index).count)
    (floors : DependentVector fun index : Fin leaves.length => VectorData Rational (parts.get index).count)
    (mapsOriginal : ∀ index cell, (maps.get index) cell = Line.Radial.parameterMatrix
      (Line.Radial.quadrant (point (starts index)) (point (finishes index)) (Line.Radial.cellAt (parts.get index) cell))
      (point (starts index)) (point (finishes index)))
    (restrictionsOriginal : ∀ index cell, (restrictions.get index) cell = Parameter.restrict ((maps.get index) cell)
      (Line.Radial.cellAt (parts.get index) cell).lower (Line.Radial.cellAt (parts.get index) cell).upper)
    (floorsOriginal : ∀ index cell, (floors.get index) cell = Line.Radial.floor
      (Line.Radial.quadrant (point (starts index)) (point (finishes index)) (Line.Radial.cellAt (parts.get index) cell))
      (point (starts index)) (point (finishes index)) (Line.Radial.cellAt (parts.get index) cell))
    (physicalCells : DependentVector fun index : Fin leaves.length =>
      DependentVector fun cell : Fin (parts.get index).count =>
      Prepared (displayCurves index) (Line.Radial.cellAt (parts.get index) cell).lower
        (Line.Radial.cellAt (parts.get index) cell).upper)
    (projectedCells : DependentVector fun index : Fin leaves.length =>
      DependentVector fun cell : Fin (parts.get index).count =>
      Prepared (Line.Radial.project (displayCurves index) ((maps.get index) cell))
        (Line.Radial.cellAt (parts.get index) cell).lower (Line.Radial.cellAt (parts.get index) cell).upper)
    (cellPrograms : DependentVector fun index : Fin leaves.length =>
      VectorData RefinementProgram (parts.get index).count)
    (cellAdmitted : ∀ index cell, ((cellPrograms.get index) cell).Admits
      (((physicalCells.get index).get cell).turningCoefficient parameter))
    (items : List (Fin leaves.length)) (itemsOriginal : items = actual.positions)
    (first last : Vertex) (incidence : PathBoundary.PathEndpoints starts finishes items first last)
    (initialPoint : point first = rootCurve.point whole.interval.lower)
    (terminalPoint : point last = rootCurve.point whole.interval.upper)
    (initialDefined : rootCurve.denominatorAt whole.interval.lower ≠ 0)
    (terminalDefined : rootCurve.denominatorAt whole.interval.upper ≠ 0)
    (canonical : Source parameter) (periodProgram : CertifiedProgram.Program periodOperations)
    (periodProgramOriginal : periodProgram = canonical.periodProgram)
    (cells : List (Primitive.CellOccurrence parts)) (cellsOriginal : cells = Primitive.wordCells parts items)
    (cellGeometric : GeometricApproximation) (cellGeometricOriginal : cellGeometric =
      RefinementProgram.geometricSum (cells.map (fun cell => (cellPrograms.get cell.1) cell.2)))
    (periodView : CoherentNamed × GeometricApproximation)
    (periodGeometricOriginal : periodView.2 = RefinementProgram.geometricSum canonical.word)
    (periodOutputOriginal : periodView.1 = RefinementProgram.outputSum canonical.word)
    (initialObservation : Endpoint.Observation canonical periodView whole.traversal.initial.direction)
    (terminalObservation : Endpoint.Observation canonical periodView whole.traversal.terminal.direction)
    (cellOutput : CoherentNamed) (cellOutputOriginal : cellOutput =
      RefinementProgram.outputSum (cells.map (fun cell => (cellPrograms.get cell.1) cell.2)))
    (cellCompared : NamedEquivalent cellOutput.name (PeriodMatrix.geometricNamed cellGeometric).name)
    (initialCompared : NamedEquivalent initialObservation.fold.1.name
      (PeriodMatrix.geometricNamed initialObservation.fold.2).name)
    (terminalCompared : NamedEquivalent terminalObservation.fold.1.name
      (PeriodMatrix.geometricNamed terminalObservation.fold.2).name)
    (periodCompared : NamedEquivalent periodView.1.name (PeriodMatrix.geometricNamed periodView.2).name) :
    Endpoint.Reading cellOutput initialObservation.fold.1 terminalObservation.fold.1 periodView.1
      whole.traversal.crossings := by
  let retained := Primitive.word_output_equivalent_ofPrefixComparisons canonical periodProgram periodProgramOriginal
    point starts finishes displayCurves displayCurvesOriginal displayWhole displayScans parts maps restrictions floors
    mapsOriginal restrictionsOriginal floorsOriginal physicalCells projectedCells cellPrograms cellAdmitted incidence
    cells cellsOriginal cellGeometric cellGeometricOriginal
    whole.traversal.initial.direction whole.traversal.terminal.direction
    initialObservation.initial terminalObservation.initial
    (sample_point_nonzero whole.interval.lower whole.traversal.initial (point first) initialPoint initialDefined)
    (sample_point_nonzero whole.interval.upper whole.traversal.terminal (point last) terminalPoint terminalDefined)
    (sample_phase whole.interval.lower whole.traversal.initial (point first) initialPoint initialDefined)
    (sample_phase whole.interval.upper whole.traversal.terminal (point last) terminalPoint terminalDefined)
    initialObservation.raw terminalObservation.raw periodView initialObservation.fold terminalObservation.fold
    initialObservation.raw_geometric terminalObservation.raw_geometric periodGeometricOriginal
    initialObservation.fold_eq terminalObservation.fold_eq cellOutput cellOutputOriginal
    initialObservation.raw_output terminalObservation.raw_output periodOutputOriginal
    cellCompared initialCompared terminalCompared periodCompared
  exact Eq.ndrec (motive := fun count => Endpoint.Reading cellOutput initialObservation.fold.1
    terminalObservation.fold.1 periodView.1 count) retained
    (canonical_count_ofComparisons actual whole intervalOriginal coverOriginal domain
      displayScans edgesOriginal scanOriginal items itemsOriginal)

end CoverSources.Chords

end Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared

namespace Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared.CoverSources.Chords

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat (Interval)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rectangle (AxisPartition)
open Purelib.Integration
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond (Source)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Riemann.Periods

open Purelib.Data.List
open Purelib.Data.List.OfFn.Basic (map_ofFn)
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)
open Purelib.Polynomial.Dense.Rational.Bounds
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)

open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Approximation.Gaussian

open Purelib.Geometry.Plane.Point.Vector (transform opposite)
open Purelib.Geometry.Triangles.Metric (Sector)

/-- A genuine generated cover retains its word count at another original comparison of the same edge.

The first comparison supplies the actual cover factory provenance. The
second retains its own resolution and endpoint samples; equality of both
raw-normalized original indices derives the signed count compatibility.
-/
theorem canonical_count_ofComparison
    {rootCurve : RationalCurve} {rootStart rootStop : Rational}
    {root : Prepared rootCurve rootStart rootStop} {rootInterval : Interval.Bounds}
    {rootCover : Path.Cover root.edge rootInterval} {leaves : List (Path.Cover.Leaf root.edge)}
    {physical : Fin leaves.length → Partition.Interval} {raw : RationalPolynomial}
    {lower upper numeratorBound parameter : Rational}
    {bank : CoverSources root rootInterval rootCover leaves physical raw lower upper numeratorBound}
    (actual : Chords bank parameter)
    (coverScan : Path.Winding.Comparison root.edge parameter)
    (coverInterval : coverScan.interval = rootInterval)
    (coverOriginal : rootCover = Eq.ndrec (motive := fun span => Path.Cover root.edge span)
      coverScan.traversal.cover coverInterval)
    (whole : Path.Winding.Comparison root.edge parameter)
    (domain : ∀ index : Fin leaves.length, ∀ time,
      (leaves[index.val]'index.isLt).1.Contains time → rootCurve.denominatorAt time ≠ 0) :
    Primitive.wordCrossings actual.comparisons actual.positions = whole.traversal.crossings :=
  (actual.canonical_count coverScan coverInterval coverOriginal domain).trans (coverScan.crossings_eq whole)

/-- The saved covered cell word has its canonical reading at an independently retained original scanner.

The generating comparison supplies only the actual cover and interval
factory equations. Both comparisons keep the same prepared edge; its true
endpoints and raw-normalized crossing law derive their compatibility.
Original cell tables, observations, saved fold and endpoint/period factors
feed the existing primitive engine without constructing another cache.
-/
def reading_ofObservations
    {rootCurve : RationalCurve} {rootStart rootStop : Rational}
    {root : Prepared rootCurve rootStart rootStop} {rootInterval : Interval.Bounds}
    {rootCover : Path.Cover root.edge rootInterval} {leaves : List (Path.Cover.Leaf root.edge)}
    {physical : Fin leaves.length → Partition.Interval} {raw : RationalPolynomial}
    {lower upper numeratorBound parameter : Rational}
    {bank : CoverSources root rootInterval rootCover leaves physical raw lower upper numeratorBound}
    (actual : Chords bank parameter)
    (coverScan : Path.Winding.Comparison root.edge parameter)
    (coverInterval : coverScan.interval = rootInterval)
    (coverOriginal : rootCover = Eq.ndrec (motive := fun span => Path.Cover root.edge span)
      coverScan.traversal.cover coverInterval)
    (whole : Path.Winding.Comparison root.edge parameter)
    (defined : ∀ time, whole.interval.Contains time → rootCurve.denominatorAt time ≠ 0)
    (parts : DependentVector fun index : Fin leaves.length =>
      AxisPartition 0 1 (cuts (actual.first index) (actual.last index)))
    (radial : DependentVector fun index : Fin leaves.length =>
      CellPrograms (actual.curves index) (actual.first index) (actual.last index) parameter (parts.get index))
    (tables : CellPrograms.Tables radial)
    (programs : DependentVector fun index : Fin leaves.length =>
      VectorData RefinementProgram (parts.get index).count)
    (programsOriginal : ∀ index, programs.get index = (CellPrograms.Tables.programs radial tables).get index)
    (cells : List (Primitive.CellOccurrence (point := fun point : Canonical => point)
      (starts := actual.first) (finishes := actual.last) parts))
    (cellsOriginal : cells = Primitive.wordCells (point := fun point : Canonical => point)
      (starts := actual.first) (finishes := actual.last) parts actual.positions)
    (observations : ∀ cell : Primitive.CellOccurrence (point := fun point : Canonical => point)
      (starts := actual.first) (finishes := actual.last) parts, ((programs.get cell.1) cell.2).Observation)
    (fold : Sum.ObservedFold (fun cell => (observations cell).output)
      (fun cell => (observations cell).geometric) cells)
    (canonical : Source parameter) (periodProgram : CertifiedProgram.Program periodOperations)
    (periodOriginal : periodProgram = canonical.periodProgram)
    (periodView : CoherentNamed × GeometricApproximation)
    (periodOutput : periodView.1 = RefinementProgram.outputSum canonical.word)
    (periodGeometric : periodView.2 = RefinementProgram.geometricSum canonical.word)
    (initial : Endpoint.Observation canonical periodView whole.traversal.initial.direction)
    (terminal : Endpoint.Observation canonical periodView whole.traversal.terminal.direction)
    (initialCompared : NamedEquivalent initial.fold.1.name (PeriodMatrix.geometricNamed initial.fold.2).name)
    (terminalCompared : NamedEquivalent terminal.fold.1.name (PeriodMatrix.geometricNamed terminal.fold.2).name)
    (periodCompared : NamedEquivalent periodView.1.name (PeriodMatrix.geometricNamed periodView.2).name) :
    Endpoint.Reading fold.1 initial.fold.1 terminal.fold.1 periodView.1 whole.traversal.crossings := by
  have bounds_equal (left right : Interval.Bounds) (first : left.lower = right.lower)
      (last : left.upper = right.upper) : left = right := by
    cases left
    cases right
    cases first
    cases last
    rfl
  have wholeInterval : whole.interval = rootInterval :=
    (bounds_equal whole.interval coverScan.interval (whole.start_eq.trans coverScan.start_eq.symm)
      (whole.stop_eq.trans coverScan.stop_eq.symm)).trans coverInterval
  have firstDefined := defined whole.interval.lower ⟨Basic.le_refl _, whole.interval.valid⟩
  have lastDefined := defined whole.interval.upper ⟨whole.interval.valid, Basic.le_refl _⟩
  let first := actual.points 0
  let last := actual.points (Fin.last actual.word.length)
  have path := actual.saved_path first last rfl rfl actual.positions rfl
  let reading := Primitive.word_output_equivalent_ofObservations canonical periodProgram periodOriginal
    (fun point : Canonical => point) actual.first actual.last actual.curves actual.curves_original
    actual.preparations actual.comparisons parts radial tables programs programsOriginal
    path cells cellsOriginal observations fold
    whole.traversal.initial.direction whole.traversal.terminal.direction
    (actual.first_nonzero whole wholeInterval first rfl firstDefined)
    (actual.last_nonzero whole wholeInterval last rfl lastDefined)
    (actual.first_phase whole wholeInterval first rfl firstDefined)
    (actual.last_phase whole wholeInterval last rfl lastDefined)
    periodView periodOutput periodGeometric initial terminal initialCompared terminalCompared periodCompared
  have domain (index : Fin leaves.length) time
      (inside : (leaves[index.val]'index.isLt).1.Contains time) : rootCurve.denominatorAt time ≠ 0 := by
    have member : leaves[index.val]'index.isLt ∈ rootCover.leaves :=
      Eq.mp (congrArg (fun values => leaves[index.val]'index.isLt ∈ values) bank.leaves_original)
        (List.getElem_mem index.isLt)
    have bounds := rootCover.leaves_bounds _ member
    have coverInside : rootInterval.Contains time := ⟨bounds.1.trans inside.1, inside.2.trans bounds.2⟩
    exact defined time (Eq.mp (congrArg (fun span : Interval.Bounds => span.Contains time) wholeInterval.symm)
      coverInside)
  have scanned := actual.canonical_count_ofComparison coverScan coverInterval coverOriginal whole domain
  exact Eq.ndrec (motive := fun count => Endpoint.Reading fold.1 initial.fold.1 terminal.fold.1 periodView.1 count)
    reading scanned

/-- The complete cover-reading factory retains its original primitive controller at the proved count index.

The two extra proofs name genuine interval/domain readbacks for the factory
equation. The constructor itself derives them from the original comparison
endpoints and cover; no count or source reading is accepted as evidence.
-/
theorem reading_ofObservations_original
    {rootCurve : RationalCurve} {rootStart rootStop : Rational}
    {root : Prepared rootCurve rootStart rootStop} {rootInterval : Interval.Bounds}
    {rootCover : Path.Cover root.edge rootInterval} {leaves : List (Path.Cover.Leaf root.edge)}
    {physical : Fin leaves.length → Partition.Interval} {raw : RationalPolynomial}
    {lower upper numeratorBound parameter : Rational}
    {bank : CoverSources root rootInterval rootCover leaves physical raw lower upper numeratorBound}
    (actual : Chords bank parameter)
    (coverScan : Path.Winding.Comparison root.edge parameter)
    (coverInterval : coverScan.interval = rootInterval)
    (coverOriginal : rootCover = Eq.ndrec (motive := fun span => Path.Cover root.edge span)
      coverScan.traversal.cover coverInterval)
    (whole : Path.Winding.Comparison root.edge parameter)
    (defined : ∀ time, whole.interval.Contains time → rootCurve.denominatorAt time ≠ 0)
    (parts : DependentVector fun index : Fin leaves.length =>
      AxisPartition 0 1 (cuts (actual.first index) (actual.last index)))
    (radial : DependentVector fun index : Fin leaves.length =>
      CellPrograms (actual.curves index) (actual.first index) (actual.last index) parameter (parts.get index))
    (tables : CellPrograms.Tables radial)
    (programs : DependentVector fun index : Fin leaves.length =>
      VectorData RefinementProgram (parts.get index).count)
    (programsOriginal : ∀ index, programs.get index = (CellPrograms.Tables.programs radial tables).get index)
    (cells : List (Primitive.CellOccurrence (point := fun point : Canonical => point)
      (starts := actual.first) (finishes := actual.last) parts))
    (cellsOriginal : cells = Primitive.wordCells (point := fun point : Canonical => point)
      (starts := actual.first) (finishes := actual.last) parts actual.positions)
    (observations : ∀ cell : Primitive.CellOccurrence (point := fun point : Canonical => point)
      (starts := actual.first) (finishes := actual.last) parts, ((programs.get cell.1) cell.2).Observation)
    (fold : Sum.ObservedFold (fun cell => (observations cell).output)
      (fun cell => (observations cell).geometric) cells)
    (canonical : Source parameter) (periodProgram : CertifiedProgram.Program periodOperations)
    (periodOriginal : periodProgram = canonical.periodProgram)
    (periodView : CoherentNamed × GeometricApproximation)
    (periodOutput : periodView.1 = RefinementProgram.outputSum canonical.word)
    (periodGeometric : periodView.2 = RefinementProgram.geometricSum canonical.word)
    (initial : Endpoint.Observation canonical periodView whole.traversal.initial.direction)
    (terminal : Endpoint.Observation canonical periodView whole.traversal.terminal.direction)
    (initialCompared : NamedEquivalent initial.fold.1.name (PeriodMatrix.geometricNamed initial.fold.2).name)
    (terminalCompared : NamedEquivalent terminal.fold.1.name (PeriodMatrix.geometricNamed terminal.fold.2).name)
    (periodCompared : NamedEquivalent periodView.1.name (PeriodMatrix.geometricNamed periodView.2).name)
    (wholeInterval : whole.interval = rootInterval)
    (domain : ∀ index : Fin leaves.length, ∀ time,
      (leaves[index.val]'index.isLt).1.Contains time → rootCurve.denominatorAt time ≠ 0) :
    reading_ofObservations actual coverScan coverInterval coverOriginal whole defined parts radial tables programs
      programsOriginal cells cellsOriginal observations fold canonical periodProgram periodOriginal periodView
      periodOutput periodGeometric initial terminal initialCompared terminalCompared periodCompared =
        Eq.ndrec (motive := fun count =>
          Endpoint.Reading fold.1 initial.fold.1 terminal.fold.1 periodView.1 count)
          (Primitive.word_output_equivalent_ofObservations canonical periodProgram periodOriginal
            (fun point : Canonical => point) actual.first actual.last actual.curves actual.curves_original
            actual.preparations actual.comparisons parts radial tables programs programsOriginal
            (actual.saved_path (actual.points 0) (actual.points (Fin.last actual.word.length))
              rfl rfl actual.positions rfl)
            cells cellsOriginal observations fold
            whole.traversal.initial.direction whole.traversal.terminal.direction
            (actual.first_nonzero whole wholeInterval (actual.points 0) rfl
              (defined whole.interval.lower ⟨Basic.le_refl _, whole.interval.valid⟩))
            (actual.last_nonzero whole wholeInterval (actual.points (Fin.last actual.word.length)) rfl
              (defined whole.interval.upper ⟨whole.interval.valid, Basic.le_refl _⟩))
            (actual.first_phase whole wholeInterval (actual.points 0) rfl
              (defined whole.interval.lower ⟨Basic.le_refl _, whole.interval.valid⟩))
            (actual.last_phase whole wholeInterval (actual.points (Fin.last actual.word.length)) rfl
              (defined whole.interval.upper ⟨whole.interval.valid, Basic.le_refl _⟩))
            periodView periodOutput periodGeometric initial terminal initialCompared terminalCompared periodCompared)
          (actual.canonical_count_ofComparison coverScan coverInterval coverOriginal whole domain) := by rfl

set_option genInjectivity false in
/-- A positive symmetric range for the original slope and its observed common integrand.

The physical span and selected polynomial tables determine the slope
being bounded. The retained programme admits the canonical comparison
coefficient rescaled to that exact range.
-/
structure SlopeRange (parameter : Rational) (interval : Interval.Bounds)
    (pivot transverse : CoordinatePolynomial) where
  /-- Radius of the symmetric comparison interval. -/
  radius : Rational
  /-- The comparison interval is proper. -/
  positive : 0 < radius
  /-- Every value of the original physical slope belongs to the comparison interval. -/
  bounds : ∀ time, interval.Contains time →
    -radius ≤ transverse.eval time / pivot.eval time ∧ transverse.eval time / pivot.eval time ≤ radius
  /-- The scale of the original slope in the normalized interval. -/
  factor : Rational
  /-- The normalization uses exactly the width of the retained comparison interval. -/
  factor_original : factor = 1 / (2 * radius)
  /-- The retained common programme for the bounded slope. -/
  program : RefinementProgram
  /-- The programme admits the common coefficient on the corresponding normalized interval. -/
  admitted : program.Admits (fun time =>
    (⟨2 * radius / (1 + parameter * (-radius + 2 * radius * time) ^ 2), 0⟩ : Canonical))

/-- Genuine source, chord and cell observations give the original whole programme its independently scanned reading.

The retained cover derives the source chain and denominator restrictions.
Actual paired derivative and quotient caches pay each physical-leaf/chord
comparison; the original radial tables pay each chord/cell comparison.
Existing ordered-fold constructors adopt all saved wholes. The same
canonical endpoint and period observations supply both open anchors at
the original scanner's computed signed count. A retained range can replace
the conservative bound for a paired row. No source comparison, per-entry
reading, prescribed count or period identity is an input.
-/
@[noinline] def admitted_reading_ofObservationsWithRanges
    {curve : RationalCurve} {start stop parameter : Rational} {root : Prepared curve start stop}
    {interval : Interval.Bounds} {cover : Path.Cover root.edge interval}
    {leaves : List (Path.Cover.Leaf root.edge)} {physical : Fin leaves.length → Partition.Interval}
    {raw : RationalPolynomial} {floor upper numeratorFactor : Rational}
    {bank : CoverSources root interval cover leaves physical raw floor upper numeratorFactor}
    (actual : Chords bank parameter) (positive : 0 < parameter)
    (coverScan : Comparison root.edge parameter) (coverInterval : coverScan.interval = interval)
    (coverOriginal : cover = Eq.ndrec (motive := fun span => Path.Cover root.edge span)
      coverScan.traversal.cover coverInterval)
    (scan : Comparison root.edge parameter)
    (defined : ∀ time, scan.interval.Contains time → curve.denominatorAt time ≠ 0)
    (proper : start < stop)
    (rootPartials : VectorData CoordinatePolynomial 2) (rootPartialsOriginal : rootPartials = root.edge.derivatives)
    (rawOriginal : raw = root.turningExpression rootPartials parameter)
    (source : RefinementProgram) (sourceAdmitted : source.Admits (root.turningCoefficient parameter))
    (whole : source.Observation) (observations : ∀ leaf, (bank.sources.get leaf).program.Observation)
    (chordPrograms : Fin leaves.length → RefinementProgram)
    (chordAdmitted : ∀ leaf, (chordPrograms leaf).Admits
      ((actual.preparations.get leaf).turningCoefficient parameter))
    (chordObservations : ∀ leaf, (chordPrograms leaf).Observation)
    (partials : Fin leaves.length → Fin 2 → VectorData CoordinatePolynomial 2)
    (partialsOriginal : ∀ leaf side, partials leaf side = (actual.pairedPreparations leaf side).edge.derivatives)
    (pivots transverses pivotDerivatives transverseDerivatives : Fin leaves.length → Fin 2 → CoordinatePolynomial)
    (pivotsOriginal : ∀ leaf side, pivots leaf side = if (actual.cell leaf).axis then
      (actual.pairedPreparations leaf side).edge.imagPart else (actual.pairedPreparations leaf side).edge.realPart)
    (transversesOriginal : ∀ leaf side, transverses leaf side = if (actual.cell leaf).axis then
      DensePolynomial.scale (-1 / parameter) (actual.pairedPreparations leaf side).edge.realPart else
        (actual.pairedPreparations leaf side).edge.imagPart)
    (pivotDerivativesOriginal : ∀ leaf side,
      pivotDerivatives leaf side = Dense.Derivative.derivative (pivots leaf side))
    (transverseDerivativesOriginal : ∀ leaf side,
      transverseDerivatives leaf side = Dense.Derivative.derivative (transverses leaf side))
    (values : ∀ leaf side, Quotient.Values (transverses leaf side) (pivots leaf side)
      (transverseDerivatives leaf side) (pivotDerivatives leaf side) (actual.pairedIntervals leaf side))
    (radii factors : Fin leaves.length → Rational)
    (radiiOriginal : ∀ leaf, radii leaf =
      (values leaf 0).numeratorBounds.value / (actual.cell leaf).pivotCertificate.squaredFloor + 1)
    (factorsOriginal : ∀ leaf, factors leaf = 1 / (2 * radii leaf))
    (common : Fin leaves.length → RefinementProgram)
    (commonAdmitted : ∀ leaf, (common leaf).Admits (fun time =>
      (⟨2 * radii leaf / (1 + parameter * (-radii leaf + 2 * radii leaf * time) ^ 2), 0⟩ : Canonical)))
    (positions : List (Fin leaves.length)) (positionsOriginal : positions = actual.positions)
    (leafFold : Sum.ObservedFold (fun leaf => (observations leaf).output)
      (fun leaf => (observations leaf).geometric) positions)
    (chordFold : Sum.ObservedFold (fun leaf => (chordObservations leaf).output)
      (fun leaf => (chordObservations leaf).geometric) positions)
    (reciprocal : Rational) (reciprocalOriginal : reciprocal = (stop - start)⁻¹)
    (normalized : List Partition.Interval) (occurrences : Fin normalized.length → Fin leaves.length)
    (inventory : positions = List.ofFn occurrences)
    (normalizedOriginal : ∀ leaf : Fin normalized.length, normalized[leaf.val]'leaf.isLt =
      Partition.Affine.normalize ⟨start, stop⟩ reciprocal reciprocalOriginal (physical (occurrences leaf)))
    (word : List RefinementProgram)
    (wordOriginal : word = positions.map (fun leaf => (bank.sources.get leaf).program))
    (parts : DependentVector fun leaf : Fin leaves.length =>
      AxisPartition 0 1 (cuts (actual.first leaf) (actual.last leaf)))
    (radial : DependentVector fun leaf : Fin leaves.length =>
      CellPrograms (actual.curves leaf) (actual.first leaf) (actual.last leaf) parameter (parts.get leaf))
    (tables : CellPrograms.Tables radial)
    (programs : DependentVector fun leaf : Fin leaves.length => VectorData RefinementProgram (parts.get leaf).count)
    (programsOriginal : ∀ leaf, programs.get leaf = (CellPrograms.Tables.programs radial tables).get leaf)
    (cellObservations : ∀ cell : Primitive.CellOccurrence (point := fun point : Canonical => point)
      (starts := actual.first) (finishes := actual.last) parts, ((programs.get cell.1) cell.2).Observation)
    (rowWords : Fin leaves.length → List RefinementProgram)
    (rowWordsOriginal : ∀ leaf, rowWords leaf = List.ofFn (programs.get leaf))
    (rowFolds : ∀ leaf, Sum.ObservedFold (fun cell => (cellObservations ⟨leaf, cell⟩).output)
      (fun cell => (cellObservations ⟨leaf, cell⟩).geometric)
      (List.ofFn fun cell : Fin (parts.get leaf).count => cell))
    (cells : List (Primitive.CellOccurrence (point := fun point : Canonical => point)
      (starts := actual.first) (finishes := actual.last) parts))
    (cellsOriginal : cells = Primitive.wordCells (point := fun point : Canonical => point)
      (starts := actual.first) (finishes := actual.last) parts actual.positions)
    (cellFold : Sum.ObservedFold (fun cell => (cellObservations cell).output)
      (fun cell => (cellObservations cell).geometric) cells)
    (canonical : Source parameter) (periodProgram : CertifiedProgram.Program periodOperations)
    (periodOriginal : periodProgram = canonical.periodProgram)
    (periodView : CoherentNamed × GeometricApproximation)
    (periodOutput : periodView.1 = RefinementProgram.outputSum canonical.word)
    (periodGeometric : periodView.2 = RefinementProgram.geometricSum canonical.word)
    (initial : Endpoint.Observation canonical periodView scan.traversal.initial.direction)
    (terminal : Endpoint.Observation canonical periodView scan.traversal.terminal.direction)
    (initialCompared : NamedEquivalent initial.fold.1.name (PeriodMatrix.geometricNamed initial.fold.2).name)
    (terminalCompared : NamedEquivalent terminal.fold.1.name (PeriodMatrix.geometricNamed terminal.fold.2).name)
    (periodCompared : NamedEquivalent periodView.1.name (PeriodMatrix.geometricNamed periodView.2).name)
    (commonRanges : Option (∀ leaf, SlopeRange parameter (actual.pairedIntervals leaf 0)
      (pivots leaf 0) (transverses leaf 0))) :
    Endpoint.Reading whole.output initial.fold.1 terminal.fold.1 periodView.1 scan.traversal.crossings := by
  have first : interval.lower = start := (congrArg Interval.Bounds.lower coverInterval).symm.trans
    (coverScan.start_eq.trans root.edge_start)
  have last : interval.upper = stop := (congrArg Interval.Bounds.upper coverInterval).symm.trans
    (coverScan.stop_eq.trans root.edge_stop)
  have aligned : scan.interval = interval := by
    apply (Interval.Bounds.mk.injEq _ _ _ _ _ _).mpr
    exact ⟨(scan.start_eq.trans root.edge_start).trans first.symm,
      (scan.stop_eq.trans root.edge_stop).trans last.symm⟩
  have leafWithin (leaf : Fin leaves.length) : (physical leaf).Within interval.lower interval.upper := by
    have member : leaves[leaf.val]'leaf.isLt ∈ cover.leaves :=
      Eq.mp (congrArg (fun entries => leaves[leaf.val]'leaf.isLt ∈ entries) bank.leaves_original)
        (List.getElem_mem leaf.isLt)
    have bound := cover.leaves_bounds _ member
    rewrite [bank.physical_original leaf]
    exact ⟨bound.1, (leaves[leaf.val]'leaf.isLt).1.valid, bound.2⟩
  have leafDomain (leaf : Fin leaves.length) (time : Rational)
      (inside : (leaves[leaf.val]'leaf.isLt).1.Contains time) : curve.denominatorAt time ≠ 0 := by
    have original := leafWithin leaf
    rewrite [bank.physical_original leaf] at original
    have insideCover : interval.Contains time := ⟨original.1.trans inside.1, inside.2.trans original.2.2⟩
    exact defined time (Eq.mpr (congrArg (fun span : Interval.Bounds => span.Contains time) aligned) insideCover)
  have leafDefined (leaf : Fin leaves.length) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
      curve.denominatorAt ((physical leaf).start + ((physical leaf).finish - (physical leaf).start) * time) ≠ 0 := by
    have inside := (leafWithin leaf).sourceParameter_bounds time lower upper
    apply leafDomain leaf _
    rewrite [bank.physical_original leaf] at inside
    rewrite [bank.physical_original leaf]
    exact inside
  let sourceCompared := bank.output_equivalent_ofObservedFold rootPartials rootPartialsOriginal rawOriginal
    first last proper leafDefined positive source sourceAdmitted whole observations positions
    (positionsOriginal.trans actual.positions_original) leafFold reciprocal reciprocalOriginal normalized occurrences
    inventory normalizedOriginal word wordOriginal
  let pairedComparisons := DependentVector.ofFn fun leaf : Fin leaves.length =>
    let pairPrograms : Fin 2 → RefinementProgram :=
      Fin.cases (bank.sources.get leaf).program (fun _ => chordPrograms leaf)
    let admitted : ∀ side, (pairPrograms side).Admits
        ((actual.pairedPreparations leaf side).turningCoefficient parameter) :=
      Fin.cases (actual.source_admitted rootPartials rootPartialsOriginal rawOriginal leafDefined positive leaf)
        (fun _ => chordAdmitted leaf)
    let floors : Fin 2 → Rational := Fin.cases (actual.cell leaf).pivotCertificate.squaredFloor
      (fun _ => actual.minima leaf)
    match commonRanges with
    | none =>
        quadratic_segment_output_equivalent_ofObservationCaches parameter positive (actual.pairedCurves leaf)
          (actual.pairedIntervals leaf) (actual.pairedPreparations leaf) (actual.cell leaf).axis
          (partials leaf) (partialsOriginal leaf) (pivots leaf) (transverses leaf) (pivotDerivatives leaf)
          (transverseDerivatives leaf) (pivotsOriginal leaf) (transversesOriginal leaf)
          (pivotDerivativesOriginal leaf) (transverseDerivativesOriginal leaf)
          (radii leaf) (factors leaf) (factorsOriginal leaf) (actual.cell leaf) rfl
          (actual.first leaf) (actual.last leaf) (actual.first_point leaf) (actual.last_point leaf)
          (leafDomain leaf) (actual.curves_original leaf) rfl (values leaf) floors rfl (actual.minima_source leaf)
          (radiiOriginal leaf) pairPrograms admitted (common leaf) (commonAdmitted leaf)
          (observations leaf) (chordObservations leaf)
    | some ranges =>
        let range := ranges leaf
        quadratic_segment_output_equivalent_ofSourceRange parameter positive (actual.pairedCurves leaf)
          (actual.pairedIntervals leaf) (actual.pairedPreparations leaf) (actual.cell leaf).axis
          (partials leaf) (partialsOriginal leaf) (pivots leaf) (transverses leaf) (pivotDerivatives leaf)
          (transverseDerivatives leaf) (pivotsOriginal leaf) (transversesOriginal leaf)
          (pivotDerivativesOriginal leaf) (transverseDerivativesOriginal leaf)
          range.radius range.factor range.factor_original (actual.cell leaf) rfl
          (actual.first leaf) (actual.last leaf) (actual.first_point leaf) (actual.last_point leaf)
          (leafDomain leaf) (actual.curves_original leaf) rfl (values leaf) floors rfl (actual.minima_source leaf)
          range.positive range.bounds pairPrograms admitted range.program range.admitted
          (observations leaf) (chordObservations leaf)
  let leafPrograms := fun leaf => (bank.sources.get leaf).program
  have leafOriginal := RefinementProgram.observedFold_output leafPrograms observations positions leafFold
  have chordOriginal := RefinementProgram.observedFold_output chordPrograms chordObservations positions chordFold
  let chordCompared := RefinementProgram.outputSum_map_compare_ofObservations leafPrograms chordPrograms
    (fun leaf => (observations leaf).output) (fun leaf => (chordObservations leaf).output)
    (fun leaf => (observations leaf).output_original) (fun leaf => (chordObservations leaf).output_original)
    (fun leaf => pairedComparisons.get leaf) positions leafFold.1 chordFold.1 leafOriginal chordOriginal
  have chordOutputs := RefinementProgram.outputSum_map_compare_ofObservations_original leafPrograms chordPrograms
    (fun leaf => (observations leaf).output) (fun leaf => (chordObservations leaf).output)
    (fun leaf => (observations leaf).output_original) (fun leaf => (chordObservations leaf).output_original)
    (fun leaf => pairedComparisons.get leaf) positions leafFold.1 chordFold.1 leafOriginal chordOriginal
  let cellProgram (cell : Primitive.CellOccurrence (point := fun point : Canonical => point)
      (starts := actual.first) (finishes := actual.last) parts) := (programs.get cell.1) cell.2
  let cellRows (leaf : Fin leaves.length) := List.ofFn fun cell : Fin (parts.get leaf).count =>
    (⟨leaf, cell⟩ : Primitive.CellOccurrence (point := fun point : Canonical => point)
      (starts := actual.first) (finishes := actual.last) parts)
  let rowComparisons := DependentVector.ofFn fun leaf : Fin leaves.length => by
    have admitted (cell : Fin (parts.get leaf).count) : ((programs.get leaf) cell).Admits
        ((((CellPrograms.Tables.physicals radial tables).get leaf).get cell).turningCoefficient parameter) :=
      Eq.mpr (congrArg (fun program : RefinementProgram => program.Admits
        ((((CellPrograms.Tables.physicals radial tables).get leaf).get cell).turningCoefficient parameter))
        (congrArg (fun entries : VectorData RefinementProgram (parts.get leaf).count => entries cell)
          (programsOriginal leaf))) (CellPrograms.Tables.programs_admitted radial tables leaf cell)
    have mapped : (List.ofFn fun cell : Fin (parts.get leaf).count => cell).map (programs.get leaf) = rowWords leaf :=
      (map_ofFn (function := fun cell : Fin (parts.get leaf).count => cell)
        (transform := programs.get leaf)).trans (rowWordsOriginal leaf).symm
    exact (actual.preparations.get leaf).partition_output_equivalent_ofObservedFold parameter (parts.get leaf)
      (cellAt (parts.get leaf)) (fun _ => rfl) ((CellPrograms.Tables.physicals radial tables).get leaf)
      (chordPrograms leaf) (chordAdmitted leaf) (programs.get leaf) admitted
      (List.ofFn fun cell : Fin (parts.get leaf).count => cell) (rowWords leaf) mapped (rowWordsOriginal leaf)
      (chordObservations leaf) (fun cell => cellObservations ⟨leaf, cell⟩) (rowFolds leaf)
  have rowOriginal (leaf : Fin leaves.length) :
      (rowFolds leaf).1 = RefinementProgram.outputSum ((cellRows leaf).map cellProgram) := by
    have kept := RefinementProgram.observedFold_output (programs.get leaf)
      (fun cell => cellObservations ⟨leaf, cell⟩)
      (List.ofFn fun cell : Fin (parts.get leaf).count => cell) (rowFolds leaf)
    have mapped : (List.ofFn fun cell : Fin (parts.get leaf).count => cell).map (programs.get leaf) =
        (cellRows leaf).map cellProgram :=
      (map_ofFn (function := fun cell : Fin (parts.get leaf).count => cell) (transform := programs.get leaf)).trans
        (map_ofFn (function := fun cell : Fin (parts.get leaf).count =>
          (⟨leaf, cell⟩ : Primitive.CellOccurrence (point := fun point : Canonical => point)
            (starts := actual.first) (finishes := actual.last) parts)) (transform := cellProgram)).symm
    exact kept.trans (congrArg RefinementProgram.outputSum mapped)
  have cellsMapped : cells = positions.flatMap cellRows :=
    cellsOriginal.trans ((congrArg (Primitive.wordCells (point := fun point : Canonical => point)
      (starts := actual.first) (finishes := actual.last) parts) positionsOriginal.symm).trans
        (Primitive.wordCells_eq (point := fun point : Canonical => point)
          (starts := actual.first) (finishes := actual.last) parts positions))
  have cellsOutput := (RefinementProgram.observedFold_output cellProgram cellObservations cells cellFold).trans
    (congrArg (fun entries => RefinementProgram.outputSum (entries.map cellProgram)) cellsMapped)
  let flattened := RefinementProgram.outputSum_flatMap_compare_ofObservations chordPrograms cellRows cellProgram
    (fun leaf => (chordObservations leaf).output) (fun cell => (cellObservations cell).output)
    (fun leaf => (chordObservations leaf).output_original) (fun cell => (cellObservations cell).output_original)
    (fun leaf => (rowFolds leaf).1) rowOriginal (fun leaf => rowComparisons.get leaf) positions
    chordFold.1 cellFold.1 chordOriginal cellsOutput
  have flatOutputs := RefinementProgram.outputSum_flatMap_compare_ofObservations_original
    chordPrograms cellRows cellProgram (fun leaf => (chordObservations leaf).output)
    (fun cell => (cellObservations cell).output) (fun leaf => (chordObservations leaf).output_original)
    (fun cell => (cellObservations cell).output_original) (fun leaf => (rowFolds leaf).1) rowOriginal
    (fun leaf => rowComparisons.get leaf) positions chordFold.1 cellFold.1 chordOriginal cellsOutput
  let sourceCells := sourceCompared.trans
    ((chordCompared.onOutputs leafFold.1 chordFold.1 chordOutputs.1 chordOutputs.2).trans
      (flattened.onOutputs chordFold.1 cellFold.1 flatOutputs.1 flatOutputs.2))
  exact sourceCells.trans (actual.reading_ofObservations coverScan coverInterval coverOriginal scan defined
    parts radial tables programs programsOriginal cells cellsOriginal cellObservations cellFold canonical
    periodProgram periodOriginal periodView periodOutput periodGeometric initial terminal
    initialCompared terminalCompared periodCompared)

/-- Genuine source, chord and cell observations give the original whole programme its independently scanned reading.

The retained cover derives the source chain and denominator restrictions.
Actual paired derivative and quotient caches pay each physical-leaf/chord
comparison; the original radial tables pay each chord/cell comparison.
Existing ordered-fold constructors adopt all saved wholes. The same
canonical endpoint and period observations supply both open anchors at
the original scanner's computed signed count. No source comparison,
per-entry reading, prescribed count or period identity is an input.
-/
@[noinline] def admitted_reading_ofObservations
    {curve : RationalCurve} {start stop parameter : Rational} {root : Prepared curve start stop}
    {interval : Interval.Bounds} {cover : Path.Cover root.edge interval}
    {leaves : List (Path.Cover.Leaf root.edge)} {physical : Fin leaves.length → Partition.Interval}
    {raw : RationalPolynomial} {floor upper numeratorFactor : Rational}
    {bank : CoverSources root interval cover leaves physical raw floor upper numeratorFactor}
    (actual : Chords bank parameter) (positive : 0 < parameter)
    (coverScan : Comparison root.edge parameter) (coverInterval : coverScan.interval = interval)
    (coverOriginal : cover = Eq.ndrec (motive := fun span => Path.Cover root.edge span)
      coverScan.traversal.cover coverInterval)
    (scan : Comparison root.edge parameter)
    (defined : ∀ time, scan.interval.Contains time → curve.denominatorAt time ≠ 0)
    (proper : start < stop)
    (rootPartials : VectorData CoordinatePolynomial 2) (rootPartialsOriginal : rootPartials = root.edge.derivatives)
    (rawOriginal : raw = root.turningExpression rootPartials parameter)
    (source : RefinementProgram) (sourceAdmitted : source.Admits (root.turningCoefficient parameter))
    (whole : source.Observation) (observations : ∀ leaf, (bank.sources.get leaf).program.Observation)
    (chordPrograms : Fin leaves.length → RefinementProgram)
    (chordAdmitted : ∀ leaf, (chordPrograms leaf).Admits
      ((actual.preparations.get leaf).turningCoefficient parameter))
    (chordObservations : ∀ leaf, (chordPrograms leaf).Observation)
    (partials : Fin leaves.length → Fin 2 → VectorData CoordinatePolynomial 2)
    (partialsOriginal : ∀ leaf side, partials leaf side = (actual.pairedPreparations leaf side).edge.derivatives)
    (pivots transverses pivotDerivatives transverseDerivatives : Fin leaves.length → Fin 2 → CoordinatePolynomial)
    (pivotsOriginal : ∀ leaf side, pivots leaf side = if (actual.cell leaf).axis then
      (actual.pairedPreparations leaf side).edge.imagPart else (actual.pairedPreparations leaf side).edge.realPart)
    (transversesOriginal : ∀ leaf side, transverses leaf side = if (actual.cell leaf).axis then
      DensePolynomial.scale (-1 / parameter) (actual.pairedPreparations leaf side).edge.realPart else
        (actual.pairedPreparations leaf side).edge.imagPart)
    (pivotDerivativesOriginal : ∀ leaf side,
      pivotDerivatives leaf side = Dense.Derivative.derivative (pivots leaf side))
    (transverseDerivativesOriginal : ∀ leaf side,
      transverseDerivatives leaf side = Dense.Derivative.derivative (transverses leaf side))
    (values : ∀ leaf side, Quotient.Values (transverses leaf side) (pivots leaf side)
      (transverseDerivatives leaf side) (pivotDerivatives leaf side) (actual.pairedIntervals leaf side))
    (radii factors : Fin leaves.length → Rational)
    (radiiOriginal : ∀ leaf, radii leaf =
      (values leaf 0).numeratorBounds.value / (actual.cell leaf).pivotCertificate.squaredFloor + 1)
    (factorsOriginal : ∀ leaf, factors leaf = 1 / (2 * radii leaf))
    (common : Fin leaves.length → RefinementProgram)
    (commonAdmitted : ∀ leaf, (common leaf).Admits (fun time =>
      (⟨2 * radii leaf / (1 + parameter * (-radii leaf + 2 * radii leaf * time) ^ 2), 0⟩ : Canonical)))
    (positions : List (Fin leaves.length)) (positionsOriginal : positions = actual.positions)
    (leafFold : Sum.ObservedFold (fun leaf => (observations leaf).output)
      (fun leaf => (observations leaf).geometric) positions)
    (chordFold : Sum.ObservedFold (fun leaf => (chordObservations leaf).output)
      (fun leaf => (chordObservations leaf).geometric) positions)
    (reciprocal : Rational) (reciprocalOriginal : reciprocal = (stop - start)⁻¹)
    (normalized : List Partition.Interval) (occurrences : Fin normalized.length → Fin leaves.length)
    (inventory : positions = List.ofFn occurrences)
    (normalizedOriginal : ∀ leaf : Fin normalized.length, normalized[leaf.val]'leaf.isLt =
      Partition.Affine.normalize ⟨start, stop⟩ reciprocal reciprocalOriginal (physical (occurrences leaf)))
    (word : List RefinementProgram)
    (wordOriginal : word = positions.map (fun leaf => (bank.sources.get leaf).program))
    (parts : DependentVector fun leaf : Fin leaves.length =>
      AxisPartition 0 1 (cuts (actual.first leaf) (actual.last leaf)))
    (radial : DependentVector fun leaf : Fin leaves.length =>
      CellPrograms (actual.curves leaf) (actual.first leaf) (actual.last leaf) parameter (parts.get leaf))
    (tables : CellPrograms.Tables radial)
    (programs : DependentVector fun leaf : Fin leaves.length => VectorData RefinementProgram (parts.get leaf).count)
    (programsOriginal : ∀ leaf, programs.get leaf = (CellPrograms.Tables.programs radial tables).get leaf)
    (cellObservations : ∀ cell : Primitive.CellOccurrence (point := fun point : Canonical => point)
      (starts := actual.first) (finishes := actual.last) parts, ((programs.get cell.1) cell.2).Observation)
    (rowWords : Fin leaves.length → List RefinementProgram)
    (rowWordsOriginal : ∀ leaf, rowWords leaf = List.ofFn (programs.get leaf))
    (rowFolds : ∀ leaf, Sum.ObservedFold (fun cell => (cellObservations ⟨leaf, cell⟩).output)
      (fun cell => (cellObservations ⟨leaf, cell⟩).geometric)
      (List.ofFn fun cell : Fin (parts.get leaf).count => cell))
    (cells : List (Primitive.CellOccurrence (point := fun point : Canonical => point)
      (starts := actual.first) (finishes := actual.last) parts))
    (cellsOriginal : cells = Primitive.wordCells (point := fun point : Canonical => point)
      (starts := actual.first) (finishes := actual.last) parts actual.positions)
    (cellFold : Sum.ObservedFold (fun cell => (cellObservations cell).output)
      (fun cell => (cellObservations cell).geometric) cells)
    (canonical : Source parameter) (periodProgram : CertifiedProgram.Program periodOperations)
    (periodOriginal : periodProgram = canonical.periodProgram)
    (periodView : CoherentNamed × GeometricApproximation)
    (periodOutput : periodView.1 = RefinementProgram.outputSum canonical.word)
    (periodGeometric : periodView.2 = RefinementProgram.geometricSum canonical.word)
    (initial : Endpoint.Observation canonical periodView scan.traversal.initial.direction)
    (terminal : Endpoint.Observation canonical periodView scan.traversal.terminal.direction)
    (initialCompared : NamedEquivalent initial.fold.1.name (PeriodMatrix.geometricNamed initial.fold.2).name)
    (terminalCompared : NamedEquivalent terminal.fold.1.name (PeriodMatrix.geometricNamed terminal.fold.2).name)
    (periodCompared : NamedEquivalent periodView.1.name (PeriodMatrix.geometricNamed periodView.2).name) :
    Endpoint.Reading whole.output initial.fold.1 terminal.fold.1 periodView.1 scan.traversal.crossings :=
  admitted_reading_ofObservationsWithRanges actual positive coverScan coverInterval coverOriginal scan defined proper
    rootPartials rootPartialsOriginal rawOriginal source sourceAdmitted whole observations chordPrograms chordAdmitted
    chordObservations partials partialsOriginal pivots transverses pivotDerivatives transverseDerivatives pivotsOriginal
    transversesOriginal pivotDerivativesOriginal transverseDerivativesOriginal values radii factors radiiOriginal
    factorsOriginal common commonAdmitted positions positionsOriginal leafFold chordFold reciprocal reciprocalOriginal
    normalized occurrences inventory normalizedOriginal word wordOriginal parts radial tables programs programsOriginal
    cellObservations rowWords rowWordsOriginal rowFolds cells cellsOriginal cellFold canonical periodProgram
    periodOriginal periodView periodOutput periodGeometric initial terminal initialCompared terminalCompared
    periodCompared none

/-- Actual admitted source and cover caches interpret the original whole output in its same retained period.

The original physical open reading is derived by the canonical endpoint
engine. Supplied complete endpoint and turn observations retain their
literal cache equations and paid quotients; genuine quarter composition
and the independent scanner then normalize the same output. No source,
normalized quotient, integer count or output relation is an input.
-/
@[noinline] def admitted_turn_ofObservations
    {curve : RationalCurve} {start stop parameter : Rational} {root : Prepared curve start stop}
    {interval : Interval.Bounds} {cover : Path.Cover root.edge interval}
    {leaves : List (Path.Cover.Leaf root.edge)} {physical : Fin leaves.length → Partition.Interval}
    {raw : RationalPolynomial} {floor upper numeratorFactor : Rational}
    {bank : CoverSources root interval cover leaves physical raw floor upper numeratorFactor}
    (actual : Chords bank parameter) (positive : 0 < parameter)
    (coverScan : Comparison root.edge parameter) (coverInterval : coverScan.interval = interval)
    (coverOriginal : cover = Eq.ndrec (motive := fun span => Path.Cover root.edge span)
      coverScan.traversal.cover coverInterval)
    (scan : Comparison root.edge parameter)
    (defined : ∀ time, scan.interval.Contains time → curve.denominatorAt time ≠ 0)
    (proper : start < stop)
    (rootPartials : VectorData CoordinatePolynomial 2) (rootPartialsOriginal : rootPartials = root.edge.derivatives)
    (rawOriginal : raw = root.turningExpression rootPartials parameter)
    (source : RefinementProgram) (sourceAdmitted : source.Admits (root.turningCoefficient parameter))
    (whole : source.Observation) (observations : ∀ leaf, (bank.sources.get leaf).program.Observation)
    (chordPrograms : Fin leaves.length → RefinementProgram)
    (chordAdmitted : ∀ leaf, (chordPrograms leaf).Admits
      ((actual.preparations.get leaf).turningCoefficient parameter))
    (chordObservations : ∀ leaf, (chordPrograms leaf).Observation)
    (partials : Fin leaves.length → Fin 2 → VectorData CoordinatePolynomial 2)
    (partialsOriginal : ∀ leaf side, partials leaf side = (actual.pairedPreparations leaf side).edge.derivatives)
    (pivots transverses pivotDerivatives transverseDerivatives : Fin leaves.length → Fin 2 → CoordinatePolynomial)
    (pivotsOriginal : ∀ leaf side, pivots leaf side = if (actual.cell leaf).axis then
      (actual.pairedPreparations leaf side).edge.imagPart else (actual.pairedPreparations leaf side).edge.realPart)
    (transversesOriginal : ∀ leaf side, transverses leaf side = if (actual.cell leaf).axis then
      DensePolynomial.scale (-1 / parameter) (actual.pairedPreparations leaf side).edge.realPart else
        (actual.pairedPreparations leaf side).edge.imagPart)
    (pivotDerivativesOriginal : ∀ leaf side,
      pivotDerivatives leaf side = Dense.Derivative.derivative (pivots leaf side))
    (transverseDerivativesOriginal : ∀ leaf side,
      transverseDerivatives leaf side = Dense.Derivative.derivative (transverses leaf side))
    (values : ∀ leaf side, Quotient.Values (transverses leaf side) (pivots leaf side)
      (transverseDerivatives leaf side) (pivotDerivatives leaf side) (actual.pairedIntervals leaf side))
    (radii factors : Fin leaves.length → Rational)
    (radiiOriginal : ∀ leaf, radii leaf =
      (values leaf 0).numeratorBounds.value / (actual.cell leaf).pivotCertificate.squaredFloor + 1)
    (factorsOriginal : ∀ leaf, factors leaf = 1 / (2 * radii leaf))
    (common : Fin leaves.length → RefinementProgram)
    (commonAdmitted : ∀ leaf, (common leaf).Admits (fun time =>
      (⟨2 * radii leaf / (1 + parameter * (-radii leaf + 2 * radii leaf * time) ^ 2), 0⟩ : Canonical)))
    (positions : List (Fin leaves.length)) (positionsOriginal : positions = actual.positions)
    (leafFold : Sum.ObservedFold (fun leaf => (observations leaf).output)
      (fun leaf => (observations leaf).geometric) positions)
    (chordFold : Sum.ObservedFold (fun leaf => (chordObservations leaf).output)
      (fun leaf => (chordObservations leaf).geometric) positions)
    (reciprocal : Rational) (reciprocalOriginal : reciprocal = (stop - start)⁻¹)
    (normalized : List Partition.Interval) (occurrences : Fin normalized.length → Fin leaves.length)
    (inventory : positions = List.ofFn occurrences)
    (normalizedOriginal : ∀ leaf : Fin normalized.length, normalized[leaf.val]'leaf.isLt =
      Partition.Affine.normalize ⟨start, stop⟩ reciprocal reciprocalOriginal (physical (occurrences leaf)))
    (word : List RefinementProgram)
    (wordOriginal : word = positions.map (fun leaf => (bank.sources.get leaf).program))
    (parts : DependentVector fun leaf : Fin leaves.length =>
      AxisPartition 0 1 (cuts (actual.first leaf) (actual.last leaf)))
    (radial : DependentVector fun leaf : Fin leaves.length =>
      CellPrograms (actual.curves leaf) (actual.first leaf) (actual.last leaf) parameter (parts.get leaf))
    (tables : CellPrograms.Tables radial)
    (programs : DependentVector fun leaf : Fin leaves.length => VectorData RefinementProgram (parts.get leaf).count)
    (programsOriginal : ∀ leaf, programs.get leaf = (CellPrograms.Tables.programs radial tables).get leaf)
    (cellObservations : ∀ cell : Primitive.CellOccurrence (point := fun point : Canonical => point)
      (starts := actual.first) (finishes := actual.last) parts, ((programs.get cell.1) cell.2).Observation)
    (rowWords : Fin leaves.length → List RefinementProgram)
    (rowWordsOriginal : ∀ leaf, rowWords leaf = List.ofFn (programs.get leaf))
    (rowFolds : ∀ leaf, Sum.ObservedFold (fun cell => (cellObservations ⟨leaf, cell⟩).output)
      (fun cell => (cellObservations ⟨leaf, cell⟩).geometric)
      (List.ofFn fun cell : Fin (parts.get leaf).count => cell))
    (cells : List (Primitive.CellOccurrence (point := fun point : Canonical => point)
      (starts := actual.first) (finishes := actual.last) parts))
    (cellsOriginal : cells = Primitive.wordCells (point := fun point : Canonical => point)
      (starts := actual.first) (finishes := actual.last) parts actual.positions)
    (cellFold : Sum.ObservedFold (fun cell => (cellObservations cell).output)
      (fun cell => (cellObservations cell).geometric) cells)
    (canonical : Source parameter) (periodProgram : CertifiedProgram.Program periodOperations)
    (periodOriginal : periodProgram = canonical.periodProgram)
    (periodView : CoherentNamed × GeometricApproximation)
    (periodOutput : periodView.1 = RefinementProgram.outputSum canonical.word)
    (periodGeometric : periodView.2 = RefinementProgram.geometricSum canonical.word)
    (initial : Endpoint.Observation canonical periodView scan.traversal.initial.direction)
    (terminal : Endpoint.Observation canonical periodView scan.traversal.terminal.direction)
    (initialCompared : NamedEquivalent initial.fold.1.name (PeriodMatrix.geometricNamed initial.fold.2).name)
    (terminalCompared : NamedEquivalent terminal.fold.1.name (PeriodMatrix.geometricNamed terminal.fold.2).name)
    (periodCompared : NamedEquivalent periodView.1.name (PeriodMatrix.geometricNamed periodView.2).name)
    {originalWord : List RefinementProgram}
    (comparison : RefinementProgram.OutputSumComparison originalWord canonical.word)
    (outputs : VectorData CoherentNamed 4) (denominator : Division.Prepared comparison.first)
    (first : TurnObservation canonical (Lifted.positiveTurn canonical.positive scan.traversal.initial.direction)
      comparison outputs periodView denominator)
    (motion : TurnObservation canonical scan.traversal.turn comparison outputs periodView denominator)
    (product : TurnObservation canonical
      (Lifted.compose (Lifted.positiveTurn canonical.positive scan.traversal.initial.direction) scan.traversal.turn)
      comparison outputs periodView denominator)
    (quotient : Division.Prepared.Quotient whole.output comparison.first)
    (initialOriginal : first.endpoint = initial.fold) (terminalOriginal : product.endpoint = terminal.fold)
    (form : Gram Rational) (diagonal : form.matrix = ⟨1, 0, 0, parameter⟩)
    (quarters : DependentVector fun entry : Quadrant =>
      Path.Winding.Comparison (canonical.preparations.get entry).edge parameter) :
    NamedEquivalent whole.output.name (CoherentNamed.mul periodView.1 motion.reading).name := by
  let reading := admitted_reading_ofObservations
    actual positive coverScan coverInterval coverOriginal
    scan defined proper rootPartials rootPartialsOriginal
    rawOriginal source sourceAdmitted whole observations
    chordPrograms chordAdmitted chordObservations partials partialsOriginal
    pivots transverses pivotDerivatives transverseDerivatives pivotsOriginal
    transversesOriginal pivotDerivativesOriginal transverseDerivativesOriginal values radii
    factors radiiOriginal factorsOriginal common commonAdmitted
    positions positionsOriginal leafFold chordFold reciprocal
    reciprocalOriginal normalized occurrences inventory normalizedOriginal
    word wordOriginal parts radial tables
    programs programsOriginal cellObservations rowWords rowWordsOriginal
    rowFolds cells cellsOriginal cellFold canonical
    periodProgram periodOriginal periodView periodOutput periodGeometric
    initial terminal initialCompared terminalCompared periodCompared
  have adopted : Endpoint.Reading whole.output first.endpoint.1 product.endpoint.1 periodView.1
      scan.traversal.crossings :=
    Eq.mpr (congrArg₂ (fun before after : CoherentNamed × GeometricApproximation =>
      Endpoint.Reading whole.output before.1 after.1 periodView.1 scan.traversal.crossings)
      initialOriginal terminalOriginal) reading
  exact TurnObservation.physical_reading scan first motion product source whole quotient adopted
    form diagonal quarters periodProgram periodOriginal

/-- Genuine admitted exterior caches give the literal half-minus-exterior head its original metric corner meaning.

The original programme Reading is derived from the retained cover, chord
and cell Observations. Actual framed affine geometry fixes the complete
exterior complement; genuine canonical half/full observations and the
original twice-half controller retain the same physical units. The corner
meaning and its signed coefficient are derived from those original caches.
-/
@[noinline] def admitted_corner_ofObservations
    {curve : RationalCurve} {start stop parameter : Rational} {root : Prepared curve start stop}
    {interval : Interval.Bounds} {cover : Path.Cover root.edge interval}
    {leaves : List (Path.Cover.Leaf root.edge)} {physical : Fin leaves.length → Partition.Interval}
    {raw : RationalPolynomial} {floor upper numeratorFactor : Rational}
    {bank : CoverSources root interval cover leaves physical raw floor upper numeratorFactor}
    (actual : Chords bank parameter) (positive : 0 < parameter)
    (coverScan : Comparison root.edge parameter) (coverInterval : coverScan.interval = interval)
    (coverOriginal : cover = Eq.ndrec (motive := fun span => Path.Cover root.edge span)
      coverScan.traversal.cover coverInterval)
    (scan : Comparison root.edge parameter)
    (defined : ∀ time, scan.interval.Contains time → curve.denominatorAt time ≠ 0)
    (proper : start < stop)
    (rootPartials : VectorData CoordinatePolynomial 2) (rootPartialsOriginal : rootPartials = root.edge.derivatives)
    (rawOriginal : raw = root.turningExpression rootPartials parameter)
    (source : RefinementProgram) (sourceAdmitted : source.Admits (root.turningCoefficient parameter))
    (whole : source.Observation) (observations : ∀ leaf, (bank.sources.get leaf).program.Observation)
    (chordPrograms : Fin leaves.length → RefinementProgram)
    (chordAdmitted : ∀ leaf, (chordPrograms leaf).Admits
      ((actual.preparations.get leaf).turningCoefficient parameter))
    (chordObservations : ∀ leaf, (chordPrograms leaf).Observation)
    (partials : Fin leaves.length → Fin 2 → VectorData CoordinatePolynomial 2)
    (partialsOriginal : ∀ leaf side, partials leaf side = (actual.pairedPreparations leaf side).edge.derivatives)
    (pivots transverses pivotDerivatives transverseDerivatives : Fin leaves.length → Fin 2 → CoordinatePolynomial)
    (pivotsOriginal : ∀ leaf side, pivots leaf side = if (actual.cell leaf).axis then
      (actual.pairedPreparations leaf side).edge.imagPart else (actual.pairedPreparations leaf side).edge.realPart)
    (transversesOriginal : ∀ leaf side, transverses leaf side = if (actual.cell leaf).axis then
      DensePolynomial.scale (-1 / parameter) (actual.pairedPreparations leaf side).edge.realPart else
        (actual.pairedPreparations leaf side).edge.imagPart)
    (pivotDerivativesOriginal : ∀ leaf side,
      pivotDerivatives leaf side = Dense.Derivative.derivative (pivots leaf side))
    (transverseDerivativesOriginal : ∀ leaf side,
      transverseDerivatives leaf side = Dense.Derivative.derivative (transverses leaf side))
    (values : ∀ leaf side, Quotient.Values (transverses leaf side) (pivots leaf side)
      (transverseDerivatives leaf side) (pivotDerivatives leaf side) (actual.pairedIntervals leaf side))
    (radii factors : Fin leaves.length → Rational)
    (radiiOriginal : ∀ leaf, radii leaf =
      (values leaf 0).numeratorBounds.value / (actual.cell leaf).pivotCertificate.squaredFloor + 1)
    (factorsOriginal : ∀ leaf, factors leaf = 1 / (2 * radii leaf))
    (common : Fin leaves.length → RefinementProgram)
    (commonAdmitted : ∀ leaf, (common leaf).Admits (fun time =>
      (⟨2 * radii leaf / (1 + parameter * (-radii leaf + 2 * radii leaf * time) ^ 2), 0⟩ : Canonical)))
    (positions : List (Fin leaves.length)) (positionsOriginal : positions = actual.positions)
    (leafFold : Sum.ObservedFold (fun leaf => (observations leaf).output)
      (fun leaf => (observations leaf).geometric) positions)
    (chordFold : Sum.ObservedFold (fun leaf => (chordObservations leaf).output)
      (fun leaf => (chordObservations leaf).geometric) positions)
    (reciprocal : Rational) (reciprocalOriginal : reciprocal = (stop - start)⁻¹)
    (normalized : List Partition.Interval) (occurrences : Fin normalized.length → Fin leaves.length)
    (inventory : positions = List.ofFn occurrences)
    (normalizedOriginal : ∀ leaf : Fin normalized.length, normalized[leaf.val]'leaf.isLt =
      Partition.Affine.normalize ⟨start, stop⟩ reciprocal reciprocalOriginal (physical (occurrences leaf)))
    (word : List RefinementProgram)
    (wordOriginal : word = positions.map (fun leaf => (bank.sources.get leaf).program))
    (parts : DependentVector fun leaf : Fin leaves.length =>
      AxisPartition 0 1 (cuts (actual.first leaf) (actual.last leaf)))
    (radial : DependentVector fun leaf : Fin leaves.length =>
      CellPrograms (actual.curves leaf) (actual.first leaf) (actual.last leaf) parameter (parts.get leaf))
    (tables : CellPrograms.Tables radial)
    (programs : DependentVector fun leaf : Fin leaves.length => VectorData RefinementProgram (parts.get leaf).count)
    (programsOriginal : ∀ leaf, programs.get leaf = (CellPrograms.Tables.programs radial tables).get leaf)
    (cellObservations : ∀ cell : Primitive.CellOccurrence (point := fun point : Canonical => point)
      (starts := actual.first) (finishes := actual.last) parts, ((programs.get cell.1) cell.2).Observation)
    (rowWords : Fin leaves.length → List RefinementProgram)
    (rowWordsOriginal : ∀ leaf, rowWords leaf = List.ofFn (programs.get leaf))
    (rowFolds : ∀ leaf, Sum.ObservedFold (fun cell => (cellObservations ⟨leaf, cell⟩).output)
      (fun cell => (cellObservations ⟨leaf, cell⟩).geometric)
      (List.ofFn fun cell : Fin (parts.get leaf).count => cell))
    (cells : List (Primitive.CellOccurrence (point := fun point : Canonical => point)
      (starts := actual.first) (finishes := actual.last) parts))
    (cellsOriginal : cells = Primitive.wordCells (point := fun point : Canonical => point)
      (starts := actual.first) (finishes := actual.last) parts actual.positions)
    (cellFold : Sum.ObservedFold (fun cell => (cellObservations cell).output)
      (fun cell => (cellObservations cell).geometric) cells)
    (canonical : Source parameter) (periodProgram : CertifiedProgram.Program periodOperations)
    (periodOriginal : periodProgram = canonical.periodProgram)
    (periodView : CoherentNamed × GeometricApproximation)
    (periodOutput : periodView.1 = RefinementProgram.outputSum canonical.word)
    (periodGeometric : periodView.2 = RefinementProgram.geometricSum canonical.word)
    (initial : Endpoint.Observation canonical periodView scan.traversal.initial.direction)
    (terminal : Endpoint.Observation canonical periodView scan.traversal.terminal.direction)
    (initialCompared : NamedEquivalent initial.fold.1.name (PeriodMatrix.geometricNamed initial.fold.2).name)
    (terminalCompared : NamedEquivalent terminal.fold.1.name (PeriodMatrix.geometricNamed terminal.fold.2).name)
    (periodCompared : NamedEquivalent periodView.1.name (PeriodMatrix.geometricNamed periodView.2).name)
    {originalWord : List RefinementProgram}
    (comparison : RefinementProgram.OutputSumComparison originalWord canonical.word)
    (outputs : VectorData CoherentNamed 4) (denominator : Division.Prepared comparison.first)
    (first : TurnObservation canonical (Lifted.positiveTurn canonical.positive scan.traversal.initial.direction)
      comparison outputs periodView denominator)
    (motion : TurnObservation canonical scan.traversal.turn comparison outputs periodView denominator)
    (product : TurnObservation canonical
      (Lifted.compose (Lifted.positiveTurn canonical.positive scan.traversal.initial.direction) scan.traversal.turn)
      comparison outputs periodView denominator)
    (quotient : Division.Prepared.Quotient whole.output comparison.first)
    (initialOriginal : first.endpoint = initial.fold) (terminalOriginal : product.endpoint = terminal.fold)
    (form : Gram Rational) (diagonal : form.matrix = ⟨1, 0, 0, parameter⟩)
    (quarters : DependentVector fun entry : Quadrant =>
      Path.Winding.Comparison (canonical.preparations.get entry).edge parameter)
    {metricForm : Gram Rational} (metricPositive : metricForm.Positive)
    (sector : Sector metricForm)
    (change : Pair.ParameterMap Rational metricForm.determinant parameter) (changePositive : 0 < change.factor)
    (axis : Point Rational) (frame : Gram.Frame metricForm change axis)
    (startOriginal : root.edge.start = 0) (stopOriginal : root.edge.stop = 1)
    (framedPositions : ∀ time, scan.interval.Contains time → root.position parameter time =
      let first := transform frame.map.matrix (opposite sector.corner.right)
      let last := transform frame.map.matrix sector.corner.left
      ⟨first.x + time * (last.x - first.x), first.y + time * (last.y - first.y)⟩)
    (corner : TurnObservation canonical (Lifted.transport change changePositive canonical.positive
      (sector.lifted metricPositive)) comparison outputs periodView denominator)
    (half : TurnObservation canonical (Lifted.halfTurn canonical.positive)
      comparison outputs periodView denominator)
    (full : TurnObservation canonical (Lifted.integerTurns canonical.positive 1)
      comparison outputs periodView denominator)
    (halfUnit head : CoherentNamed)
    (twiceHalf : NamedEquivalent (CoherentNamed.add halfUnit halfUnit).name periodView.1.name)
    (headOriginal : head = Coherent.Additive.subtractName halfUnit whole.output)
    {sectorCanonical : Source metricForm.determinant} {sectorWord : List RefinementProgram}
    {sectorComparison : RefinementProgram.OutputSumComparison sectorWord sectorCanonical.word}
    {sectorOutputs : VectorData CoherentNamed 4} {sectorPeriod : CoherentNamed × GeometricApproximation}
    {sectorDenominator : Division.Prepared sectorComparison.first}
    (observed : Sector.Observation metricPositive sector sectorCanonical sectorComparison
      sectorOutputs sectorPeriod sectorDenominator)
    (parameterImages : Diamond.Source.ParameterImages change sectorCanonical)
    (parameterPrefix : Diamond.Source.ParameterImages.Prefix parameterImages observed.source.arc)
    (parameterQuarterWord : List Quadrant) (parameterQuarterWordOriginal : parameterQuarterWord = [0, 1, 2, 3])
    (parameterPrefixWord : List (Option Quadrant))
    (parameterPrefixWordOriginal : parameterPrefixWord = Endpoint.occurrences observed.source.arc.quadrant) :
    NamedEquivalent head.name (CoherentNamed.mul periodView.1 observed.source.reading).name := by
  let reading := admitted_reading_ofObservations
    actual positive coverScan coverInterval coverOriginal
    scan defined proper rootPartials rootPartialsOriginal
    rawOriginal source sourceAdmitted whole observations
    chordPrograms chordAdmitted chordObservations partials partialsOriginal
    pivots transverses pivotDerivatives transverseDerivatives pivotsOriginal
    transversesOriginal pivotDerivativesOriginal transverseDerivativesOriginal values radii
    factors radiiOriginal factorsOriginal common commonAdmitted
    positions positionsOriginal leafFold chordFold reciprocal
    reciprocalOriginal normalized occurrences inventory normalizedOriginal
    word wordOriginal parts radial tables
    programs programsOriginal cellObservations rowWords rowWordsOriginal
    rowFolds cells cellsOriginal cellFold canonical
    periodProgram periodOriginal periodView periodOutput periodGeometric
    initial terminal initialCompared terminalCompared periodCompared
  have adopted : Endpoint.Reading whole.output first.endpoint.1 product.endpoint.1 periodView.1
      scan.traversal.crossings :=
    Eq.mpr (congrArg₂ (fun before after : CoherentNamed × GeometricApproximation =>
      Endpoint.Reading whole.output before.1 after.1 periodView.1 scan.traversal.crossings)
      initialOriginal terminalOriginal) reading
  let clearing := fun time => (curve.denominatorAt time).normSq
  have clearingPositive (time : Rational) (inside : scan.interval.Contains time) : 0 < clearing time :=
    root.scale_positive time (defined time inside)
  have framedValues (time : Rational) (inside : scan.interval.Contains time) :
      Path.value root.edge parameter time =
        let first := transform frame.map.matrix (opposite sector.corner.right)
        let last := transform frame.map.matrix sector.corner.left
        Pair.scale (clearing time)
          ⟨first.x + time * (last.x - first.x), first.y + time * (last.y - first.y)⟩ :=
    (root.value_eq parameter time (defined time inside)).trans
      (congrArg (Pair.scale (clearing time)) (framedPositions time inside))
  exact Sector.Observation.physical_corner metricPositive sector change
    changePositive axis frame scan startOriginal stopOriginal clearing clearingPositive framedValues
    first motion product
    corner half full source whole quotient adopted halfUnit head twiceHalf headOriginal form diagonal quarters
    periodProgram periodOriginal observed parameterImages parameterPrefix
    parameterQuarterWord parameterQuarterWordOriginal parameterPrefixWord parameterPrefixWordOriginal

end Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared.CoverSources.Chords
