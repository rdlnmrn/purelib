module

import Purelib.RationalFunctions.Curve.Canonical.Line.Radial
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Winding
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Primitive.Winding
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Primitive.Path
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Primitive.Path.Turning
import Purelib.Geometry.Rational.Plane.Turn.Lifted
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source
import Purelib.Integration.CertifiedProgram
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Projection
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Partition
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Pairing
import Purelib.Data.Vector.Basic
import Purelib.Data.Vector.Dependent
import Purelib.Data.Gaussian.Norm.Sum.Basic
import Purelib.Topology.Chain.PathBoundary
import Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate
import Purelib.Integration.Polynomial.Gaussian.Cell.Primitive
import Purelib.LinearAlgebra.Coordinates2.Invertible
import Purelib.RationalFunctions.Curve.Differential
import Purelib.RationalFunctions.Curve.Turning
import Purelib.Geometry.Projective.Homography.Parameter
import Purelib.Geometry.Rational.Plane.Turn.Path.Cover
import Purelib.Data.Sign.Pair.Cut
import Purelib.Data.Rat.Sign.Typed
import Purelib.Polynomial.Dense.Gaussian.Path.Segment.Coordinate
import Purelib.Polynomial.Dense.Rational.Sign.Interval.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-!
# Actual axis partitions of original affine segments

The original segment crosses both axes at distinct rational parameters.
Its retained original partition has three actual cells, each with a computed
closed quadrant and a genuine uniform positive radial denominator floor.
Stationary-axis and opposite-orientation segments exercise the same producer.
-/

namespace TestPurelib.Geometry.Rational.RadialSegments

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rectangle.Partition.PreparedAxisPartitions (Interval)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.RationalFunctions.Curve.Canonical.Line
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Projective.Homography
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Data.Rat.Interval (Bounds)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.Vector (DependentVector)
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Dense.Rational.Sign.Interval.Basic renaming Certificate → StrictSign

/-- The first original endpoint lies in the fourth coordinate quadrant. -/
private def start : Canonical := ⟨2, -1⟩

/-- The second original endpoint lies in the second coordinate quadrant. -/
private def finish : Canonical := ⟨-1, 2⟩

/-- Retain the original physical segment curve. -/
private def source := segment start finish

/-- Retain the original derivative cache of the same physical segment. -/
private def differential := RationalCurve.Differential.ofCurve source

/-- Cache the original sorted axis partition once. -/
private def actual := Radial.partition start finish

example : Radial.cuts start finish = [2 / 3, 1 / 3] := by decide

example : actual.coordinates = [0, 1 / 3, 2 / 3, 1] := by decide

example : actual.count = 3 := by decide

example (cell : Interval) (member : cell ∈ actual.intervals) (time : Rational)
    (inside : cell.lower ≤ time ∧ time ≤ cell.upper) :
    Quadrant.Contains (Radial.quadrant start finish cell)
      (Radial.coordinates start finish time) :=
  Radial.quadrant_contains start finish actual member time inside

example (cell : Interval) (member : cell ∈ actual.intervals) :
    0 < Radial.floor (Radial.quadrant start finish cell) start finish cell :=
  Radial.floor_positive start finish actual (by decide) member

example (cell : Interval) (time : Rational)
    (inside : cell.lower ≤ time ∧ time ≤ cell.upper) :
    Radial.floor (Radial.quadrant start finish cell) start finish cell ≤
      Radial.radius (Radial.quadrant start finish cell) start finish time :=
  Radial.floor_le _ start finish cell time inside

example (time : Rational) : differential.tangent time = finish - start :=
  segment_tangent start finish differential time

example : (Radial.partition (⟨0, 1⟩ : Canonical) ⟨0, 2⟩).coordinates = [0, 1] := by decide

example : (Radial.partition finish start).coordinates = [0, 1 / 3, 2 / 3, 1] := by decide

/-- Retain the actual first bounded cell of the computed original partition. -/
private def firstCell : Interval := actual.intervals[0]'(by decide)

/-- The same bounded read retains membership in its actual original partition cache. -/
private theorem firstCell_mem : firstCell ∈ actual.intervals := List.getElem_mem (by decide)

/-- Cache the genuine nonaffine side-parameter matrix from those same original endpoints. -/
private def sideMatrix := Radial.parameterMatrix (Radial.quadrant start finish firstCell) start finish

/-- Retain the original quotient expression computed from the same actual side matrix. -/
private def sideExpression := Parameter.expression sideMatrix

/-- Retain the actual formal quotient derivative expression of that same original quotient. -/
private def sideDerivative := sideExpression.derivative

example : firstCell.lower = 0 ∧ firstCell.upper = 1 / 3 := by decide

example : Radial.quadrant start finish firstCell = 3 := by decide

example : sideMatrix.c = -6 ∧ sideMatrix.determinant = 3 := by decide

example : Parameter.value sideMatrix (1 / 4) = 5 / 6 := by decide

example : Parameter.value sideMatrix.adjugate (5 / 6) = 1 / 4 := by decide

example (time : Rational) (defined : Parameter.denominator sideMatrix time ≠ 0) :
    sideDerivative.eval (⟨time, 0⟩ : Canonical) = ⟨Parameter.derivative sideMatrix time, 0⟩ :=
  (sideExpression.derivative_eval _).trans (Parameter.expression_derivative sideMatrix time defined)

example (cell : Interval) (member : cell ∈ actual.intervals) (time : Rational)
    (inside : cell.lower ≤ time ∧ time ≤ cell.upper) :
    0 ≤ Parameter.value (Radial.parameterMatrix (Radial.quadrant start finish cell) start finish) time ∧
      Parameter.value (Radial.parameterMatrix (Radial.quadrant start finish cell) start finish) time ≤ 1 :=
  Radial.parameter_between start finish actual (by decide) member time inside

example (time : Rational) (inside : 0 ≤ time ∧ time ≤ 1 / 3) :
    0 ≤ Parameter.value sideMatrix time ∧ Parameter.value sideMatrix time ≤ 1 := by
  have original : firstCell.lower ≤ time ∧ time ≤ firstCell.upper := by
    change 0 ≤ time ∧ time ≤ 1 / 3
    exact inside
  exact Radial.parameter_between start finish actual (by decide) firstCell_mem time original

example (cell : Interval) (member : cell ∈ actual.intervals) (first last : Rational)
    (firstInside : cell.lower ≤ first ∧ first ≤ cell.upper)
    (lastInside : cell.lower ≤ last ∧ last ≤ cell.upper) (ordered : first < last) :
    Parameter.value (Radial.parameterMatrix (Radial.quadrant start finish cell) start finish) first <
      Parameter.value (Radial.parameterMatrix (Radial.quadrant start finish cell) start finish) last :=
  Radial.parameter_increasing start finish actual (by decide) member first last firstInside lastInside ordered

example (cell : Interval) (member : cell ∈ actual.intervals) (time : Rational)
    (inside :
      Parameter.value (Radial.parameterMatrix (Radial.quadrant start finish cell) start finish) cell.lower < time ∧
        time < Parameter.value (Radial.parameterMatrix (Radial.quadrant start finish cell) start finish) cell.upper) :
    cell.lower <
      Parameter.value (Radial.parameterMatrix (Radial.quadrant start finish cell) start finish).adjugate time ∧
      Parameter.value (Radial.parameterMatrix (Radial.quadrant start finish cell) start finish).adjugate time <
        cell.upper :=
  Radial.parameter_inverse_inside start finish actual (by decide) member time inside

example (cell : Interval) (member : cell ∈ actual.intervals) (time : Rational)
    (inside :
      Parameter.value (Radial.parameterMatrix (Radial.quadrant start finish cell) start finish) cell.lower ≤ time ∧
        time ≤ Parameter.value (Radial.parameterMatrix (Radial.quadrant start finish cell) start finish) cell.upper) :
    Parameter.value (Radial.parameterMatrix (Radial.quadrant start finish cell) start finish)
      (Parameter.value (Radial.parameterMatrix (Radial.quadrant start finish cell) start finish).adjugate time) =
        time :=
  Radial.parameter_inverse_image start finish actual (by decide) member time inside

example (cell : Interval) (member : cell ∈ actual.intervals) (time : Rational)
    (inside : cell.lower ≤ time ∧ time ≤ cell.upper) :
    let matrix := Radial.parameterMatrix (Radial.quadrant start finish cell) start finish
    let minimum := Radial.floor (Radial.quadrant start finish cell) start finish cell
    (Parameter.derivative matrix time) ^ 2 ≤ matrix.determinant ^ 2 / minimum ^ 4 :=
  Radial.parameter_derivative_square_le start finish actual (by decide) member time inside

example (cell : Interval) (member : cell ∈ actual.intervals) (first last : Rational)
    (firstInside : cell.lower ≤ first ∧ first ≤ cell.upper)
    (lastInside : cell.lower ≤ last ∧ last ≤ cell.upper) :
    let matrix := Radial.parameterMatrix (Radial.quadrant start finish cell) start finish
    let minimum := Radial.floor (Radial.quadrant start finish cell) start finish cell
    (Parameter.value matrix first - Parameter.value matrix last) ^ 2 ≤
      (matrix.determinant ^ 2 / minimum ^ 4) * (first - last) ^ 2 :=
  Radial.parameter_displacement_square_le start finish actual (by decide) member first last firstInside lastInside

example (cell : Interval) (member : cell ∈ actual.intervals) (first last : Rational)
    (firstInside : cell.lower ≤ first ∧ first ≤ cell.upper)
    (lastInside : cell.lower ≤ last ∧ last ≤ cell.upper) :
    let matrix := Radial.parameterMatrix (Radial.quadrant start finish cell) start finish
    let minimum := Radial.floor (Radial.quadrant start finish cell) start finish cell
    (Parameter.value matrix first - Parameter.value matrix last -
        Parameter.derivative matrix last * (first - last)) ^ 2 ≤
      ((matrix.determinant * matrix.c) ^ 2 / minimum ^ 6) * (first - last) ^ 4 :=
  Radial.parameter_remainder_square_le start finish actual (by decide) member first last firstInside lastInside

/-- Retain the original canonical diamond side whose actual coordinates are the side parameter and its complement. -/
private def canonicalCurve := segment (⟨0, -1⟩ : Canonical) ⟨1, 0⟩

/-- Cache the genuine original derivative of that same canonical side. -/
private def canonicalDifferential := RationalCurve.Differential.ofCurve canonicalCurve

/-- Adopt the same original derivative on the actual mapped endpoint interval. -/
private def canonicalPrepared := Prepared.ofDifferential canonicalDifferential (2 / 3) 1

/-- The actual retained canonical edge has its original proper mapped parameter interval. -/
private theorem canonicalProper : canonicalPrepared.edge.start < canonicalPrepared.edge.stop := by
  rewrite (config := {transparency := .default}) [segment_edge_start, segment_edge_stop]
  decide

/-- Independently scan the same original canonical edge in non-unit parameter five using derived affine clearance. -/
private def canonicalComparison : Path.Winding.Comparison canonicalPrepared.edge 5 :=
  let clearance := Gaussian.Path.Segment.affine_clearance canonicalPrepared.edge ⟨0, -1⟩ ⟨1, 0⟩
    (segment_edge_real _ _ canonicalPrepared) (segment_edge_imaginary _ _ canonicalPrepared) (by decide)
    ⟨canonicalPrepared.edge.start, canonicalPrepared.edge.stop, canonicalProper.le⟩
  Path.Winding.Comparison.scan canonicalPrepared.edge (by decide) canonicalProper clearance

/-- The actual target interval reads the same original computed partition cell. -/
private def target : Bounds := ⟨firstCell.lower, firstCell.upper, firstCell.ordered.le⟩

/-- Every original target point has the genuine positive denominator from the same original computed quadrant cell. -/
private theorem sideDomain (time : Rational) (inside : target.Contains time) :
    0 < Parameter.denominator sideMatrix time := by
  change 0 < Parameter.denominator
    (Radial.parameterMatrix (Radial.quadrant start finish firstCell) start finish) time
  rewrite [Radial.parameterMatrix_denominator]
  exact Radial.radius_positive start finish actual (by decide) firstCell_mem time inside

example : Path.Cover.CutLift canonicalComparison.traversal.cover (Parameter.value sideMatrix)
    target.lower target.upper := by
  apply Path.Cover.CutLift.ofParameter _ sideMatrix (by decide) target _ _ sideDomain
  · have original := canonicalComparison.start_eq.trans
      (segment_edge_start (⟨0, -1⟩ : Canonical) ⟨1, 0⟩ canonicalPrepared)
    exact (show Parameter.value sideMatrix target.lower = 2 / 3 by decide).trans original.symm
  · have original := canonicalComparison.stop_eq.trans
      (segment_edge_stop (⟨0, -1⟩ : Canonical) ⟨1, 0⟩ canonicalPrepared)
    exact (show Parameter.value sideMatrix target.upper = 1 by decide).trans original.symm

/-- Retain an actual left closed-cell sign witness on the same original canonical edge. -/
private def leftSign : StrictSign canonicalPrepared.edge.realPart ⟨2 / 3, 5 / 6, by decide⟩ where
  sample := 3 / 4
  sampleInside := by decide
  margin := by decide

/-- Retain an actual right closed-cell sign witness on that same original canonical edge. -/
private def rightSign : StrictSign canonicalPrepared.edge.realPart ⟨5 / 6, 1, by decide⟩ where
  sample := 11 / 12
  sampleInside := by decide
  margin := by decide

/-- The actual original source cover retains its two proper children joined at their same original rational cut. -/
private def splitCover : Path.Cover canonicalPrepared.edge ⟨2 / 3, 1, by decide⟩ :=
  .split (5 / 6) (by decide) (by decide) (.cell (.real leftSign)) (.cell (.real rightSign))

example : Path.Cover.CutLift splitCover (Parameter.value sideMatrix) target.lower target.upper :=
  Path.Cover.CutLift.ofParameter splitCover sideMatrix (by decide) target (by decide) (by decide) sideDomain

example : Parameter.value sideMatrix.adjugate (5 / 6) = 1 / 4 ∧
    target.lower < (1 / 4 : Rational) ∧ (1 / 4 : Rational) < target.upper := by decide

/-- Adopt the same original physical derivative on the actual first partition cell. -/
private def physicalPrepared :=
  Prepared.ofDifferential differential firstCell.lower firstCell.upper

/-- Compute the genuine rational radial projection from the same original source and actual retained matrix. -/
private def projected := Radial.project source sideMatrix

/-- Retain the actual formal derivative bank for that same projected quotient. -/
private def projectedDifferential := RationalCurve.Differential.ofCurve projected

/-- Adopt the same projected derivative on the same original partition cell. -/
private def projectedPrepared :=
  Prepared.ofDifferential projectedDifferential firstCell.lower firstCell.upper

/-- The actual projected edge retains the original bounded cell's initial endpoint. -/
private theorem projected_start : projectedPrepared.edge.start = firstCell.lower := by
  rewrite [projectedPrepared.edge_eq]
  rfl

/-- The actual projected edge retains the original bounded cell's terminal endpoint. -/
private theorem projected_stop : projectedPrepared.edge.stop = firstCell.upper := by
  rewrite [projectedPrepared.edge_eq]
  rfl

/-- The same original cell makes the actual projected edge proper. -/
private theorem projectedProper : projectedPrepared.edge.start < projectedPrepared.edge.stop := by
  rewrite [projected_start, projected_stop]
  exact firstCell.ordered

/-- Retain genuine physical clearance over the same actual projected endpoint interval. -/
private def physicalClearance := Gaussian.Path.Segment.affine_clearance physicalPrepared.edge start finish
  (segment_edge_real _ _ physicalPrepared) (segment_edge_imaginary _ _ physicalPrepared) (by decide)
  ⟨projectedPrepared.edge.start, projectedPrepared.edge.stop, projectedProper.le⟩

/-- The original cell's actual positive radius floor bounds the retained projected denominator on its whole interval. -/
private theorem projected_floor (time : Rational) (inside :
    (⟨projectedPrepared.edge.start, projectedPrepared.edge.stop, projectedProper.le⟩ : Bounds).Contains time) :
    Radial.floor (Radial.quadrant start finish firstCell) start finish firstCell ≤
      Parameter.denominator sideMatrix time := by
  have original : firstCell.lower ≤ time ∧ time ≤ firstCell.upper := by
    change projectedPrepared.edge.start ≤ time ∧ time ≤ projectedPrepared.edge.stop at inside
    rewrite [projected_start, projected_stop] at inside
    exact inside
  change _ ≤ Parameter.denominator
    (Radial.parameterMatrix (Radial.quadrant start finish firstCell) start finish) time
  rewrite [Radial.parameterMatrix_denominator]
  exact Radial.floor_le _ start finish firstCell time original

/-- Independently scan the new quotient edge in parameter five from its derived genuine whole-cell clearance. -/
private def projectedComparison : Path.Winding.Comparison projectedPrepared.edge 5 :=
  Radial.projectComparison source sideMatrix physicalPrepared projectedPrepared 5 (by decide) projectedProper
    physicalClearance (Radial.floor (Radial.quadrant start finish firstCell) start finish firstCell)
    (Radial.floor_positive start finish actual (by decide) firstCell_mem)
    (fun time _ => segment_defined start finish time) projected_floor

/-- Independently scan the same original physical edge using the retained actual physical clearance. -/
private def physicalComparison : Path.Winding.Comparison physicalPrepared.edge 5 :=
  let resolution := Path.Winding.Resolution.scan physicalClearance projectedProper
  Path.Winding.Comparison.ofResolution (by decide)
    (projected_start.trans (segment_edge_start _ _ physicalPrepared).symm)
    (projected_stop.trans (segment_edge_stop _ _ physicalPrepared).symm) resolution

example : projected.numerator = source.numerator := Radial.project_numerator source sideMatrix

example : physicalPrepared.differential = differential := rfl

example : projectedPrepared.differential = projectedDifferential := rfl

example (time : Rational) (inside : target.Contains time) :
    projected.point time =
      Purelib.Data.Gaussian.Scale.scale (Parameter.denominator sideMatrix time)⁻¹ (source.point time) :=
  Radial.project_point source sideMatrix time (segment_defined start finish time) (sideDomain time inside).ne'

example (time : Rational) (inside : target.Contains time) :
    projectedDifferential.tangent time =
      Purelib.Data.Gaussian.Scale.scale (Parameter.denominator sideMatrix time)⁻¹ (differential.tangent time) +
        Purelib.Data.Gaussian.Scale.scale (-sideMatrix.c * ((Parameter.denominator sideMatrix time)⁻¹ *
          (Parameter.denominator sideMatrix time)⁻¹)) (source.point time) :=
  Radial.project_tangent source differential sideMatrix projectedDifferential time
    (segment_defined start finish time) (sideDomain time inside).ne'

/-- The pair reading retains the same nonzero geometric coordinates of the segment. -/
private theorem position_nonzero {first last : Canonical} {lower upper : Rational}
    (prepared : Prepared (segment first last) lower upper) (parameter time : Rational)
    (original : Radial.coordinates first last time ≠ ⟨0, 0⟩) : prepared.position parameter time ≠ 0 := by
  intro zero
  apply original
  rewrite [Radial.coordinates_point]
  have real := congrArg (fun value : Purelib.Algebra.Quadratic.Pair Rational parameter => value.re) zero
  have imaginary := congrArg (fun value : Purelib.Algebra.Quadratic.Pair Rational parameter => value.im) zero
  exact Point.ext real imaginary

/-- Every actual physical source point is nonzero by its original endpoint determinant. -/
private theorem physicalNonzero (time : Rational) : physicalPrepared.position 5 time ≠ 0 :=
  position_nonzero physicalPrepared 5 time (Radial.coordinates_nonzero start finish (by decide) time)

example (time : Rational) (inside : target.Contains time) :
    Differential.eta (projectedPrepared.position 5 time) (projectedPrepared.tangent 5 time) =
      Differential.eta (physicalPrepared.position 5 time) (physicalPrepared.tangent 5 time) :=
  Radial.project_eta source sideMatrix physicalPrepared projectedPrepared 5 time (by decide)
    (segment_defined start finish time) (sideDomain time inside).ne' (physicalNonzero time)

/-- Equal actual endpoints identify the original nominal bounded intervals without evaluating either scanner. -/
private theorem bounds_eq {first last : Bounds} (lower : first.lower = last.lower)
    (upper : first.upper = last.upper) : first = last := by
  cases first
  cases last
  cases lower
  cases upper
  rfl

/-- Read the physical scanner's original endpoints without unfolding its retained scan. -/
private theorem physical_interval : physicalComparison.interval = target :=
  bounds_eq (physicalComparison.start_eq.trans (segment_edge_start _ _ physicalPrepared))
    (physicalComparison.stop_eq.trans (segment_edge_stop _ _ physicalPrepared))

/-- Read the projected scanner's same original endpoints without unfolding its retained scan. -/
private theorem projected_interval : projectedComparison.interval = target :=
  bounds_eq (projectedComparison.start_eq.trans projected_start)
    (projectedComparison.stop_eq.trans projected_stop)

example : projectedComparison.traversal.turn = physicalComparison.traversal.turn :=
  Radial.project_turn source sideMatrix physicalPrepared projectedPrepared physicalComparison projectedComparison
    (physical_interval.trans projected_interval.symm) (fun time _ => segment_defined start finish time)
    (fun time inside => sideDomain time (physical_interval ▸ inside))

/-- The retained original canonical curve is the actual side of the original computed quadrant. -/
private theorem canonical_side : canonicalCurve = Radial.diamondSide (Radial.quadrant start finish firstCell) := by
  have actualQuadrant : Radial.quadrant start finish firstCell = 3 := by decide
  rewrite [actualQuadrant, Radial.diamondSide]
  apply congrArg₂ segment
  · apply Purelib.Data.Gaussian.Basic.ext <;> decide
  · apply Purelib.Data.Gaussian.Basic.ext <;> decide

example (time : Rational) (inside : target.Contains time) :
    projected.point time = canonicalCurve.point (Parameter.value sideMatrix time) :=
  Radial.project_diamondSide_point source canonicalCurve sideMatrix (Radial.quadrant start finish firstCell)
    start finish rfl rfl canonical_side time (sideDomain time inside).ne'

example (time : Rational) (inside : target.Contains time) :
    projectedDifferential.tangent time =
      Purelib.Data.Gaussian.Scale.scale (Parameter.derivative sideMatrix time)
        (canonicalDifferential.tangent (Parameter.value sideMatrix time)) :=
  Radial.project_diamondSide_tangent source canonicalCurve differential canonicalDifferential sideMatrix
    (Radial.quadrant start finish firstCell) start finish rfl rfl canonical_side projectedDifferential time
    (sideDomain time inside).ne'

example (time : Rational) (inside : target.Contains time) :
    Differential.eta (projectedPrepared.position 5 time) (projectedPrepared.tangent 5 time) =
      Parameter.derivative sideMatrix time *
        Differential.eta (canonicalPrepared.position 5 (Parameter.value sideMatrix time))
          (canonicalPrepared.tangent 5 (Parameter.value sideMatrix time)) :=
  Radial.project_diamondSide_eta source canonicalCurve sideMatrix (Radial.quadrant start finish firstCell)
    start finish rfl rfl canonical_side physicalPrepared projectedPrepared canonicalPrepared 5 time
    (sideDomain time inside).ne'

example : projectedComparison.traversal.turn = canonicalComparison.traversal.turn :=
  Radial.project_diamondSide_turn source canonicalCurve sideMatrix (Radial.quadrant start finish firstCell)
    start finish rfl rfl canonical_side projectedPrepared canonicalPrepared (by decide) (by decide)
    canonicalComparison projectedComparison (by decide)
    (fun time inside => sideDomain time (projected_interval ▸ inside))

namespace DiamondImages

/-- Retain an actual positively oriented map with all four matrix entries nonzero. -/
private def map : Matrix2.Invertible Rational := ⟨⟨2, -1, 1, 2⟩, by decide⟩

/-- The same original actual map has positive determinant five. -/
private theorem positive : 0 < map.matrix.determinant := by decide

/-- Retain the original computed inverse once outside all entry factories. -/
private def inverse := map.inverse

/-- The actual retained original inverse is positively oriented too. -/
private theorem inversePositive : 0 < inverse.matrix.determinant :=
  Radial.Diamond.inverse_oriented map inverse rfl positive

/-- Retain the same original image-vertex bank. -/
private def vertices := Radial.Diamond.imageVertices map.matrix

/-- Retain the same original inverse-image vertex bank. -/
private def preimages := Radial.Diamond.imageVertices inverse.matrix

/-- Compute each original source partition once on the same original image sides. -/
private def sources := Radial.Diamond.partitions vertices

/-- Compute each actual canonical grouped partition once on the same original inverse-image sides. -/
private def targets := Radial.Diamond.partitions preimages

/-- Cache the actual original source-side selected quadrants in the same bounded cell order. -/
private def quadrants := DependentVector.ofFn fun side : Quadrant =>
  vectorOfFn fun index : Fin (sources.get side).count =>
    Radial.quadrant (vertices side) (vertices (Quadrant.next side)) (Radial.cellAt (sources.get side) index)

/-- Each stored quadrant reads the original selected quadrant of its same original source occurrence. -/
private theorem quadrant_at (source : Radial.Diamond.Occurrence vertices sources) :
    (quadrants.get source.1) source.2 = Radial.quadrant (vertices source.1) (vertices (Quadrant.next source.1))
      (Radial.cellAt (sources.get source.1) source.2) := by
  dsimp only [quadrants]
  rewrite [DependentVector.ofFn_get, vectorOfFn_apply]
  rfl

/-- Cache each actual source-side homography once using the same original retained quadrant. -/
private def parameters := DependentVector.ofFn fun side : Quadrant =>
  vectorOfFn fun index : Fin (sources.get side).count =>
    Radial.parameterMatrix ((quadrants.get side) index) (vertices side) (vertices (Quadrant.next side))

/-- Each original cached homography retains its literal original endpoint and quadrant equation. -/
private theorem parameter_at (source : Radial.Diamond.Occurrence vertices sources) :
    (parameters.get source.1) source.2 = Radial.parameterMatrix ((quadrants.get source.1) source.2)
      (vertices source.1) (vertices (Quadrant.next source.1)) := by
  dsimp only [parameters]
  rewrite [DependentVector.ofFn_get, vectorOfFn_apply]
  rfl

/-- Cache each actual inverse homography once on the original source occurrence's paired inverse-image side. -/
private def inverseParameters := DependentVector.ofFn fun side : Quadrant =>
  vectorOfFn fun index : Fin (sources.get side).count =>
    let target := (quadrants.get side) index
    Radial.parameterMatrix side (preimages target) (preimages (Quadrant.next target))

/-- Each cached inverse homography reads its same original paired inverse-image vertices and source side. -/
private theorem inverse_parameter_at (source : Radial.Diamond.Occurrence vertices sources) :
    (inverseParameters.get source.1) source.2 = Radial.parameterMatrix source.1
      (preimages ((quadrants.get source.1) source.2))
      (preimages (Quadrant.next ((quadrants.get source.1) source.2))) := by
  dsimp only [inverseParameters]
  rewrite [DependentVector.ofFn_get, vectorOfFn_apply]
  rfl

/-- Compute the actual original paired bounded occurrence using the same retained quadrant and homography caches. -/
private def forward (source : Radial.Diamond.Occurrence vertices sources) :
    Radial.Diamond.Occurrence preimages targets :=
  Radial.Diamond.imageOccurrence map.matrix positive vertices preimages (fun _ => rfl) sources targets source
    ((quadrants.get source.1) source.2) (quadrant_at source) ((parameters.get source.1) source.2) (parameter_at source)

/-- The same actual forward paired occurrence derives its original source quadrant independently of a pairing table. -/
private theorem forward_quadrant (source : Radial.Diamond.Occurrence vertices sources) :
    Radial.quadrant (preimages (forward source).1) (preimages (Quadrant.next (forward source).1))
      (Radial.cellAt (targets.get (forward source).1) (forward source).2) = source.1 :=
  Radial.Diamond.imageOccurrence_quadrant map inverse rfl positive vertices preimages (fun _ => rfl) (fun _ => rfl)
    sources targets source ((quadrants.get source.1) source.2) (quadrant_at source)
    ((parameters.get source.1) source.2) (parameter_at source)

/-- Pair the same actual forward occurrence back through its original retained inverse matrix and inverse homography. -/
private def retrace (source : Radial.Diamond.Occurrence vertices sources) :
    Radial.Diamond.Occurrence vertices sources :=
  Radial.Diamond.imageOccurrence inverse.matrix inversePositive preimages vertices (fun _ => rfl) targets sources
    (forward source) source.1 (forward_quadrant source).symm ((inverseParameters.get source.1) source.2)
    (inverse_parameter_at source)

/-- Every actual bounded source occurrence is recovered by the same original inverse construction. -/
example (source : Radial.Diamond.Occurrence vertices sources) : retrace source = source :=
  Radial.Diamond.imageOccurrence_inverse map inverse rfl positive vertices preimages (fun _ => rfl) (fun _ => rfl)
    sources targets source ((quadrants.get source.1) source.2) (quadrant_at source)
    ((parameters.get source.1) source.2) ((inverseParameters.get source.1) source.2)
    (parameter_at source) (inverse_parameter_at source)

/-- The computed pairing starts inside a canonical side rather than at its first original cell. -/
example : forward ⟨0, ⟨0, by decide⟩⟩ = ⟨0, ⟨1, by decide⟩⟩ := by decide

/-- The next actual source cell crosses into the first original cell of the next canonical side. -/
example : forward ⟨0, ⟨1, by decide⟩⟩ = ⟨1, ⟨0, by decide⟩⟩ := by decide

/-- Retain the actual inverse-side quadrant table once on its original target partition bank. -/
private def backQuadrants := Radial.Diamond.quadrants preimages targets

/-- Retain the actual inverse homographies once from their same original inverse-side quadrants. -/
private def backParameters := Radial.Diamond.parameters preimages targets backQuadrants

/-- Adopt both original source and inverse-side tables into the exhaustive original occurrence bijection. -/
private def exhaustive := Radial.Diamond.pairingOfTables map inverse rfl positive vertices preimages
  (fun _ => rfl) (fun _ => rfl) sources targets quadrants parameters backQuadrants backParameters
  quadrant_at parameter_at (Radial.Diamond.quadrants_at preimages targets)
  (Radial.Diamond.parameters_at preimages targets backQuadrants)

/-- The exhaustive forward selector retains the original previously constructed forward-map caches. -/
example (source : Radial.Diamond.Occurrence vertices sources) : exhaustive.forward source = forward source := rfl

/-- The actual exhaustive inverse recovers every original bounded source occurrence. -/
example (source : Radial.Diamond.Occurrence vertices sources) :
    exhaustive.backward (exhaustive.forward source) = source :=
  exhaustive.backward_forward source (Radial.Diamond.mem_occurrences vertices sources source)

/-- The actual exhaustive forward map recovers every original bounded target occurrence. -/
example (target : Radial.Diamond.Occurrence preimages targets) :
    exhaustive.forward (exhaustive.backward target) = target :=
  exhaustive.forward_backward target (Radial.Diamond.mem_occurrences preimages targets target)

/-- Both original exhaustive words contain the same actual eight distinct bounded cell occurrences. -/
example : (Radial.Diamond.occurrences vertices sources).length = 8 ∧
    (Radial.Diamond.occurrences preimages targets).length = 8 := by decide

/-- The two actual exhaustive words are related by the derived original occurrence permutation. -/
example : List.Perm ((Radial.Diamond.occurrences vertices sources).map exhaustive.forward)
    (Radial.Diamond.occurrences preimages targets) :=
  exhaustive.map_forward_perm (Radial.Diamond.occurrences_nodup vertices sources)
    (Radial.Diamond.occurrences_nodup preimages targets)

end DiamondImages

namespace Nonvanishing

/-- Retain the same original clockwise segment's actual axis partition once. -/
private def reversed := Radial.partition finish start

/-- A clockwise retained cell has its actual positive radial floor without requiring positive orientation. -/
example (cell : Interval) (member : cell ∈ reversed.intervals) :
    0 < Radial.floor (Radial.quadrant finish start cell) finish start cell :=
  Radial.floor_positive_of_coordinates finish start reversed member
    (Radial.coordinates_nonzero finish start (by decide) cell.lower)
    (Radial.coordinates_nonzero finish start (by decide) cell.upper)

/-- Each actual decreasing side parameter remains inside its same original closed quadrant side. -/
example (cell : Interval) (member : cell ∈ reversed.intervals) (time : Rational)
    (inside : cell.lower ≤ time ∧ time ≤ cell.upper) :
    0 ≤ Parameter.value (Radial.parameterMatrix (Radial.quadrant finish start cell) finish start) time ∧
      Parameter.value (Radial.parameterMatrix (Radial.quadrant finish start cell) finish start) time ≤ 1 :=
  Radial.parameter_between_of_coordinates finish start reversed member time inside
    (Radial.coordinates_nonzero finish start (by decide) time)

/-- Retain an original nonzero segment that remains on the positive real axis. -/
private def axisStart : Canonical := ⟨1, 0⟩

/-- Its distinct original target remains on that same actual axis. -/
private def axisFinish : Canonical := ⟨2, 0⟩

/-- Retain the actual original stationary-coordinate cut producer once. -/
private def axis := Radial.partition axisStart axisFinish

/-- The same original axis segment is nonzero throughout its actual unit interval. -/
private theorem axis_nonzero (time : Rational) (lower : 0 ≤ time) :
    Radial.coordinates axisStart axisFinish time ≠ ⟨0, 0⟩ := by
  intro zero
  have reading := congrArg Point.x zero
  change 1 + time * (2 - 1) = (0 : Rational) at reading
  have positive := Arithmetic.add_pos_of_pos_of_nonneg_direct
    (by decide : (0 : Rational) < 1) lower
  exact positive.ne' ((show 1 + time = 1 + time * (2 - 1) by ring1).trans reading)

/-- Actual axis-aligned cells have a genuine positive original endpoint floor even with determinant zero. -/
example (cell : Interval) (member : cell ∈ axis.intervals) :
    0 < Radial.floor (Radial.quadrant axisStart axisFinish cell) axisStart axisFinish cell :=
  Radial.floor_positive_of_coordinates axisStart axisFinish axis member
    (axis_nonzero cell.lower (axis.interval_bounds member).1)
    (axis_nonzero cell.upper ((axis.interval_bounds member).1.trans cell.ordered.le))

/-- The same constant radial side parameter is defined and belongs to its original closed side. -/
example (cell : Interval) (member : cell ∈ axis.intervals) (time : Rational)
    (inside : cell.lower ≤ time ∧ time ≤ cell.upper) :
    0 ≤ Parameter.value (Radial.parameterMatrix (Radial.quadrant axisStart axisFinish cell)
      axisStart axisFinish) time ∧
      Parameter.value (Radial.parameterMatrix (Radial.quadrant axisStart axisFinish cell)
        axisStart axisFinish) time ≤ 1 :=
  Radial.parameter_between_of_coordinates axisStart axisFinish axis member time inside
    (axis_nonzero time ((axis.interval_bounds member).1.trans inside.1))

/-- Retain one original nonzero point as both endpoints of an actual stationary segment. -/
private def stationaryPoint : Canonical := ⟨0, -2⟩

/-- Retain its actual original finite partition without inventing a nonzero tangent. -/
private def stationary := Radial.partition stationaryPoint stationaryPoint

/-- The actual stationary segment retains its same nonzero coordinate at every rational parameter. -/
private theorem stationary_nonzero (time : Rational) :
    Radial.coordinates stationaryPoint stationaryPoint time ≠ ⟨0, 0⟩ := by
  intro zero
  have reading := congrArg Point.y zero
  change -2 + time * (-2 - -2) = (0 : Rational) at reading
  exact (show (-2 : Rational) ≠ 0 by decide)
    ((show (-2 : Rational) = -2 + time * (-2 - -2) by ring1).trans reading)

/-- A genuine stationary cell has a positive original radial floor without a span or determinant inverse. -/
example (cell : Interval) (member : cell ∈ stationary.intervals) :
    0 < Radial.floor (Radial.quadrant stationaryPoint stationaryPoint cell) stationaryPoint stationaryPoint cell :=
  Radial.floor_positive_of_coordinates stationaryPoint stationaryPoint stationary member
    (stationary_nonzero cell.lower) (stationary_nonzero cell.upper)

/-- Every retained stationary cell uses its same actual constant closed-side parameter. -/
example (cell : Interval) (member : cell ∈ stationary.intervals) (time : Rational)
    (inside : cell.lower ≤ time ∧ time ≤ cell.upper) :
    0 ≤ Parameter.value (Radial.parameterMatrix (Radial.quadrant stationaryPoint stationaryPoint cell)
      stationaryPoint stationaryPoint) time ∧
      Parameter.value (Radial.parameterMatrix (Radial.quadrant stationaryPoint stationaryPoint cell)
        stationaryPoint stationaryPoint) time ≤ 1 :=
  Radial.parameter_between_of_coordinates stationaryPoint stationaryPoint stationary member time inside
    (stationary_nonzero time)

end Nonvanishing

namespace JoinedCells

open Purelib.Data (Sign)
open Purelib.Data.Sign.Pair

/-- Adopt the same original physical derivative cache on the whole original segment. -/
private def whole := Prepared.ofDifferential differential 0 1

/-- Independently scan that same original physical path, preserving its actual parameter and coordinate owner. -/
private def comparison : Path.Winding.Comparison whole.edge 5 :=
  let proper : whole.edge.start < whole.edge.stop := by
    rewrite [whole.edge_start, whole.edge_stop]
    decide
  let clearance := Gaussian.Path.Segment.affine_clearance whole.edge start finish
    (segment_edge_real _ _ whole) (segment_edge_imaginary _ _ whole) (by decide)
    ⟨whole.edge.start, whole.edge.stop, proper.le⟩
  Path.Winding.Comparison.scan whole.edge (by decide) proper clearance

/-- Retain the next actual bounded occurrence of the original three-cell partition. -/
private def nextCell : Interval := Radial.cellAt actual ⟨1, by decide⟩

/-- The next bounded occurrence keeps membership in that same original partition. -/
private theorem nextCell_mem : nextCell ∈ actual.intervals := Radial.cellAt_mem actual ⟨1, by decide⟩

/-- The two actual original cell occurrences have their same original shared endpoint. -/
private theorem joined : firstCell.upper = nextCell.lower := by decide

/-- Cache the next actual original cell's own radial matrix once. -/
private def nextMatrix := Radial.parameterMatrix (Radial.quadrant start finish nextCell) start finish

/-- The original closed quadrant order crosses the positive-real cut at this actual shared cell endpoint. -/
example : Radial.quadrant start finish firstCell = 3 ∧ Radial.quadrant start finish nextCell = 0 := by decide

/-- The actual whole-path scan derives the same two original cells' canonical endpoint cases. -/
private theorem endpointCases :
    (Radial.quadrant start finish firstCell = Radial.quadrant start finish nextCell ∧
        Parameter.value sideMatrix firstCell.upper = Parameter.value nextMatrix nextCell.lower) ∨
      (Radial.quadrant start finish nextCell = Quadrant.next (Radial.quadrant start finish firstCell) ∧
        Parameter.value sideMatrix firstCell.upper = 1 ∧ Parameter.value nextMatrix nextCell.lower = 0) ∨
      (Radial.quadrant start finish firstCell = Quadrant.next (Radial.quadrant start finish nextCell) ∧
        Parameter.value sideMatrix firstCell.upper = 0 ∧ Parameter.value nextMatrix nextCell.lower = 1) :=
  Radial.parameterMatrix_consecutive start finish source rfl whole 5 comparison actual firstCell nextCell
    firstCell_mem nextCell_mem joined

/-- The actual positive-cut joint has terminal one and initial zero, derived from the original cells and scan. -/
example : Parameter.value sideMatrix firstCell.upper = 1 ∧ Parameter.value nextMatrix nextCell.lower = 0 := by
  rcases endpointCases with equal | forward | backward
  · exact ((by decide : Radial.quadrant start finish firstCell ≠ Radial.quadrant start finish nextCell)
      equal.1).elim
  · exact forward.2
  · exact ((by decide : Radial.quadrant start finish firstCell ≠
      Quadrant.next (Radial.quadrant start finish nextCell)) backward.1).elim

/-- Reversing the same actual endpoint incidences reverses their canonical terminal and initial readings. -/
example : Parameter.value nextMatrix nextCell.lower = 0 ∧ Parameter.value sideMatrix firstCell.upper = 1 := by
  have original := Radial.parameterMatrix_join (Radial.quadrant start finish nextCell)
    (Radial.quadrant start finish firstCell) start finish start finish nextCell.lower firstCell.upper
    (congrArg (Radial.coordinates start finish) joined.symm)
    (Radial.quadrant_contains start finish actual nextCell_mem _ ⟨Basic.le_refl _, nextCell.ordered.le⟩)
    (Radial.quadrant_contains start finish actual firstCell_mem _ ⟨firstCell.ordered.le, Basic.le_refl _⟩)
    (Radial.coordinates_nonzero start finish (by decide) _)
  rcases original with equal | forward | backward
  · exact ((by decide : Radial.quadrant start finish nextCell ≠ Radial.quadrant start finish firstCell)
      equal.1).elim
  · exact ((by decide : Radial.quadrant start finish firstCell ≠
      Quadrant.next (Radial.quadrant start finish nextCell)) forward.1).elim
  · exact backward.2

/-- Retain the final original bounded cell before the same physical target vertex. -/
private def lastCell : Interval := Radial.cellAt actual ⟨2, by decide⟩

/-- Retain the first actual bounded cell of the original reversed endpoint path. -/
private def returnCell : Interval := Radial.cellAt Nonvanishing.reversed ⟨0, by decide⟩

/-- Cache the same original outgoing cell's own radial matrix. -/
private def lastMatrix := Radial.parameterMatrix (Radial.quadrant start finish lastCell) start finish

/-- Cache the returning occurrence's own original endpoint-reversed matrix. -/
private def returnMatrix := Radial.parameterMatrix (Radial.quadrant finish start returnCell) finish start

/-- Two original edge occurrences meeting at their actual non-axis vertex share one canonical endpoint reading. -/
example : Parameter.value lastMatrix lastCell.upper = Parameter.value returnMatrix returnCell.lower := by
  have original := Radial.parameterMatrix_join (Radial.quadrant start finish lastCell)
    (Radial.quadrant finish start returnCell) start finish finish start lastCell.upper returnCell.lower
    (by decide)
    (Radial.quadrant_contains start finish actual (Radial.cellAt_mem actual ⟨2, by decide⟩) _
      ⟨lastCell.ordered.le, Basic.le_refl _⟩)
    (Radial.quadrant_contains finish start Nonvanishing.reversed
      (Radial.cellAt_mem Nonvanishing.reversed ⟨0, by decide⟩) _ ⟨Basic.le_refl _, returnCell.ordered.le⟩)
    (Radial.coordinates_nonzero start finish (by decide) _)
  rcases original with equal | forward | backward
  · exact equal.2
  · exact ((by decide : Radial.quadrant finish start returnCell ≠
      Quadrant.next (Radial.quadrant start finish lastCell)) forward.1).elim
  · exact ((by decide : Radial.quadrant start finish lastCell ≠
      Quadrant.next (Radial.quadrant finish start returnCell)) backward.1).elim

/-- The original bounded-cell list retains exactly the same three occurrences in their traversal order. -/
private theorem interval_word : actual.intervals = [firstCell, nextCell, lastCell] := rfl

/-- The actual three-cell geometric partition derives the independently retained original scan's positive-cut count. -/
private theorem crossings_eq_one : comparison.traversal.crossings = 1 := by
  have count := Radial.Winding.partition_crossings start finish source rfl whole 5 comparison actual
  rewrite [interval_word] at count
  dsimp only [List.foldr] at count
  have firstQuadrant : Radial.quadrant start finish firstCell = 3 := by decide
  have nextQuadrant : Radial.quadrant start finish nextCell = 0 := by decide
  have lastQuadrant : Radial.quadrant start finish lastCell = 1 := by decide
  rewrite [firstQuadrant, nextQuadrant, lastQuadrant] at count
  have initial : whole.edge.imagPart.eval firstCell.lower = -1 :=
    (segment_edge_imaginary start finish whole firstCell.lower).trans (by decide)
  have terminal : whole.edge.imagPart.eval firstCell.upper = 0 :=
    (segment_edge_imaginary start finish whole firstCell.upper).trans (by decide)
  rewrite [initial, terminal] at count
  change comparison.traversal.crossings = (1 - 0 : Int) + (0 + (0 + 0)) at count
  exact count.trans (by decide)

/-- The same original independent scanner retains raw factor four and its actual open endpoint phases. -/
example : whole.edge.doubledWinding = Path.Winding.quarterPhase whole.edge whole.edge.stop -
    Path.Winding.quarterPhase whole.edge whole.edge.start +
      4 * actual.intervals.foldr (fun cell total =>
        (if (Radial.quadrant start finish cell).val = 3 then
          Cut.lowerIndicator
              (Sign.ofCoordinate (whole.edge.imagPart.eval cell.lower)) -
            Cut.lowerIndicator
              (Sign.ofCoordinate (whole.edge.imagPart.eval cell.upper)) else 0) + total) 0 :=
  Radial.Winding.partition_raw_eq start finish source rfl whole 5 comparison actual

namespace SourcePrimitives

open Purelib.Integration
open Purelib.Integration.Polynomial.Gaussian
open Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate (DensePrimitive)
open Purelib.Data.Gaussian.Norm.Sum.Basic (gaussianSum)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial
open Diamond.Source

/-- Cache the actual four original canonical side curves for this physical source fixture once. -/
private def curves := vectorOfFn diamondSide

/-- Retain their actual four original differential/preparation banks once. -/
private def preparations := DependentVector.ofFn fun entry : Fin 4 =>
  Prepared.ofCurve (curves entry) 0 1

/-- Construct the genuine positive parameter-five source bank on these same actual canonical preparations. -/
private def periodSource := Diamond.Source.ofPrepared 5 (by decide) curves (vectorOfFn_apply _) preparations

/-- Retain its actual original four-cache period program once. -/
private def period := periodSource.periodProgram

/-- Read the supplied actual period preparation and materialize the same four original primitives once. -/
private def primitives {request : CertifiedProgram.Request} (prepared : period.Prepared request) :=
  Primitive.ofPrepared periodSource period rfl prepared

/-- The actual three-cell physical path has its endpoint source residual plus precisely one same-cache period.

The original comparison's crossing count is derived from its actual
quadrant cells and original cover. The period sample and all four
primitives come from the same independently supplied period preparation.
-/
example {request : CertifiedProgram.Request} (prepared : period.Prepared request) :
    gaussianSum
        (actual.intervals.map (Primitive.cellValue (primitives prepared).2 start finish)) =
      Primitive.pointValue (primitives prepared).2 prepared (Radial.coordinates start finish 1) -
        Primitive.pointValue (primitives prepared).2 prepared (Radial.coordinates start finish 0) +
          prepared.cache.sample := by
  have source := Primitive.partition_increment periodSource period rfl prepared (primitives prepared).1
    (Primitive.ofPrepared_cells periodSource period rfl prepared) (primitives prepared).2
    (Primitive.ofPrepared_bank periodSource period rfl prepared)
    start finish source rfl whole comparison actual
  rewrite [crossings_eq_one] at source
  change _ = _ + (1 : Canonical) * prepared.cache.sample at source
  exact source.trans (by ring1)

namespace Words

open Purelib.Topology.Chain

/-- A genuine third physical vertex closes the original first segment into an actual triangle. -/
private def third : Canonical := ⟨-2, -2⟩

/-- Retain both original first-edge endpoint values in their same physical vertex bank. -/
private def points : Purelib.Data.Vector Canonical 3 :=
  .cons (n := 2) start (.cons (n := 1) finish (.cons (n := 0) third .nil))

/-- The actual ordered source incidence of the three original bounded physical edge occurrences. -/
private def starts : Purelib.Data.Vector (Fin 3) 3 :=
  .cons (n := 2) 0 (.cons (n := 1) 1 (.cons (n := 0) 2 .nil))

/-- The actual ordered target incidence closes the same physical vertex bank. -/
private def finishes : Purelib.Data.Vector (Fin 3) 3 :=
  .cons (n := 2) 1 (.cons (n := 1) 2 (.cons (n := 0) 0 .nil))

/-- Retain the second actual original affine curve once. -/
private def secondCurve := segment finish third

/-- Retain the third actual original affine curve once. -/
private def thirdCurve := segment third start

/-- Preserve the existing original first curve and both new original physical curve owners. -/
private def curves : Purelib.Data.Vector RationalCurve 3 :=
  .cons (n := 2) source (.cons (n := 1) secondCurve (.cons (n := 0) thirdCurve .nil))

/-- The complete original bounded occurrence type has exactly its three retained positions. -/
private theorem indices : ∀ entry : Fin 3, entry = 0 ∨ entry = 1 ∨ entry = 2 := by decide

/-- Every original curve has its actual same-bank source and target vertex parents. -/
private theorem curves_original (entry : Fin 3) :
    curves entry = segment (points (starts entry)) (points (finishes entry)) := by
  rcases indices entry with rfl | rfl | rfl <;> rfl

/-- Construct the actual second preparation/differential bank once. -/
private def secondWhole := Prepared.ofCurve secondCurve 0 1

/-- Construct the actual third preparation/differential bank once. -/
private def thirdWhole := Prepared.ofCurve thirdCurve 0 1

/-- Adopt the exact original first preparation and retain the two other actual preparation caches. -/
private def whole : DependentVector fun entry : Fin 3 => Prepared (curves entry) 0 1 :=
  .cons (size := 2) JoinedCells.whole (.cons (size := 1) secondWhole (.cons (size := 0) thirdWhole .nil))

/-- Independently scan the actual second whole physical edge from genuine whole-interval clearance. -/
private def secondComparison : Path.Winding.Comparison secondWhole.edge 5 :=
  let proper : secondWhole.edge.start < secondWhole.edge.stop := by
    rewrite [secondWhole.edge_start, secondWhole.edge_stop]
    decide
  let clearance := Gaussian.Path.Segment.affine_clearance secondWhole.edge finish third
    (segment_edge_real _ _ secondWhole) (segment_edge_imaginary _ _ secondWhole) (by decide)
    ⟨secondWhole.edge.start, secondWhole.edge.stop, proper.le⟩
  Path.Winding.Comparison.scan secondWhole.edge (by decide) proper clearance

/-- Independently scan the actual third whole physical edge with its own retained original clearance. -/
private def thirdComparison : Path.Winding.Comparison thirdWhole.edge 5 :=
  let proper : thirdWhole.edge.start < thirdWhole.edge.stop := by
    rewrite [thirdWhole.edge_start, thirdWhole.edge_stop]
    decide
  let clearance := Gaussian.Path.Segment.affine_clearance thirdWhole.edge third start
    (segment_edge_real _ _ thirdWhole) (segment_edge_imaginary _ _ thirdWhole) (by decide)
    ⟨thirdWhole.edge.start, thirdWhole.edge.stop, proper.le⟩
  Path.Winding.Comparison.scan thirdWhole.edge (by decide) proper clearance

/-- Adopt the same original first independent comparison, retaining both other original scan caches. -/
private def comparisons : DependentVector fun entry : Fin 3 => Path.Winding.Comparison (whole.get entry).edge 5 :=
  .cons (size := 2) comparison (.cons (size := 1) secondComparison (.cons (size := 0) thirdComparison .nil))

/-- Compute the actual second edge's original axis partition once. -/
private def secondPartition := Radial.partition finish third

/-- Compute the actual third edge's original axis partition once. -/
private def thirdPartition := Radial.partition third start

/-- Adopt the existing original first partition and both other actual stored physical partitions. -/
private def partitions : DependentVector fun entry : Fin 3 =>
    Purelib.Geometry.Rectangle.AxisPartition 0 1 (Radial.cuts (points (starts entry)) (points (finishes entry))) :=
  .cons (size := 2) actual (.cons (size := 1) secondPartition (.cons (size := 0) thirdPartition .nil))

/-- The actual second edge retains its original two bounded axis cells in order. -/
private theorem second_word : secondPartition.intervals =
    [Radial.cellAt secondPartition ⟨0, by decide⟩, Radial.cellAt secondPartition ⟨1, by decide⟩] := rfl

/-- Both genuine second-edge cells avoid the included positive-axis cut in their retained independent scan. -/
private theorem second_crossings : secondComparison.traversal.crossings = 0 := by
  have count := Radial.Winding.partition_crossings finish third secondCurve rfl secondWhole 5
    secondComparison secondPartition
  rewrite [second_word] at count
  dsimp only [List.foldr] at count
  have firstQuadrant : Radial.quadrant finish third (Radial.cellAt secondPartition ⟨0, by decide⟩) = 1 := by decide
  have lastQuadrant : Radial.quadrant finish third (Radial.cellAt secondPartition ⟨1, by decide⟩) = 2 := by decide
  rewrite [firstQuadrant, lastQuadrant] at count
  exact count.trans (by decide)

/-- The actual third edge retains its original two bounded axis cells in order. -/
private theorem third_word : thirdPartition.intervals =
    [Radial.cellAt thirdPartition ⟨0, by decide⟩, Radial.cellAt thirdPartition ⟨1, by decide⟩] := rfl

/-- The genuine final fourth-quadrant cell has two negative imaginary endpoints and hence no positive-cut crossing. -/
private theorem third_crossings : thirdComparison.traversal.crossings = 0 := by
  have count := Radial.Winding.partition_crossings third start thirdCurve rfl thirdWhole 5
    thirdComparison thirdPartition
  rewrite [third_word] at count
  dsimp only [List.foldr] at count
  have firstQuadrant : Radial.quadrant third start (Radial.cellAt thirdPartition ⟨0, by decide⟩) = 2 := by decide
  have lastQuadrant : Radial.quadrant third start (Radial.cellAt thirdPartition ⟨1, by decide⟩) = 3 := by decide
  rewrite [firstQuadrant, lastQuadrant] at count
  have initial : thirdWhole.edge.imagPart.eval (Radial.cellAt thirdPartition ⟨1, by decide⟩).lower = -3 / 2 :=
    (segment_edge_imaginary third start thirdWhole _).trans (by decide)
  have terminal : thirdWhole.edge.imagPart.eval (Radial.cellAt thirdPartition ⟨1, by decide⟩).upper = -1 :=
    (segment_edge_imaginary third start thirdWhole _).trans (by decide)
  rewrite [initial, terminal] at count
  exact count.trans (by decide)

/-- The original three independent scanner caches derive exactly one positive-cut traversal for the actual triangle. -/
private theorem triangle_crossings : Primitive.wordCrossings comparisons [0, 1, 2] = 1 := by
  rewrite [Primitive.wordCrossings_eq]
  change comparison.traversal.crossings +
    (secondComparison.traversal.crossings + (thirdComparison.traversal.crossings + 0)) = (1 : Int)
  rewrite [crossings_eq_one, second_crossings, third_crossings]
  decide

/-- Two traversals of the same actual triangle add the same retained scanner counts without another scan. -/
example : Primitive.wordCrossings comparisons (([0, 1, 2] : List (Fin 3)) ++ [0, 1, 2]) = 2 := by
  rewrite [Primitive.wordCrossings_append, triangle_crossings]
  decide

/-- The two original first incidences form a genuine open path between its actual nominal vertices. -/
private theorem openPath : PathBoundary.PathEndpoints starts finishes [0, 1] 0 2 := .cons (.cons (.nil 2))

/-- The three original incidences close at the actual original nominal source vertex. -/
private theorem closedPath : PathBoundary.PathEndpoints starts finishes [0, 1, 2] 0 0 := .cons (.cons (.cons (.nil 0)))

/-- Materialize one actual primitive bank and its three actual row readings once for the supplied period preparation. -/
private def realized {request : CertifiedProgram.Request} (prepared : period.Prepared request) :=
  let original := primitives prepared
  let rows := Primitive.rowValues points starts finishes partitions original.2
  (original, rows)

/-- The realized word retains each same original period cell in its once-built primitive bank. -/
private theorem realized_cells {request : CertifiedProgram.Request} (prepared : period.Prepared request)
    (entry : Quadrant) : (realized prepared).1.1 entry = periodSource.preparedCell period rfl prepared entry :=
  Primitive.ofPrepared_cells periodSource period rfl prepared entry

/-- The realized word retains the actual original primitive of each same stored period cell. -/
private theorem realized_bank {request : CertifiedProgram.Request} (prepared : period.Prepared request)
    (entry : Quadrant) : (realized prepared).1.2.get entry =
      DensePrimitive.ofPolynomial
        (Cell.Primitive.displacedPolynomial
          ((realized prepared).1.1 entry)) Cell.Primitive.unitBox :=
  Primitive.ofPrepared_bank periodSource period rfl prepared entry

/-- Every stored realized row reads the exact original partition and the same retained primitive bank. -/
private theorem realized_rows {request : CertifiedProgram.Request} (prepared : period.Prepared request)
    (entry : Fin 3) :
    (realized prepared).2 entry = gaussianSum
      ((partitions.get entry).intervals.map
        (Primitive.cellValue (realized prepared).1.2 (points (starts entry)) (points (finishes entry)))) :=
  Primitive.rowValues_get points starts finishes partitions (realized prepared).1.2 entry

/-- All original first-edge geometry, scan and partition caches remain the exact adopted entries. -/
example : curves 0 = source ∧ whole.get 0 = JoinedCells.whole ∧ comparisons.get 0 = comparison ∧
    partitions.get 0 = actual := ⟨rfl, rfl, rfl, rfl⟩

/-- An actual multi-edge open word has its original endpoint source residual and independent period correction. -/
example {request : CertifiedProgram.Request} (prepared : period.Prepared request) :
    gaussianSum ([0, 1].map (realized prepared).2) =
      Primitive.pointValue (realized prepared).1.2 prepared ⟨third.re, third.im⟩ -
        Primitive.pointValue (realized prepared).1.2 prepared ⟨start.re, start.im⟩ +
          (Primitive.wordCrossings comparisons [0, 1] : Canonical) * prepared.cache.sample :=
  Primitive.word_increment periodSource period rfl prepared (realized prepared).1.1
    (realized_cells prepared) (realized prepared).1.2 (realized_bank prepared)
    (Vertex := Fin 3) (count := 3) points starts finishes curves curves_original
    whole comparisons partitions (realized prepared).2 (realized_rows prepared)
    (word := [0, 1]) (first := 0) (last := 2) openPath

/-- The actual closed triangle cancels the same endpoint potential and derives precisely one same-cache period. -/
example {request : CertifiedProgram.Request} (prepared : period.Prepared request) :
    gaussianSum ([0, 1, 2].map (realized prepared).2) = prepared.cache.sample := by
  have actual := Primitive.closed_word_increment periodSource period rfl prepared (realized prepared).1.1
    (realized_cells prepared) (realized prepared).1.2 (realized_bank prepared)
    (Vertex := Fin 3) (count := 3) points starts finishes curves curves_original
    whole comparisons partitions (realized prepared).2 (realized_rows prepared) closedPath
  rewrite [triangle_crossings] at actual
  change _ = (1 : Canonical) * prepared.cache.sample at actual
  exact actual.trans (by ring1)

/-- The same generic original path construction covers an empty word without a direction or artificial edge. -/
example {request : CertifiedProgram.Request} (prepared : period.Prepared request) :
    gaussianSum (([] : List (Fin 3)).map (realized prepared).2) =
      (Primitive.wordCrossings comparisons [] : Canonical) * prepared.cache.sample :=
  Primitive.closed_word_increment periodSource period rfl prepared (realized prepared).1.1
    (realized_cells prepared) (realized prepared).1.2 (realized_bank prepared)
    (Vertex := Fin 3) (count := 3) points starts finishes curves curves_original
    whole comparisons partitions (realized prepared).2 (realized_rows prepared) (.nil 0)

/-- The same retained caches traverse the actual closed physical triangle twice through original path append. -/
example {request : CertifiedProgram.Request} (prepared : period.Prepared request) :
    gaussianSum
        ((([0, 1, 2] : List (Fin 3)) ++ [0, 1, 2]).map (realized prepared).2) =
      (Primitive.wordCrossings comparisons (([0, 1, 2] : List (Fin 3)) ++ [0, 1, 2]) : Canonical) *
        prepared.cache.sample :=
  Primitive.closed_word_increment periodSource period rfl prepared (realized prepared).1.1
    (realized_cells prepared) (realized prepared).1.2 (realized_bank prepared)
    (Vertex := Fin 3) (count := 3) points starts finishes curves curves_original
    whole comparisons partitions (realized prepared).2 (realized_rows prepared) (closedPath.append closedPath)

/-- Retain the actual original raw readings once, separately from all independent scanner counts. -/
private def raws := Primitive.rawValues whole

/-- Retain each actual original scanner displacement once, including both original endpoint caches. -/
private def turns := Primitive.turnValues comparisons

/-- Every stored raw reading retains its same original prepared polynomial edge. -/
private theorem raws_original (entry : Fin 3) : raws entry = (whole.get entry).edge.doubledWinding :=
  Primitive.rawValues_get whole entry

/-- Every stored turn retains its same actual original traversal and endpoint normalizations. -/
private theorem turns_original (entry : Fin 3) : turns entry = (comparisons.get entry).traversal.turn :=
  Primitive.turnValues_get comparisons entry

/-- Actual first-edge scanner zero exclusion supplies its original physical source nonvanishing. -/
example : points (starts 0) ≠ 0 :=
  Primitive.initial_nonzero points starts finishes curves curves_original whole comparisons 0

/-- Actual terminal scanner zero exclusion supplies the open prefix's original physical target nonvanishing. -/
example : points (finishes 1) ≠ 0 :=
  Primitive.terminal_nonzero points starts finishes curves curves_original whole comparisons 1

/-- The open prefix retains both original included-cut endpoint phases and its independently scanned correction. -/
example : ([0, 1] : List (Fin 3)).foldr (fun entry total => raws entry + total) 0 =
    Cut.quarterPhase (Sign.ofCoordinate (points 2).re) (Sign.ofCoordinate (points 2).im) -
      Cut.quarterPhase (Sign.ofCoordinate (points 0).re) (Sign.ofCoordinate (points 0).im) +
        4 * Primitive.wordCrossings comparisons [0, 1] := by
  have actual := Primitive.word_raw_eq (Vertex := Fin 3) (count := 3)
    points starts finishes curves curves_original whole comparisons raws raws_original
    (word := [0, 1]) (first := 0) (last := 2) openPath
  exact actual

/-- The original cached endpoint directions supply the actual open lifted displacement and same scanner count. -/
example : Lifted.sum (by decide : (0 : Rational) < 5) turns [0, 1] = Lifted.compose
    (Lifted.compose (Lifted.positiveTurn (by decide) (comparisons.get 0).traversal.initial.direction).inverse
      (Lifted.positiveTurn (by decide) (comparisons.get 1).traversal.terminal.direction))
    (Lifted.integerTurns (by decide) (Primitive.wordCrossings comparisons [0, 1])) :=
  Primitive.word_turn points starts finishes curves curves_original whole comparisons (by decide) turns turns_original
    openPath (comparisons.get 0).traversal.initial.direction (comparisons.get 1).traversal.terminal.direction
    (Primitive.initial_direction_value points starts finishes curves curves_original whole comparisons 0)
    (Primitive.terminal_direction_value points starts finishes curves curves_original whole comparisons 1)

/-- The actual closed triangle derives one signed complete turn from those same retained original displacements. -/
example : Lifted.sum (by decide : (0 : Rational) < 5) turns [0, 1, 2] = Lifted.integerTurns (by decide) 1 := by
  have actual := Primitive.closed_word_turn points starts finishes curves curves_original whole comparisons
    (by decide) turns turns_original closedPath
  rewrite [triangle_crossings] at actual
  exact actual

/-- Its actual original closed raw readings retain the factor four through the independently scanned count. -/
example : ([0, 1, 2] : List (Fin 3)).foldr (fun entry total => raws entry + total) 0 = 4 := by
  have actual := Primitive.closed_word_raw_eq points starts finishes curves curves_original whole comparisons
    raws raws_original closedPath
  rewrite [triangle_crossings] at actual
  exact actual.trans (by decide)

/-- The actual primitive source sum reads the winding of the same retained closed lifted word. -/
example {request : CertifiedProgram.Request} (prepared : period.Prepared request) :
    gaussianSum ([0, 1, 2].map (realized prepared).2) =
      ((Lifted.sum (by decide : (0 : Rational) < 5) turns [0, 1, 2]).winding : Canonical) * prepared.cache.sample := by
  have source := Primitive.closed_word_increment periodSource period rfl prepared (realized prepared).1.1
    (realized_cells prepared) (realized prepared).1.2 (realized_bank prepared)
    (Vertex := Fin 3) (count := 3) points starts finishes curves curves_original
    whole comparisons partitions (realized prepared).2 (realized_rows prepared) closedPath
  have winding := Primitive.closed_word_winding points starts finishes curves curves_original whole comparisons
    (by decide) turns turns_original closedPath
  rewrite [← winding] at source
  exact source

end Words

end SourcePrimitives

end JoinedCells

end TestPurelib.Geometry.Rational.RadialSegments
