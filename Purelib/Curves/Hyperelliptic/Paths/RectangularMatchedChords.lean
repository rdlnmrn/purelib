module

import Purelib.Curves.Hyperelliptic.Integration.RectangularMatchedSideEndpoints
public import Purelib.Curves.Hyperelliptic.Paths.RectangularMatchedVerticalSideTrace
import Purelib.Data.Gaussian.Basic
import Purelib.Geometry.Rectangle.Partition.PreparedRectangleCuts
import Purelib.Integration.Readings.RectangularObservationAssembly
public import Purelib.Curves.Hyperelliptic.Paths.RectangularMatchedSideTrace
import Purelib.Geometry.Rectangle.Partition.RectangularObservationMesh
import Purelib.Geometry.Rectangle.Partition.PreparedAxisPartitions
import Purelib.Integration.InverseModel.RectangularInverseModels
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Integration.Periods.CenteredBilinearPath
import Purelib.Integration.Path.JoinedTrace
import Purelib.Integration.Readings.RectangularMatchedObservationSides
import Purelib.Geometry.Rectangle.Partition.RectangularPairedSegments
import Purelib.Approximation.InverseRootPolynomial
import Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions
import Purelib.Data.Vector.Basic
import Purelib.Topology.Polygon.Stokes
import Purelib.Integration.Rectangular.RectangularSegmentSplitting

@[expose] public section

/-! Canonical endpoint determinants of matched sides, independent of trace subdivision. -/
namespace Purelib.Integration.Readings.RectangularMatchedObservationSides.ObservationMesh

open Purelib.Approximation.InverseRootPolynomial (Box Gaussian Coordinate)
open Purelib.Topology.Polygon.Stokes (PrimitivePoint edgeArea)
open Purelib.Integration.Path.JoinedTrace (VertexTrace)
open Purelib.Integration.Periods.CenteredBilinearPath (Sample)
open Purelib.Curves.Hyperelliptic.Paths.RectangularDyadicPairedTrace (dyadicCount)
open Purelib.Integration.InverseModel.RectangularInverseModels (Geometry)
open Purelib.Integration.Rectangular.RectangularSegmentSplitting (GridCuts)
open Purelib.Geometry.Rectangle.Partition.RectangularObservationMesh (ObservationMesh)
open Purelib.Integration.Readings.RectangularMatchedObservationSides.ObservationMesh (MatchedHorizontalSide
  MatchedVerticalSide)

variable {leftColumns leftRows rightColumns rightRows : Nat}
  {leftGeometry : Geometry leftColumns leftRows} {rightGeometry : Geometry rightColumns rightRows}
  {leftCuts : GridCuts leftGeometry} {rightCuts : GridCuts rightGeometry} {leftBox rightBox : Box}
  {left : ObservationMesh leftCuts leftBox} {right : ObservationMesh rightCuts rightBox}

namespace MatchedHorizontalSide
variable {leftRow : Fin left.partition.y.intervals.length}
  {rightRow : Fin right.partition.y.intervals.length} {height : Coordinate}
  {side : MatchedHorizontalSide left right leftRow rightRow height} {depth : Nat}

/-- The chord area between the matched side's exact first and last left-owner primitive values. -/
def leftChord
  (side : MatchedHorizontalSide left right leftRow rightRow height)
    (values : Fin (leftColumns + 1) → Fin (leftRows + 1) → Gaussian → PrimitivePoint) : Gaussian :=
  edgeArea
    (values (side.pieces (Fin.cast left.boundaryColumns_eq 0)).leftColumn
      (side.pieces (Fin.cast left.boundaryColumns_eq 0)).leftRow
      (side.pieces (Fin.cast left.boundaryColumns_eq 0)).first)
    (values (side.pieces (Fin.cast left.boundaryColumns_eq (Fin.last left.boundaryColumns))).leftColumn
      (side.pieces (Fin.cast left.boundaryColumns_eq (Fin.last left.boundaryColumns))).leftRow
      (side.pieces (Fin.cast left.boundaryColumns_eq (Fin.last left.boundaryColumns))).last)

/-- The retained sample's endpoint term equals the original matched side's left chord. -/
theorem
  Trace.left_endpoint_eq_chord
  (trace : side.Trace depth)
    (values : Fin (leftColumns + 1) → Fin (leftRows + 1) → Gaussian → PrimitivePoint)
    {readings : Fin (trace.vertices.rest.length + 1) → PrimitivePoint}
    (sample : Sample readings)
    (readback : ∀ vertex, readings vertex = trace.leftValue values (trace.vertices.indexed vertex)) :
    sample.endpoint = side.leftChord values :=
  trace.left_endpoint values sample readback

/-- The chord area between the matched side's exact first and last right-owner primitive values. -/
def rightChord
  (side : MatchedHorizontalSide left right leftRow rightRow height)
    (values : Fin (rightColumns + 1) → Fin (rightRows + 1) → Gaussian → PrimitivePoint) : Gaussian :=
  edgeArea
    (values (side.pieces (Fin.cast left.boundaryColumns_eq 0)).rightColumn
      (side.pieces (Fin.cast left.boundaryColumns_eq 0)).rightRow
      (side.pieces (Fin.cast left.boundaryColumns_eq 0)).first)
    (values (side.pieces (Fin.cast left.boundaryColumns_eq (Fin.last left.boundaryColumns))).rightColumn
      (side.pieces (Fin.cast left.boundaryColumns_eq (Fin.last left.boundaryColumns))).rightRow
      (side.pieces (Fin.cast left.boundaryColumns_eq (Fin.last left.boundaryColumns))).last)

/-- The retained sample's endpoint term equals the original matched side's right chord. -/
theorem
  Trace.right_endpoint_eq_chord
  (trace : side.Trace depth)
    (values : Fin (rightColumns + 1) → Fin (rightRows + 1) → Gaussian → PrimitivePoint)
    {readings : Fin (trace.vertices.rest.length + 1) → PrimitivePoint}
    (sample : Sample readings)
    (readback : ∀ vertex, readings vertex = trace.rightValue values (trace.vertices.indexed vertex)) :
    sample.endpoint = side.rightChord values :=
  trace.right_endpoint values sample readback

end MatchedHorizontalSide

namespace MatchedVerticalSide
variable {leftColumn : Fin left.partition.x.intervals.length}
  {rightColumn : Fin right.partition.x.intervals.length} {horizontal : Coordinate}
  {side : MatchedVerticalSide left right leftColumn rightColumn horizontal} {depth : Nat}

/-- The chord area between the matched side's exact first and last left-owner primitive values. -/
def leftChord
  (side : MatchedVerticalSide left right leftColumn rightColumn horizontal)
    (values : Fin (leftColumns + 1) → Fin (leftRows + 1) → Gaussian → PrimitivePoint) : Gaussian :=
  edgeArea
    (values (side.pieces (Fin.cast left.boundaryRows_eq 0)).leftColumn
      (side.pieces (Fin.cast left.boundaryRows_eq 0)).leftRow
      (side.pieces (Fin.cast left.boundaryRows_eq 0)).first)
    (values (side.pieces (Fin.cast left.boundaryRows_eq (Fin.last left.boundaryRows))).leftColumn
      (side.pieces (Fin.cast left.boundaryRows_eq (Fin.last left.boundaryRows))).leftRow
      (side.pieces (Fin.cast left.boundaryRows_eq (Fin.last left.boundaryRows))).last)

/-- The retained sample's endpoint term equals the original matched side's left chord. -/
theorem
  Trace.left_endpoint_eq_chord
  (trace : side.Trace depth)
    (values : Fin (leftColumns + 1) → Fin (leftRows + 1) → Gaussian → PrimitivePoint)
    {readings : Fin (trace.vertices.rest.length + 1) → PrimitivePoint}
    (sample : Sample readings)
    (readback : ∀ vertex, readings vertex = trace.leftValue values (trace.vertices.indexed vertex)) :
    sample.endpoint = side.leftChord values :=
  trace.left_endpoint values sample readback

/-- The chord area between the matched side's exact first and last right-owner primitive values. -/
def rightChord
  (side : MatchedVerticalSide left right leftColumn rightColumn horizontal)
    (values : Fin (rightColumns + 1) → Fin (rightRows + 1) → Gaussian → PrimitivePoint) : Gaussian :=
  edgeArea
    (values (side.pieces (Fin.cast left.boundaryRows_eq 0)).rightColumn
      (side.pieces (Fin.cast left.boundaryRows_eq 0)).rightRow
      (side.pieces (Fin.cast left.boundaryRows_eq 0)).first)
    (values (side.pieces (Fin.cast left.boundaryRows_eq (Fin.last left.boundaryRows))).rightColumn
      (side.pieces (Fin.cast left.boundaryRows_eq (Fin.last left.boundaryRows))).rightRow
      (side.pieces (Fin.cast left.boundaryRows_eq (Fin.last left.boundaryRows))).last)

/-- The retained sample's endpoint term equals the original matched side's right chord. -/
theorem
  Trace.right_endpoint_eq_chord
  (trace : side.Trace depth)
    (values : Fin (rightColumns + 1) → Fin (rightRows + 1) → Gaussian → PrimitivePoint)
    {readings : Fin (trace.vertices.rest.length + 1) → PrimitivePoint}
    (sample : Sample readings)
    (readback : ∀ vertex, readings vertex = trace.rightValue values (trace.vertices.indexed vertex)) :
    sample.endpoint = side.rightChord values :=
  trace.right_endpoint values sample readback

end MatchedVerticalSide

end Purelib.Integration.Readings.RectangularMatchedObservationSides.ObservationMesh
