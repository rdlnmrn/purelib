module

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Base
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Traces
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Traces.Sources
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.Traces.SourcesChordsAnchors
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.Traces.SourcesChordsAnchorsSewing
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Corner
import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.Relative
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.RelativeScans
import Purelib.RationalFunctions.Curve.Differential

public import Purelib.Geometry.Plane.Metric.Frame
import Purelib.Geometry.Plane.Point.RationalMap.Contraction
import Purelib.Polynomial.Dense.Gaussian.Path.Segment.Coordinate
public import Purelib.Geometry.Rational.Polygon.Turning.Realization
import Purelib.Geometry.Rational.Polygon.Turning.Realization.Source.Observation
public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Observation
import Purelib.Geometry.Rational.Plane.Turn.Path.Filling.Grid.Jacobian
public import Purelib.RationalFunctions.Curve.Turning
public import Purelib.RationalFunctions.Curve.Canonical.Line.Segment
public import Purelib.Data.Rat.Interval.Basic
public import Purelib.Geometry.Rational.Polygon.Turning.Realization.Source
import Purelib.Examples.RationalFunctions.MappedBoxSewing.Base
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange
import Purelib.Geometry.Plane.Metric.Connection.Scaled
import Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange.Curve
public import Purelib.RationalFunctions.Curve.Basic
import Purelib.Polynomial.Clearance.Pair.Basic
public import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Geometry.Plane.Point.RationalMap.Curve
import Purelib.RationalFunctions.Curve.Turning.Map
public import Purelib.Data.Vector.Dependent
public import Purelib.Data.Vector.Basic
import Purelib.Geometry.Plane.Metric.Curvature.Expressions
import Purelib.Geometry.Plane.Metric.Connection.Expressions
public import Purelib.Geometry.Plane.Metric.Field.DeterminantFactor.Frame
import Purelib.Geometry.Plane.Metric.Field.Pullback
public import Purelib.Geometry.Plane.Metric.Field
import Purelib.Geometry.Plane.Metric.Gram
public import Purelib.Geometry.Plane.Point.Basic
public import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.Polynomial.Multivariate.Sparse
import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring
import Purelib.Polynomial.Dense.Gaussian.Monomial.Coordinate
import Purelib.Algebra.Quadratic.Pair.Parameter
public import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Multivariate.Evaluation
public import Purelib.Polynomial.Dense.Rational.Pair.Path.Basic
import Purelib.Algebra.Quadratic.Pair.Basic
import Purelib.Approximation.Gaussian.Name.Coherent
public import Purelib.Data.Gaussian.Basic

/-!
# Local positive frame density on the original radial chart
The original chart and pullback caches remain private in their parent, whose
bodies are needed for the actual finite determinant identity. The same signed
Jacobian is positive on the retained unit box and negative on another admitted
component of this same source metric. A local factor constructs the original
parameter map and frame there without asserting a positive global extension.
The retained scalar, map and frame caches are built once outside readers.
-/
open Purelib.Data.Rat.Fraction.Cast.Order (natCast_pos_direct)

namespace Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary (Family)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane.Metric.Field (DeterminantFactor Differential)
open Purelib.Geometry.Plane.Metric.Connection (Scaled)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
namespace Jacobian.Boundary.PhysicalSources.Relative.Corners

open Purelib.Data.Gaussian
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rational.Plane.Turn.Path
open Purelib.Geometry.Rational.Polygon.Turning (Segment Realization Chain)
open Purelib.Geometry.Rational.Polygon.Turning.Realization (Sources)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source
open Traces.Sources.Chords
open Traces.Sources.Chords.Anchors

/-- The corner vertex remains the terminal point of its original source preparation. -/
public abbrev vertex (side : Fin 4) := (sourcePreparations.get side).chartPoint 1

/-- Retain only the missing source differentials at the actual four corner vertices. -/
@[expose] public def data : DependentVector fun side : Fin 4 =>
    Differential sourceMetric (vertex side) (unitSourceAdmitted side 1 (by decide) (by decide)) :=
  .ofFn fun side => unitSourceData side 1 (by decide) (by decide)

/-- Every saved vertex differential is the same original point-cache construction. -/
public theorem data_original (side : Fin 4) :
    data.get side = unitSourceData side 1 (by decide) (by decide) :=
  DependentVector.ofFn_get _ side

/-- Retain each actual positive signed-density frame on that same cached differential once. -/
@[expose] public def frames : DependentVector fun side : Fin 4 =>
    Metric.Gram.Frame (data.get side).form
      (localFactor.parameterMap (data.get side) (source_domain side 1 (by decide) (by decide)))
      (⟨1, 0⟩ : Point Rational) :=
  .ofFn fun side => localFactor.frame (data.get side) (source_domain side 1 (by decide) (by decide))

/-- Each frame is the exact original local-density construction on its retained differential. -/
private theorem frame_original (side : Fin 4) : frames.get side =
    localFactor.frame (data.get side) (source_domain side 1 (by decide) (by decide)) :=
  DependentVector.ofFn_get _ side

/-- The original frame reads its full actual metric row and signed determinant factor. -/
public theorem frame_matrix (side : Fin 4) : (frames.get side).map.matrix =
    ⟨(1 + (vertex side).y ^ 2) ^ 2,
      2 * (1 + (vertex side).x) * ((vertex side).y * (1 + (vertex side).y ^ 2)),
      0, 2 * (1 + (vertex side).x) * (1 + (vertex side).y ^ 2)⟩ := by
  rewrite [(frames.get side).first_axis_matrix, localFactor.parameterMap_factor,
    (data.get side).form_eq]
  change (⟨sourceMetric.xx.eval (Point.environment (vertex side)),
    sourceMetric.xy.eval (Point.environment (vertex side)), 0,
    sourceDensity.eval (Point.environment (vertex side))⟩ : Matrix Rational) = _
  rewrite [first_value, mixed_value, density_value]
  rfl

/-- Cache the true outgoing source-frame endpoints without replacing the original source velocities. -/
@[expose] public def starts : VectorData Canonical 4 := vectorOfFn fun side =>
  let actual := Point.Vector.transform (frames.get side).map.matrix (sourceVelocities.get side)
  ⟨actual.x, actual.y⟩

/-- Cache the true following source-frame endpoints at the same original corner vertex. -/
@[expose] public def finishes : VectorData Canonical 4 := vectorOfFn fun side =>
  let actual := Point.Vector.transform (frames.get side).map.matrix
    (sourceVelocities.get (Sewing.following.get side))
  ⟨actual.x, actual.y⟩

/-- The first endpoint preserves the complete actual frame and its original outgoing velocity. -/
public theorem start_original (side : Fin 4) : starts.get side =
    let actual := Point.Vector.transform (frames.get side).map.matrix (sourceVelocities.get side)
    (⟨actual.x, actual.y⟩ : Canonical) := vectorOfFn_apply _ side

/-- The last endpoint preserves the same actual frame and the next original velocity. -/
public theorem finish_original (side : Fin 4) : finishes.get side =
    let actual := Point.Vector.transform (frames.get side).map.matrix
      (sourceVelocities.get (Sewing.following.get side))
    (⟨actual.x, actual.y⟩ : Canonical) := vectorOfFn_apply _ side

/-- Construct only the missing source-frame corner curves from their actual retained endpoints. -/
@[expose] public def curves : VectorData RationalCurve 4 := vectorOfFn fun side =>
  Line.segment (starts.get side) (finishes.get side)

/-- Each saved curve is the original affine procedure on those same complete endpoint readings. -/
public theorem curve_original (side : Fin 4) : curves.get side =
    Line.segment (starts.get side) (finishes.get side) := vectorOfFn_apply _ side

/-- The whole corner is the actual retained ray map transformed by the same original vertex frame. -/
public theorem point_original (side : Fin 4) (time : Rational) :
    (curves.get side).point time =
      let actual := Point.Vector.transform (frames.get side).map.matrix
        ((Jacobian.Corner.fields.get side).vectors.eval (⟨1, time⟩ : Point Rational))
      (⟨actual.x, actual.y⟩ : Canonical) := by
  rewrite [curve_original, Line.segment_point, start_original, finish_original,
    (Jacobian.Corner.fields.get side).vectors_original, RationalMap.Contraction.rays_eval]
  apply Basic.ext
  all_goals dsimp only [Point.Vector.transform]
  all_goals ring1

/-- A matching original source point gives the same actual retained frame map, including its signed density factor. -/
private theorem frame_at (side sourceSide : Fin 4) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1)
    (same : (sourcePreparations.get sourceSide).chartPoint time = vertex side) :
    (localFactor.frame (unitSourceData sourceSide time lower upper)
      (source_domain sourceSide time lower upper)).map = (frames.get side).map := by
  apply (frames.get side).map_congr
    (localFactor.frame (unitSourceData sourceSide time lower upper)
      (source_domain sourceSide time lower upper))
  · exact (unitSourceData sourceSide time lower upper).form_eq.trans
      ((congrArg sourceMetric.formAt same).trans (data.get side).form_eq.symm)
  · rewrite [localFactor.parameterMap_factor, localFactor.parameterMap_factor]
    exact congrArg (fun point : Point Rational => sourceDensity.eval (Point.environment point)) same
  · rfl

/-- Scalar transport compares actual frame and velocity readings without unfolding either retained curve. -/
private theorem frame_position_at (side sourceSide : Fin 4) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1)
    (same : (sourcePreparations.get sourceSide).chartPoint time = vertex side) :
    (retained.get sourceSide).preparation.position 1 time =
      let value := Point.Vector.transform (frames.get side).map.matrix (sourceVelocities.get sourceSide)
      (⟨value.x, value.y⟩ : Pair Rational 1) := by
  have matrix := congrArg (fun value : Matrix.Invertible Rational =>
    value.matrix) (frame_at side sourceSide time lower upper same)
  have coordinate := congrArg₂ (fun matrix : Matrix Rational => fun velocity : Point Rational =>
    (⟨(Point.Vector.transform matrix velocity).x,
      (Point.Vector.transform matrix velocity).y⟩ : Pair Rational 1)) matrix (source_tangent sourceSide time)
  exact (frame_position sourceSide time lower upper).trans coordinate

/-- The corner's actual initial point is the same retained terminal point of the preceding Relative curve. -/
private theorem leaving_point (side : Fin 4) : (curves.get side).point 0 =
    (retained.get side).horizontal.curve.point 1 := by
  have actual := frame_position_at side side 1 (by decide) (by decide) rfl
  have reading := congrArg (fun value : Pair Rational 1 => (⟨value.re, value.im⟩ : Canonical)) actual.symm
  apply Eq.trans ?_ reading
  rewrite [curve_original, (Line.segment_endpoints (starts.get side) (finishes.get side)).1,
    start_original]
  rfl

/-- The corner's actual terminal point is the same retained initial point of the following Relative curve. -/
private theorem arriving_point (side : Fin 4) : (curves.get side).point 1 =
    (retained.get (Sewing.following.get side)).horizontal.curve.point 0 := by
  have same := (Jacobian.Corner.source_meets side).symm
  have actual := frame_position_at side (Sewing.following.get side) 0 (by decide) (by decide) same
  have reading := congrArg (fun value : Pair Rational 1 => (⟨value.re, value.im⟩ : Canonical)) actual.symm
  apply Eq.trans ?_ reading
  rewrite [curve_original, (Line.segment_endpoints (starts.get side) (finishes.get side)).2,
    finish_original]
  rfl

/-- The first corner endpoint values retain the actual nonidentity source frame at each original vertex. -/
@[expose] public def startValues : VectorData Canonical 4 :=
  .cons ⟨1, 0⟩ (.cons ⟨8, 8⟩ (.cons ⟨-4, 0⟩ (.cons ⟨0, -2⟩ .nil)))

/-- The following corner endpoint values preserve the actual signed source velocities in the same frames. -/
@[expose] public def finishValues : VectorData Canonical 4 :=
  .cons ⟨0, 4⟩ (.cons ⟨-4, 0⟩ (.cons ⟨-4, -4⟩ (.cons ⟨1, 0⟩ .nil)))

/-- Exact scalar readbacks derive every outgoing endpoint from the retained source metric and frame. -/
public theorem start_value (side : Fin 4) : starts.get side = startValues.get side := by
  rewrite [start_original, frame_matrix]
  dsimp only [vertex]
  rewrite [source_point]
  rcases side_cases side with rfl | rfl | rfl | rfl <;> decide

/-- Exact scalar readbacks derive every following endpoint from the same retained source frame. -/
public theorem finish_value (side : Fin 4) : finishes.get side = finishValues.get side := by
  rewrite [finish_original, frame_matrix]
  dsimp only [vertex]
  rewrite [source_point]
  rcases side_cases side with rfl | rfl | rfl | rfl <;> decide

/-- Each true source-frame corner has a nonzero oriented endpoint determinant in its own coordinates. -/
public theorem noncollinear (side : Fin 4) :
    (starts.get side).re * (finishes.get side).im -
      (starts.get side).im * (finishes.get side).re ≠ 0 := by
  rewrite [start_value, finish_value]
  rcases side_cases side with rfl | rfl | rfl | rfl <;> decide

/-- Retain each missing original quotient derivative and cleared edge preparation once. -/
@[expose] public def preparations : DependentVector fun side : Fin 4 =>
    RationalCurve.Turning.Prepared (curves.get side) 0 1 := .ofFn fun side => .ofCurve (curves.get side) 0 1

/-- Every actual source-frame corner curve has its original unit denominator on the whole interval. -/
public theorem denominator (side : Fin 4) (time : Rational) : (curves.get side).denominatorAt time = 1 :=
  (congrArg (fun curve : RationalCurve => curve.denominatorAt time) (curve_original side)).trans
    (Line.segment_denominator _ _ _)

/-- The saved corner preparations retain the exact forward unit interval. -/
public theorem proper (side : Fin 4) :
    (preparations.get side).edge.start < (preparations.get side).edge.stop :=
  ((preparations.get side).edge_start).trans_lt
    ((by decide : (0 : Rational) < 1).trans_eq (preparations.get side).edge_stop.symm)

/-- The saved real edge reads the same original affine coordinate on the retained curve. -/
public theorem edge_real (side : Fin 4) (time : Rational) :
    (preparations.get side).edge.realPart.eval time =
      (starts.get side).re + time * ((finishes.get side).re - (starts.get side).re) := by
  have actual := Line.segment_edge_real _ _ ((preparations.get side).cast (curve_original side)) time
  rewrite [RationalCurve.Turning.Prepared.cast_edge] at actual
  exact actual

/-- The saved imaginary edge reads the same original affine coordinate on the retained curve. -/
public theorem edge_imaginary (side : Fin 4) (time : Rational) :
    (preparations.get side).edge.imagPart.eval time =
      (starts.get side).im + time * ((finishes.get side).im - (starts.get side).im) := by
  have actual := Line.segment_edge_imaginary _ _ ((preparations.get side).cast (curve_original side)) time
  rewrite [RationalCurve.Turning.Prepared.cast_edge] at actual
  exact actual

/-- The original affine endpoint determinant supplies the actual zero-excluding corner clearance. -/
private def clearances : DependentVector fun side : Fin 4 =>
    Purelib.Polynomial.Clearance.Pair.Basic.Certificate
      (preparations.get side).edge.realPart (preparations.get side).edge.imagPart
      ⟨0, 1, by decide⟩ := .ofFn fun side =>
  Purelib.Polynomial.Dense.Gaussian.Path.Segment.affine_clearance (preparations.get side).edge
    (starts.get side) (finishes.get side)
    (edge_real side) (edge_imaginary side)
    (noncollinear side) ⟨0, 1, by decide⟩

/-- The retained formal quotient derivative reads the actual affine source-frame endpoint displacement. -/
public theorem tangent_original (side : Fin 4) (time : Rational) :
    (preparations.get side).tangent 1 time =
      let velocity := Point.Vector.displacement (sourceVelocities.get side)
        (sourceVelocities.get (Sewing.following.get side))
      let actual := Point.Vector.transform (frames.get side).map.matrix velocity
      (⟨actual.x, actual.y⟩ : Pair Rational 1) := by
  have original := (preparations.get side).differential.cast_tangent (curve_original side) time
  have actual := Line.segment_tangent (starts.get side) (finishes.get side)
    ((preparations.get side).differential.cast (curve_original side)) time
  have reading := congrArg (fun value : Canonical => (⟨value.re, value.im⟩ : Pair Rational 1))
    (original.symm.trans actual)
  apply reading.trans
  rewrite [start_original, finish_original]
  apply Pair.ext
  all_goals dsimp only [Point.Vector.transform, Point.Vector.displacement,
    Basic.sub_re, Basic.sub_im]
  all_goals ring1

/-- The interval-indexed certificate family keeps each same original corner edge owner. -/
@[expose] public def Clearance (side : Fin 4) (interval : Interval.Bounds) : Type :=
  Purelib.Polynomial.Clearance.Pair.Basic.Certificate
    (preparations.get side).edge.realPart (preparations.get side).edge.imagPart interval

/-- Interval transport adopts the same complete zero-excluding affine corner certificate. -/
public def edgeClearance (side : Fin 4) : Clearance side
    ⟨(preparations.get side).edge.start, (preparations.get side).edge.stop, (proper side).le⟩ := by
  have same := Traces.Sources.interval_original (proper side).le
    (preparations.get side).edge_start (preparations.get side).edge_stop
  exact Eq.ndrec (motive := Clearance side) (clearances.get side) same.symm

/-- Scan the actual four source-frame corner edges independently once from their own retained clearances. -/
@[expose] public def scans : DependentVector fun side : Fin 4 => Winding.Comparison (preparations.get side).edge 1 :=
  .ofFn fun side => Winding.Comparison.scan (preparations.get side).edge (by decide)
    (proper side) (edgeClearance side)

/-- Every corner comparison is the complete original scan on that same independently retained edge. -/
private theorem scan_original (side : Fin 4) : scans.get side =
    Winding.Comparison.scan (preparations.get side).edge (by decide) (proper side) (edgeClearance side) :=
  DependentVector.ofFn_get _ side

/-- The same independent corner traversal retains the actual whole unit interval. -/
public theorem scan_interval (side : Fin 4) : (scans.get side).interval = ⟨0, 1, by decide⟩ := by
  apply (congrArg Winding.Comparison.interval (scan_original side)).trans
  change (⟨(preparations.get side).edge.start, (preparations.get side).edge.stop,
    (proper side).le⟩ : Interval.Bounds) = ⟨0, 1, by decide⟩
  exact Traces.Sources.interval_original (proper side).le
    (preparations.get side).edge_start (preparations.get side).edge_stop

/-- Actual side/corner point incidence identifies the independently computed terminal and initial sample directions. -/
public theorem leaving_phase (side : Fin 4) :
    (Scans.scans.get side).traversal.terminal.direction = (scans.get side).traversal.initial.direction := by
  have first := congrArg Interval.Bounds.lower (scan_interval side)
  have last := congrArg Interval.Bounds.upper (Scans.scan_interval side)
  apply (retained.get side).preparation.sample_direction_eq_of_point_eq (preparations.get side) 1 _ _
    (Scans.scans.get side).traversal.terminal (scans.get side).traversal.initial
  · intro zero
    exact (by decide : (1 : Canonical) ≠ 0) ((Scans.relative_denominator side _).symm.trans zero)
  · intro zero
    exact (by decide : (1 : Canonical) ≠ 0) ((denominator side _).symm.trans zero)
  · exact (congrArg (fun time : Rational => (retained.get side).horizontal.curve.point time) last).trans
      ((leaving_point side).symm.trans
        (congrArg (fun time : Rational => (curves.get side).point time) first).symm)

/-- Actual corner/following-side incidence identifies both separately retained original scan directions. -/
public theorem arriving_phase (side : Fin 4) :
    (scans.get side).traversal.terminal.direction =
      (Scans.scans.get (Sewing.following.get side)).traversal.initial.direction := by
  have first := congrArg Interval.Bounds.lower (Scans.scan_interval (Sewing.following.get side))
  have last := congrArg Interval.Bounds.upper (scan_interval side)
  apply (preparations.get side).sample_direction_eq_of_point_eq
    (retained.get (Sewing.following.get side)).preparation 1 _ _
    (scans.get side).traversal.terminal (Scans.scans.get (Sewing.following.get side)).traversal.initial
  · intro zero
    exact (by decide : (1 : Canonical) ≠ 0) ((denominator side _).symm.trans zero)
  · intro zero
    exact (by decide : (1 : Canonical) ≠ 0)
      ((Scans.relative_denominator (Sewing.following.get side) _).symm.trans zero)
  · exact (congrArg (fun time : Rational => (curves.get side).point time) last).trans
      ((arriving_point side).trans
        (congrArg (fun time : Rational =>
          (retained.get (Sewing.following.get side)).horizontal.curve.point time) first).symm)

/-- Normalize only each missing actual corner chord while retaining its own independent signed traversal. -/
@[expose] public def segments : DependentVector fun side : Fin 4 =>
    Segment (scans.get side).traversal.initial.direction (scans.get side).traversal.turn := .ofFn fun side =>
  Segment.ofNoncollinearComparison (scans.get side) (starts.get side) (finishes.get side)
    (edge_real side) (edge_imaginary side) (preparations.get side).edge_start
    (preparations.get side).edge_stop (noncollinear side)

/-- The actual normalized source-frame chord retains the original terminal scan direction. -/
private theorem segment_product (side : Fin 4) :
    (segments.get side).product = (scans.get side).traversal.terminal.direction := by
  dsimp only [segments]
  rewrite [DependentVector.ofFn_get]
  exact Segment.ofNoncollinearComparison_product _ _ _ _ _ _ _ _

/-- The same normalization retains the full raw-four winding in its actual original cut convention. -/
private theorem segment_raw (side : Fin 4) :
    (segments.get side).edge.doubledWinding = (preparations.get side).edge.doubledWinding := by
  dsimp only [segments]
  rewrite [DependentVector.ofFn_get]
  exact Segment.ofNoncollinearComparison_raw _ _ _ _ _ _ _ _

/-- Construct only missing original radial source tuples on the same independently normalized corner chords. -/
@[expose] public def sources : DependentVector fun side : Fin 4 => (segments.get side).Sources :=
  .ofFn fun side => (segments.get side).sources

/-- The retained corner radial source reads the same full signed turn, count and cached raw-four winding. -/
private theorem source_readings (side : Fin 4) :
    (sources.get side).comparison.traversal.crossings = (scans.get side).traversal.crossings ∧
    (sources.get side).comparison.traversal.turn = (scans.get side).traversal.turn ∧
    (sources.get side).raw = (preparations.get side).edge.doubledWinding :=
  ⟨Segment.Sources.crossings_eq (scans.get side) (segments.get side) (sources.get side),
    (sources.get side).readings.2.1.trans (segments.get side).turn_eq,
    ((sources.get side).raw_original.trans (sources.get side).readings.2.2).trans (segment_raw side)⟩

/-- Reuse the actual preceding terminal endpoint tuple through the genuine independently scanned corner incidence. -/
@[expose] public def firstAnchors : DependentVector fun side : Fin 4 => Endpoint.Observation Anchors.canonical
    Anchors.canonicalFolds (scans.get side).traversal.initial.direction := .ofFn fun side =>
  (Scans.lastAnchor side).cast ((Scans.directions side).2.symm.trans (leaving_phase side))

/-- Reuse the actual following initial endpoint tuple through the same complete source-frame corner incidence. -/
@[expose] public def lastAnchors : DependentVector fun side : Fin 4 => Endpoint.Observation Anchors.canonical
    Anchors.canonicalFolds (scans.get side).traversal.terminal.direction := .ofFn fun side =>
  (Scans.firstAnchors.get (Sewing.following.get side)).cast
    ((Scans.directions (Sewing.following.get side)).1.symm.trans (arriving_phase side).symm)

/-- The corner's initial transport retains both complete saved endpoint folds. -/
public theorem first_fold (side : Fin 4) :
    (firstAnchors.get side).fold = (Scans.lastAnchor side).fold := by
  dsimp only [firstAnchors]
  rewrite [DependentVector.ofFn_get]
  exact Endpoint.Observation.cast_fold _ _

/-- The corner's terminal transport retains the following side's complete original endpoint folds. -/
public theorem last_fold (side : Fin 4) :
    (lastAnchors.get side).fold = (Scans.firstAnchors.get (Sewing.following.get side)).fold := by
  dsimp only [lastAnchors]
  rewrite [DependentVector.ofFn_get]
  exact Endpoint.Observation.cast_fold _ _

/-- The actual final source coefficient reads the same retained radial-circle polynomial. -/
private theorem last_value (point : Point Rational) :
    sourceMetric.yy.eval (Point.environment point) = 4 * (1 + point.x) ^ 2 * (1 + point.y ^ 2) := by
  rewrite [source_last, RationalFunction.eval_ofPolynomial]
  dsimp only [sourceRadius, slopeDenominator]
  simp only [-eq_self, -iff_self, Sparse.eval_mul,
    Sparse.eval_add, Sparse.eval_constant,
    Sparse.eval_atom, Sparse.eval_pow,
    Point.environment_zero, Point.environment_one]
  rfl

/-- The retained original source metric at the base vertex is genuinely diagonal with entries one and four. -/
private theorem base_form : (data.get 3).form = Metric.Gram.ofCoefficients 1 0 4 := by
  apply (data.get 3).form_eq.trans
  dsimp only [Metric.Field.formAt]
  rewrite [first_value, mixed_value, last_value]
  dsimp only [vertex]
  rewrite [source_point]
  rfl

/-- The same original base frame retains its nonidentity matrix with signed factor two. -/
private theorem base_frame : (frames.get 3).map.matrix = ⟨1, 0, 0, 2⟩ := by
  apply (frame_matrix 3).trans
  dsimp only [vertex]
  rewrite [source_point]
  rfl

/-- The base parameter map keeps the original density factor two in the source determinant four. -/
private theorem base_factor :
    (localFactor.parameterMap (data.get 3) (source_domain 3 1 (by decide) (by decide))).factor = 2 := by
  rewrite [localFactor.parameterMap_factor, density_value]
  dsimp only [vertex]
  rewrite [source_point]
  rfl

/-- The original one-segment realization uses that same independent corner turn and initial sample. -/
@[expose] public def original (side : Fin 4) : Realization (by decide : (0 : Rational) < 1)
    (fun _ : Unit => (scans.get side).traversal.turn)
    (scans.get side).traversal.initial.direction [()] :=
  .cons (segments.get side) (.nil (segments.get side).product)

/-- The source spine adopts the complete same corner radial tuple without rebuilding any of its caches. -/
@[expose] public def sourceSpine (side : Fin 4) : Realization.Sources (original side) :=
  ⟨sources.get side, PUnit.unit⟩

/-- The original corner realization ends at its same independent terminal sample. -/
private theorem original_terminal (side : Fin 4) :
    (original side).terminal = (scans.get side).traversal.terminal.direction := segment_product side

/-- The original one-cell chain has exactly its same independently computed signed corner count. -/
private theorem original_crossings (side : Fin 4) :
    (original side).chain.crossings = (scans.get side).traversal.crossings := by
  have clause {base : Direction (1 : Rational)} {lift : Lifted (1 : Rational)}
      (segment : Segment base lift) :
      (@Realization.cons (1 : Rational) Unit (by decide) (fun _ => lift) base () []
        segment (.nil segment.product)).chain.crossings = segment.comparison.traversal.crossings := by
    dsimp only [Realization.chain, Chain.crossings, Segment.compared]
    exact (Int.add_zero _).trans (Winding.Comparison.cast_crossings segment.comparison segment.edge_eq)
  exact (clause (segments.get side)).trans
    ((sources.get side).readings.1.symm.trans (source_readings side).1)

/-- The final endpoint view retains the same whole following anchor at the original corner realization index. -/
private def terminalAnchor (side : Fin 4) : Endpoint.Observation Anchors.canonical Anchors.canonicalFolds
    (original side).terminal := (lastAnchors.get side).cast (original_terminal side).symm

/-- The final corner realization transport preserves both actual supplied endpoint folds. -/
private theorem terminal_fold (side : Fin 4) :
    (terminalAnchor side).fold = (lastAnchors.get side).fold :=
  Endpoint.Observation.cast_fold (original_terminal side).symm (lastAnchors.get side)

/-- The corner observation family keeps the same full path, radial source and normalization indices. -/
public abbrev RadialObservation (side : Fin 4) :=
  Sources.Observation (original side) (sourceSpine side) 1 rfl

/-- The actual corner reading retains both adjacent whole anchors and its independently computed signed count. -/
public abbrev RadialReading (side : Fin 4) (actual : RadialObservation side) :=
  Endpoint.Reading actual.summary.folds.1 (firstAnchors.get side).fold.1 (lastAnchors.get side).fold.1
    Anchors.canonicalFolds.1 (scans.get side).traversal.crossings

/-- Cache the missing corner table observation and its completed canonical controller together once. -/
public def radialResults : DependentVector fun side : Fin 4 =>
    (actual : RadialObservation side) × RadialReading side actual := .ofFn fun side =>
  let originalValue := original side
  let sourceValue := sourceSpine side
  let actual : RadialObservation side := Sources.Observation.prepare originalValue sourceValue 1 rfl
  let reading : RadialReading side actual := actual.reading_ofFolds Anchors.canonical
    Anchors.canonicalFolds Anchors.canonicalOutput_original rfl
    Anchors.canonicalHeads Anchors.canonicalHead_original
    (firstAnchors.get side) (terminalAnchor side) actual.summary.folds.1
    (firstAnchors.get side).fold.1 (lastAnchors.get side).fold.1 (scans.get side).traversal.crossings
    rfl rfl (congrArg Prod.fst (terminal_fold side)) (actual.crossings_eq.trans (original_crossings side))
  ⟨actual, reading⟩

/-- Read the already retained complete corner radial observation without rerunning a factory. -/
@[expose] public def radialObservations (side : Fin 4) : RadialObservation side := (radialResults.get side).1

/-- The corner radial observation is the complete original factory on its same supplied source spine. -/
private theorem radial_observation_original (side : Fin 4) : radialObservations side =
    Sources.Observation.prepare (original side) (sourceSpine side) 1 rfl := by
  dsimp only [radialObservations, radialResults]
  rewrite [DependentVector.ofFn_get]
  rfl

/-- Read only the already completed canonical corner controller on both genuine adjacent anchors. -/
@[expose] public def radial_reading (side : Fin 4) : RadialReading side (radialObservations side) :=
  (radialResults.get side).2

end Jacobian.Boundary.PhysicalSources.Relative.Corners

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
