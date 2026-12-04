module

import Purelib.Examples.RationalFunctions.MappedBoxSewing.CoframeTriangle.AngularCornerSources

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.RawNormalized
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.RawCoveredCanonicalAnchors
import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.RawCoveredCanonicalReading

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.Physical
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Coframe.Triangle
import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.Raw

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceReference.Triangle

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.Traces.SourcesChordsAnchors
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary.Core
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary.SurfaceReference
import Purelib.RationalFunctions.Curve.Differential

import Purelib.Approximation.Gaussian.Coherent.Additive
import Purelib.Geometry.Surfaces.Triangulation.Face.Planar
import Purelib.Topology.Surface.Triangulation.Quadrilateral
public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Observation
import Purelib.Geometry.Rational.Plane.Turn.Path.Filling.Grid.Jacobian
import Purelib.RationalFunctions.Curve.Turning
import Purelib.Algebra.Quadratic.Pair.Scale
import Purelib.Data.Rat.Interval.Basic
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange
import Purelib.RationalFunctions.Curve.Basic
public import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding
import Purelib.Integration.Program.Gaussian.Admission
import Purelib.Geometry.Rational.Plane.Turn.Differential
public import Purelib.Integration.Program.Comparison
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Polynomial.Bounds.Horner
import Purelib.Integration.Program.Gaussian.Rational.Affine
public import Purelib.Data.Vector.Dependent
import Purelib.Data.Vector.Basic
import Purelib.Geometry.Plane.Metric.Gram
import Purelib.Geometry.Plane.Point.Basic
import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.Polynomial.Multivariate.Sparse
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring
import Purelib.Geometry.Rational.Polygon.Turning.Realization.Refinement
import Purelib.LinearAlgebra.Coordinates2.Matrix.RationalFunctions
import Purelib.Geometry.Rational.Affine
import Purelib.Geometry.Surfaces.Triangulation.Face
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Dense.Rational.Pair.Path.Basic
import Purelib.Algebra.Quadratic.Pair.Basic
import Purelib.RationalFunctions.Ascending.Rational.Basic
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Data.Gaussian.Basic
import Purelib.Approximation.Gaussian.Equivalence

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

section

namespace Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain

namespace Jacobian.Boundary.SurfaceReference.Triangle.Physical.Missing

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane (Point)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rational.Plane.Turn.Path
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Geometry.Rational.Plane.Turn.Path.Filling
open Purelib.Data.Rat (Interval)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning renaming Prepared → CurvePrepared
open Purelib.Geometry.Surfaces.Triangulation.Turning.CommonParameter
open Purelib.Topology.Surface.Triangulation (Corner)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Traces.Sources.Chords
open Raw.Covered

namespace FinalCorner

/-- The same final source ray interpolation commutes with the retained base Jacobian action. -/
private theorem ray_value (time : Rational) :
    Point.Vector.transform baseMatrix (Coframe.Triangle.inputRay 5 time) = Raw.Normalized.rayPoint 2 time := by
  dsimp only [Raw.Normalized.rayPoint]
  rewrite [show Corner.nextPosition (2 : Fin 3) = 0 by decide]
  change Point.Vector.transform baseMatrix
      (⟨(1 - time) * (JacobianTriangle.ray (realization := reference.realization) 1 2).x +
        time * (JacobianTriangle.ray (realization := reference.realization) 1 0).x,
        (1 - time) * (JacobianTriangle.ray (realization := reference.realization) 1 2).y +
        time * (JacobianTriangle.ray (realization := reference.realization) 1 0).y⟩ : Point Rational) = _
  apply Point.ext <;> dsimp only [Point.Vector.transform] <;> ring1

/-- The true terminal physical corner is the same base-vertex Jacobian ray path as the saved raw corner. -/
private theorem value (time : Rational) :
    Path.value ((whole.get 5).edges 1) 1 time = Path.value (Raw.Corners.preparations.get 2).edge 1 time := by
  have original := (whole.get 5).value 1 time
  have parameters := Grid.WholeSides.unit_parameters
  have right : Affine.line (Grid.WholeSides.start Box.unit 1)
      (Grid.WholeSides.finish Box.unit 1 - Grid.WholeSides.start Box.unit 1) time = (⟨1, time⟩ : Canonical) := by
    rewrite [parameters.2.2.1, parameters.2.2.2.1]
    apply Canonical.ext
    · change 1 + (time * (1 - 1) - 0 * (1 - 0)) = (1 : Rational)
      ring1
    · change 0 + (time * (1 - 0) + 0 * (1 - 1)) = time
      ring1
  rewrite [right] at original
  have image := Coframe.Triangle.Angular.CornerSources.original_image 2 time
  have vertexZero : Coframe.Triangle.vertex (Corner.nextPosition (2 : Fin 3)) = (⟨0, 0⟩ : Canonical) := by
    change Coframe.Triangle.vertex 0 = _
    exact Coframe.Triangle.Angular.CornerSources.vertex_values.1
  have matrixSame := congrArg (fun point : Canonical => Matrix.RationalFunctions.eval
    (Point.environment (⟨point.re, point.im⟩ : Point Rational)) slopeExpressions.jacobian) vertexZero
  change _ = baseMatrix at matrixSame
  have actualImage := image.trans (congrArg (fun matrix =>
    Point.Vector.transform matrix (Coframe.Triangle.inputRay 5 time)) matrixSame)
  have actual := original.trans (congrArg (fun point : Point Rational =>
    (⟨point.x, point.y⟩ : Pair Rational 1)) (actualImage.trans (ray_value time)))
  exact actual.trans (CanonicalAnchors.value 2 time).symm

/-- The two original quotient curves have the same whole position at their retained parameters. -/
private theorem position (time : Rational) :
    (curves.get 2).point time = (Raw.Corners.curves.get 2).point time := by
  have physical := (Missing.position 2 time).trans
    ((congrArg (fun edge => Path.value edge (1 : Rational) time) (Missing.edge_original 2)).trans (value time))
  have reference := Raw.Corners.position 2 time
  exact Canonical.ext (congrArg Pair.re (physical.trans ((Raw.Corners.value 2 time).trans reference.symm)))
    (congrArg Pair.im (physical.trans ((Raw.Corners.value 2 time).trans reference.symm)))

/-- Finite formal quotient identities identify the two saved boundary tangents on the proper original interval. -/
private theorem tangent (time : Rational) :
    (preparations.get 2).differential.tangent time =
      (Raw.Corners.preparations.get 2).differential.tangent time :=
  RationalCurve.Differential.tangent_eq_of_interval (Raw.Corners.preparations.get 2).differential
    (preparations.get 2).differential 0 1 (by decide)
    (fun time _ _ => ⟨Raw.Corners.defined 2 time, defined 2 time, position time⟩)
    time (Raw.Corners.defined 2 time) (defined 2 time)

/-- Both actual old source programmes admit the same coefficient through their genuine saved point and first jets. -/
private theorem coefficient (time : Rational) :
    (preparations.get 2).turningCoefficient 1 time =
      (Raw.Corners.preparations.get 2).turningCoefficient 1 time := by
  rewrite [CurvePrepared.turningCoefficient_unit, CurvePrepared.turningCoefficient_unit]
  have point := congrArg (fun point : Canonical => (⟨point.re, point.im⟩ : Pair Rational 1)) (position time)
  have derivative := congrArg (fun point : Canonical => (⟨point.re, point.im⟩ : Pair Rational 1)) (tangent time)
  exact congrArg (fun value : Rational => (⟨value, 0⟩ : Canonical))
    (congrArg₂ Differential.eta point derivative)

/-- Both independent scans keep their actual endpoint parameters on the same proper unit interval. -/
private theorem times :
    ((compared.get 5).get 1).interval.lower = (Raw.Normalized.scans.get 2).interval.lower ∧
    ((compared.get 5).get 1).interval.upper = (Raw.Normalized.scans.get 2).interval.upper :=
  ⟨(((compared.get 5).get 1).start_eq.trans ((whole.get 5).unit 1).1).trans
      ((Raw.Normalized.scans.get 2).start_eq.trans (Raw.Corners.preparations.get 2).edge_start).symm,
    (((compared.get 5).get 1).stop_eq.trans ((whole.get 5).unit 1).2).trans
      ((Raw.Normalized.scans.get 2).stop_eq.trans (Raw.Corners.preparations.get 2).edge_stop).symm⟩

/-- Actual whole-ray agreement identifies both saved endpoint phases without replacing either independent scanner. -/
public theorem phases :
    ((compared.get 5).get 1).traversal.initial.direction =
      (Raw.Normalized.scans.get 2).traversal.initial.direction ∧
    ((compared.get 5).get 1).traversal.terminal.direction =
      (Raw.Normalized.scans.get 2).traversal.terminal.direction :=
  ⟨Sample.direction_eq_of_source_eq ((compared.get 5).get 1).traversal.initial
    (Raw.Normalized.scans.get 2).traversal.initial
    ((value _).trans (congrArg (Path.value (Raw.Corners.preparations.get 2).edge (1 : Rational)) times.1)),
    Sample.direction_eq_of_source_eq ((compared.get 5).get 1).traversal.terminal
      (Raw.Normalized.scans.get 2).traversal.terminal
      ((value _).trans (congrArg (Path.value (Raw.Corners.preparations.get 2).edge (1 : Rational)) times.2))⟩

/-- Whole value geometry derives full lift agreement of the original independent physical and raw-corner scans. -/
private theorem turn : ((compared.get 5).get 1).traversal.turn =
    (Raw.Normalized.scans.get 2).traversal.turn := by
  have same (first last : Interval.Bounds) (lower : first.lower = last.lower)
      (upper : first.upper = last.upper) : first = last := by
    cases first
    cases last
    cases lower
    cases upper
    rfl
  have proper : (Raw.Normalized.scans.get 2).interval.lower < (Raw.Normalized.scans.get 2).interval.upper := by
    rewrite [(Raw.Normalized.scans.get 2).start_eq.trans (Raw.Corners.preparations.get 2).edge_start,
      (Raw.Normalized.scans.get 2).stop_eq.trans (Raw.Corners.preparations.get 2).edge_stop]
    decide
  exact (Comparison.similarity_readings (Raw.Normalized.scans.get 2) ((compared.get 5).get 1)
    (same _ _ times.1 times.2) proper (⟨1, 0⟩ : Pair Rational 1) (by decide)
    (fun _ => 1) (fun _ _ => by decide) (fun time _ => (value time).trans (by
      rewrite [Pair.scale_one]
      change _ = 1 * _
      have unit (point : Pair Rational 1) : point = (⟨1, 0⟩ : Pair Rational 1) * point := by
        apply Pair.ext
        · change point.re = 1 * point.re - 1 * 0 * point.im
          ring1
        · change point.im = 1 * point.im + 0 * point.re
          ring1
      exact unit _))).1

/-- Original full-lift and both endpoint-carry laws derive equality of the two computed counts. -/
private theorem count : ((compared.get 5).get 1).traversal.crossings =
    (Raw.Normalized.scans.get 2).traversal.crossings :=
  ((compared.get 5).get 1).crossings_eq_winding_add_cut.trans
    ((congrArg₂ (fun winding carry : Int => winding + carry) (congrArg Lifted.winding turn)
      (congrArg₂ Direction.branchCarry phases.1 phases.2)).trans
        (Raw.Normalized.scans.get 2).crossings_eq_winding_add_cut.symm)

/-- Adopt the complete saved initial canonical observation at the actual physical endpoint phase. -/
@[expose] public def initial : Endpoint.Observation Anchors.canonical Anchors.canonicalFolds
    ((compared.get 5).get 1).traversal.initial.direction :=
  (CanonicalAnchors.observations.get 2).cast phases.1.symm

/-- Adopt the complete saved terminal canonical observation at the actual physical endpoint phase. -/
@[expose] public def terminal : Endpoint.Observation Anchors.canonical Anchors.canonicalFolds
    ((compared.get 5).get 1).traversal.terminal.direction :=
  (CanonicalAnchors.terminal 2).cast phases.2.symm

/-- The initial endpoint cache retains its exact original observation and phase-index transport. -/
private theorem initial_original : initial =
    (CanonicalAnchors.observations.get 2).cast phases.1.symm := by rfl

/-- The terminal endpoint cache retains its distinct original observation and actual phase-index transport. -/
private theorem terminal_original : terminal =
    (CanonicalAnchors.terminal 2).cast phases.2.symm := by rfl

/-- Both saved fields of the initial fold are adopted without a prefix or observer factory. -/
public theorem initial_fold : initial.fold = (CanonicalAnchors.observations.get 2).fold :=
  Endpoint.Observation.cast_fold _ _

/-- Both saved fields of the terminal fold are adopted without another endpoint controller. -/
public theorem terminal_fold : terminal.fold = (CanonicalAnchors.terminal 2).fold :=
  Endpoint.Observation.cast_fold _ _

/-- Both complete endpoint observations survive, including their original prefixes, heads and cut-normalized folds. -/
private theorem endpoints_retained : HEq initial (CanonicalAnchors.observations.get 2) ∧
    HEq terminal (CanonicalAnchors.terminal 2) := by
  have original {first last : Direction (1 : Rational)} (same : first = last)
      (actual : Endpoint.Observation Anchors.canonical Anchors.canonicalFolds first) :
      HEq (actual.cast same) actual := by
    cases same
    exact heq_of_eq (Endpoint.Observation.cast_rfl actual)
  exact ⟨original phases.1.symm _, original phases.2.symm _⟩

/-- The original physical raw index retains both open endpoint corrections and its computed signed count. -/
private theorem raw : ((whole.get 5).edges 1).doubledWinding =
    Winding.quarterPhase ((whole.get 5).edges 1) ((whole.get 5).edges 1).stop -
      Winding.quarterPhase ((whole.get 5).edges 1) ((whole.get 5).edges 1).start +
        4 * ((compared.get 5).get 1).traversal.crossings := ((compared.get 5).get 1).raw_eq

/-- The two original programmes are compared through their same actual coefficient and complete saved observations. -/
private def sourceCompared : NamedEquivalent (Physical.Perimeter.observations.get 5).output.name
    (Raw.Corners.observations.get 2).output.name :=
  ((Missing.admitted 2).congr (fun time _ _ => coefficient time)).observations_equivalent
    (Raw.Corners.admitted 2) (Missing.observations.get 2) (Raw.Corners.observations.get 2)

/-- The source comparison consumes the two exact original complete Observation controllers. -/
private theorem sourceCompared_original : sourceCompared =
    ((Missing.admitted 2).congr (fun time _ _ => coefficient time)).observations_equivalent
      (Raw.Corners.admitted 2) (Missing.observations.get 2) (Raw.Corners.observations.get 2) := by rfl

/-- The genuine physical programme retains its own observed head, both actual endpoints and computed signed count.

Whole point and formal first-jet agreement compare the two old source
observations. The complete saved canonical cell reading is adopted at
its independently proved physical count and exact endpoint phase casts;
no programme, cover, canonical cell or endpoint is prepared again.
-/
public def reading : Endpoint.Reading (Physical.Perimeter.observations.get 5).output initial.fold.1 terminal.fold.1
    Anchors.canonicalFolds.1 ((compared.get 5).get 1).traversal.crossings := by
  have retained := sourceCompared.trans (CanonicalReading.sourceReadings.get 2)
  have counted := Eq.mpr (congrArg (fun value : Int => Endpoint.Reading
    (Physical.Perimeter.observations.get 5).output (CanonicalAnchors.observations.get 2).fold.1
    (CanonicalAnchors.terminal 2).fold.1 Anchors.canonicalFolds.1 value) count) retained
  have first := congrArg (fun pair : CoherentNamed × GeometricApproximation => pair.1) initial_fold
  have last := congrArg (fun pair : CoherentNamed × GeometricApproximation => pair.1) terminal_fold
  exact Eq.mp (congrArg (fun value => Endpoint.Reading (Physical.Perimeter.observations.get 5).output
    initial.fold.1 value Anchors.canonicalFolds.1 ((compared.get 5).get 1).traversal.crossings) last.symm)
      (Eq.mp (congrArg (fun value => Endpoint.Reading (Physical.Perimeter.observations.get 5).output
        value (CanonicalAnchors.terminal 2).fold.1 Anchors.canonicalFolds.1
        ((compared.get 5).get 1).traversal.crossings) first.symm) counted)

/-- The full reading factory retains its source factors, canonical reading and exact scalar casts. -/
private theorem reading_original : reading = (by
  have retained := sourceCompared.trans (CanonicalReading.sourceReadings.get 2)
  have counted := Eq.mpr (congrArg (fun value : Int => Endpoint.Reading
    (Physical.Perimeter.observations.get 5).output (CanonicalAnchors.observations.get 2).fold.1
    (CanonicalAnchors.terminal 2).fold.1 Anchors.canonicalFolds.1 value) count) retained
  have first := congrArg (fun pair : CoherentNamed × GeometricApproximation => pair.1) initial_fold
  have last := congrArg (fun pair : CoherentNamed × GeometricApproximation => pair.1) terminal_fold
  exact Eq.mp (congrArg (fun value => Endpoint.Reading (Physical.Perimeter.observations.get 5).output
    initial.fold.1 value Anchors.canonicalFolds.1 ((compared.get 5).get 1).traversal.crossings) last.symm)
      (Eq.mp (congrArg (fun value => Endpoint.Reading (Physical.Perimeter.observations.get 5).output
        value (CanonicalAnchors.terminal 2).fold.1 Anchors.canonicalFolds.1
        ((compared.get 5).get 1).traversal.crossings) first.symm) counted)
) := by rfl

/-- The same physical reading retains its genuine lifted winding and both actual endpoint cut operands. -/
private def reading_cut : Endpoint.Reading (Physical.Perimeter.observations.get 5).output initial.fold.1 terminal.fold.1
    Anchors.canonicalFolds.1 (((compared.get 5).get 1).traversal.turn.winding +
      Direction.branchCarry ((compared.get 5).get 1).traversal.initial.direction
        ((compared.get 5).get 1).traversal.terminal.direction) :=
  Eq.mp (congrArg (fun value : Int => Endpoint.Reading (Physical.Perimeter.observations.get 5).output
    initial.fold.1 terminal.fold.1 Anchors.canonicalFolds.1 value)
      ((compared.get 5).get 1).crossings_eq_winding_add_cut) reading

end FinalCorner

end Jacobian.Boundary.SurfaceReference.Triangle.Physical.Missing

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain

end
