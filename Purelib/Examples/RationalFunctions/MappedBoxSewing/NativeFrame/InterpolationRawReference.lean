module

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.InterpolationFilling

import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.Interpolation

import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceReference.NativeFrame
import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.Source

import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Base
import Purelib.Examples.RationalFunctions.MappedBoxSewing.Traces.SourcesChordsAnchorsSewing
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Cycle
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Corner
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary.Core
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary.Connectors
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary.SurfaceReference

import Purelib.Polynomial.Dense.Gaussian.Path.Segment.Coordinate
import Purelib.Geometry.Surfaces.Triangulation.Face.Planar
import Purelib.Topology.Surface.Triangulation.Quadrilateral
public import Purelib.Geometry.Rational.Plane.Turn.Lifted.Sum
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Scale
import Purelib.Geometry.Rational.Plane.Turn.Path.Filling.Grid.Jacobian
import Purelib.Algebra.Quadratic.Pair.Scale
import Purelib.Data.Rat.Interval.Basic
import Purelib.Examples.RationalFunctions.MappedBoxSewing.Base
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange
public import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
public import Purelib.Data.Vector.Dependent
import Purelib.Data.Vector.Basic
import Purelib.Geometry.Plane.Metric.Gram
import Purelib.Geometry.Plane.Point.Basic
import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.Polynomial.Multivariate.Sparse
import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Segment
import Purelib.Polynomial.Dense.Gaussian.Monomial.Coordinate
import Purelib.RationalFunctions.Multivariate.Composition.Guarded
import Purelib.Geometry.Rational.Polygon.Turning.Realization.Refinement
import Purelib.Geometry.Rational.Affine
import Purelib.Geometry.Surfaces.Triangulation.Face
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.Polynomial.Dense.Rational.Pair.Path.Basic
import Purelib.Algebra.Quadratic.Pair.Basic
import Purelib.Data.Gaussian.Basic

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
namespace Jacobian.Boundary.SurfaceReference.NativeFrame.Interpolation

open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rational.Plane.Turn.Path.Filling
open Purelib.Geometry.Rational
open Purelib.Geometry.Plane (Point)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Polynomial.Dense.Gaussian.Path
open Traces.Sources.Chords.Anchors

/-- The same raw native boundary reads its actual full base restriction, including its original clearing coordinates. -/
private theorem raw_restriction (kind : Bool) (side : Fin 4) (time : Rational) :
    Path.value ((whole kind side).edges 3) 1 time = point kind side (⟨0, time⟩ : Canonical) := by
  have parameters := Grid.WholeSides.unit_parameters
  have actual := (whole kind side).value 3 time
  rewrite [parameters.2.2.2.2.2.2.1, parameters.2.2.2.2.2.2.2, Cycle.raw_parameter] at actual
  exact actual

/-- Each raw native side is the same fixed phase ray with its retained genuine positive clearing square. -/
private theorem raw_side_value (side : Fin 4) (time : Rational) :
    Path.value ((whole false side).edges 3) 1 time =
      Pair.scale (baseSquare side time)
        (phaseFactors.get (Source.face side) * pair (referenceRays.get side)) := by
  have parameters := Grid.WholeSides.unit_parameters
  have physical := (sideWhole.get side).value 3 time
  rewrite [parameters.2.2.2.2.2.2.1, parameters.2.2.2.2.2.2.2, Cycle.raw_parameter] at physical
  have retained := physical.symm.trans (base_side_value side time)
  apply (raw_restriction false side time).trans
  apply (point_value false side (⟨0, time⟩ : Canonical)).trans
  apply (congrArg (fun value : Pair Rational 1 => phaseFactors.get (Source.face side) * value) retained).trans
  exact Pair.mul_scale _ _ _

/-- Genuine full-interval positive clearing makes each same retained raw native side displacement zero. -/
private theorem raw_side_turn (side : Fin 4) : boundaryTurn false side 3 = Lifted.zero common.positive :=
  ((whole false side).comparisons.get 3).turn_of_positive_ray
    (phaseFactors.get (Source.face side) * pair (referenceRays.get side))
    (baseSquare side) (fun time _ => base_square_positive side time) (fun time _ => raw_side_value side time)

/-- The same original raw side scanner has zero cut count by its actual positive-ray geometry. -/
private theorem raw_side_crossings (side : Fin 4) :
    ((whole false side).comparisons.get 3).traversal.crossings = 0 :=
  ((whole false side).comparisons.get 3).crossings_of_positive_ray
    (phaseFactors.get (Source.face side) * pair (referenceRays.get side))
    (baseSquare side) (fun time _ => base_square_positive side time) (fun time _ => raw_side_value side time)

/-- The retained raw physical corner is the full original affine base-Jacobian reference.

The original corner's four saved Jacobian-entry denominator readbacks
prove its clearing denominator is one. Its genuine initial-image law then
uses the same nonidentity base matrix and both ordered source velocities.
-/
private theorem physical_raw_corner (side : Fin 4) (time : Rational) :
    physicalPoint true side (⟨0, time⟩ : Canonical) =
      Path.value (referenceEdges.get side) 1 time := by
  have actual := congrArg (fun value : Point Rational => (⟨value.x, value.y⟩ : Pair Rational 1))
    ((Corner.fields.get side).initial_image baseMatrix rfl (slope_defined ⟨0, 0⟩) time)
  change physicalPoint true side (⟨0, time⟩ : Canonical) =
    Pair.scale ((Corner.fields.get side).source.denominator.eval
      (Point.environment (⟨0, time⟩ : Point Rational)) ^ 2)
      (let first := Point.Vector.transform baseMatrix (sourceVelocities.get side)
       let last := Point.Vector.transform baseMatrix (sourceVelocities.get (Sewing.following side))
       (⟨first.x + time * (last.x - first.x), first.y + time * (last.y - first.y)⟩ : Pair Rational 1)) at actual
  rewrite [Jacobian.Corner.denominator_value side (⟨0, time⟩ : Canonical),
    show (1 : Rational) ^ 2 = 1 by decide, Pair.scale_one] at actual
  exact actual.trans (reference_value side time).symm

/-- The raw native corner keeps its actual face phase on the same whole affine reference path. -/
private theorem raw_corner_value (side : Fin 4) (time : Rational) :
    Path.value ((whole true side).edges 3) 1 time =
      phaseFactors.get (Source.face side) * Path.value (referenceEdges.get side) 1 time :=
  (raw_restriction true side time).trans ((point_value true side (⟨0, time⟩ : Canonical)).trans
    (congrArg (fun value : Pair Rational 1 => phaseFactors.get (Source.face side) * value)
      (physical_raw_corner side time)))

/-- The two retained independent raw corner scans have the same full lift under their genuine fixed face action.

The original reference edge is affine with positive oriented determinant.
Its full parameter map to the actual native raw edge retains the same base
Jacobian and phase factor. Both endpoint samples and open cut inventories
remain retained; their counts are not assumed equal.
-/
public theorem raw_corner_turn (side : Fin 4) : boundaryTurn true side 3 =
    (referenceScans.get side).traversal.turn := by
  have real (time : Rational) : (referenceEdges.get side).realPart.eval time =
      (referenceRays.get side).re + time *
        ((referenceRays.get (Sewing.following side)).re - (referenceRays.get side).re) := by
    rewrite [reference_original]
    exact Segment.coordinate_real _ _ time
  have imaginary (time : Rational) : (referenceEdges.get side).imagPart.eval time =
      (referenceRays.get side).im + time *
        ((referenceRays.get (Sewing.following side)).im - (referenceRays.get side).im) := by
    rewrite [reference_original]
    exact Segment.coordinate_imaginary _ _ time
  have oriented : 0 < (referenceRays.get side).re * (referenceRays.get (Sewing.following side)).im -
      (referenceRays.get side).im * (referenceRays.get (Sewing.following side)).re := by
    rewrite [reference_ray, reference_ray, base_matrix_value]
    rcases side_cases side with rfl | rfl | rfl | rfl <;> decide
  exact Path.Winding.Comparison.turn_eq_of_multiply_affine (referenceScans.get side)
    ((whole true side).comparisons.get 3) (referenceRays.get side)
    (referenceRays.get (Sewing.following side)) real imaginary (reference_unit side).1 (reference_unit side).2
    ((whole true side).unit 3).1 ((whole true side).unit 3).2
    (phaseFactors.get (Source.face side)) (phase_nonzero _) (raw_corner_value side) oriented

/-- The original ordered raw eight-fold reads the same four independent base-Jacobian corner scans.

Each true raw side is a fixed positively cleared ray. Every raw corner
retains the actual face action on its same affine base reference, so the
full ordered lifted fold follows those genuine occurrence readbacks.
-/
public theorem raw_reference_turn : nativeFold 3 =
    Lifted.sum common.positive (fun side : Fin 4 => (referenceScans.get side).traversal.turn) Cycle.word := by
  have folded := Lifted.sum_congr common.positive Connectors.word
    (fun item => boundaryTurn item.1 item.2 3)
    (fun item : Bool × Fin 4 =>
      Bool.casesOn item.1 (Lifted.zero common.positive) (referenceScans.get item.2).traversal.turn)
    (fun item _ => by
      rcases item with ⟨kind, side⟩
      cases kind
      · exact raw_side_turn side
      · exact raw_corner_turn side)
  have reduced : Lifted.sum common.positive
      (fun item : Bool × Fin 4 =>
        Bool.casesOn item.1 (Lifted.zero common.positive) (referenceScans.get item.2).traversal.turn) Connectors.word =
      Lifted.sum common.positive (fun side : Fin 4 => (referenceScans.get side).traversal.turn) Cycle.word := by
    dsimp only [Connectors.word, Cycle.word, Lifted.sum, Bool.casesOn]
    rewrite [Lifted.zero_compose, Lifted.zero_compose, Lifted.zero_compose, Lifted.zero_compose]
    rfl
  exact folded.trans reduced

end Jacobian.Boundary.SurfaceReference.NativeFrame.Interpolation

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
