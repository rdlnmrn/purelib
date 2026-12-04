module

import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Base
import Purelib.Examples.RationalFunctions.MappedBoxSewing.Traces.SourcesChordsAnchorsSewing
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Cycle
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Tangent
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Corner
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary.Core
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary.Connectors

public import Purelib.Geometry.Rational.Plane.Turn.Lifted.Sum
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Scale
public import Purelib.Geometry.Rational.Plane.Turn.Path.Filling.Grid.Jacobian
import Purelib.Data.Rat.Interval.Basic
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange
public import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
public import Purelib.Data.Vector.Dependent
public import Purelib.Data.Vector.Basic
public import Purelib.Geometry.Plane.Point.Basic
import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.Polynomial.Multivariate.Sparse
import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.Data.Rat.Fraction.Field
public import Purelib.RationalFunctions.Multivariate.Composition.Guarded
import Purelib.Geometry.Rational.Affine
public import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.Polynomial.Dense.Rational.Pair.Path.Basic
public import Purelib.Algebra.Quadratic.Pair.Basic
public import Purelib.Data.Gaussian.Basic
import Purelib.Geometry.Plane.Point.RationalMap.Composition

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
namespace Jacobian.Boundary
open Purelib.Geometry.Rectangle.Partition
open Purelib.Geometry.Rational.Plane.Turn.Path.Filling
open Traces.Sources.Chords.Anchors
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Monomial.Coordinate (coordinatePolynomial)
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.Polynomial.Clearance.Pair.Basic (Certificate)
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Purelib.Polynomial.Bounds (Horner)
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Reversal)

/-- Read each original physical tangent's true clearing square on its retained base restriction. -/
@[expose] public def baseSquare (side : Fin 4) (time : Rational) : Rational :=
  (Tangent.contractions.get side).source.denominator.eval (Point.environment (⟨0, time⟩ : Point Rational)) ^ 2

/-- The original quantitative denominator payment makes the same whole base-side factor strictly positive. -/
public theorem base_square_positive (side : Fin 4) (time : Rational) : 0 < baseSquare side time :=
  (show (0 : Rational) < 1 by decide).trans_le (Tangent.denominator_squared side ⟨0, time⟩)

/-- The whole original base side is the positive cleared image of its same actual vector under the base Jacobian. -/
public theorem base_side_value (side : Fin 4) (time : Rational) :
    Path.value ((sideWhole.get side).edges 3) (1 : Rational) time =
      Pair.scale (baseSquare side time)
        (⟨(referenceRays.get side).re, (referenceRays.get side).im⟩ : Pair Rational 1) := by
  have parameters := Grid.WholeSides.unit_parameters
  rewrite [Grid.WholeSides.value, parameters.2.2.2.2.2.2.1, parameters.2.2.2.2.2.2.2,
    Cycle.raw_parameter, side_coordinates side, reference_ray]
  have actual := Grid.Jacobian.base_image slopeExpressions (⟨0, 0⟩ : Canonical)
    (starts.get side) (finishes.get side) (sourceVelocities.get side)
    (Tangent.contractions.get side).direction (Tangent.contractions.get side).points
    (Tangent.contractions.get side).composition.1
    (Tangent.contractions.get side).direction_original (Tangent.contractions.get side).points_original
    (Tangent.contractions.get side).parameterSource (Tangent.contractions.get side).composition.2
    (Tangent.contractions.get side).source (Tangent.contractions.get side).coordinates
    (Tangent.contractions.get side).coordinates_original baseMatrix rfl (slope_defined ⟨0, 0⟩) time
  exact congrArg (fun point : Point Rational => (⟨point.x, point.y⟩ : Pair Rational 1)) actual

/-- Each independently scanned physical base side has zero complete turn through its genuine whole-ray geometry. -/
private theorem base_side_turn (side : Fin 4) :
    ((sideWhole.get side).comparisons.get 3).traversal.turn = Lifted.zero (by decide) :=
  ((sideWhole.get side).comparisons.get 3).turn_of_positive_ray
    (⟨(referenceRays.get side).re, (referenceRays.get side).im⟩ : Pair Rational 1)
    (baseSquare side) (fun time _ => base_square_positive side time) (fun time _ => base_side_value side time)

/-- The same independent physical base-side scanner has zero cut crossings, including every axis case. -/
public theorem base_side_crossings (side : Fin 4) :
    ((sideWhole.get side).comparisons.get 3).traversal.crossings = 0 :=
  ((sideWhole.get side).comparisons.get 3).crossings_of_positive_ray
    (⟨(referenceRays.get side).re, (referenceRays.get side).im⟩ : Pair Rational 1)
    (baseSquare side) (fun time _ => base_square_positive side time) (fun time _ => base_side_value side time)

/-- The raw corner payload and full geometric comparison retain the independently scanned base-Jacobian reference. -/
private theorem retained_reference_turn (side : Fin 4) :
    ((cornerWhole.get side).comparisons.get 3).traversal.turn = (referenceScans.get side).traversal.turn :=
  (Comparison.turn_eq_of_heq (corner_raw_retained side).1 _ _ (corner_raw_retained side).2.1).trans
    (corner_base_readings side).2.2.1

/-- Genuine eight-grid geometry relates the whole physical turn to the independently scanned base-Jacobian reference.

Only the four true constant-vector base sides vanish. Each corner keeps
its independently scanned full reference lift. The physical tangent word
and nonconstant reference remain distinct from any Euler/source assertion.
-/
public theorem physical_reference_turn :
    Lifted.sum (by decide) (fun item : Bool × Fin 4 =>
      ((Connectors.whole item.1 item.2).comparisons.get 1).traversal.turn) Connectors.word =
      Lifted.sum (by decide) (fun side : Fin 4 => (referenceScans.get side).traversal.turn) Cycle.word := by
  have every (item : Bool × Fin 4) :
      ((Connectors.whole item.1 item.2).comparisons.get 3).traversal.turn =
        Bool.casesOn item.1 (Lifted.zero (by decide)) (referenceScans.get item.2).traversal.turn := by
    rcases item with ⟨kind, side⟩
    cases kind
    · exact base_side_turn side
    · exact retained_reference_turn side
  have folded := Lifted.sum_congr (by decide) Connectors.word
    (fun item : Bool × Fin 4 => ((Connectors.whole item.1 item.2).comparisons.get 3).traversal.turn)
    (fun item : Bool × Fin 4 =>
      Bool.casesOn item.1 (Lifted.zero (by decide)) (referenceScans.get item.2).traversal.turn)
    (fun item _ => every item)
  have reduced : Lifted.sum (by decide)
      (fun item : Bool × Fin 4 =>
        Bool.casesOn item.1 (Lifted.zero (by decide)) (referenceScans.get item.2).traversal.turn) Connectors.word =
        Lifted.sum (by decide) (fun side : Fin 4 => (referenceScans.get side).traversal.turn) Cycle.word := by
    dsimp only [Connectors.word, Cycle.word, Lifted.sum, Bool.casesOn]
    rewrite [Lifted.zero_compose, Lifted.zero_compose, Lifted.zero_compose, Lifted.zero_compose]
    rfl
  exact Connectors.filled_sum.1.trans (folded.trans reduced)


end Jacobian.Boundary

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
