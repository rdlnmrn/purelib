module

import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Base
import Purelib.Examples.RationalFunctions.MappedBoxSewing.Traces.SourcesChordsAnchorsSewing
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary.Core
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.RelativeCorners

import Purelib.Geometry.Plane.Metric.Frame
public import Purelib.RationalFunctions.Curve.Turning
import Purelib.Data.Rat.Interval.Basic
import Purelib.Examples.RationalFunctions.MappedBoxSewing.Base
import Purelib.RationalFunctions.Curve.Basic
public import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
import Purelib.Geometry.Plane.Point.RationalMap.Curve
import Purelib.RationalFunctions.Curve.Turning.Map
public import Purelib.Data.Vector.Dependent
public import Purelib.Data.Vector.Basic
import Purelib.Geometry.Plane.Metric.Field.DeterminantFactor.Frame
import Purelib.Geometry.Plane.Metric.Field
import Purelib.Geometry.Plane.Metric.Gram
import Purelib.Geometry.Plane.Point.Basic
import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring
import Purelib.Algebra.Quadratic.Pair.Parameter
import Purelib.Polynomial.Dense.Evaluation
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

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Rational.Plane
open Purelib.Geometry.Rational.Plane.Turn.Path
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.Data renaming Vector → VectorData
open Traces.Sources.Chords.Anchors

namespace Jacobian.Boundary.PhysicalSources.Relative.Corners

/-- Multiplication by the genuine base inverse cancels its retained positive vertical factor. -/
private theorem frame_half_product (value scalar : Rational) : value / 2 * (2 * scalar) = value * scalar :=
  (Fraction.Field.mul_assoc _ _ _).symm.trans
    (congrArg (fun factor : Rational => factor * scalar)
      (Fraction.Field.div_mul_cancel_of_ne value 2 (by decide)))

/-- The same original whole corner connector is transformed by the actual source frame composed with the base inverse.

The reference uses the retained base matrix diag(1,2), while the target
uses the retained vertex frame. Its complete triangular action has mixed
entry b/2 and final entry density/2. A single scalar is not substituted
along this non-axis connector; the original unit denominator readbacks
retain both preparations and all original scanner data.
-/
private theorem frame_reference_value (side : Fin 4) (time : Rational) :
    Turn.Path.value (preparations.get side).edge 1 time = Pair.scale 1
      ⟨(frames.get side).map.matrix.a * (Turn.Path.value (referenceEdges.get side) 1 time).re +
          ((frames.get side).map.matrix.b / 2) * (Turn.Path.value (referenceEdges.get side) 1 time).im,
        ((frames.get side).map.matrix.d / 2) * (Turn.Path.value (referenceEdges.get side) 1 time).im⟩ := by
  change (⟨(preparations.get side).edge.realPart.eval time,
    (preparations.get side).edge.imagPart.eval time⟩ : Pair Rational 1) = _
  rewrite [edge_real, edge_imaginary, reference_value, start_original, finish_original, base_matrix_value,
    (frames.get side).first_axis_matrix]
  apply Pair.ext
  all_goals dsimp only [Point.Vector.transform, Pair.scale]
  all_goals simp only [Fraction.Field.one_mul, Fraction.Field.zero_mul_direct, Fraction.Field.zero_add]
  all_goals
    rewrite [show 2 * (sourceVelocities.get side).y +
      time * (2 * (sourceVelocities.get (Sewing.following side)).y -
        2 * (sourceVelocities.get side).y) =
      2 * ((sourceVelocities.get side).y +
        time * ((sourceVelocities.get (Sewing.following side)).y - (sourceVelocities.get side).y)) by ring1,
      frame_half_product]
  all_goals ring1

/-- The original four retained vertex frames pay positive diagonal floors and a finite mixed-entry bound. -/
private theorem frame_reference_bounds (side : Fin 4) :
    1 ≤ (frames.get side).map.matrix.a ∧ 1 ≤ (frames.get side).map.matrix.d / 2 ∧
      ((frames.get side).map.matrix.b / 2) ^ 2 ≤ 8 * 8 := by
  rewrite [frame_matrix]
  dsimp only [vertex]
  rewrite [source_point]
  rcases side_cases side with rfl | rfl | rfl | rfl <;> decide

/-- The two original corner scans retain raw and cut readings under their genuine frame-to-base triangular action.

Both endpoint branch carries remain in the open full-winding relation.
Each actual whole affine connector, preparation, zero-exclusion clearance
and independent original scan is retained; no count or turn balance is
assumed and no replacement comparison is constructed.
-/
public theorem frame_reference_readings (side : Fin 4) :
    (scans.get side).traversal.crossings = (referenceScans.get side).traversal.crossings ∧
      (preparations.get side).edge.doubledWinding = (referenceEdges.get side).doubledWinding ∧
      (scans.get side).traversal.turn.winding - (referenceScans.get side).traversal.turn.winding =
        Turn.Direction.branchCarry (referenceScans.get side).traversal.initial.direction
          (referenceScans.get side).traversal.terminal.direction -
        Turn.Direction.branchCarry (scans.get side).traversal.initial.direction
          (scans.get side).traversal.terminal.direction := by
  have interval := (scan_interval side).trans (reference_interval side).symm
  have proper : (referenceScans.get side).interval.lower < (referenceScans.get side).interval.upper := by
    rewrite [reference_interval]
    decide
  have compared := (referenceScans.get side).positive_triangular_readings (scans.get side) interval proper
    (fun _ => (frames.get side).map.matrix.a) (fun _ => (frames.get side).map.matrix.b / 2)
    (fun _ => (frames.get side).map.matrix.d / 2) (fun _ => 1) 1 1 (8 * 8) (by decide) (by decide)
    (Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 8) (by decide))
    (fun _ _ => frame_reference_bounds side) (fun _ _ => by decide)
    (fun time _ => frame_reference_value side time)
  exact ⟨compared.1, compared.2.1, compared.2.2.1⟩

end Jacobian.Boundary.PhysicalSources.Relative.Corners

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
