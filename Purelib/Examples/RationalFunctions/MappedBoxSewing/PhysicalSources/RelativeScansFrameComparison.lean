module

import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Base
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Traces
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Traces.Sources
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary.Core
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary
import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.Relative
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.RelativeScans

import Purelib.RationalFunctions.Curve.Turning.Frame

import Purelib.Geometry.Plane.Metric.Frame
public import Purelib.RationalFunctions.Curve.Turning
import Purelib.Data.Rat.Interval.Basic
import Purelib.Examples.RationalFunctions.MappedBoxSewing.Base
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange
import Purelib.Geometry.Plane.Metric.Connection.Scaled
public import Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange.Curve
import Purelib.RationalFunctions.Curve.Basic
public import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
import Purelib.Geometry.Plane.Point.RationalMap.Curve
import Purelib.RationalFunctions.Curve.Turning.Map
public import Purelib.Data.Vector.Dependent
import Purelib.Data.Vector.Basic
import Purelib.Geometry.Plane.Metric.Curvature.Expressions
import Purelib.Geometry.Plane.Metric.Connection.Expressions
import Purelib.Geometry.Plane.Metric.Field.DeterminantFactor.Frame
import Purelib.Geometry.Plane.Metric.Field.Pullback
import Purelib.Geometry.Plane.Metric.Field
import Purelib.Geometry.Plane.Metric.Gram
import Purelib.Geometry.Plane.Point.Basic
import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.Polynomial.Multivariate.Sparse
import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring
import Purelib.Algebra.Quadratic.Pair.Parameter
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
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Geometry.Rational.Plane
open Purelib.Geometry.Rational.Plane.Turn.Path
open Purelib.Geometry.Rational.Plane.Turn.Path.Filling
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.Data renaming Vector → VectorData

namespace Jacobian.Boundary.PhysicalSources.Relative.Scans

/-- The old whole raw side and its actual independently scanned Relative curve have the same original interval. -/
private theorem frame_interval (side : Fin 4) :
    (scans.get side).interval = ((sideWhole.get side).comparisons.get 3).interval := by
  apply (scan_interval side).trans
  symm
  exact Traces.Sources.interval_original _
    (((sideWhole.get side).comparisons.get 3).start_eq.trans ((sideWhole.get side).unit 3).1)
    (((sideWhole.get side).comparisons.get 3).stop_eq.trans ((sideWhole.get side).unit 3).2)

/-- An actual original raw-side interval witness supplies its genuine unit parameter bounds. -/
private theorem frame_inside (side : Fin 4) (time : Rational)
    (inside : ((sideWhole.get side).comparisons.get 3).interval.Contains time) : 0 ≤ time ∧ time ≤ 1 := by
  have lower := ((sideWhole.get side).comparisons.get 3).start_eq.trans ((sideWhole.get side).unit 3).1
  have upper := ((sideWhole.get side).comparisons.get 3).stop_eq.trans ((sideWhole.get side).unit 3).2
  exact ⟨lower ▸ inside.1, upper ▸ inside.2⟩

/-- The original two vertical base-Jacobian rays require their true positive half scaling. -/
private def frame_factor (side : Fin 4) : Rational :=
  (sourceVelocities.get side).x ^ 2 + (sourceVelocities.get side).y ^ 2 / 2

/-- Each actual axis factor is positive, with no restriction on the varying metric coefficients. -/
private theorem frame_factor_positive (side : Fin 4) : 0 < frame_factor side := by
  rcases side_cases side with rfl | rfl | rfl | rfl <;> decide

/-- The same positive axis factor recovers the original velocity from the retained nonidentity base Jacobian. -/
private theorem frame_factor_ray (side : Fin 4) :
    Point.Vector.scale (frame_factor side) (Point.Vector.transform baseMatrix (sourceVelocities.get side)) =
      sourceVelocities.get side := by
  rewrite [base_matrix_value]
  rcases side_cases side with rfl | rfl | rfl | rfl <;> decide

/-- The retained source frame acts on the same base-Jacobian ray with its actual positive axis factor. -/
private theorem frame_target_position (side : Fin 4) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (relativeSide side).preparation.position 1 time = Pair.scale (frame_factor side)
      ⟨(Point.Vector.transform
        (localFactor.frame (unitSourceData side time lower upper) (source_domain side time lower upper)).map.matrix
        (Point.Vector.transform baseMatrix (sourceVelocities.get side))).x,
       (Point.Vector.transform
        (localFactor.frame (unitSourceData side time lower upper) (source_domain side time lower upper)).map.matrix
        (Point.Vector.transform baseMatrix (sourceVelocities.get side))).y⟩ := by
  apply (frame_position side time lower upper).trans
  have mapped := (congrArg (Point.Vector.transform
    (localFactor.frame (unitSourceData side time lower upper) (source_domain side time lower upper)).map.matrix)
    ((source_tangent side time).trans (frame_factor_ray side).symm)).trans
      (Point.Vector.transform_scale _ _ _)
  exact congrArg (fun point : Point Rational => (⟨point.x, point.y⟩ : Pair Rational 1)) mapped

/-- The same source differential, parameter map and Gram frame retain their original scalar coefficient readings. -/
private theorem frame_coefficients (side : Fin 4) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (unitSourceData side time lower upper).form.matrix.a =
        sourceMetric.xx.eval (Point.environment ((sourcePoints time).get side)) ∧
      (unitSourceData side time lower upper).form.matrix.b =
        sourceMetric.xy.eval (Point.environment ((sourcePoints time).get side)) ∧
      (localFactor.parameterMap (unitSourceData side time lower upper)
        (source_domain side time lower upper)).factor =
        sourceDensity.eval (Point.environment ((sourcePoints time).get side)) := by
  have first := congrArg (fun form : Gram Rational => form.matrix.a) (unitSourceData side time lower upper).form_eq
  have mixed := congrArg (fun form : Gram Rational => form.matrix.b) (unitSourceData side time lower upper).form_eq
  change (unitSourceData side time lower upper).form.matrix.a =
    sourceMetric.xx.eval (Point.environment ((sourcePreparations.get side).chartPoint time)) at first
  change (unitSourceData side time lower upper).form.matrix.b =
    sourceMetric.xy.eval (Point.environment ((sourcePreparations.get side).chartPoint time)) at mixed
  refine ⟨first.trans (congrArg (fun point : Point Rational =>
    sourceMetric.xx.eval (Point.environment point)) (source_point side time)),
    mixed.trans (congrArg (fun point : Point Rational =>
      sourceMetric.xy.eval (Point.environment point)) (source_point side time)), ?_⟩
  exact (localFactor.parameterMap_factor (unitSourceData side time lower upper)
    (source_domain side time lower upper)).trans (congrArg (fun point : Point Rational =>
      sourceDensity.eval (Point.environment point)) (source_point side time))

/-- Explicit scalar unit-box bounds pay the original metric-row and density coefficients. -/
public theorem frame_scalar_bounds (x y : Rational)
    (inside : 0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ y ∧ y ≤ 1) :
    1 ≤ (1 + y ^ 2) ^ 2 ∧ 2 ≤ 2 * (1 + x) * (1 + y ^ 2) ∧
      (2 * (1 + x) * (y * (1 + y ^ 2))) ^ 2 ≤ 8 * 8 := by
  have radiusLower : 1 ≤ 1 + x :=
    (show (1 : Rational) = 1 + 0 by decide).trans_le
      (Arithmetic.add_le_add_direct (Basic.le_refl 1) inside.1)
  have radiusUpper : 1 + x ≤ 2 :=
    (Arithmetic.add_le_add_direct (Basic.le_refl 1) inside.2.1).trans_eq (by decide)
  have squareLower := Arithmetic.sq_nonneg_direct y
  have squareUpper : y ^ 2 ≤ 1 :=
    (Arithmetic.pow_le_pow_direct inside.2.2.1 inside.2.2.2 2).trans_eq (by decide)
  have circleLower : 1 ≤ 1 + y ^ 2 :=
    (show (1 : Rational) = 1 + 0 by decide).trans_le
      (Arithmetic.add_le_add_direct (Basic.le_refl 1) squareLower)
  have circleUpper : 1 + y ^ 2 ≤ 2 :=
    (Arithmetic.add_le_add_direct (Basic.le_refl 1) squareUpper).trans_eq (by decide)
  have circleNonnegative := (by decide : (0 : Rational) ≤ 1).trans circleLower
  have radiusNonnegative := (by decide : (0 : Rational) ≤ 1).trans radiusLower
  have twiceLower : 2 ≤ 2 * (1 + x) :=
    (show (2 : Rational) = 2 * 1 by decide).trans_le
      (Arithmetic.mul_le_mul_of_nonneg_left_direct radiusLower (by decide))
  have densityLower : 2 ≤ 2 * (1 + x) * (1 + y ^ 2) :=
    (show (2 : Rational) = 2 * 1 by decide).trans_le
      (Arithmetic.mul_le_mul_direct twiceLower circleLower (by decide)
        ((by decide : (0 : Rational) ≤ 2).trans twiceLower))
  have twiceUpper : 2 * (1 + x) ≤ 4 :=
    (Arithmetic.mul_le_mul_of_nonneg_left_direct radiusUpper (by decide : (0 : Rational) ≤ 2)).trans_eq
      (by decide)
  have innerUpper : y * (1 + y ^ 2) ≤ 2 :=
    (Arithmetic.mul_le_mul_direct inside.2.2.2 circleUpper circleNonnegative (by decide)).trans_eq (by decide)
  have mixedLower : 0 ≤ 2 * (1 + x) * (y * (1 + y ^ 2)) :=
    Arithmetic.mul_nonneg_direct (Arithmetic.mul_nonneg_direct (by decide) radiusNonnegative)
      (Arithmetic.mul_nonneg_direct inside.2.2.1 circleNonnegative)
  have mixedUpper : 2 * (1 + x) * (y * (1 + y ^ 2)) ≤ 8 :=
    (Arithmetic.mul_le_mul_direct twiceUpper innerUpper
      (Arithmetic.mul_nonneg_direct inside.2.2.1 circleNonnegative) (by decide)).trans_eq (by decide)
  refine ⟨?_, densityLower, ?_⟩
  · exact (show (1 : Rational) = 1 ^ 2 by decide).trans_le
      (Arithmetic.pow_le_pow_direct (by decide) circleLower 2)
  · have paid := Arithmetic.mul_le_mul_direct mixedUpper mixedUpper mixedLower (by decide : (0 : Rational) ≤ 8)
    exact (show (2 * (1 + x) * (y * (1 + y ^ 2))) ^ 2 =
      (2 * (1 + x) * (y * (1 + y ^ 2))) * (2 * (1 + x) * (y * (1 + y ^ 2))) by ring1).trans_le paid

/-- The genuine metric first-row scalar reads the original source point's circle denominator. -/
private def frame_first (side : Fin 4) (time : Rational) : Rational :=
  (1 + ((sourcePoints time).get side).y ^ 2) ^ 2

/-- The mixed scalar retains both original source coordinates and their signed radial-circle factor. -/
private def frame_mixed (side : Fin 4) (time : Rational) : Rational :=
  2 * (1 + ((sourcePoints time).get side).x) *
    (((sourcePoints time).get side).y * (1 + ((sourcePoints time).get side).y ^ 2))

/-- The final coordinate scalar is the same original positive signed density on each physical side. -/
private def frame_last (side : Fin 4) (time : Rational) : Rational :=
  2 * (1 + ((sourcePoints time).get side).x) * (1 + ((sourcePoints time).get side).y ^ 2)

/-- Original scalar coefficient identities read the very same supplied local frame and parameter-map caches. -/
private theorem frame_formula_coefficients (side : Fin 4) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (unitSourceData side time lower upper).form.matrix.a = frame_first side time ∧
      (unitSourceData side time lower upper).form.matrix.b = frame_mixed side time ∧
      (localFactor.parameterMap (unitSourceData side time lower upper)
        (source_domain side time lower upper)).factor = frame_last side time := by
  have actual := frame_coefficients side time lower upper
  exact ⟨actual.1.trans (first_value _), actual.2.1.trans (mixed_value _), actual.2.2.trans (density_value _)⟩

/-- Original physical unit-box coordinates pay genuine uniform bounds on those same frame coefficient readings. -/
private theorem frame_bounds (side : Fin 4) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    1 ≤ frame_first side time ∧ 2 ≤ frame_last side time ∧ (frame_mixed side time) ^ 2 ≤ 8 * 8 :=
  frame_scalar_bounds ((sourcePoints time).get side).x ((sourcePoints time).get side).y
    (source_inside side time lower upper)

/-- The two original side scans retain raw and cut readings under the actual nonconstant locally positive source frame.

The raw reference is the same saved base-Jacobian side, not a new
preparation or scan. The actual Relative preparation and its original
comparison retain their full endpoint directions and both branch carries.
The nonidentity base matrix supplies the true vertical half factor; all
metric-frame floors follow from the original physical unit-box geometry.
-/
public theorem frame_readings (side : Fin 4) :
    (scans.get side).traversal.crossings = ((sideWhole.get side).comparisons.get 3).traversal.crossings ∧
      (relativeSide side).preparation.edge.doubledWinding = ((sideWhole.get side).edges 3).doubledWinding ∧
      (scans.get side).traversal.turn.winding - ((sideWhole.get side).comparisons.get 3).traversal.turn.winding =
        Turn.Direction.branchCarry ((sideWhole.get side).comparisons.get 3).traversal.initial.direction
          ((sideWhole.get side).comparisons.get 3).traversal.terminal.direction -
        Turn.Direction.branchCarry (scans.get side).traversal.initial.direction
          (scans.get side).traversal.terminal.direction := by
  let original := (sideWhole.get side).comparisons.get 3
  have bounds (time : Rational) (inside : original.interval.Contains time) := frame_inside side time inside
  have interval := frame_interval side
  have proper : original.interval.lower < original.interval.upper :=
    (original.start_eq.trans ((sideWhole.get side).unit 3).1).trans_lt
      ((by decide : (0 : Rational) < 1).trans_eq
        (original.stop_eq.trans ((sideWhole.get side).unit 3).2).symm)
  have result := (relativeSide side).preparation.positive_frame_readings original (scans.get side)
    interval proper
    (fun time inside => (unitSourceData side time (bounds time inside).1 (bounds time inside).2).form)
    (fun time inside => localFactor.parameterMap
      (unitSourceData side time (bounds time inside).1 (bounds time inside).2)
      (source_domain side time (bounds time inside).1 (bounds time inside).2))
    (fun time inside => localFactor.frame
      (unitSourceData side time (bounds time inside).1 (bounds time inside).2)
      (source_domain side time (bounds time inside).1 (bounds time inside).2))
    (frame_first side)
    (frame_mixed side)
    (frame_last side)
    (fun time inside => frame_formula_coefficients side time (bounds time inside).1 (bounds time inside).2)
    (fun _ => Point.Vector.transform baseMatrix (sourceVelocities.get side)) (baseSquare side)
    (fun _ => frame_factor side) 1 2 (8 * 8) (by decide) (by decide)
    (Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 8) (by decide))
    (fun time inside => frame_bounds side time (bounds time inside).1 (bounds time inside).2)
    (fun time _ => base_square_positive side time) (fun _ _ => frame_factor_positive side)
    (fun time _ => by
      have actual := base_side_value side time
      rewrite [reference_ray] at actual
      exact actual)
    (fun time inside => frame_target_position side time (bounds time inside).1 (bounds time inside).2)
    (fun time _ => by
      intro zero
      exact (by decide : (1 : Purelib.Data.Gaussian.Basic.Canonical) ≠ 0)
        ((relative_denominator side time).symm.trans zero))
  exact ⟨result.1, result.2.1, result.2.2.1⟩

end Jacobian.Boundary.PhysicalSources.Relative.Scans

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
