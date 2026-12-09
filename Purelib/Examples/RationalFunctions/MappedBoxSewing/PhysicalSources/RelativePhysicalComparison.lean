module

import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Base
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Traces
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Traces.Sources
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian
import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.Side
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.Normalized
import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.Relative
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.RelativeScans

import Purelib.Geometry.Plane.Metric.Frame
import Purelib.RationalFunctions.Curve.Turning.Scale
import Purelib.RationalFunctions.Curve.Turning
import Purelib.RationalFunctions.Curve.Canonical.Line.Segment
import Purelib.Algebra.Quadratic.Pair.Scale
import Purelib.Data.Rat.Interval.Basic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Examples.RationalFunctions.MappedBoxSewing.Base
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange
import Purelib.Geometry.Plane.Metric.Connection.Scaled
import Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange.Curve
import Purelib.RationalFunctions.Curve.Basic
public import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
import Purelib.Geometry.Plane.Point.RationalMap.Curve
import Purelib.RationalFunctions.Curve.Turning.Map
public import Purelib.Data.Vector.Dependent
import Purelib.Data.Vector.Basic
import Purelib.Geometry.Plane.Metric.Field.Constant
import Purelib.Geometry.Plane.Metric.Curvature.Expressions
import Purelib.Geometry.Plane.Metric.Connection.Expressions
import Purelib.Geometry.Plane.Metric.Field.DeterminantFactor.Frame
import Purelib.Geometry.Plane.Metric.Euclidean
import Purelib.Geometry.Plane.Metric.Field.Pullback
import Purelib.Geometry.Plane.Metric.Field
import Purelib.Geometry.Plane.Metric.Gram
import Purelib.Geometry.Plane.Point.Basic
import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring
import Purelib.LinearAlgebra.Coordinates2.Matrix.RationalFunctions
import Purelib.Algebra.Quadratic.Pair.Parameter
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
namespace Jacobian.Boundary.PhysicalSources.Relative

open Purelib.Geometry.Rational.Plane
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rational.Plane.Turn.Path

open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Metric (Gram Field)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Curve.Canonical

/-- The same flat target frame reads the original physical Jacobian velocity without changing its preparation. -/
private theorem mapped_frame_position (side : Fin 4) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    (⟨(Point.Vector.transform (unitFrame side time lower upper).map.matrix
        (Point.Vector.transform (unitMapData side time lower upper).jacobian
          ((sourcePreparations.get side).chartTangent time))).x,
      (Point.Vector.transform (unitFrame side time lower upper).map.matrix
        (Point.Vector.transform (unitMapData side time lower upper).jacobian
          ((sourcePreparations.get side).chartTangent time))).y⟩ : Pair Rational 1) =
      (Side.prepared side).position 1 time := by
  have form : (unitTargetData side time lower upper).form = Gram.euclidean :=
    (unitTargetData side time lower upper).form_eq.trans
      (Field.constant_formAt Gram.euclidean (unitMapData side time lower upper).image)
  have factor : (flatFactor.parameterMap (unitTargetData side time lower upper)).factor = 1 := by
    change (RationalFunction.constant (1 : Rational)).eval
      (Point.environment (unitMapData side time lower upper).image) = 1
    exact RationalFunction.eval_constant _ _
  have first : (unitTargetData side time lower upper).form.matrix.a = 1 :=
    congrArg (fun actual : Gram Rational => actual.matrix.a) form
  have mixed : (unitTargetData side time lower upper).form.matrix.b = 0 :=
    congrArg (fun actual : Gram Rational => actual.matrix.b) form
  have matrix : (unitFrame side time lower upper).map.matrix = ⟨1, 0, 0, 1⟩ := by
    apply (unitFrame side time lower upper).first_axis_matrix.trans
    rewrite [first, mixed, factor]
    rfl
  rewrite [matrix, physical_position, (unitMapData side time lower upper).jacobian_eq,
    Jacobian.jacobian_value, source_point, source_tangent]
  apply Pair.ext
  all_goals dsimp only [Point.Vector.transform]
  all_goals ring1

/-- The original local metric frame product determines the actual physical quotient-position product. -/
private theorem quotient_position_product (side : Fin 4) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    (Side.prepared side).position 1 time =
      Pair.scale (radialSquare := (1 : Rational))
        (sourceMetric.xx.eval (Point.environment ((sourcePreparations.get side).chartPoint time)))⁻¹
        ((Traces.retained.get side).output.outputPrepared.position 1 time *
          (retained.get side).preparation.position 1 time) := by
  let amount := sourceMetric.xx.eval (Point.environment ((sourcePreparations.get side).chartPoint time))
  have original : ProductReading side time lower upper := product side time lower upper
  have actual : (Traces.retained.get side).output.outputPrepared.position 1 time *
      (retained.get side).preparation.position 1 time =
      Pair.scale amount ((Side.prepared side).position 1 time) :=
    original.trans (congrArg (Pair.scale amount) (mapped_frame_position side time lower upper))
  have positive : 0 < sourceMetric.xx.eval
      (Point.environment ((sourcePreparations.get side).chartPoint time)) :=
    (unitSourceAdmitted side time lower upper).2.1
  have cleared := congrArg (Pair.scale (radialSquare := (1 : Rational)) amount⁻¹) actual
  exact (cleared.trans ((Pair.scale_scale _ _ _).trans
    ((congrArg (fun amount : Rational => Pair.scale amount ((Side.prepared side).position 1 time))
      (Fraction.Field.inv_mul_cancel _ positive.ne')).trans (Pair.scale_one _)))).symm

/-- The independently saved frame, source-relative and physical tangent scans derive their full turn and cut balance.

The whole original nonlinear side geometry supplies the product and its
strict positive scale. Both endpoint carries survive; no scanner, source
programme, observation, head or geometric controller is reconstructed.
-/
public theorem physical_scan_product_readings (side : Fin 4) :
    (Normalized.sides.get side).traversal.turn =
        Turn.Lifted.compose (Traces.Sources.scans.get side).traversal.turn
          (Scans.scans.get side).traversal.turn ∧
      (Normalized.sides.get side).traversal.crossings =
        (Traces.Sources.scans.get side).traversal.crossings + (Scans.scans.get side).traversal.crossings +
          Turn.Direction.carry (by decide) (Traces.Sources.scans.get side).traversal.terminal.direction
            (Scans.scans.get side).traversal.terminal.direction -
          Turn.Direction.carry (by decide) (Traces.Sources.scans.get side).traversal.initial.direction
            (Scans.scans.get side).traversal.initial.direction := by
  have sameRelative := (Scans.scan_interval side).trans (Traces.Sources.scan_interval side).symm
  have samePhysical := (Normalized.side_interval side).trans (Traces.Sources.scan_interval side).symm
  have proper : (Traces.Sources.scans.get side).interval.lower <
      (Traces.Sources.scans.get side).interval.upper := by
    rewrite [Traces.Sources.scan_interval]
    decide
  let factor := fun time =>
    (sourceMetric.xx.eval (Point.environment ((sourcePreparations.get side).chartPoint time)))⁻¹
  have bounds (time : Rational) (inside : (Traces.Sources.scans.get side).interval.Contains time) :
      0 ≤ time ∧ time ≤ 1 := by
    rewrite [Traces.Sources.scan_interval] at inside
    exact inside
  have positive (time : Rational) (inside : (Traces.Sources.scans.get side).interval.Contains time) :
      0 < factor time :=
    Fraction.Order.Field.inv_pos_direct
      (unitSourceAdmitted side time (bounds time inside).1 (bounds time inside).2).2.1
  have relativeDefined (time : Rational) (inside : (Traces.Sources.scans.get side).interval.Contains time) :=
    (retained.get side).horizontal.defined time (defined side time (bounds time inside).1 (bounds time inside).2)
  have actual := (Traces.retained.get side).output.outputPrepared.quadratic_product_readings_of_positions
    (retained.get side).preparation (Side.prepared side) (Traces.Sources.scans.get side)
    (Scans.scans.get side) (Normalized.sides.get side) sameRelative samePhysical proper factor
    (fun time inside => by
      rewrite [Traces.output_curve_original side]
      exact Traces.defined side time (bounds time inside).1 (bounds time inside).2)
    relativeDefined (fun time _ => Line.segment_defined _ _ time) positive
    (fun time inside => quotient_position_product side time (bounds time inside).1 (bounds time inside).2)
  exact ⟨actual.1.symm, actual.2⟩

end Jacobian.Boundary.PhysicalSources.Relative

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
