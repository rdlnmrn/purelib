module

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Base
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Traces
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Traces.Sources
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.Side
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.Relative
import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.RelativeScans

import Purelib.Integration.Partition.Interval.Bisection
import Purelib.Geometry.Rational.Plane.Turn.Path.Cover
public import Purelib.RationalFunctions.Curve.Turning
import Purelib.RationalFunctions.Curve.Canonical.Line.Segment
import Purelib.Algebra.Quadratic.Pair.Scale
import Purelib.Data.Rat.Interval.Basic
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.Base
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange
import Purelib.Geometry.Plane.Metric.Connection.Scaled
import Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange
public import Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange.Curve
import Purelib.RationalFunctions.Curve.Basic
import Purelib.Data.Gaussian.Norm.Basic
public import Purelib.Integration.Program.Gaussian.Admission
import Purelib.Polynomial.Bounds.Horner
public import Purelib.RationalFunctions.Curve.Turning.HalfPlane.Sources.Cover
public import Purelib.Integration.Program.Gaussian.Rational.Affine
import Purelib.RationalFunctions.Curve.Turning.Expression
import Purelib.Geometry.Plane.Point.RationalMap.Curve
import Purelib.RationalFunctions.Curve.Turning.Map
public import Purelib.Data.Vector.Dependent
public import Purelib.Data.Vector.Basic
import Purelib.Geometry.Plane.Metric.Curvature.Expressions
import Purelib.Geometry.Plane.Metric.Connection.Expressions
import Purelib.Geometry.Plane.Metric.Field.Pullback
import Purelib.Geometry.Plane.Metric.Field
public import Purelib.Geometry.Plane.Point.Basic
import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring
public import Purelib.Algebra.Quadratic.Pair.Basic
import Purelib.RationalFunctions.Ascending.Rational.Basic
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
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data.Vector.Basic (vectorOfFn_apply)
open Purelib.Approximation.Gaussian
namespace Traces.Sources

/-- The exact original cover places each retained physical leaf's normalized time inside its original whole side. -/
private theorem leaf_parameter_inside (side : Fin 4) (index : Fin (leaves.get side).length)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    0 ≤ ((physical.get side) index).start +
        (((physical.get side) index).finish - ((physical.get side) index).start) * time ∧
      ((physical.get side) index).start +
        (((physical.get side) index).finish - ((physical.get side) index).start) * time ≤ 1 := by
  let leaf := (leaves.get side)[index.val]'index.isLt
  have member : leaf ∈ (covers.get side).leaves :=
    Eq.mp (congrArg (fun entries => leaf ∈ entries) (leaves_original side)) (List.getElem_mem index.isLt)
  have bounds := (covers.get side).leaves_bounds leaf member
  have within : ((physical.get side) index).Within 0 1 := by
    rewrite [physical_original side index]
    exact ⟨bounds.1, leaf.1.valid, bounds.2⟩
  have actual := within.sourceParameter_bounds time lower upper
  exact ⟨within.1.trans actual.1, actual.2.trans within.2.2⟩

/-- Each same original nonlinear leaf programme admits the physical frame correction with its true signed width.

The original strict cover and cached interval retain the physical time.
The same Trace, prepared leaf, formal derivative bank and actual positive
frame norm derive the coefficient. No source, programme, head, scan or
canonical controller is rebuilt; the existing nonlinear reader can consume
these original observations with this physical interpretation.
-/
public theorem leaf_form_admitted (side : Fin 4) (index : Fin (leaves.get side).length) :
    ((banks.get side).sources.get index).program.Admits (fun time =>
      (⟨(((physical.get side) index).finish - ((physical.get side) index).start) *
        physicalChange.alongCurve (sourcePreparations.get side)
          (((physical.get side) index).start +
            (((physical.get side) index).finish - ((physical.get side) index).start) * time), 0⟩ : Canonical)) := by
  have outputDefined (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
      (retained.get side).output.outputCurve.denominatorAt time ≠ 0 := by
    rewrite [Traces.output_curve_original]
    exact Traces.defined side time lower upper
  have admitted := (banks.get side).admitted
    (positive := natCast_pos_direct (n := 1) (Nat.zero_lt_succ 0))
    (retained.get side).output.edgePartials
    (retained.get side).output.edgePartials_eq (vectorOfFn_apply _ side) (by
      intro entry time lower upper
      have inside := leaf_parameter_inside side entry time lower upper
      exact outputDefined _ inside.1 inside.2) index
  apply admitted.congr
  intro time lower upper
  have inside := leaf_parameter_inside side index time lower upper
  exact (retained.get side).turningCoefficient_of_coordinates ((banks.get side).pieces.get index) time
    (source_defined side _ inside.1 inside.2)
    (physicalChange.coordinates_defined (factor := flatFactor) (unitMapData side _ inside.1 inside.2)
      (unitTargetAdmitted side _ inside.1 inside.2))
    (physicalChange.norm_positive (factor := flatFactor) (unitMapData side _ inside.1 inside.2)
      (unitFrame side _ inside.1 inside.2)).ne'

end Traces.Sources

namespace Jacobian.Boundary.PhysicalSources.Relative

open Purelib.Geometry.Rational.Plane
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rational.Plane.Turn.Path

/-- The same original unit frame denominator retains the exact polynomial position readback. -/
public theorem frame_scan_value (side : Fin 4) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    Path.value (Traces.retained.get side).output.outputPrepared.edge 1 time =
      (Traces.retained.get side).output.outputPrepared.position 1 time := by
    have actual := (Traces.retained.get side).output.outputPrepared.value_eq 1 time
      (by
        rewrite [Traces.output_curve_original]
        exact Traces.defined side time lower upper)
    have denominator : (Traces.retained.get side).output.outputCurve.denominatorAt time = 1 := by
      rewrite [Traces.output_curve_original]
      exact Traces.Sources.denominator_value side time
    have scale := (congrArg Canonical.normSq denominator).trans
      (by decide : (1 : Canonical).normSq = 1)
    exact actual.trans ((congrArg (fun amount =>
      Pair.scale amount ((Traces.retained.get side).output.outputPrepared.position 1 time))
        scale).trans (Pair.scale_one _))
/-- The same saved Relative unit denominator retains the original polynomial position readback. -/
public theorem relative_scan_value (side : Fin 4) (time : Rational) :
    Path.value (retained.get side).preparation.edge 1 time =
      (retained.get side).preparation.position 1 time := by
    have defined : (retained.get side).horizontal.curve.denominatorAt time ≠ 0 := by
      intro zero
      exact (by decide : (1 : Canonical) ≠ 0) ((Scans.relative_denominator side time).symm.trans zero)
    have actual := (retained.get side).preparation.value_eq 1 time defined
    have scale := (congrArg Canonical.normSq (Scans.relative_denominator side time)).trans
      (by decide : (1 : Canonical).normSq = 1)
    exact actual.trans ((congrArg (fun amount =>
      Pair.scale amount ((retained.get side).preparation.position 1 time)) scale).trans (Pair.scale_one _))
/-- The original nonlinear frame and Relative positions multiply to the same scaled physical side tangent. -/
public theorem physical_frame_product (side : Fin 4) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (Traces.retained.get side).output.outputPrepared.position 1 time *
      (retained.get side).preparation.position 1 time =
      Pair.scale ((1 + ((sourcePoints time).get side).y ^ 2) ^ 2) ((Side.prepared side).position 1 time) := by
    have outputPoint : (Traces.retained.get side).output.outputCurve.point time =
        (⟨1 - ((sourcePoints time).get side).y ^ 2, 2 * ((sourcePoints time).get side).y⟩ : Canonical) := by
      rewrite [Traces.output_curve_original]
      exact Traces.point_value side time lower upper
    have frame := congrArg (fun z : Canonical => (⟨z.re, z.im⟩ : Pair Rational 1)) outputPoint
    change (Traces.retained.get side).output.outputPrepared.position 1 time = _ at frame
    exact (congrArg₂ (fun first last : Pair Rational 1 => first * last)
      frame (relative_position side time lower upper)).trans
        ((product_position_scalar ((sourcePoints time).get side).x ((sourcePoints time).get side).y
          (sourceVelocities.get side).x (sourceVelocities.get side).y).trans
            (congrArg (Pair.scale ((1 + ((sourcePoints time).get side).y ^ 2) ^ 2))
              (physical_position side time).symm))

/-- The three original cleared side paths satisfy the true whole-time positive product relation. -/
private theorem physical_scan_product (side : Fin 4) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    Path.value (Side.edge side) 1 time =
      Pair.scale (((1 + ((sourcePoints time).get side).y ^ 2) ^ 2)⁻¹)
        (Path.value (Traces.retained.get side).output.outputPrepared.edge 1 time *
          Path.value (retained.get side).preparation.edge 1 time) := by
  let clearing := (1 + ((sourcePoints time).get side).y ^ 2) ^ 2
  have circlePositive : 0 < 1 + ((sourcePoints time).get side).y ^ 2 :=
    (Traces.axis_scale_positive side time).trans_eq (by ring1)
  have nonzero : clearing ≠ 0 :=
    (Arithmetic.exact_rational_sq_pos circlePositive.ne').ne'
  have product : Path.value (Traces.retained.get side).output.outputPrepared.edge 1 time *
      Path.value (retained.get side).preparation.edge 1 time =
      Pair.scale clearing (Path.value (Side.edge side) 1 time) :=
    (congrArg₂ (fun first last : Pair Rational 1 => first * last)
      (frame_scan_value side time lower upper) (relative_scan_value side time)).trans
      ((physical_frame_product side time lower upper).trans
        (congrArg (Pair.scale clearing) (Side.position side time)))
  have canceled := congrArg (Pair.scale clearing⁻¹) product
  exact (canceled.trans ((Pair.scale_scale _ _ _).trans
    ((congrArg (fun amount => Pair.scale amount (Path.value (Side.edge side) 1 time))
      (Fraction.Field.inv_mul_cancel _ nonzero)).trans (Pair.scale_one _)))).symm

end Jacobian.Boundary.PhysicalSources.Relative

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
