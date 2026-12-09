module

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.CurvesFour

import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.RelativeGeodesic

import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Base
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Traces
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary.Connectors
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.Core
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.Side
import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.Relative
public import Purelib.RationalFunctions.Curve.Differential

public import Purelib.RationalFunctions.Curve.Turning
import Purelib.RationalFunctions.Curve.Canonical.Line.Segment
import Purelib.Examples.RationalFunctions.MappedBoxSewing.Base
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange
import Purelib.Geometry.Plane.Metric.Connection.Scaled
import Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange.Curve
public import Purelib.Geometry.Plane.Metric.Connection.Geodesic
public import Purelib.RationalFunctions.Curve.Basic
public import Purelib.Integration.Program.Gaussian.Admission
import Purelib.Polynomial.Bounds.Horner
public import Purelib.Integration.Program.Gaussian.Rational.Affine
public import Purelib.Geometry.Plane.Point.RationalMap.Curve
import Purelib.RationalFunctions.Curve.Turning.Map
public import Purelib.Data.Vector.Dependent
public import Purelib.Data.Vector.Basic
import Purelib.Geometry.Plane.Metric.Curvature.Expressions
import Purelib.Geometry.Plane.Metric.Connection.Expressions
import Purelib.Geometry.Plane.Metric.Field.Pullback
import Purelib.Geometry.Plane.Metric.Field
import Purelib.Geometry.Plane.Point.Basic
import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring
import Purelib.LinearAlgebra.Coordinates2.Matrix.RationalFunctions
import Purelib.Algebra.Quadratic.Pair.Basic
import Purelib.Polynomial.Dense.Arithmetic
public import Purelib.Data.Gaussian.Basic
import Purelib.Geometry.Plane.Point.RationalMap.Composition
import Purelib.Polynomial.Dense.Basic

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

namespace Jacobian.Boundary.SurfaceReference.Triangle.Curves.Acceleration

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Plane.Point.RationalMap
open Purelib.Geometry.Plane.Metric
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Algebra.Quadratic (Pair)
open Jacobian.Boundary.PhysicalSources

/-- Retain the four genuinely missing tangent-curve tables from the same original position differentials. -/
@[expose] public def velocityCurves : VectorData RationalCurve 4 :=
  vectorOfFn fun side => (Four.differentials.get side).tangentCurve

/-- Every tangent curve keeps its actual original position differential and both original polynomial operands. -/
public theorem velocity_original (side : Fin 4) : velocityCurves.get side =
    (Four.differentials.get side).tangentCurve := vectorOfFn_apply _ side

/-- Each acceleration field retains its exact original tangent-curve owner. -/
@[expose] public def DerivativeField (side : Fin 4) : Type := (velocityCurves.get side).Differential

/-- Compute only the missing formal tangent-curve derivative caches once, before any coefficient reader. -/
@[expose] public def derivatives : DependentVector DerivativeField :=
  .ofFn fun side => RationalCurve.Differential.ofCurve (velocityCurves.get side)

/-- The complete missing acceleration cache is the original derivative constructor at the same tangent curve. -/
private theorem derivative_original (side : Fin 4) : derivatives.get side =
    RationalCurve.Differential.ofCurve (velocityCurves.get side) := DependentVector.ofFn_get _ side

/-- The same original position denominator excludes the actual tangent-curve denominator at every finite probe. -/
private theorem defined (side : Fin 4) (time : Rational) : (velocityCurves.get side).denominatorAt time ≠ 0 := by
  rewrite [velocity_original]
  exact (Four.differentials.get side).tangentCurve_defined time (Four.defined side time)

/-- The retained chart and position tables give the first jet on the whole rational parameter axis.

This uses only actual rational-map domains. No metric admission or
orientation is extrapolated outside the original unit interval.
-/
private theorem tangent_of_map (side : Fin 4) (time : Rational) :
    (⟨((Four.differentials.get side).tangent time).re,
      ((Four.differentials.get side).tangent time).im⟩ : Point Rational) =
      Point.Vector.transform
        (Purelib.LinearAlgebra.Coordinates2.Matrix.RationalFunctions.eval
          (Point.environment ((sourcePreparations.get side).chartPoint time)) slopeExpressions.jacobian)
        ((sourcePreparations.get side).chartTangent time) := by
  have actual := Horizontal.tangent_of_realization (Four.positions.get side).2
    (sourceSides.get side) (Four.curves.get side)
    (sourcePreparations.get side).differential (Four.differentials.get side)
    slopeExpressions.first slopeExpressions.first_eq
    (sourceExpressions.get side).first (sourceExpressions.get side).first_eq
    (Four.firsts.get side) (Four.first_equations side) time (parameter_defined side time) (Four.outer_defined side time)
  rewrite [parameter_value, ← source_point side time] at actual
  rewrite [slopeExpressions.jacobian_eq]
  exact actual

/-- The old affine velocity curve and the actual position tangent curve have the same whole rational readings. -/
public theorem points (side : Fin 4) (time : Rational) :
    (Side.curves.get side).point time = (velocityCurves.get side).point time := by
  have actual := tangent_of_map side time
  rewrite [Jacobian.jacobian_value, source_point, source_tangent] at actual
  have old := Relative.physical_position side time
  have retained := (Side.preparations.get side).cast_position (Side.curve_original side) 1 time
  change (Side.prepared side).position 1 time = (Side.preparations.get side).position 1 time at retained
  rewrite [retained] at old
  rewrite [velocity_original, (Four.differentials.get side).tangentCurve_point]
  apply Canonical.ext
  · have first := congrArg Point.x actual
    have last := congrArg Pair.re old
    change ((Side.curves.get side).point time).re = _ at last
    refine last.trans (Eq.trans ?_ first.symm)
    dsimp only [Point.Vector.transform]
    ring1
  · have first := congrArg Point.y actual
    have last := congrArg Pair.im old
    change ((Side.curves.get side).point time).im = _ at last
    refine last.trans (Eq.trans ?_ first.symm)
    dsimp only [Point.Vector.transform]

/-- The original physical side scan excludes zero for the same actual position velocity on its unit interval. -/
public theorem nonzero (side : Fin 4) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (Four.differentials.get side).tangent time ≠ 0 := by
  intro zero
  have original := (congrArg (fun curve : RationalCurve => curve.point time) (velocity_original side)).trans
    ((Four.differentials.get side).tangentCurve_point time)
  have oldZero := (points side time).trans (original.trans zero)
  have oldPositionZero : (Side.preparations.get side).position 1 time = (0 : Pair Rational 1) :=
    Pair.ext (congrArg Canonical.re oldZero) (congrArg Canonical.im oldZero)
  have retained := (Side.preparations.get side).cast_position (Side.curve_original side) 1 time
  change (Side.prepared side).position 1 time = (Side.preparations.get side).position 1 time at retained
  exact Side.nonzero side time lower upper ((Side.position side time).symm.trans (retained.trans oldPositionZero))

/-- The old velocity-curve denominator is excluded at its actual original natural probes and unit parameters. -/
public theorem old_defined (side : Fin 4) (time : Rational) : (Side.curves.get side).denominatorAt time ≠ 0 := by
  rewrite [Side.curve_original]
  exact Line.segment_defined _ _ time

/-- This exact finite degree-count proposition retains the actual tangent and old velocity curve parents. -/
private def Samples (side : Fin 4) : Prop :=
  RationalCurve.Differential.ProbeAgreement (velocityCurves.get side) (Side.curves.get side)

/-- The original map and curve domains supply both exclusions at every unchanged degree-count natural probe. -/
private theorem samples (side : Fin 4) : Samples side := by
  intro index
  exact ⟨defined side (index.val : Rational), old_defined side (index.val : Rational), points side _⟩

/-- Finite cross-table identity and the original formal quotient rule identify both retained acceleration jets. -/
public theorem derivative_eq (side : Fin 4) (time : Rational) :
    (Side.preparations.get side).differential.tangent time = (derivatives.get side).tangent time :=
  RationalCurve.Differential.tangent_eq_of_probes (derivatives.get side)
    (Side.preparations.get side).differential (samples side) time (defined side time) (old_defined side time)

/-- The actual tangent-curve derivative is the original chart's genuine second-jet pushforward.

Both original source first-partial derivatives and the retained Jacobian
partial matrices remain in the acceleration. No pointwise position or
velocity equality is differentiated.
-/
private theorem pushforward (side : Fin 4) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    let velocity := (sourcePreparations.get side).chartTangent time
    let acceleration : Point Rational :=
      ⟨((((Traces.retained.get side).coordinate.sourcePartials.get 0).get 0).derivative 0).eval
          (Point.environment (⟨time, 0⟩ : Point Rational)),
        ((((Traces.retained.get side).coordinate.sourcePartials.get 0).get 1).derivative 0).eval
          (Point.environment (⟨time, 0⟩ : Point Rational))⟩
    (⟨((derivatives.get side).tangent time).re, ((derivatives.get side).tangent time).im⟩ : Point Rational) =
      (unitMapData side time lower upper).pushforwardDerivative velocity velocity acceleration := by
  have old := Relative.Geodesic.physical_acceleration side time lower upper
  have retained := (Side.preparations.get side).cast_tangent (Side.curve_original side) 1 time
  change (Side.prepared side).tangent 1 time = (Side.preparations.get side).tangent 1 time at retained
  dsimp only at old
  rewrite [retained] at old
  have actual := derivative_eq side time
  apply Point.ext
  · have previous := congrArg Pair.re old
    change ((Side.preparations.get side).differential.tangent time).re = _ at previous
    exact (congrArg Canonical.re actual).symm.trans previous
  · have previous := congrArg Pair.im old
    change ((Side.preparations.get side).differential.tangent time).im = _ at previous
    exact (congrArg Canonical.im actual).symm.trans previous

/-- Evaluate intrinsic curvature on the same actual position, velocity and newly retained formal acceleration owners. -/
@[expose] public def coefficient (side : Fin 4) (time : Rational) : Canonical :=
  let point := (Four.curves.get side).curve.point time
  let velocity := (Four.differentials.get side).tangent time
  let acceleration := (derivatives.get side).tangent time
  ⟨Connection.Geodesic.expressionValue flatFactor.factorization flatConnection
    ⟨point.re, point.im⟩ ⟨velocity.re, velocity.im⟩ ⟨velocity.re, velocity.im⟩
    ⟨acceleration.re, acceleration.im⟩, 0⟩

/-- Actual first and second jets identify the original intrinsic source coefficient with this same physical curve. -/
private theorem coefficient_original (side : Fin 4) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    coefficient side time = Relative.Geodesic.coefficient side time := by
  have old := Relative.Geodesic.coefficient_pullback side time lower upper
  dsimp only at old
  rewrite [← Four.point side time lower upper, ← Four.tangent side time lower upper,
    ← pushforward side time lower upper] at old
  exact old.symm

/-- The original physical programme admits the intrinsic coefficient of its same actual position curve. -/
public theorem admitted (side : Fin 4) : (PhysicalSources.source false side).program.Admits (coefficient side) :=
  (Relative.Geodesic.admitted side).congr (fun time lower upper => (coefficient_original side time lower upper).symm)

/-- The original physical programme also retains the same old prepared angular meaning through the actual second jet. -/
private theorem angular_original (side : Fin 4) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    coefficient side time = (Side.prepared side).turningCoefficient 1 time :=
  (coefficient_original side time lower upper).trans (Relative.Geodesic.coefficient_original side time lower upper)

end Jacobian.Boundary.SurfaceReference.Triangle.Curves.Acceleration

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
