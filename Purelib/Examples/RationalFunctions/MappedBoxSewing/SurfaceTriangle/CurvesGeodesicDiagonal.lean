module

import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.CurvesBoundaryWord

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.CurvesBoundary

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.Physical

import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceReference.Triangle

import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary.SurfaceReference
public import Purelib.RationalFunctions.Curve.Differential
import Purelib.RationalFunctions.Multivariate.Composition.Realization

import Purelib.Geometry.Plane.Point.RationalMap.Contraction
import Purelib.Geometry.Surfaces.Triangulation.Face.Planar
import Purelib.Topology.Surface.Triangulation.Quadrilateral
import Purelib.Geometry.Rational.Plane.Turn.Path.Filling.Grid.Jacobian
public import Purelib.RationalFunctions.Curve.Turning
import Purelib.Algebra.Quadratic.Pair.Scale
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange
import Purelib.Geometry.Plane.Metric.Connection.Scaled
public import Purelib.Geometry.Plane.Metric.Connection.Geodesic
public import Purelib.RationalFunctions.Curve.Basic
public import Purelib.Integration.Program.Gaussian.Admission
import Purelib.Geometry.Rational.Plane.Turn.Differential
import Purelib.Integration.Program.Comparison
import Purelib.Polynomial.Bounds.Horner
public import Purelib.Integration.Program.Gaussian.Rational.Affine
import Purelib.RationalFunctions.Multivariate.Composition
import Purelib.Geometry.Plane.Point.RationalMap.Curve
public import Purelib.Data.Vector.Dependent
public import Purelib.Data.Vector.Basic
import Purelib.Geometry.Plane.Metric.Connection.Differential
import Purelib.Geometry.Plane.Metric.Field.Constant
import Purelib.Geometry.Plane.Metric.Field.Conformal
import Purelib.Geometry.Plane.Metric.Euclidean
import Purelib.Geometry.Plane.Metric.Field
import Purelib.Geometry.Plane.Metric.Gram
import Purelib.Geometry.Plane.Point.Basic
import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.Polynomial.Multivariate.Sparse
import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring
import Purelib.RationalFunctions.Multivariate.Composition.Guarded
import Purelib.Geometry.Rational.Polygon.Turning.Realization.Refinement
import Purelib.Geometry.Surfaces.Triangulation.Face
import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.Polynomial.Dense.Rational.Pair.Path.Basic
import Purelib.Algebra.Quadratic.Pair.Basic
import Purelib.RationalFunctions.Ascending.Rational.Basic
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

section

namespace Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain

namespace Jacobian.Boundary.SurfaceReference.Triangle.Curves

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Plane.Point.RationalMap
open Purelib.Geometry.Plane.Point.RationalMap.Composition renaming Realization → MapRealization
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Multivariate.RationalFunction.Composition (Source Guarded Realization)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Geometry.Rational.Plane.Turn.Path.Filling

open Purelib.Data.Gaussian

namespace GeodesicDiagonal

/-- Every retained triangle side clearing is one, from the actual polynomial map and Jacobian coordinate domains. -/
private theorem side_clearing (position : Fin 3) (point : Point Rational) :
    (sides.get position).source.denominator.eval (Point.environment point) = 1 := by
  let actual := sides.get position
  let environment := Point.environment point
  have coordinateOne (axis : Fin 2) :
      (Point.environment actual.points axis).denominator.eval environment = 1 := by
    rewrite [actual.points_original]
    exact RationalMap.Contraction.denominator _ _ _ point axis
  have sourceOne : actual.parameterSource.denominator.eval environment = 1 := by
    rewrite [actual.parameterSource.denominator_eq, Sparse.eval_mul, coordinateOne 0, coordinateOne 1]
    rfl
  have sourceDefined : actual.parameterSource.Defined environment := by
    apply (actual.parameterSource.defined_iff environment).mpr
    rewrite [sourceOne]
    decide
  have outerOne (axis : Fin 2) :
      (Point.environment actual.direction axis).denominator.eval
        (fun axis => (Point.environment actual.points axis).eval environment) = 1 := by
    have original := side_direction_denominator position (actual.points.eval point)
    have reading := Sparse.eval_congr (Point.environment actual.direction axis).denominator _ _
      (fun coordinate => (actual.points.coordinate_eval point coordinate).symm)
    refine reading.trans ?_
    exact Fin.cases original.1 (fun next => Fin.cases original.2 (fun empty => Fin.elim0 empty) next) axis
  have unit (input result : RationalFunction 2)
      (retained : Realization input actual.parameterSource result)
      (inputOne : input.denominator.eval
        (fun axis => (Point.environment actual.points axis).eval environment) = 1) :
      result.denominator.eval environment = 1 := by
    cases retained with
    | original same =>
      rewrite [same, RationalFunction.compose_denominator_of_unit_coordinates _ _ _ coordinateOne]
      exact inputOne
    | guarded bank same =>
      rewrite [same, bank.result_denominator, Sparse.eval_mul, sourceOne,
        bank.denominator_eval environment sourceDefined, inputOne, sourceOne, one_pow]
      decide
  have first := unit actual.direction.x actual.composition.1.x actual.composition.2.first (outerOne 0)
  have last := unit actual.direction.y actual.composition.1.y actual.composition.2.second (outerOne 1)
  rewrite [actual.source.denominator_eq, Sparse.eval_mul]
  exact (congrArg₂ HMul.hMul first last).trans (by decide)

open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning renaming Prepared → CurvePrepared
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Algebra.Quadratic (Pair)

/-- Retain the actual tangent-curve owner of the already saved nonlinear diagonal position jet. -/
@[expose] public def velocityCurve : RationalCurve := Perimeter.diagonalDifferential.tangentCurve

/-- Construct only the missing diagonal acceleration Differential at that same tangent-curve owner. -/
@[expose] public def acceleration : velocityCurve.Differential := RationalCurve.Differential.ofCurve velocityCurve

/-- The original preparation constructor adopts that one saved acceleration without differentiating again. -/
@[expose] public def prepared : CurvePrepared velocityCurve 0 1 := CurvePrepared.ofDifferential acceleration 0 1

/-- The missing acceleration keeps its exact original tangent-curve constructor. -/
private theorem acceleration_original : acceleration = RationalCurve.Differential.ofCurve velocityCurve := by rfl

/-- The complete preparation retains the same supplied acceleration Differential. -/
private theorem prepared_original : prepared = CurvePrepared.ofDifferential acceleration 0 1 := by rfl

/-- The preparation's derivative field is exactly the saved new acceleration, with no derivative replay. -/
public theorem prepared_acceleration : prepared.differential = acceleration := by rfl

/-- The existing physical diagonal source has exactly the true quotient velocity at every original parameter. -/
private theorem old_position (time : Rational) :
    (Physical.Missing.curves.get 1).point time = velocityCurve.point time := by
  have original := Physical.Missing.position 1 time
  have edge := congrArg (fun edge => Path.value edge (1 : Rational) time) (Physical.Missing.edge_original 1)
  have scan := Perimeter.Word.side_value 4 rfl time
  change Pair.scale ((sides.get 2).source.denominator.eval
    (Point.environment (⟨1, time⟩ : Point Rational)) ^ 2)
      (⟨(Perimeter.diagonalDifferential.tangent time).re,
        (Perimeter.diagonalDifferential.tangent time).im⟩ : Pair Rational 1) =
        Path.value ((whole.get 4).edges 1) 1 time at scan
  rewrite [side_clearing 2 (⟨1, time⟩ : Point Rational), show (1 : Rational) ^ 2 = 1 by decide,
    Pair.scale_one] at scan
  have reading := original.trans (edge.trans scan.symm)
  have point : (Physical.Missing.curves.get 1).point time = Perimeter.diagonalDifferential.tangent time :=
    Canonical.ext (congrArg Pair.re reading) (congrArg Pair.im reading)
  exact point.trans (Perimeter.diagonalDifferential.tangentCurve_point time).symm

/-- The same old quotient domain excludes the true tangent-curve denominator, including both endpoints. -/
private theorem defined (time : Rational) : velocityCurve.denominatorAt time ≠ 0 :=
  Perimeter.diagonalDifferential.tangentCurve_defined time (Perimeter.image_defined 2 time)

/-- Finite formal quotient identities identify the old angular source jet with the true saved acceleration. -/
private theorem old_tangent (time : Rational) :
    (Physical.Missing.preparations.get 1).differential.tangent time = acceleration.tangent time :=
  RationalCurve.Differential.tangent_eq_of_interval acceleration
    (Physical.Missing.preparations.get 1).differential 0 1 (by decide)
    (fun time _ _ => ⟨defined time, Physical.Missing.defined 1 time, old_position time⟩)
    time (defined time) (Physical.Missing.defined 1 time)

/-- The existing physical diagonal programme has the same angular coefficient as the actual tangent preparation. -/
private theorem turning (time : Rational) :
    (Physical.Missing.preparations.get 1).turningCoefficient 1 time = prepared.turningCoefficient 1 time := by
  rewrite [CurvePrepared.turningCoefficient_unit, CurvePrepared.turningCoefficient_unit]
  have point : (Physical.Missing.preparations.get 1).position 1 time = prepared.position 1 time :=
    congrArg (fun point : Canonical => (⟨point.re, point.im⟩ : Pair Rational 1)) (old_position time)
  have tangent : (Physical.Missing.preparations.get 1).tangent 1 time = prepared.tangent 1 time :=
    congrArg (fun point : Canonical => (⟨point.re, point.im⟩ : Pair Rational 1)) (old_tangent time)
  exact congrArg (fun value : Rational => (⟨value, 0⟩ : Canonical))
    (congrArg₂ Differential.eta point tangent)

open Purelib.Geometry.Plane.Metric

/-- The old flat metric and connection banks have zero form coefficients at the actual saved diagonal point. -/
private theorem connection_zero (time : Rational) (direction : Fin 2) :
    (flatScaled.forms.get direction).eval
      (Point.environment (⟨(Perimeter.diagonalCurve.curve.point time).re,
        (Perimeter.diagonalCurve.curve.point time).im⟩ : Point Rational)) = 0 := by
  let point : Point Rational := ⟨(Perimeter.diagonalCurve.curve.point time).re,
    (Perimeter.diagonalCurve.curve.point time).im⟩
  have admitted : flatMetric.Admitted point := Field.constant_admitted _ Gram.euclidean_positive point
  let data := Field.Differential.ofPoint flatPartials point admitted
  let connection := Connection.ofDifferential data
  let differential := Connection.Differential.ofConnection flatConnection data rfl connection
  have first (direction : Fin 2) : data.first.get direction = ⟨0, 0, 0, 0⟩ :=
    (data.first_original direction).trans (Field.constant_derivative _ _ direction)
  rewrite [flatScaled.forms_eval (differential := differential), differential.forms_eq,
    connection.forms_zero_of_first first]
  ring1

/-- The intrinsic geodesic reader retains the old position jet and the new diagonal acceleration preparation. -/
@[expose] public def coefficient : Rational → Canonical :=
  Connection.Geodesic.curveCoefficient flatFactor flatConnection Perimeter.diagonalDifferential prepared rfl

/-- Genuine nonzero velocity and the old flat connection identify the same original angular source coefficient. -/
private theorem coefficient_original (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    coefficient time = (Physical.Missing.preparations.get 1).turningCoefficient 1 time := by
  let point : Point Rational := ⟨(Perimeter.diagonalCurve.curve.point time).re,
    (Perimeter.diagonalCurve.curve.point time).im⟩
  have admitted : flatMetric.Admitted point := Field.constant_admitted _ Gram.euclidean_positive point
  let data := Field.Differential.ofPoint flatPartials point admitted
  let connection := Connection.ofDifferential data
  let differential := Connection.Differential.ofConnection flatConnection data rfl connection
  have actual := Connection.Geodesic.curve_decomposition (factor := flatFactor)
    Perimeter.diagonalDifferential prepared rfl time
    differential flatScaled (Perimeter.image_defined 2 time) (Perimeter.nonzero 2 time lower upper)
  have zero : RationalForm.coefficient flatScaled.forms Perimeter.diagonalCurve.curve
      Perimeter.diagonalDifferential time = 0 := by
    apply Canonical.ext
    · change RationalForm.value flatScaled.forms point
        ⟨(Perimeter.diagonalDifferential.tangent time).re, (Perimeter.diagonalDifferential.tangent time).im⟩ = 0
      dsimp only [RationalForm.value]
      rewrite [connection_zero time 0, connection_zero time 1]
      ring1
    · rfl
  exact actual.trans ((congrArg (fun value : Canonical => prepared.turningCoefficient 1 time + value) zero).trans
    ((Basic.add_zero _).trans (turning time).symm))

/-- The saved diagonal programme admits true intrinsic geodesic curvature with its original complete observation. -/
public theorem admitted : (Physical.Missing.sources.get 1).program.Admits coefficient :=
  (Physical.Missing.admitted 1).congr fun time lower upper => (coefficient_original time lower upper).symm

/-- The diagonal whole boundary occurrence keeps its original programme while gaining the actual intrinsic meaning. -/
public theorem boundary_admitted : (Physical.Perimeter.programs.get 4).Admits coefficient := admitted

/-- The geodesic interpretation keeps the complete old diagonal Observation and all of its controller fields. -/
private theorem observation_original : HEq (Physical.Perimeter.observations.get 4)
    (Physical.Missing.observations.get 1) := HEq.rfl

end GeodesicDiagonal

end Jacobian.Boundary.SurfaceReference.Triangle.Curves

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain

end
