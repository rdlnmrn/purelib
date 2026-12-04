module

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.CurvesGeodesicDiagonal
import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.CurvesGerms

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.CurvesBoundary

import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceReference.Triangle

import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary.SurfaceReference
public import Purelib.RationalFunctions.Curve.Differential

import Purelib.Geometry.Plane.Point.RationalMap.Contraction
import Purelib.Topology.Surface.Triangulation.Quadrilateral
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.Base
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange
public import Purelib.RationalFunctions.Curve.Basic
import Purelib.RationalFunctions.Multivariate.Identity
public import Purelib.Geometry.Plane.Point.RationalMap.Curve
import Purelib.Data.Vector.Basic
public import Purelib.Geometry.Plane.Point.Basic
public import Purelib.Geometry.Plane.Point.Vector.Matrix
public import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring
public import Purelib.LinearAlgebra.Coordinates2.Matrix.RationalFunctions
import Purelib.Geometry.Rational.Affine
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

namespace Jacobian.Boundary.SurfaceReference.Triangle.Curves.GeodesicDiagonal.Native

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Plane.Point.Vector (transform)
open Purelib.Geometry.Plane.Point.RationalMap
open Purelib.Geometry.Plane.Metric
open Purelib.Geometry.Rational
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)

/-- The original descending diagonal source supplies the same actual native parameter point. -/
public abbrev sourcePoint (time : Rational) : Point Rational := Perimeter.diagonalMap.eval ⟨time, 0⟩

/-- The true original diagonal endpoints give the full descending parameter reading. -/
private theorem source_point (time : Rational) : sourcePoint time = (⟨1 - time, 1 - time⟩ : Point Rational) := by
  dsimp only [sourcePoint, Perimeter.diagonalMap]
  rewrite [point_two, point_zero, Germs.endpoints.1,
    Germs.endpoints.2]
  have actual := RationalMap.Contraction.eval (⟨1, 1⟩ : Canonical) (⟨0, 0⟩ : Canonical)
    (⟨0, 0⟩ : Canonical) (⟨time, 0⟩ : Canonical)
  apply actual.trans
  rewrite [RationalMap.Contraction.point_same]
  apply Point.ext
  · change 1 + (time * (0 - 1) - 0 * (0 - 1)) = 1 - time
    ring1
  · change 1 + (time * (0 - 1) + 0 * (0 - 1)) = 1 - time
    ring1

/-- The same original source diagonal stays in the genuine local metric box on its closed unit interval. -/
public theorem inside (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    box.Contains (⟨(sourcePoint time).x, (sourcePoint time).y⟩ : Canonical) := by
  rewrite [source_point]
  have after := Arithmetic.sub_nonneg_direct upper
  have before : 1 - time ≤ (1 : Rational) :=
    (Arithmetic.sub_le_sub_left_direct lower 1).trans_eq (by ring1)
  exact ⟨after, before, after, before⟩

/-- The same retained source quotient has its genuine whole-parameter denominator domain. -/
private theorem source_defined (time : Rational) : Perimeter.diagonalSource.curve.denominatorAt time ≠ 0 :=
  Perimeter.diagonalSource.defined time (Perimeter.source_defined 2 time)

/-- The actual original image quotient keeps its independent denominator domain. -/
private theorem target_defined (time : Rational) : Perimeter.diagonalCurve.curve.denominatorAt time ≠ 0 :=
  Perimeter.image_defined 2 time

/-- The original source quotient reads the same saved source-map point, including its genuine zero endpoint. -/
public theorem source_position (time : Rational) :
    (⟨(Perimeter.diagonalSource.curve.point time).re,
      (Perimeter.diagonalSource.curve.point time).im⟩ : Point Rational) = sourcePoint time :=
  congrArg (fun point : Canonical => (⟨point.re, point.im⟩ : Point Rational))
    (Perimeter.diagonalSource.point time (Perimeter.source_defined 2 time))

/-- The retained image quotient and original Realization read the same actual chart image. -/
public theorem target_position (time : Rational) :
    (⟨(Perimeter.diagonalCurve.curve.point time).re,
      (Perimeter.diagonalCurve.curve.point time).im⟩ : Point Rational) = slopeMap.eval (sourcePoint time) := by
  have point := Perimeter.diagonalCurve.point time
    (Perimeter.diagonalPosition.2.defined _ (Perimeter.source_defined 2 time) (Perimeter.map_defined 2 time))
  have image := Perimeter.diagonalPosition.2.eval (⟨time, 0⟩ : Point Rational)
    (Perimeter.source_defined 2 time) (Perimeter.map_defined 2 time)
  have eq := congrArg (fun point : Canonical => (⟨point.re, point.im⟩ : Point Rational))
    (point.trans (congrArg (fun value : Point Rational => (⟨value.x, value.y⟩ : Canonical)) image))
  exact eq.trans (by cases slopeMap.eval (sourcePoint time); rfl)

/-- Adopt a supplied same-source acceleration before computing only its missing quotient derivative.

The target acceleration remains the separately retained original target
cache. This constructor never prepares a cleared tangent edge or replaces
any source/target curve, first bank, programme or observation.
-/
public def prepareSourceAcceleration
    (saved : Option Perimeter.diagonalSourceDifferential.tangentCurve.Differential) :
    Perimeter.diagonalSourceDifferential.tangentCurve.Differential :=
  match saved with
  | some actual => actual
  | none => RationalCurve.Differential.ofCurve Perimeter.diagonalSourceDifferential.tangentCurve

/-- A supplied original source acceleration is returned before differentiation. -/
private theorem prepareSourceAcceleration_some
    (saved : Perimeter.diagonalSourceDifferential.tangentCurve.Differential) :
    prepareSourceAcceleration (some saved) = saved := by rfl

/-- Retain only the genuinely missing source acceleration once, with its exact original tangent-curve parent. -/
@[expose] public def sourceAcceleration := prepareSourceAcceleration none

/-- The retained source acceleration has its complete original missing-branch factory. -/
private theorem sourceAcceleration_original : sourceAcceleration = prepareSourceAcceleration none := by rfl

/-- Actual original first banks give the true Jacobian velocity on these same two diagonal quotients. -/
public theorem velocity (time : Rational) :
    (⟨(Perimeter.diagonalDifferential.tangent time).re,
      (Perimeter.diagonalDifferential.tangent time).im⟩ : Point Rational) =
      transform (Matrix.RationalFunctions.eval (Point.environment (sourcePoint time)) slopeExpressions.jacobian)
        ⟨(Perimeter.diagonalSourceDifferential.tangent time).re,
          (Perimeter.diagonalSourceDifferential.tangent time).im⟩ :=
  Horizontal.tangent_of_realization Perimeter.diagonalPosition.2 Perimeter.diagonalSource Perimeter.diagonalCurve
    Perimeter.diagonalSourceDifferential Perimeter.diagonalDifferential slopeExpressions.first slopeExpressions.first_eq
    Perimeter.diagonalSourceFirst (Perimeter.source_first_equations 2)
    Perimeter.diagonalFirst (Perimeter.first_equations 2) time (Perimeter.source_defined 2 time)
    (Perimeter.map_defined 2 time)

/-- The same retained first tables give the source's actual constant signed velocity. -/
private theorem source_velocity (time : Rational) :
    Perimeter.diagonalSourceDifferential.tangent time = (⟨-1, -1⟩ : Canonical) := by
  have actual := Perimeter.diagonalSource.tangent_of_partials Perimeter.diagonalSourceDifferential
    Perimeter.diagonalSourceFirst (Perimeter.source_first_equations 2) time (Perimeter.source_defined 2 time)
  have component (coordinate : Fin 2) :
      ((Perimeter.diagonalSourceFirst.get 0).get coordinate).eval
        (Point.environment (⟨time, 0⟩ : Point Rational)) = -1 :=
    ((Germs.diagonal_first coordinate).eval _
      (Perimeter.diagonalSourceFirst.defined (Perimeter.source_first_equations 2) _
        (Perimeter.source_defined 2 time) 0 coordinate) (RationalFunction.defined_constant _ _)).trans
      (RationalFunction.eval_constant _ _)
  exact actual.trans (Canonical.ext (component 0) (component 1))

/-- The genuine same-source velocity is nonzero independently of its physical image scan. -/
private theorem source_nonzero (time : Rational) : Perimeter.diagonalSourceDifferential.tangent time ≠ 0 := by
  intro zero
  exact (by decide : (⟨-1, -1⟩ : Canonical) ≠ 0) ((source_velocity time).symm.trans zero)

/-- The retained original physical comparison excludes zero for the distinct target diagonal velocity. -/
private theorem target_nonzero (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    Perimeter.diagonalDifferential.tangent time ≠ 0 := Perimeter.nonzero 2 time lower upper

/-- The genuine same-source and saved target accelerations retain the actual Jacobian product rule.

The original source/target Horizontals, Differentials, first tables and
Realization enter the proper-interval second-jet reader. The numeric map
cache supplies its exact old Jacobian and partial readbacks; no target
acceleration or derivative bank is rebuilt.
-/
public theorem acceleration
    (original : Perimeter.diagonalSourceDifferential.tangentCurve.Differential) (time : Rational)
    {admitted : slopeExpressions.Admitted (sourcePoint time)}
    (data : RationalMap.Differential slopeExpressions (sourcePoint time) admitted) :
    (⟨(GeodesicDiagonal.acceleration.tangent time).re,
      (GeodesicDiagonal.acceleration.tangent time).im⟩ : Point Rational) =
      data.pushforwardDerivative
        ⟨(Perimeter.diagonalSourceDifferential.tangent time).re,
          (Perimeter.diagonalSourceDifferential.tangent time).im⟩
        ⟨(Perimeter.diagonalSourceDifferential.tangent time).re,
          (Perimeter.diagonalSourceDifferential.tangent time).im⟩
        ⟨(original.tangent time).re, (original.tangent time).im⟩ := by
  have actual := Horizontal.second_tangent_of_realization Perimeter.diagonalPosition.2
    Perimeter.diagonalSource Perimeter.diagonalCurve Perimeter.diagonalSourceDifferential Perimeter.diagonalDifferential
    original GeodesicDiagonal.acceleration rfl rfl slopeExpressions
    Perimeter.diagonalSourceFirst (Perimeter.source_first_equations 2)
    Perimeter.diagonalFirst (Perimeter.first_equations 2) 0 1 (by decide)
    (fun input _ _ => ⟨Perimeter.source_defined 2 input, Perimeter.map_defined 2 input⟩)
    time (Perimeter.source_defined 2 time) (Perimeter.map_defined 2 time)
  dsimp only at actual
  dsimp only [Differential.pushforwardDerivative, Differential.jacobianVariation]
  rewrite [data.jacobian_eq, data.derivatives_eq, data.derivatives_eq]
  refine actual.trans ?_
  apply Point.ext <;> ring1

end Jacobian.Boundary.SurfaceReference.Triangle.Curves.GeodesicDiagonal.Native

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
