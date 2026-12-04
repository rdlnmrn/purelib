module

public import Purelib.Geometry.Space.Sphere.Stereographic
public import Purelib.RationalFunctions.Curve.Canonical.Circle.Quadratic.Path
import Purelib.RationalFunctions.Curve.Canonical.Circle.Turning
import Purelib.RationalFunctions.Multivariate.Differential
import Purelib.Data.Vector.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-!
# The original nonsingular stereographic curvature primitive

The original ambient expression bank supplies the rational one-form
`beta = 2 (x dy - y dx)/(1+x*x+y*y)`. Its retained RF partials have the
same exact exterior coefficient as the original sphere density. The two
actual original circle reductions consume the same supplied derivatives,
path comparisons and endpoint samples when reducing this form to eta_1.
This supplies a differential/geometric bridge, with no disk-coverage or
analytic integration assertion.
-/

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic.Primitive

open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Rational.Plane
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Curve.RationalCurve
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Algebra.Quadratic (Pair)

/-- Retain the original sphere expression bank's two coefficients of the nonsingular curvature primitive. -/
@[expose] def coefficients : VectorData (RationalFunction 2) 2 :=
  let original := expressions
  vectorOfFn (fun index => if index = 0 then RationalFunction.neg original.r else original.t)

/-- The first retained primitive coefficient is the negative original ambient second coordinate expression. -/
theorem coefficients_first : coefficients 0 = RationalFunction.neg expressions.r := by
  dsimp only [coefficients]
  rewrite [vectorOfFn_apply]
  rfl

/-- The second primitive coefficient adopts the original ambient first coordinate expression. -/
theorem coefficients_second : coefficients 1 = expressions.t := by
  dsimp only [coefficients]
  rewrite [vectorOfFn_apply]
  rfl

/-- Every original primitive coefficient has its actual nonzero denominator throughout the whole rational plane. -/
theorem coefficients_defined (point : Point Rational) (index : Fin 2) :
    (coefficients index).Defined (Point.environment point) := by
  have positions : ∀ index : Fin 2, index = 0 ∨ index = 1 := by decide
  rcases positions index with rfl | rfl
  · rewrite [coefficients_first]
    exact RationalFunction.defined_neg _ _ (expressions_defined point).2.1
  · rewrite [coefficients_second]
    exact (expressions_defined point).1

/-- Compute and retain the actual original RF partials of the same two primitive coefficients once. -/
@[expose] def partials : VectorData (VectorData (RationalFunction 2) 2) 2 :=
  let original := coefficients
  vectorOfFn (fun direction => vectorOfFn (fun index => (original index).derivative direction))

/-- Each retained primitive partial is the actual RF derivative of its same original coefficient and coordinate. -/
theorem partials_readback (direction index : Fin 2) :
    partials direction index = (coefficients index).derivative direction := by
  dsimp only [partials]
  rewrite [vectorOfFn_apply, vectorOfFn_apply]
  rfl

/-- All retained primitive partials preserve their same original coefficient domains on the whole plane. -/
theorem partials_defined (point : Point Rational) (direction index : Fin 2) :
    (partials direction index).Defined (Point.environment point) := by
  rewrite [partials_readback]
  exact RationalFunction.defined_derivative _ _ _ (coefficients_defined point index)

/-- Construct the exterior coefficient from the same retained ordered RF partials. -/
@[expose] def exterior : RationalFunction 2 :=
  let original := partials
  RationalFunction.sub (original 0 1) (original 1 0)

/-- The original exterior coefficient is defined throughout the whole original rational plane. -/
theorem exterior_defined (point : Point Rational) : exterior.Defined (Point.environment point) :=
  RationalFunction.defined_sub _ _ _ (partials_defined point 0 1) (partials_defined point 1 0)

/-- The same retained exterior coefficient reads the actual sphere density on both original denominator domains. -/
theorem exterior_eval (point : Point Rational) :
    exterior.eval (Point.environment point) = density.eval (Point.environment point) := by
  have first := (congrArg Vector3.t (tangent_readback point 0)).symm.trans
    (congrArg Vector3.t (tangent_first point))
  have second := (congrArg Vector3.r (tangent_readback point 1)).symm.trans
    (congrArg Vector3.r (tangent_second point))
  change (expressions.t.derivative 0).eval (Point.environment point) =
    (2 * (1 + point.x * point.x + point.y * point.y) - 4 * point.x * point.x) /
      ((1 + point.x * point.x + point.y * point.y) * (1 + point.x * point.x + point.y * point.y)) at first
  change (expressions.r.derivative 1).eval (Point.environment point) =
    (2 * (1 + point.x * point.x + point.y * point.y) - 4 * point.y * point.y) /
      ((1 + point.x * point.x + point.y * point.y) * (1 + point.x * point.x + point.y * point.y)) at second
  dsimp only [exterior]
  rewrite [RationalFunction.eval_sub _ _ _ (partials_defined point 0 1) (partials_defined point 1 0),
    partials_readback, partials_readback, coefficients_second, coefficients_first,
    RationalFunction.derivative_eval_neg, first, second, density_eval]
  rewrite [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct,
    Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- Read the actual first primitive coefficient at the original point without changing its expression owner. -/
theorem coefficients_eval_first (point : Point Rational) :
    (coefficients 0).eval (Point.environment point) =
      -(2 * point.y / (1 + point.x * point.x + point.y * point.y)) := by
  rewrite [coefficients_first, RationalFunction.eval_neg]
  exact congrArg (fun value : Rational => -value) (congrArg Vector3.r (position_readback point))

/-- The retained second primitive coefficient reads its original rational first-coordinate expression. -/
theorem coefficients_eval_second (point : Point Rational) :
    (coefficients 1).eval (Point.environment point) =
      2 * point.x / (1 + point.x * point.x + point.y * point.y) := by
  rewrite [coefficients_second]
  exact congrArg Vector3.t (position_readback point)

/-- Contract the retained original primitive coefficients with the supplied actual coordinate tangent. -/
@[expose] def value (point tangent : Point Rational) : Rational :=
  let original := coefficients
  let environment := Point.environment point
  (original 0).eval environment * tangent.x + (original 1).eval environment * tangent.y

/-- The original primitive's actual tangent reading has its nonsingular rational coordinate formula. -/
theorem value_readback (point tangent : Point Rational) : value point tangent =
    -(2 * point.y / (1 + point.x * point.x + point.y * point.y)) * tangent.x +
      (2 * point.x / (1 + point.x * point.x + point.y * point.y)) * tangent.y := by
  dsimp only [value]
  rewrite [coefficients_eval_first, coefficients_eval_second]
  rfl

/-- On the actual unit circle the same primitive reads the original directed tangent determinant. -/
theorem value_unit (point tangent : Point Rational) (unit : point.x * point.x + point.y * point.y = 1) :
    value point tangent = point.x * tangent.y - point.y * tangent.x := by
  rewrite [value_readback]
  have denominator : 1 + point.x * point.x + point.y * point.y = (2 : Rational) := by
    calc
      _ = 1 + (point.x * point.x + point.y * point.y) := by ring1
      _ = 2 := by rewrite [unit]; decide
  rewrite [denominator, Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
  have cancel : (2 : Rational) * (2 : Rational)⁻¹ = 1 := by decide
  calc
    _ = (2 * (2 : Rational)⁻¹) * (point.x * tangent.y - point.y * tangent.x) := by ring1
    _ = _ := by rewrite [cancel]; ring1

/-- The actual original unit-base circle quotient position and retained tangent pull this primitive back to eta_1. -/
theorem circle_value {base : Gaussian.Basic.Canonical} {start stop : Rational}
    (prepared : Turning.Prepared (Circle.circle base) start stop) (unit : base.normSq = 1) (time : Rational) :
    value ⟨(prepared.position 1 time).re, (prepared.position 1 time).im⟩
      ⟨(prepared.tangent 1 time).re, (prepared.tangent 1 time).im⟩ =
      Turn.Differential.eta (prepared.position 1 time) (prepared.tangent 1 time) := by
  have actual := (Circle.normSq_circle_point base time).trans unit
  have norm : (prepared.position 1 time).norm = 1 := by
    have reading : (prepared.position 1 time).norm = ((Circle.circle base).point time).normSq := by
      change ((Circle.circle base).point time).re * ((Circle.circle base).point time).re +
        1 * ((Circle.circle base).point time).im * ((Circle.circle base).point time).im =
        ((Circle.circle base).point time).re * ((Circle.circle base).point time).re +
          ((Circle.circle base).point time).im * ((Circle.circle base).point time).im
      ring1
    exact reading.trans actual
  have pointUnit : (prepared.position 1 time).re * (prepared.position 1 time).re +
      (prepared.position 1 time).im * (prepared.position 1 time).im = 1 := actual
  have restriction := value_unit
    ⟨(prepared.position 1 time).re, (prepared.position 1 time).im⟩
    ⟨(prepared.tangent 1 time).re, (prepared.tangent 1 time).im⟩ pointUnit
  apply restriction.trans
  dsimp only [Turn.Differential.eta]
  rewrite [norm, Fraction.Field.div_eq_mul_inv_direct]
  have inverse : (1 : Rational)⁻¹ = 1 := by decide
  rewrite [inverse]
  ring1

/-- The same original circle reduction identifies its actual retained kernel with the original primitive pullback. -/
theorem circle_reduction_identity {base : Gaussian.Basic.Canonical} {start stop : Rational}
    {prepared : Turning.Prepared (Circle.circle base) start stop}
    (reduction : Turning.Reduction prepared Circle.kernel 1) (unit : base.normSq = 1)
    (time : Rational) (inside : reduction.1.interval.Contains time) :
    Circle.kernel.eval (Gaussian.Cast.Path.ofCoordinate time) =
      Gaussian.RationalEmbedding.PolynomialEmbedding.coordinate
      (value ⟨(prepared.position 1 time).re, (prepared.position 1 time).im⟩
        ⟨(prepared.tangent 1 time).re, (prepared.tangent 1 time).im⟩) := by
  have actual := reduction.differential_eq time inside
  rewrite [← circle_value prepared unit time] at actual
  exact actual

end Purelib.Geometry.Space.Sphere.Stereographic.Primitive
