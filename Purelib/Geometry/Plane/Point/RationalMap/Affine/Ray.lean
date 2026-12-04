module

public import Purelib.Geometry.Plane.Point.RationalMap.Affine
public import Purelib.RationalFunctions.Ascending.Rational.Bounds.Endpoint
import Purelib.RationalFunctions.Multivariate.Restriction
import Purelib.RationalFunctions.Multivariate.Composition
import Purelib.Tactic.Ring

/-! # Positive rational ray intervals for original bivariate quotient expressions -/

namespace Purelib.Geometry.Plane.Point.RationalMap.Affine

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Cast.Path (ofCoordinate)
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Point.Vector (transform)

/-- The original affine point at the supplied rational clock on a ray. -/
@[expose] public def rayPoint (base direction : Point Rational) (time : Rational) : Point Rational :=
  ⟨base.x + time * direction.x, base.y + time * direction.y⟩

/-- The actual affine ray starts at its original base. -/
public theorem rayPoint_zero (base direction : Point Rational) : rayPoint base direction 0 = base := by
  apply Point.ext <;> dsimp only [rayPoint] <;> ring1

/-- Route the horizontal unit clock to its original affine physical ray. -/
@[expose] public def rayClock (base direction : Point Rational) : RationalMap :=
  ofMatrix ⟨direction.x, 0, direction.y, 0⟩ base

/-- Read the original ray clock at its actual horizontal argument. -/
public theorem rayClock_eval (base direction : Point Rational) (time : Rational) :
    (rayClock base direction).eval ⟨time, 0⟩ = rayPoint base direction time := by
  change (ofMatrix ⟨direction.x, 0, direction.y, 0⟩ base).eval ⟨time, 0⟩ = _
  rw [eval]
  apply Point.ext <;> dsimp only [Point.Affine.translationPoint, transform, rayPoint] <;> ring1

/-- The entire original affine clock retains both of its original coordinate domains. -/
private theorem rayClock_defined (base direction : Point Rational) (time : Rational) :
    (rayClock base direction).Defined ⟨time, 0⟩ :=
  defined _ _ _

/-- Restrict the original bivariate quotient to its same actual affine ray coordinate expression. -/
public def onRay (expression : RationalFunction 2) (base direction : Point Rational) : RationalPolynomial :=
  (expression.compose (Point.environment (rayClock base direction))).horizontal 0

/-- The original restricted denominator is nonzero exactly where the original expression is defined on that ray. -/
public theorem onRay_defined (expression : RationalFunction 2) (base direction : Point Rational) (time : Rational) :
    (onRay expression base direction).Defined (ofCoordinate time) ↔
      expression.Defined (Point.environment (rayPoint base direction time)) := by
  let clock := rayClock base direction
  let source : Point Rational := ⟨time, 0⟩
  let coordinates := Point.environment clock
  have domains := clock.coordinate_defined source (rayClock_defined base direction time)
  have same (index : Fin 2) :
      (coordinates index).eval (Point.environment source) = Point.environment (rayPoint base direction time) index :=
    (clock.coordinate_eval source index).symm.trans (congrArg (fun point => Point.environment point index)
      (rayClock_eval base direction time))
  have restricted := (expression.compose coordinates).horizontal_defined 0 time
  have composite := expression.defined_compose_iff coordinates (Point.environment source) domains
  exact restricted.trans (composite.trans
    ⟨expression.defined_congr _ _ same, expression.defined_congr _ _ (fun index => (same index).symm)⟩)

/-- The actual restricted quotient reads its original two-coordinate expression at the same ray point. -/
public theorem onRay_eval (expression : RationalFunction 2) (base direction : Point Rational) (time : Rational)
    (domain : expression.Defined (Point.environment (rayPoint base direction time))) :
    (onRay expression base direction).eval (ofCoordinate time) =
      ⟨expression.eval (Point.environment (rayPoint base direction time)), 0⟩ := by
  let clock := rayClock base direction
  let source : Point Rational := ⟨time, 0⟩
  let coordinates := Point.environment clock
  let composite := expression.compose coordinates
  have domains := clock.coordinate_defined source (rayClock_defined base direction time)
  have same (index : Fin 2) :
      (coordinates index).eval (Point.environment source) = Point.environment (rayPoint base direction time) index :=
    (clock.coordinate_eval source index).symm.trans
      (congrArg (fun point => Point.environment point index) (rayClock_eval base direction time))
  have outer := expression.defined_congr _ _ (fun index => (same index).symm) domain
  have compositeDomain := expression.defined_compose coordinates (Point.environment source) domains outer
  have restricted := composite.horizontal_eval 0 time compositeDomain
  have actual := (expression.eval_compose coordinates (Point.environment source) domains outer).trans
    (expression.eval_congr _ _ same)
  exact restricted.trans (congrArg (fun value : Rational => (⟨value, 0⟩ : Canonical)) actual)

/-- The actual ray derivative is the directional contraction of the original scalar quotient partials. -/
public theorem onRay_derivative (expression : RationalFunction 2) (base direction : Point Rational) (time : Rational)
    (domain : expression.Defined (Point.environment (rayPoint base direction time))) :
    (onRay expression base direction).derivativeEval (ofCoordinate time) =
      ⟨(expression.derivative 0).eval (Point.environment (rayPoint base direction time)) * direction.x +
        (expression.derivative 1).eval (Point.environment (rayPoint base direction time)) * direction.y, 0⟩ := by
  let matrix : Matrix2 Rational := ⟨direction.x, 0, direction.y, 0⟩
  let clock := rayClock base direction
  let source : Point Rational := ⟨time, 0⟩
  let coordinates := Point.environment clock
  let composite := expression.compose coordinates
  have domains := clock.coordinate_defined source (rayClock_defined base direction time)
  have same (index : Fin 2) :
      (coordinates index).eval (Point.environment source) = Point.environment (rayPoint base direction time) index :=
    (clock.coordinate_eval source index).symm.trans
      (congrArg (fun point => Point.environment point index) (rayClock_eval base direction time))
  have outer := expression.defined_congr _ _ (fun index => (same index).symm) domain
  have compositeDomain := expression.defined_compose coordinates (Point.environment source) domains outer
  have retained := composite.horizontal_derivative_eval 0 time compositeDomain
  have chain := expression.derivative_eval_compose coordinates (Point.environment source) domains outer 0
  let expressions := Expressions.ofMap clock
  have jac := jacobian matrix base rfl expressions source
  have horizontal := congrArg Matrix2.a jac
  have vertical := congrArg Matrix2.c jac
  rw [expressions.jacobian_eq] at horizontal vertical
  change ((expressions.first.get 0).get 0).eval (Point.environment source) = direction.x at horizontal
  change ((expressions.first.get 0).get 1).eval (Point.environment source) = direction.y at vertical
  rw [expressions.first_eq] at horizontal vertical
  rw [horizontal, vertical, (expression.derivative 0).eval_congr _ _ same,
    (expression.derivative 1).eval_congr _ _ same] at chain
  exact retained.trans (congrArg (fun value : Rational => (⟨value, 0⟩ : Canonical)) chain)

/-- Retain the nonzero original quotient denominator on a finite interval of its physical ray. -/
public def rayDomainRadius (expression : RationalFunction 2) (base direction : Point Rational)
    (definedAtBase : expression.Defined (Point.environment base)) :
    {radius : Rational // 0 < radius ∧ radius ≤ 1 ∧ ∀ time : Rational, 0 ≤ time → time ≤ radius →
      expression.Defined (Point.environment (rayPoint base direction time))} :=
  let source := onRay expression base direction
  have domain := (rayPoint_zero base direction).symm ▸ definedAtBase
  let guard := RationalPolynomial.denominatorRadius source ((onRay_defined expression base direction 0).mpr domain)
  ⟨guard.val, guard.property.1, guard.property.2.1, fun time nonnegative within =>
    (onRay_defined expression base direction time).mp (guard.property.2.2 time nonnegative within)⟩

/-- A positive right interval of the original bivariate quotient along the original affine ray. -/
public abbrev RayPositive (expression : RationalFunction 2) (base direction : Point Rational) :=
  RationalPolynomial.RightPositive (onRay expression base direction)

namespace RayPositive

variable {expression : RationalFunction 2} {base direction : Point Rational}

/-- Every point in the retained positive clock interval has its original bivariate denominator domain. -/
public theorem original_defined (saved : RayPositive expression base direction) (time : Rational)
    (nonnegative : 0 ≤ time) (inside : time ≤ saved.radius) :
    expression.Defined (Point.environment (rayPoint base direction time)) :=
  (onRay_defined expression base direction time).mp
    (RationalPolynomial.RightPositive.original_defined saved time nonnegative inside)

/-- Every positive clock in the same retained interval has a strictly positive original quotient reading. -/
public theorem original_strict (saved : RayPositive expression base direction) (time : Rational)
    (positive : 0 < time) (inside : time ≤ saved.radius) :
    0 < expression.eval (Point.environment (rayPoint base direction time)) := by
  have actual := RationalPolynomial.RightPositive.original_strict saved time positive inside
  rw [onRay_eval expression base direction time (saved.original_defined time positive.le inside)] at actual
  exact actual

/-- A positive original base value yields a finite positive interval along the original physical ray. -/
public def ofPositive (expression : RationalFunction 2) (base direction : Point Rational)
    (defined : expression.Defined (Point.environment base)) (positive : 0 < expression.eval (Point.environment base)) :
    RayPositive expression base direction :=
  have domain := (rayPoint_zero base direction).symm ▸ defined
  RationalPolynomial.RightPositive.ofPositive (onRay expression base direction)
    ((onRay_defined expression base direction 0).mpr domain) (by
      rw [onRay_eval expression base direction 0 domain, rayPoint_zero]
      exact positive)

/-- A zero base value and positive directional derivative yield a finite positive interval on the original ray. -/
public def ofZeroDerivative (expression : RationalFunction 2) (base direction : Point Rational)
    (defined : expression.Defined (Point.environment base)) (zero : expression.eval (Point.environment base) = 0)
    (increasing : 0 < (expression.derivative 0).eval (Point.environment base) * direction.x +
      (expression.derivative 1).eval (Point.environment base) * direction.y) :
    RayPositive expression base direction :=
  have domain := (rayPoint_zero base direction).symm ▸ defined
  RationalPolynomial.RightPositive.ofZeroDerivative (onRay expression base direction)
    ((onRay_defined expression base direction 0).mpr domain) (by
      rw [onRay_eval expression base direction 0 domain, rayPoint_zero]
      exact zero) (by
        rw [onRay_derivative expression base direction 0 domain, rayPoint_zero]
        exact increasing)

end RayPositive

end Purelib.Geometry.Plane.Point.RationalMap.Affine
