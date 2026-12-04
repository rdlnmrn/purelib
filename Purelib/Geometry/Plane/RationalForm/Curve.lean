module

public import Purelib.Geometry.Plane.RationalForm
public import Purelib.RationalFunctions.Curve.Differential
public import Purelib.RationalFunctions.Multivariate.Identity
import Purelib.Tactic.Ring

/-!
# Rational one-form coefficients on original rational curves

The original coefficient bank is evaluated on the supplied original curve
and its retained genuine differential. Point and velocity transports operate
on those same owners, including actual complementary-parameter reversal.
-/

public section

namespace Purelib.Geometry.Plane.RationalForm

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Cast
open Purelib.Data renaming Vector → VectorData
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Gaussian

/-- Evaluate the original rational form on the original curve and its actual supplied differential. -/
@[expose] def coefficient (forms : VectorData (RationalFunction 2) 2) (curve : RationalCurve)
    (differential : curve.Differential) (time : Rational) : Canonical :=
  let point := curve.point time
  let tangent := differential.tangent time
  ⟨value forms ⟨point.re, point.im⟩ ⟨tangent.re, tangent.im⟩, 0⟩

/-- A genuine coordinate-axis velocity reads exactly the corresponding original one-form component.

The actual curve point and supplied derivative cache retain their original
owners. Either coordinate and every signed or zero velocity are allowed;
no source admission or output relation is assumed.
-/
theorem coefficient_axis (forms : VectorData (RationalFunction 2) 2) (curve : RationalCurve)
    (differential : curve.Differential) (time : Rational) (position : Canonical) (component : Fin 2)
    (speed : Rational) (point : curve.point time = position)
    (velocity : differential.tangent time = if component = 0 then ⟨speed, 0⟩ else ⟨0, speed⟩) :
    coefficient forms curve differential time =
      ⟨speed * (forms.get component).eval (Point.environment ⟨position.re, position.im⟩), 0⟩ := by
  dsimp only [coefficient]
  rewrite [point, velocity]
  have cases : ∀ value : Fin 2, value = 0 ∨ value = 1 := by decide
  rcases cases component with rfl | rfl <;> apply Basic.ext
  · change speed * _ + 0 * _ = speed * _
    ring1
  · rfl
  · change 0 * _ + speed * _ = speed * _
    ring1
  · rfl

/-- Equal original form readings at the same actual curve point preserve its physical coefficient.

Both form banks and the supplied genuine differential remain the original
owners; only their evaluated coordinate coefficients are compared.
-/
theorem coefficient_eq_of_values_eq (first last : VectorData (RationalFunction 2) 2)
    (curve : RationalCurve) (differential : curve.Differential) (time : Rational)
    (same : ∀ direction, (first.get direction).eval
      (Point.environment ⟨(curve.point time).re, (curve.point time).im⟩) =
        (last.get direction).eval (Point.environment ⟨(curve.point time).re, (curve.point time).im⟩)) :
    coefficient first curve differential time = coefficient last curve differential time := by
  dsimp only [coefficient, value]
  rewrite [same 0, same 1]
  rfl

/-- Equal actual point and tangent readings preserve the coefficient of the same retained form. -/
theorem coefficient_eq_of_point_tangent_eq (forms : VectorData (RationalFunction 2) 2)
    {first last : RationalCurve} (firstDifferential : first.Differential) (lastDifferential : last.Differential)
    (firstTime lastTime : Rational) (point : first.point firstTime = last.point lastTime)
    (tangent : firstDifferential.tangent firstTime = lastDifferential.tangent lastTime) :
    coefficient forms first firstDifferential firstTime = coefficient forms last lastDifferential lastTime := by
  dsimp only [coefficient]
  rewrite [point, tangent]
  rfl

/-- Actual polynomial reparameterization preserves the physical coefficient with its genuine real velocity factor.

Both original quotient curves and their independently supplied derivative
banks remain in the statement. The original polynomial map and its actual
derivative readback derive the chain rule at the same admitted source point;
no coefficient, source-output or integral equality is supplied as a premise.
-/
theorem coefficient_precompose (forms : VectorData (RationalFunction 2) 2)
    {curve : RationalCurve} (source : curve.Differential)
    (map : DensePolynomial Canonical)
    (target : (curve.precompose map).Differential) (time mappedTime speed : Rational)
    (mapped : map.eval (Path.ofCoordinate time) = Path.ofCoordinate mappedTime)
    (velocity : (Derivative.derivative map).eval
      (Path.ofCoordinate time) = (⟨speed, 0⟩ : Canonical))
    (defined : curve.denominatorAt mappedTime ≠ 0) :
    coefficient forms (curve.precompose map) target time =
      coefficient forms curve source mappedTime * (⟨speed, 0⟩ : Canonical) := by
  dsimp only [coefficient]
  rewrite [curve.point_precompose map time mappedTime mapped,
    source.tangent_precompose map target time mappedTime mapped defined, velocity]
  apply Basic.ext
  · dsimp only [value]
    rewrite [Basic.mul_re, Basic.mul_im]
    change (_ * speed - _ * 0) * _ + (_ * 0 + _ * speed) * _ = _ * speed - 0 * 0
    ring1
  · change (0 : Rational) = _ * 0 + 0 * speed
    ring1

/-- Actual complementary-parameter point reversal and genuine velocity negation reverse the physical coefficient.

This is an equality of the original evaluated form coefficients, independent
of any program, winding or claimed source balance.
-/
theorem coefficient_reverse (forms : VectorData (RationalFunction 2) 2)
    {first last : RationalCurve} (firstDifferential : first.Differential) (lastDifferential : last.Differential)
    (time : Rational) (point : last.point time = first.point (1 - time))
    (tangent : lastDifferential.tangent time = -firstDifferential.tangent (1 - time)) :
    coefficient forms last lastDifferential time = -coefficient forms first firstDifferential (1 - time) := by
  dsimp only [coefficient]
  rewrite [point, tangent]
  apply Basic.ext
  · dsimp only [value]
    rewrite [Basic.neg_re, Basic.neg_im]
    change -((firstDifferential.tangent (1 - time)).re) * _ +
      -((firstDifferential.tangent (1 - time)).im) * _ = -(_ + _)
    ring1
  · change (0 : Rational) = -0
    decide

/-- Genuine point and real-scaled tangent readings transport coefficients between two original curves.

Both curves and their independently supplied formal differentials remain
retained. The two actual parameter values and any signed or zero speed
are allowed; no reparameterized curve, source programme or coefficient
identity is required as an input.
-/
theorem coefficient_of_point_scaled_tangent (forms : VectorData (RationalFunction 2) 2)
    {first last : RationalCurve} (firstDifferential : first.Differential) (lastDifferential : last.Differential)
    (firstTime lastTime speed : Rational) (point : last.point lastTime = first.point firstTime)
    (tangent : lastDifferential.tangent lastTime =
      firstDifferential.tangent firstTime * (⟨speed, 0⟩ : Canonical)) :
    coefficient forms last lastDifferential lastTime =
      coefficient forms first firstDifferential firstTime * (⟨speed, 0⟩ : Canonical) := by
  dsimp only [coefficient]
  rewrite [point, tangent]
  apply Basic.ext
  · dsimp only [value]
    rewrite [Basic.mul_re, Basic.mul_im]
    change (_ * speed - _ * 0) * _ + (_ * 0 + _ * speed) * _ = _ * speed - 0 * 0
    ring1
  · change (0 : Rational) = _ * 0 + 0 * speed
    ring1

/-- Finite signed component identities identify the original form readings on one original curve.

Both original component banks must be defined at the same actual point of the supplied curve. The
original differential and signed factor determine the common coefficient without replacing either form.
-/
theorem coefficient_signed_of_identities (common physical : VectorData (RationalFunction 2) 2)
    (sign : Rational) (curve : RationalCurve) (differential : curve.Differential) (time : Rational)
    (identities : ∀ direction, (common.get direction).Identity
      (RationalFunction.mul (RationalFunction.constant sign) (physical.get direction)))
    (commonDefined : ∀ direction, (common.get direction).Defined
      (Point.environment ⟨(curve.point time).re, (curve.point time).im⟩))
    (physicalDefined : ∀ direction, (physical.get direction).Defined
      (Point.environment ⟨(curve.point time).re, (curve.point time).im⟩)) :
    coefficient common curve differential time =
      ⟨sign * value physical ⟨(curve.point time).re, (curve.point time).im⟩
        ⟨(differential.tangent time).re, (differential.tangent time).im⟩, 0⟩ := by
  let environment := Point.environment ⟨(curve.point time).re, (curve.point time).im⟩
  have entry (direction : Fin 2) : (common.get direction).eval environment =
      sign * (physical.get direction).eval environment := by
    calc
      _ = (RationalFunction.mul (RationalFunction.constant sign) (physical.get direction)).eval environment :=
        (identities direction).eval environment (commonDefined direction)
          (RationalFunction.defined_mul environment _ _ (RationalFunction.defined_constant environment sign)
            (physicalDefined direction))
      _ = _ := by
        rewrite [RationalFunction.eval_mul, RationalFunction.eval_constant]
        rfl
  apply Canonical.ext
  · dsimp only [coefficient, value]
    change _ * (common.get 0).eval environment + _ * (common.get 1).eval environment = _
    rewrite [entry 0, entry 1]
    ring1
  · rfl

end Purelib.Geometry.Plane.RationalForm
