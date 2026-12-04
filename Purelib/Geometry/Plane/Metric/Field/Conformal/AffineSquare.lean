module

public import Purelib.Geometry.Plane.Metric.Field.Conformal
import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.RationalFunctions.Multivariate.Differential
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-!
# Conformal metrics with an affine square coefficient

The original rational coefficient is the square of `offset + rate*x`.
Its exact domains, partials and positive metric admission are derived from
those same original coefficient expressions.
-/

public section

namespace Purelib.Geometry.Plane.Metric.Field.Conformal.AffineSquare

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.RationalFunctions.Multivariate (RationalFunction)

/-- Construct the original affine factor in the first coordinate. -/
@[expose] def factor (offset rate : Rational) : RationalFunction 2 :=
  RationalFunction.add (RationalFunction.constant offset)
    (RationalFunction.mul (RationalFunction.constant rate) (RationalFunction.coordinate 0))

/-- Square the original affine factor, retaining the same factor in both occurrences. -/
@[expose] def coefficient (offset rate : Rational) : RationalFunction 2 :=
  let affine := factor offset rate
  RationalFunction.mul affine affine

/-- Construct the original conformal field from its affine square coefficient. -/
@[expose] def metric (offset rate : Rational) : Field := conformal (coefficient offset rate)

/-- The original first coordinate has its polynomial denominator domain. -/
private theorem coordinate_defined (point : Point Rational) :
    (RationalFunction.coordinate (0 : Fin 2)).Defined (Point.environment point) :=
  RationalFunction.defined_ofPolynomial _ _

/-- The original affine factor has no denominator exclusions. -/
theorem factor_defined (offset rate : Rational) (point : Point Rational) :
    (factor offset rate).Defined (Point.environment point) :=
  RationalFunction.defined_add _ _ _ (RationalFunction.defined_constant _ _)
    (RationalFunction.defined_mul _ _ _ (RationalFunction.defined_constant _ _)
      (coordinate_defined point))

/-- The same original affine coefficient reads its supplied offset and first-coordinate slope. -/
theorem factor_eval (offset rate : Rational) (point : Point Rational) :
    (factor offset rate).eval (Point.environment point) = offset + rate * point.x := by
  rewrite [factor, RationalFunction.eval_add _ _ _ (RationalFunction.defined_constant _ _)
    (RationalFunction.defined_mul _ _ _ (RationalFunction.defined_constant _ _)
      (coordinate_defined point)), RationalFunction.eval_constant,
    RationalFunction.eval_mul, RationalFunction.eval_constant, RationalFunction.eval_coordinate]
  rfl

/-- The original squared coefficient has no denominator exclusions. -/
theorem coefficient_defined (offset rate : Rational) (point : Point Rational) :
    (coefficient offset rate).Defined (Point.environment point) :=
  RationalFunction.defined_mul _ _ _ (factor_defined offset rate point) (factor_defined offset rate point)

/-- The original squared coefficient reads the square of its actual affine value. -/
theorem coefficient_eval (offset rate : Rational) (point : Point Rational) :
    (coefficient offset rate).eval (Point.environment point) =
      (offset + rate * point.x) * (offset + rate * point.x) := by
  rewrite [coefficient, RationalFunction.eval_mul, factor_eval]
  rfl

/-- The actual affine partial is its supplied slope in the first coordinate and zero in the other. -/
theorem factor_derivative (offset rate : Rational) (point : Point Rational) (direction : Fin 2) :
    ((factor offset rate).derivative direction).eval (Point.environment point) =
      rate * (if (0 : Fin 2) = direction then 1 else 0) := by
  rewrite [factor, RationalFunction.derivative_eval_add _ _ _ _
    (RationalFunction.defined_constant _ _)
    (RationalFunction.defined_mul _ _ _ (RationalFunction.defined_constant _ _)
      (coordinate_defined point)), RationalFunction.derivative_eval_constant,
    RationalFunction.derivative_eval_mul _ _ _ _ (RationalFunction.defined_constant _ _)
      (coordinate_defined point), RationalFunction.derivative_eval_constant,
    RationalFunction.eval_constant, RationalFunction.derivative_eval_coordinate]
  ring1

/-- The actual coefficient partial reads twice its original factor times its slope and coordinate indicator. -/
theorem coefficient_derivative (offset rate : Rational) (point : Point Rational) (direction : Fin 2) :
    ((coefficient offset rate).derivative direction).eval (Point.environment point) =
      2 * rate * (offset + rate * point.x) * (if (0 : Fin 2) = direction then 1 else 0) := by
  rewrite [coefficient, RationalFunction.derivative_eval_mul _ _ _ _
    (factor_defined offset rate point) (factor_defined offset rate point), factor_derivative, factor_eval]
  ring1

/-- A positive original affine factor admits the actual squared conformal metric at the same point. -/
theorem admitted (offset rate : Rational) (point : Point Rational)
    (positive : 0 < offset + rate * point.x) : (metric offset rate).Admitted point := by
  apply Conformal.admitted _ _ (coefficient_defined offset rate point)
  rewrite [coefficient_eval]
  exact Fraction.Order.Arithmetic.mul_pos_direct positive positive

/-- The original positive-offset metric is admitted along the complete second-coordinate axis. -/
theorem axis_admitted (offset rate parameter : Rational) (positive : 0 < offset) :
    (metric offset rate).Admitted ⟨0, parameter⟩ := by
  apply admitted
  change 0 < offset + rate * 0
  have equal : offset + rate * 0 = offset := by ring1
  rewrite [equal]
  exact positive

end Purelib.Geometry.Plane.Metric.Field.Conformal.AffineSquare
