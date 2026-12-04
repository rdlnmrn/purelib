module

public import Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Boundary
public import Purelib.RationalFunctions.Curve.Differential
import Purelib.Polynomial.Dense.Gaussian.Derivative
import Purelib.Data.Gaussian.Division
import Purelib.Tactic.Ring

/-! # Exact rational jets of the original height-level arc -/

namespace Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Arc

open Purelib.Data
open Gaussian.Basic (Canonical)
open Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Surfaces.Implicit.Graph (polynomialPosition)
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Gaussian.Derivative (derivative)
open Purelib.RationalFunctions.Curve (RationalCurve)

/-- The literal height level in its original ascending-ordinate clock `time = -x`.

The numerator is `-time³ + i (1/2 - time²)`. The denominator is the
original rational change of ordinate, `time²`.
-/
@[expose] public def curve : RationalCurve :=
  ⟨⟨[⟨-1, 0⟩, ⟨0, -1⟩, 0, ⟨0, 1 / 2⟩]⟩, ⟨[1, 0, 0]⟩⟩

/-- Retain the original polynomial quotient's first formal differential. -/
public def velocity : curve.Differential := .ofCurve curve

/-- The original acceleration consumes the same retained tangent curve. -/
public def acceleration : velocity.tangentCurve.Differential := .ofCurve velocity.tangentCurve

/-- The real denominator is the square of the original nonzero clock. -/
public theorem denominator (time : Rational) : curve.denominatorAt time = ⟨time ^ 2, 0⟩ := by
  apply Gaussian.Basic.ext <;>
    dsimp only [curve, RationalCurve.denominatorAt, DensePolynomial.eval, DensePolynomial.evalCoeffs,
      List.foldl_cons, List.foldl_nil, Gaussian.Cast.Path.ofCoordinate,
      Gaussian.Basic.one_re, Gaussian.Basic.one_im, Gaussian.Basic.zero_re, Gaussian.Basic.zero_im,
      Gaussian.Basic.mul_re, Gaussian.Basic.mul_im, Gaussian.Basic.add_re, Gaussian.Basic.add_im] <;> ring1

/-- Every strictly negative original clock has a defined nonzero quotient. -/
public theorem defined {time : Rational} (negative : time < 0) : curve.denominatorAt time ≠ 0 := by
  intro zero
  have square : time ^ 2 = 0 := congrArg Canonical.re ((denominator time).symm.trans zero)
  exact Fraction.Field.pow_ne_zero_direct time negative.ne 2 square

/-- The numerator reads the exact original cubic and quadratic coefficients. -/
private theorem numerator (time : Rational) :
    curve.numeratorAt time = ⟨-time ^ 3, 1 / 2 - time ^ 2⟩ := by
  apply Gaussian.Basic.ext <;>
    dsimp only [curve, RationalCurve.numeratorAt, DensePolynomial.eval, DensePolynomial.evalCoeffs,
      List.foldl_cons, List.foldl_nil, Gaussian.Cast.Path.ofCoordinate,
      Gaussian.Basic.zero_re, Gaussian.Basic.zero_im,
      Gaussian.Basic.mul_re, Gaussian.Basic.mul_im, Gaussian.Basic.add_re, Gaussian.Basic.add_im] <;> ring1

/-- A finite word of original coefficients gives the actual numerator derivative table. -/
private theorem numeratorDerivative :
    velocity.numeratorDerivative = (⟨[⟨-3, 0⟩, ⟨0, -2⟩, 0]⟩ : DensePolynomial Canonical) :=
  (rfl)

/-- The exact first denominator derivative table belongs to the same original quadratic. -/
private theorem denominatorDerivative :
    velocity.denominatorDerivative = (⟨[⟨2, 0⟩, 0]⟩ : DensePolynomial Canonical) :=
  (rfl)

/-- Read both original first derivative polynomials at the same exact clock. -/
private theorem firstReads (time : Rational) :
    velocity.numeratorDerivative.eval (Gaussian.Cast.Path.ofCoordinate time) = ⟨-3 * time ^ 2, -2 * time⟩ ∧
      velocity.denominatorDerivative.eval (Gaussian.Cast.Path.ofCoordinate time) = ⟨2 * time, 0⟩ := by
  rw [numeratorDerivative, denominatorDerivative]
  constructor <;> apply Gaussian.Basic.ext <;>
    dsimp only [DensePolynomial.eval, DensePolynomial.evalCoeffs, List.foldl_cons, List.foldl_nil,
      Gaussian.Cast.Path.ofCoordinate, Gaussian.Basic.zero_re, Gaussian.Basic.zero_im,
      Gaussian.Basic.mul_re, Gaussian.Basic.mul_im, Gaussian.Basic.add_re, Gaussian.Basic.add_im] <;> ring1

/-- The exact original second derivative polynomials read the cubic and quadratic jets. -/
private theorem secondReads (time : Rational) :
    (derivative velocity.numeratorDerivative).eval
        (Gaussian.Cast.Path.ofCoordinate time) = ⟨-6 * time, -2⟩ ∧
      (derivative velocity.denominatorDerivative).eval
        (Gaussian.Cast.Path.ofCoordinate time) = ⟨2, 0⟩ := by
  have numeratorTable : derivative velocity.numeratorDerivative =
    (⟨[⟨-6, 0⟩, ⟨0, -2⟩]⟩ : DensePolynomial Canonical) := (rfl)
  have denominatorTable : derivative velocity.denominatorDerivative =
    (⟨[⟨2, 0⟩]⟩ : DensePolynomial Canonical) := (rfl)
  rw [numeratorTable, denominatorTable]
  constructor <;> apply Gaussian.Basic.ext <;>
    dsimp only [DensePolynomial.eval, DensePolynomial.evalCoeffs, List.foldl_cons, List.foldl_nil,
      Gaussian.Cast.Path.ofCoordinate, Gaussian.Basic.zero_re, Gaussian.Basic.zero_im,
      Gaussian.Basic.mul_re, Gaussian.Basic.mul_im, Gaussian.Basic.add_re, Gaussian.Basic.add_im] <;> ring1

/-- The actual original rational curve reads the already certified height-level position. -/
public theorem point {time : Rational} (negative : time < 0) :
    curve.point time = ⟨(levelPoint (-time)).x, (levelPoint (-time)).y⟩ := by
  have nonzero : time ^ 2 ≠ 0 := Fraction.Field.pow_ne_zero_direct time negative.ne 2
  have cancel := Fraction.Field.div_mul_cancel_of_ne (1 / 2) (time ^ 2) nonzero
  have domain := defined negative
  apply Gaussian.Field.mul_right_cancel_of_ne domain
  rw [← curve.numeratorAt_eq_point_mul_denominatorAt time domain, numerator, denominator]
  have same : (-time) * (-time) = time ^ 2 := by ring1
  apply Gaussian.Basic.ext <;> dsimp only [levelPoint, Gaussian.Basic.mul_re, Gaussian.Basic.mul_im]
  · ring1
  · rw [same]
    calc
      _ = ((1 / 2) / time ^ 2) * time ^ 2 - time ^ 2 := by rw [cancel]
      _ = _ := by ring1

/-- The original quotient-rule first jet has descending abscissa and ascending ordinate. -/
public theorem tangent {time : Rational} (negative : time < 0) :
    velocity.tangent time = ⟨-1, -(1 / time ^ 3)⟩ := by
  have d := defined negative
  have d₂ := Gaussian.Field.mul_ne_zero_direct d d
  have formal := velocity.tangent_readback time
  rw [← velocity.numeratorDerivative_eq, ← velocity.denominatorDerivative_eq, (firstReads time).1,
    (firstReads time).2] at formal
  apply Gaussian.Field.mul_right_cancel_of_ne d₂
  rw [formal, Gaussian.Division.gaussian_div_mul_cancel _ _ d₂, numerator, denominator]
  have cube : time ^ 3 ≠ 0 := Fraction.Field.pow_ne_zero_direct time negative.ne 3
  have cancel := Fraction.Field.div_mul_cancel_of_ne 1 (time ^ 3) cube
  apply Gaussian.Basic.ext <;>
    dsimp only [Gaussian.Basic.mul_re, Gaussian.Basic.mul_im, Gaussian.Basic.sub_re, Gaussian.Basic.sub_im]
  · ring1
  · calc
      _ = -time := by
        have half : (2 : Rational) * (1 / 2) = 1 := by decide +kernel
        calc
          _ = -((2 : Rational) * (1 / 2)) * time := by ring1
          _ = _ := by rw [half]; ring1
      _ = -(((1 : Rational) / time ^ 3) * time ^ 3) * time := by rw [cancel]; ring1
      _ = _ := by ring1

/-- The exact second formal jet belongs to the same original descending-abscissa clock. -/
public theorem second {time : Rational} (negative : time < 0) :
    acceleration.tangent time = ⟨0, 3 / time ^ 4⟩ := by
  have d := defined negative
  have d₂ := Gaussian.Field.mul_ne_zero_direct d d
  have d₄ := Gaussian.Field.mul_ne_zero_direct d₂ d₂
  have formal := velocity.acceleration_readback acceleration _ _ rfl rfl time
  rw [(firstReads time).1, (firstReads time).2, (secondReads time).1, (secondReads time).2] at formal
  apply Gaussian.Field.mul_right_cancel_of_ne d₄
  rw [formal, Gaussian.Division.gaussian_div_mul_cancel _ _ d₄, numerator, denominator]
  have power : time ^ 4 ≠ 0 := Fraction.Field.pow_ne_zero_direct time negative.ne 4
  have cancel := Fraction.Field.div_mul_cancel_of_ne 3 (time ^ 4) power
  apply Gaussian.Basic.ext <;>
    dsimp only [Gaussian.Basic.mul_re, Gaussian.Basic.mul_im, Gaussian.Basic.add_re, Gaussian.Basic.add_im,
      Gaussian.Basic.sub_re, Gaussian.Basic.sub_im]
  · ring1
  · calc
      _ = 3 * time ^ 4 := by
        have half : (6 : Rational) * (1 / 2) = 3 := by decide +kernel
        calc
          _ = ((6 : Rational) * (1 / 2)) * time ^ 4 := by ring1
          _ = _ := by rw [half]
      _ = ((3 : Rational) / time ^ 4 * time ^ 4) * time ^ 4 := by rw [cancel]
      _ = _ := by ring1

end Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Arc
