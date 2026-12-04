module

public import Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Boundary.Arc
public import Purelib.Geometry.Surfaces.Implicit.Graph.Polynomial.Connection
public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod.Quadrature
-- The actual Hessian readback reduces the original sparse height.
import Purelib.Examples.Geometry.PolynomialGraph.HeightTrim
import Purelib.RationalFunctions.Multivariate.Differential
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Intrinsic induced-metric geodesic turning of the original height-level arc -/

namespace Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Arc

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (environment environment_zero environment_one)
open Purelib.Geometry.Plane.Point.Determinant (positionDeterminant)
open Purelib.Geometry.Plane.Metric (Connection)
open Purelib.Geometry.Surfaces.Implicit.Graph
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

/-- The Hessian of the same original sparse polynomial in its original coordinate order. -/
public theorem hessian_eq (point : Point Rational) :
    polynomialHessian height point = ⟨2 * (1 + point.y), 2 * point.x, 2 * point.x, 0⟩ := by
  have firstAtom (axis direction : Fin 2) :
      ((Sparse.atom axis : Sparse Rational 2).derivative direction).eval point.environment =
        if axis = direction then 1 else 0 :=
    (RationalFunction.derivative_eval_ofPolynomial direction point.environment (Sparse.atom axis)).symm.trans
      (RationalFunction.derivative_eval_coordinate point.environment axis direction)
  have secondAtom (axis outer inner : Fin 2) :
      (((Sparse.atom axis : Sparse Rational 2).derivative inner).derivative outer).eval point.environment = 0 :=
    (RationalFunction.derivative_eval_second_ofPolynomial outer inner point.environment
        (Sparse.atom axis)).symm.trans (RationalFunction.derivative_eval_second_coordinate
        point.environment axis outer inner)
  apply Matrix.ext <;> dsimp only [polynomialHessian, height] <;>
    simp only [-eq_self, -iff_self, Sparse.eval_partial_second_mul, Sparse.eval_partial_second_add,
      Sparse.eval_partial_second_constant, Sparse.eval_partial_mul, Sparse.eval_partial_add,
      Sparse.eval_partial_constant, Sparse.eval_mul, Sparse.eval_add, Sparse.eval_constant,
      Sparse.eval_atom, firstAtom, secondAtom, environment_zero, environment_one,
      ite_eq_left (show (0 : Fin 2) = 0 from rfl), ite_eq_left (show (1 : Fin 2) = 1 from rfl),
      ite_eq_right (by decide +kernel : (0 : Fin 2) ≠ 1),
      ite_eq_right (by decide +kernel : (1 : Fin 2) ≠ 0)] <;> ring1

/-- Cancel the displayed nonzero power of the original coordinate against its quotient. -/
private theorem power_factor (factor x : Rational) (nonzero : x ≠ 0) (a b : Nat) :
    x ^ a * (factor / x ^ (a + b)) = factor / x ^ b := by
  have whole := Fraction.Field.pow_ne_zero_direct x nonzero (a + b)
  have remaining := Fraction.Field.pow_ne_zero_direct x nonzero b
  have cancel := Fraction.Field.div_mul_cancel_of_ne factor (x ^ b) remaining
  apply Fraction.Field.mul_right_cancel_of_ne whole
  calc
    _ = x ^ a * ((factor / x ^ (a + b)) * x ^ (a + b)) := by ring1
    _ = x ^ a * factor := by rw [Fraction.Field.div_mul_cancel_of_ne _ _ whole]
    _ = (factor / x ^ b) * x ^ (a + b) := by
      rw [pow_add]
      calc
        _ = x ^ a * ((factor / x ^ b) * x ^ b) := by rw [cancel]
        _ = _ := by ring1

/-- Twice the half-level divided by a fixed denominator is its reciprocal. -/
private theorem twiceHalf (d : Rational) : 2 * ((1 / 2 : Rational) / d) = 1 / d := by
  rw [Fraction.Field.div_eq_mul_inv_direct (1 / 2) d, Fraction.Field.div_eq_mul_inv_direct 1 d]
  calc
    _ = ((2 : Rational) * (1 / 2)) * d⁻¹ := by ring1
    _ = _ := by rw [show (2 : Rational) * (1 / 2) = 1 by decide +kernel]

/-- The exact formal gradient on the original level arc sees the positive horizontal coordinate. -/
private theorem levelSlope {x : Rational} (nonzero : x ≠ 0) :
    polynomialSlope height (levelPoint x) = ⟨1 / x, x ^ 2⟩ := by
  rw [slope_eq]
  have factor : 1 + (levelPoint x).y = (1 / 2) / x ^ 2 := by
    dsimp only [levelPoint]
    rw [show x * x = x ^ 2 by ring1]
    ring1
  have cancel := power_factor (1 / 2) x nonzero 1 1
  rw [pow_one] at cancel
  refine Point.ext ?_ rfl
  change 2 * x * (1 + (levelPoint x).y) = _
  rw [factor]
  calc
    _ = 2 * (x * ((1 / 2) / x ^ 2)) := by ring1
    _ = _ := by rw [cancel, twiceHalf]

/-- The original coordinate Hessian specializes to the exact level arc. -/
private theorem levelHessian (x : Rational) :
    polynomialHessian height (levelPoint x) = ⟨1 / x ^ 2, 2 * x, 2 * x, 0⟩ := by
  rw [hessian_eq]
  have factor : 1 + (levelPoint x).y = (1 / 2) / x ^ 2 := by
    dsimp only [levelPoint]
    rw [show x * x = x ^ 2 by ring1]
    ring1
  exact Matrix.ext ((congrArg (fun value => 2 * value) factor).trans (twiceHalf _)) rfl rfl rfl

/-- The metric determinant keeps the two true level-arc slope coordinates. -/
@[expose] public def determinant (x : Rational) : Rational := 1 + (1 / x) ^ 2 + (x ^ 2) ^ 2

/-- The original induced determinant reads this value on the exact original level arc. -/
public theorem determinant_eq {x : Rational} (nonzero : x ≠ 0) :
    ((polynomialMetric height).formAt (levelPoint x)).determinant = determinant x := by
  rw [polynomialMetric_formAt, levelSlope nonzero, gram_determinant]
  rfl

/-- The original first and second physical jets both have zero vertical component. -/
private theorem horizontal {x : Rational} (nonzero : x ≠ 0) :
    let point := levelPoint x
    let slope := polynomialSlope height point
    let hessian := polynomialHessian height point
    let v : Point Rational := ⟨-1, 1 / x ^ 3⟩
    let a : Point Rational := ⟨0, 3 / x ^ 4⟩
    slope.x * v.x + slope.y * v.y = 0 ∧
      hessian.a * v.x ^ 2 + (hessian.b + hessian.c) * v.x * v.y + hessian.d * v.y ^ 2 +
        (slope.x * a.x + slope.y * a.y) = 0 := by
  dsimp only
  rw [levelSlope nonzero, levelHessian]
  have first := power_factor 1 x nonzero 2 1
  have mixed := power_factor 1 x nonzero 1 2
  have last := power_factor 3 x nonzero 2 2
  rw [pow_one] at first mixed
  constructor
  · rw [first]
    ring1
  · change (1 / x ^ 2) * (-1) ^ 2 + (2 * x + 2 * x) * (-1) * (1 / x ^ 3) +
      0 * (1 / x ^ 3) ^ 2 + (1 / x * 0 + x ^ 2 * (3 / x ^ 4)) = 0
    calc
      _ = (1 / x ^ 2) - 4 * (x * (1 / x ^ 3)) + x ^ 2 * (3 / x ^ 4) := by ring1
      _ = _ := by rw [mixed, last]; simp only [-eq_self, -iff_self, Fraction.Field.div_eq_mul_inv_direct]; ring1

/-- The polynomial graph's normalized original smooth curvature on the same ascending-ordinate arc.

This fast rational expression uses the original period density and the
exact horizontal-level induced metric contraction. The following identity
retains the same first and second formal curve jets and Levi–Civita bank.
-/
@[expose] public def coefficient (grid : Quadrature) (time : Rational) : Rational :=
  let x := -time
  let magnitude := ((3 / x ^ 4) / determinant x) / (1 + (1 / x ^ 3) ^ 2)
  Neg.neg ((grid.density (determinant x) * magnitude) / grid.fullTurnDenominator)

/-- The exact rational computation reads the original induced-metric geodesic coefficient. -/
public theorem coefficient_eq_intrinsic (grid : Quadrature) {time : Rational} (negative : time < 0) :
    coefficient grid time =
      Connection.Geodesic.weightedTurningCoefficient velocity acceleration (polynomialConnection height)
        grid.density time / grid.fullTurnDenominator := by
  let x := -time
  have nonzero : x ≠ 0 := by
    have positive := Arithmetic.neg_lt_neg_direct negative
    have reading : -(0 : Rational) = 0 := by decide +kernel
    exact (reading ▸ positive).ne'
  have cube : -(1 / time ^ 3) = 1 / x ^ 3 := by
    have first : time ^ 3 = -(x ^ 3) := by dsimp only [x]; ring1
    have power := Fraction.Field.pow_ne_zero_direct x nonzero 3
    apply Fraction.Field.mul_right_cancel_of_ne power
    rw [Fraction.Field.div_mul_cancel_of_ne _ _ power]
    rw [first]
    have cancel := Fraction.Field.div_mul_cancel_of_ne (1 : Rational) (-(x ^ 3))
      (Fraction.Field.pow_ne_zero_direct time negative.ne 3 |> (first ▸ ·))
    calc
      _ = (1 / -(x ^ 3)) * (-(x ^ 3)) := by ring1
      _ = _ := cancel
  have fourth : time ^ 4 = x ^ 4 := by dsimp only [x]; ring1
  have first := horizontal nonzero
  unfold Connection.Geodesic.weightedTurningCoefficient
  rw [point negative, tangent negative, second negative, cube, fourth]
  change coefficient grid time =
    (grid.density ((polynomialMetric height).formAt (levelPoint x)).determinant *
      Connection.Geodesic.covariantTurningExpression (polynomialConnection height)
        (levelPoint x) ⟨-1, 1 / x ^ 3⟩ ⟨-1, 1 / x ^ 3⟩ ⟨0, 3 / x ^ 4⟩) /
      grid.fullTurnDenominator
  rw [polynomialLevelTurning_eq height (levelPoint x) _ _ first.1 first.2, determinant_eq nonzero]
  have numerator : positionDeterminant (⟨-1, 1 / x ^ 3⟩ : Point Rational) ⟨0, 3 / x ^ 4⟩ =
      -(3 / x ^ 4) := by dsimp only [positionDeterminant]; ring1
  rw [numerator]
  have one : ((-1 : Rational) ^ 2) = 1 := by decide +kernel
  rw [one]
  dsimp only [coefficient, x]
  simp only [-eq_self, -iff_self, Fraction.Field.div_eq_mul_inv_direct]
  ring1

end Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Arc
