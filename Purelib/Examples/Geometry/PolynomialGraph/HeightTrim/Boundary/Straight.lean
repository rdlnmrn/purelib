module

public import Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Boundary.Arc.Geodesic
import Purelib.Tactic.Ring

/-! # Original straight-sided induced curvature of the polynomial height trim -/

namespace Purelib.Examples.Geometry.PolynomialGraph.HeightTrim

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point.Determinant (positionDeterminant)
open Purelib.Geometry.Plane.Metric (Connection Gram)
open Purelib.Geometry.Surfaces.Implicit.Graph
open Purelib.LinearAlgebra.Coordinates3 (Vector)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

/-- The determinant of the original graph metric in the actual square coordinates. -/
@[expose] public def graphDeterminant (x y : Rational) : Rational :=
  1 + (2 * x * (1 + y)) ^ 2 + (x ^ 2) ^ 2

/-- The original induced metric has the same determinant at every original chart point. -/
public theorem graphDeterminant_eq (x y : Rational) :
    ((polynomialMetric height).formAt ⟨x, y⟩).determinant = graphDeterminant x y := by
  rw [polynomialMetric_formAt, slope_eq, gram_determinant]
  rfl

/-- The positive floor of the original graph determinant follows from the two squared partials. -/
public theorem one_le_graphDeterminant (x y : Rational) : 1 ≤ graphDeterminant x y := by
  rw [← graphDeterminant_eq, polynomialMetric_formAt]
  exact gram_determinant_floor _

/-- Read the original horizontal induced curvature with an explicit sign for the traversal. -/
@[expose] public def horizontalCoefficient (grid : Quadrature) (direction x y : Rational) : Rational :=
  let det := graphDeterminant x y
  let speed := 1 + (2 * x * (1 + y)) ^ 2
  grid.density det * (direction * ((x ^ 2 / det) * (2 * (1 + y))) / speed) / grid.fullTurnDenominator

/-- Original horizontal curvature agrees with the induced connection at both unit clock orientations. -/
public theorem horizontalCoefficient_eq (grid : Quadrature) (direction x y : Rational)
    (unitDirection : direction ^ 2 = 1) :
    horizontalCoefficient grid direction x y =
      grid.density ((polynomialMetric height).formAt ⟨x, y⟩).determinant *
        Connection.Geodesic.covariantTurningExpression (polynomialConnection height) ⟨x, y⟩
          ⟨direction, 0⟩ ⟨direction, 0⟩ ⟨0, 0⟩ / grid.fullTurnDenominator := by
  have speed :
      ((polynomialMetric height).formAt ⟨x, y⟩).quadrance ⟨direction, 0⟩ =
        1 + (2 * x * (1 + y)) ^ 2 := by
    rw [polynomialMetric_formAt, slope_eq]
    dsimp only [Gram.quadrance, Gram.pairing]
    rw [gram, Gram.ofCoefficients_matrix]
    dsimp only [tangentX, tangentY, Vector.dot]
    calc
      _ = (1 + (2 * x * (1 + y)) ^ 2) * direction ^ 2 := by ring1
      _ = _ := by rw [unitDirection]; ring1
  have connection : ((polynomialConnection height).covariantDerivative ⟨x, y⟩
      ⟨direction, 0⟩ ⟨direction, 0⟩ ⟨0, 0⟩).y =
        (x ^ 2 / graphDeterminant x y) * (2 * (1 + y)) := by
    rw [polynomialCovariantAcceleration_eq]
    dsimp only
    rw [slope_eq, Arc.hessian_eq, gram_determinant]
    dsimp only [graphDeterminant]
    rw [unitDirection]
    ring1
  unfold horizontalCoefficient Connection.Geodesic.covariantTurningExpression
  rw [graphDeterminant_eq, speed]
  have numerator :
      positionDeterminant (⟨direction, 0⟩ : Point Rational)
        ((polynomialConnection height).covariantDerivative ⟨x, y⟩
          ⟨direction, 0⟩ ⟨direction, 0⟩ ⟨0, 0⟩) =
      direction * ((x ^ 2 / graphDeterminant x y) * (2 * (1 + y))) := by
    dsimp only [positionDeterminant]
    rw [connection]
    ring1
  rw [numerator]

/-- Every original ordinate fiber is geodesic, including the artificial cap.

The fixed abscissa makes the original polynomial height affine in the
ordinate. The retained induced connection therefore reads zero turning
at any constant vertical chart velocity.
-/
public theorem verticalSideCoefficient_eq_zero (x y direction : Rational) :
    Connection.Geodesic.covariantTurningExpression (polynomialConnection height) ⟨x, y⟩
      ⟨0, direction⟩ ⟨0, direction⟩ ⟨0, 0⟩ = 0 := by
  unfold Connection.Geodesic.covariantTurningExpression
  rw [polynomialCovariantAcceleration_eq]
  dsimp only [positionDeterminant]
  rw [Arc.hessian_eq]
  dsimp only
  have heightChange : 2 * (1 + y) * (0 : Rational) ^ 2 +
      (2 * x + 2 * x) * 0 * direction + 0 * direction ^ 2 = 0 := by ring1
  have numerator (a b : Rational) : (0 : Rational) * (0 + a * 0) - (0 + b * 0) * direction = 0 := by ring1
  rw [heightChange, numerator, Fraction.Field.div_eq_mul_inv_direct, zero_mul]

/-- The original left side is the corresponding descending geodesic fiber. -/
public theorem leftSideCoefficient_eq_zero (y : Rational) :
    Connection.Geodesic.covariantTurningExpression (polynomialConnection height) ⟨0, y⟩
      ⟨0, -1⟩ ⟨0, -1⟩ ⟨0, 0⟩ = 0 :=
  verticalSideCoefficient_eq_zero 0 y (-1)

end Purelib.Examples.Geometry.PolynomialGraph.HeightTrim
