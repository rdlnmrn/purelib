module

public import Purelib.Geometry.Plane.Metric.Gram
public import Purelib.LinearAlgebra.Coordinates3.Matrix
public import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Pointwise derivatives of a regular implicit graph

The coordinates are ordered with the dependent coordinate last. The
differentiated level equation determines the graph slope and Hessian when
the original derivative in that coordinate is nonzero.
-/

namespace Purelib.Geometry.Surfaces.Implicit.Graph

open Purelib.Data.Rat
open Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.LinearAlgebra.Coordinates3 (Vector Matrix3)

public section

/-- Solve the two original first derivative equations for the graph slope. -/
@[expose] def slope (gradient : Vector Rational) : Point Rational :=
  ⟨-gradient.t / gradient.s, -gradient.r / gradient.s⟩

/-- The graph's first coordinate tangent at the supplied slope. -/
@[expose] def tangentX (slope : Point Rational) : Vector Rational :=
  ⟨1, 0, slope.x⟩

/-- The graph's second coordinate tangent at the supplied slope. -/
@[expose] def tangentY (slope : Point Rational) : Vector Rational :=
  ⟨0, 1, slope.y⟩

/-- Pair two ambient directions using the original Hessian. -/
@[expose] def pairing (hessian : Matrix3 Rational) (left right : Vector Rational) : Rational :=
  (hessian.rowMul left).dot right

/-- Solve the original second derivative equations in the same graph coordinates.

The tangent arguments retain the supplied first derivatives. The division
uses the original derivative in the dependent coordinate at the same point.
-/
@[expose] def hessian (pivot : Rational) (ambient : Matrix3 Rational)
    (first : Point Rational) : Matrix Rational :=
  let alongX := tangentX first
  let alongY := tangentY first
  ⟨-pairing ambient alongX alongX / pivot, -pairing ambient alongX alongY / pivot,
    -pairing ambient alongY alongX / pivot, -pairing ambient alongY alongY / pivot⟩

/-- The two graph tangents induce this Euclidean Gram matrix. -/
@[expose] def gram (first : Point Rational) : Gram Rational :=
  Gram.ofCoefficients ((tangentX first).dot (tangentX first))
    ((tangentX first).dot (tangentY first)) ((tangentY first).dot (tangentY first))

/-- The graph's area determinant is one plus the squares of the two slopes. -/
theorem gram_determinant (first : Point Rational) :
    (gram first).determinant = 1 + first.x ^ 2 + first.y ^ 2 := by
  rw [gram, Gram.ofCoefficients_determinant]
  dsimp only [tangentX, tangentY, Vector.dot]
  ring1

/-- Every graph Gram determinant has the uniform positive floor one. -/
theorem gram_determinant_floor (first : Point Rational) :
    1 ≤ (gram first).determinant := by
  rw [gram_determinant]
  have nonnegative := Fraction.Order.Arithmetic.add_le_add_direct
    (Fraction.Order.Arithmetic.sq_nonneg_direct first.x)
    (Fraction.Order.Arithmetic.sq_nonneg_direct first.y)
  rw [show (0 : Rational) + 0 = 0 by ring1] at nonnegative
  have translated := Fraction.Order.Arithmetic.add_le_add_right_direct nonnegative 1
  rw [show (0 : Rational) + 1 = 1 by ring1] at translated
  exact translated.trans_eq (by ring1)

/-- Multiplication by the original dependent derivative identifies the two slope coordinates. -/
theorem slope_mul (gradient : Vector Rational) (nonzero : gradient.s ≠ 0) :
    (slope gradient).x * gradient.s = -gradient.t ∧
      (slope gradient).y * gradient.s = -gradient.r :=
  ⟨Fraction.Field.div_mul_cancel_of_ne _ _ nonzero,
    Fraction.Field.div_mul_cancel_of_ne _ _ nonzero⟩

/-- The original first derivative equations identify the slope of the graph.

Each candidate slope is multiplied by the same original nonzero dependent
derivative. This law identifies the two coefficients without a root choice.
-/
theorem slope_eq_of_chain (gradient : Vector Rational) (nonzero : gradient.s ≠ 0)
    (first : Point Rational)
    (alongX : first.x * gradient.s = -gradient.t)
    (alongY : first.y * gradient.s = -gradient.r) :
    first = slope gradient := by
  have computed := slope_mul gradient nonzero
  have x := Fraction.Field.mul_right_cancel_of_ne nonzero (alongX.trans computed.1.symm)
  have y := Fraction.Field.mul_right_cancel_of_ne nonzero (alongY.trans computed.2.symm)
  exact Point.ext x y

/-- The original second derivative equations identify the Hessian of the graph.

The candidate supplies one directional second derivative for each ordered
coordinate pair, with the same original first derivatives in their Hessian
pairings.
-/
theorem hessian_eq_of_chain (pivot : Rational) (nonzero : pivot ≠ 0)
    (ambient : Matrix3 Rational) (first : Point Rational) (second : Matrix Rational)
    (xx : second.a * pivot = -pairing ambient (tangentX first) (tangentX first))
    (xy : second.b * pivot = -pairing ambient (tangentX first) (tangentY first))
    (yx : second.c * pivot = -pairing ambient (tangentY first) (tangentX first))
    (yy : second.d * pivot = -pairing ambient (tangentY first) (tangentY first)) :
    second = hessian pivot ambient first := by
  apply Matrix.ext
  · exact Fraction.Field.mul_right_cancel_of_ne nonzero
      (xx.trans (Fraction.Field.div_mul_cancel_of_ne _ _ nonzero).symm)
  · exact Fraction.Field.mul_right_cancel_of_ne nonzero
      (xy.trans (Fraction.Field.div_mul_cancel_of_ne _ _ nonzero).symm)
  · exact Fraction.Field.mul_right_cancel_of_ne nonzero
      (yx.trans (Fraction.Field.div_mul_cancel_of_ne _ _ nonzero).symm)
  · exact Fraction.Field.mul_right_cancel_of_ne nonzero
      (yy.trans (Fraction.Field.div_mul_cancel_of_ne _ _ nonzero).symm)

end

end Purelib.Geometry.Surfaces.Implicit.Graph
