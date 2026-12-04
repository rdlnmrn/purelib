module

public import Purelib.Geometry.Surfaces.Implicit.Jet
public import Purelib.Geometry.Surfaces.Implicit.ValueRange
import Purelib.Data.Rat.Interval.Arithmetic
import Purelib.Data.Rat.Interval.Arithmetic.Square
import Purelib.Data.Rat.Interval.Arithmetic.Reciprocal
import Purelib.Tactic.Ring

/-! # Certified Gram coefficient enclosures for a regular implicit graph

The original ambient derivative intervals enclose the induced metric on
the same graph's parameter domain. Quotients share the square of the
selected nonzero derivative. The graph area determinant has floor one
even if an interval evaluation overestimates other coefficients.
-/

namespace Purelib.Geometry.Surfaces.Implicit.Graph

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval (Bounds)
open Interval.Arithmetic (reciprocal reciprocal_contains)
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3

set_option genInjectivity false in
/-- The three induced Gram coefficients and their determinant enclosed at the same original gradient.

The gradient intervals use the graph coordinate order, with the dependent
direction last. A pointwise readback uses any actual original gradient
whose three coordinates belong to those intervals.
-/
public structure GramEnclosure (ranges : Vector3 Bounds) where
  /-- The first diagonal coefficient. -/
  xx : Bounds
  /-- The off-diagonal coefficient. -/
  xy : Bounds
  /-- The second diagonal coefficient. -/
  yy : Bounds
  /-- The induced metric's area determinant. -/
  determinant : Bounds
  /-- The same enclosed gradient supplies all four induced metric values. -/
  contains : ∀ gradient : Vector3 Rational,
    ranges.t.Contains gradient.t → ranges.r.Contains gradient.r → ranges.s.Contains gradient.s →
      let metric := gram (slope gradient)
      xx.Contains metric.matrix.a ∧ xy.Contains metric.matrix.b ∧
        yy.Contains metric.matrix.d ∧ determinant.Contains metric.determinant

namespace GramEnclosure

/-- The product of two graph slopes uses the same squared ambient derivative denominator. -/
private theorem slope_product (left right pivot : Rational) :
    (-left / pivot) * (-right / pivot) = (left * right) * (pivot ^ 2)⁻¹ := by
  simp only [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.inv_pow_direct]
  ring1

/-- Compute the metric coefficient intervals directly from the original signed gradient intervals.

The successful derivative sign supplies the reciprocal enclosure. Its two
endpoint evaluations are shared by the three coefficients and determinant.
The calculation uses exact rational interval products with no root extraction.
-/
public def ofSignedGradient (ranges : Vector3 Bounds) (sign : StrictSign ranges.s) :
    GramEnclosure ranges :=
  let inverse := reciprocal ranges.s.square (ranges.s.square_lower_pos (fun inside => sign.ne_zero inside rfl))
  let firstSquare := ranges.t.square
  let secondSquare := ranges.r.square
  let one := Interval.Arithmetic.constant 1
  let xx := Interval.Arithmetic.add one (Interval.Arithmetic.mul firstSquare inverse)
  let xy := Interval.Arithmetic.mul (Interval.Arithmetic.mul ranges.t ranges.r) inverse
  let yy := Interval.Arithmetic.add one (Interval.Arithmetic.mul secondSquare inverse)
  let determinant := Interval.Arithmetic.add one
    (Interval.Arithmetic.mul (Interval.Arithmetic.add firstSquare secondSquare) inverse)
  { xx := xx
    xy := xy
    yy := yy
    determinant := determinant
    contains := fun gradient insideX insideY insideZ => by
      have xSq := Bounds.square_contains insideX
      have ySq := Bounds.square_contains insideY
      have inverseInside : inverse.Contains (gradient.s ^ 2)⁻¹ :=
        reciprocal_contains _ _ (Bounds.square_contains insideZ)
      have unit : one.Contains 1 := ⟨le_rfl, le_rfl⟩
      have x := Interval.Arithmetic.add_contains _ _ unit
        (Interval.Arithmetic.mul_contains _ _ xSq inverseInside)
      have y := Interval.Arithmetic.add_contains _ _ unit
        (Interval.Arithmetic.mul_contains _ _ ySq inverseInside)
      have mixed := Interval.Arithmetic.mul_contains _ _
        (Interval.Arithmetic.mul_contains _ _ insideX insideY) inverseInside
      have area := Interval.Arithmetic.add_contains _ _ unit
        (Interval.Arithmetic.mul_contains _ _ (Interval.Arithmetic.add_contains _ _ xSq ySq) inverseInside)
      have gx := slope_product gradient.t gradient.t gradient.s
      have gy := slope_product gradient.r gradient.r gradient.s
      have gxy := slope_product gradient.t gradient.r gradient.s
      refine ⟨?_, ?_, ?_, ?_⟩
      · suffices coefficient :
            (gram (slope gradient)).matrix.a = 1 + gradient.t ^ 2 * (gradient.s ^ 2)⁻¹ by
          rw [coefficient]
          exact x
        rw [gram, Gram.ofCoefficients_matrix]
        dsimp only [tangentX, Vector3.dot, slope]
        calc
          _ = 1 + (-gradient.t / gradient.s) * (-gradient.t / gradient.s) := by ring1
          _ = _ := by rw [gx]; ring1
      · suffices coefficient :
            (gram (slope gradient)).matrix.b = (gradient.t * gradient.r) * (gradient.s ^ 2)⁻¹ by
          rw [coefficient]
          exact mixed
        rw [gram, Gram.ofCoefficients_matrix]
        dsimp only [tangentX, tangentY, Vector3.dot, slope]
        calc
          _ = (-gradient.t / gradient.s) * (-gradient.r / gradient.s) := by ring1
          _ = _ := gxy
      · suffices coefficient :
            (gram (slope gradient)).matrix.d = 1 + gradient.r ^ 2 * (gradient.s ^ 2)⁻¹ by
          rw [coefficient]
          exact y
        rw [gram, Gram.ofCoefficients_matrix]
        dsimp only [tangentY, Vector3.dot, slope]
        calc
          _ = 1 + (-gradient.r / gradient.s) * (-gradient.r / gradient.s) := by ring1
          _ = _ := by rw [gy]; ring1
      · rw [gram_determinant]
        change determinant.Contains (1 + (-gradient.t / gradient.s) ^ 2 + (-gradient.r / gradient.s) ^ 2)
        have equal : 1 + (-gradient.t / gradient.s) ^ 2 + (-gradient.r / gradient.s) ^ 2 =
            1 + (gradient.t ^ 2 + gradient.r ^ 2) * (gradient.s ^ 2)⁻¹ := by
          calc
            _ = 1 + (-gradient.t / gradient.s) * (-gradient.t / gradient.s) +
                (-gradient.r / gradient.s) * (-gradient.r / gradient.s) := by ring1
            _ = _ := by rw [gx, gy]; ring1
        rw [equal]
        exact area }

end GramEnclosure

end Purelib.Geometry.Surfaces.Implicit.Graph
