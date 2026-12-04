module

public import Purelib.Geometry.Surfaces.Triangulation.AffineCut.Central
public import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.Geometry.Surfaces.Triangulation.AffineCut
import Purelib.LinearAlgebra.Coordinates2.Matrix.RationalFunctions
import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.Polynomial.Multivariate.Rational.Partial
import Purelib.RationalFunctions.Multivariate.Differential
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-! # The derivative of normalized projective triangle weights -/

namespace Purelib.Geometry.Surfaces.Triangulation.AffineCut

open Purelib.Algebra.FiniteSum.Fin (sumFin)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Field
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap environment environment_zero environment_one)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Multivariate (RationalFunction)

/-- The normalizing mass evaluated in the second and third barycentric coordinates. -/
public def scaledWeightMass (factors : Fin 3 → Rational) (point : Point Rational) : Rational :=
  factors 0 + (factors 1 - factors 0) * point.x + (factors 2 - factors 0) * point.y

/-- The affine normalizer is the original weighted sum for any normalized coefficient family. -/
public theorem scaledWeightMass_eq (weights factors : Fin 3 → Rational) (total : sumFin weights = 1) :
    scaledWeightMass factors ⟨weights 1, weights 2⟩ = sumFin (fun slot => weights slot * factors slot) := by
  rw [sum_cyclic weights 0] at total
  change weights 0 + weights 1 + weights 2 = 1 at total
  rw [sum_cyclic _ 0]
  have first : weights 0 = 1 - weights 1 - weights 2 := by
    calc
      _ = (weights 0 + weights 1 + weights 2) - weights 1 - weights 2 := by ring1
      _ = _ := by rw [total]
  rw [first]
  unfold scaledWeightMass
  change factors 0 + (factors 1 - factors 0) * weights 1 + (factors 2 - factors 0) * weights 2 =
    (1 - weights 1 - weights 2) * factors 0 + weights 1 * factors 1 + weights 2 * factors 2
  ring1

/-- The linear polynomial for one coordinate scaled by its original coefficient. -/
private def linear (factor : Rational) (axis : Fin 2) : Sparse Rational 2 :=
  Sparse.mul (Sparse.constant factor) (Sparse.atom axis)

/-- The affine denominator shared by both normalized coordinate quotients. -/
private def denominator (factors : Fin 3 → Rational) : Sparse Rational 2 :=
  Sparse.add (Sparse.add (Sparse.constant (factors 0)) (linear (factors 1 - factors 0) 0))
    (linear (factors 2 - factors 0) 1)

/-- The projective weight map reads the normalized second and third original coordinates. -/
public def scaledWeightMap (factors : Fin 3 → Rational) : RationalMap :=
  ⟨⟨linear (factors 1) 0, denominator factors⟩, ⟨linear (factors 2) 1, denominator factors⟩⟩

/-- The retained linear numerator evaluates to its original scaled coordinate. -/
private theorem linear_eval (factor : Rational) (axis : Fin 2) (point : Point Rational) :
    (linear factor axis).eval (environment point) = factor * environment point axis := by
  unfold linear
  rw [Sparse.eval_mul, Sparse.eval_constant, Sparse.eval_atom]

/-- The denominator polynomial reads the exact affine normalizing mass. -/
private theorem denominator_eval (factors : Fin 3 → Rational) (point : Point Rational) :
    (denominator factors).eval (environment point) = scaledWeightMass factors point := by
  unfold denominator scaledWeightMass
  rw [Sparse.eval_add, Sparse.eval_add, Sparse.eval_constant, linear_eval, linear_eval,
    environment_zero, environment_one]

/-- The shared mass pays both coordinate quotients of the original projective map. -/
public theorem scaledWeightMap_defined (factors : Fin 3 → Rational) (point : Point Rational)
    (mass : scaledWeightMass factors point ≠ 0) : (scaledWeightMap factors).Defined point := by
  constructor <;> change (denominator factors).eval (environment point) ≠ 0 <;> rw [denominator_eval] <;> exact mass

/-- The projective map gives exactly the second and third weights of the existing rescaling constructor. -/
public theorem scaledWeightMap_eval (weights factors : Fin 3 → Rational) (nonnegative : ∀ slot, 0 ≤ weights slot)
    (total : sumFin weights = 1) (positive : ∀ slot, 0 < factors slot) :
    (scaledWeightMap factors).eval ⟨weights 1, weights 2⟩ =
      ⟨(scaleWeights weights factors nonnegative total positive).val 1,
        (scaleWeights weights factors nonnegative total positive).val 2⟩ := by
  apply Point.ext
  · change (linear (factors 1) 0).eval _ / (denominator factors).eval _ = _
    rw [linear_eval, environment_zero, denominator_eval, scaledWeightMass_eq weights factors total,
      scaleWeights_read weights factors nonnegative total positive 1]
    rw [mul_comm]
  · change (linear (factors 2) 1).eval _ / (denominator factors).eval _ = _
    rw [linear_eval, environment_one, denominator_eval, scaledWeightMass_eq weights factors total,
      scaleWeights_read weights factors nonnegative total positive 2]
    rw [mul_comm]

/-- The partial of a scaled coordinate reads its scale in that coordinate alone. -/
private theorem linear_partial (factor : Rational) (axis direction : Fin 2) (point : Point Rational) :
    (Sparse.derivative direction (linear factor axis)).eval (environment point) =
      factor * (if axis = direction then 1 else 0) := by
  have atom : (Sparse.derivative direction (Sparse.atom axis)).eval (environment point) =
      if axis = direction then 1 else 0 :=
    (RationalFunction.derivative_eval_ofPolynomial direction (environment point) _).symm.trans
      (RationalFunction.derivative_eval_coordinate (environment point) axis direction)
  unfold linear
  rw [Sparse.eval_partial_mul, Sparse.eval_partial_constant, Sparse.eval_constant, atom, zero_mul, zero_add]

/-- Each partial reads the corresponding original mass coefficient. -/
private theorem denominator_partial (factors : Fin 3 → Rational) (point : Point Rational) (direction : Fin 2) :
    (Sparse.derivative direction (denominator factors)).eval (environment point) =
      (if direction = 0 then factors 1 - factors 0 else factors 2 - factors 0) := by
  unfold denominator
  rw [Sparse.eval_partial_add, Sparse.eval_partial_add, Sparse.eval_partial_constant, linear_partial, linear_partial]
  have casesDirection : direction = 0 ∨ direction = 1 := (by decide +kernel : ∀ k : Fin 2, k = 0 ∨ k = 1) direction
  rcases casesDirection with rfl | rfl
  · rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right (by decide +kernel : (1 : Fin 2) ≠ 0)]
    ring1
  · rw [ite_eq_right (by decide +kernel : (0 : Fin 2) ≠ 1), ite_eq_left rfl,
      ite_eq_right (by decide +kernel : (1 : Fin 2) ≠ 0)]
    ring1

/-- The quotient rule keeps the original coordinate's numerator and common mass. -/
private theorem scaledWeightPartial (factors : Fin 3 → Rational) (point : Point Rational)
    (factor : Rational) (component direction : Fin 2) :
    (RationalFunction.derivative direction ⟨linear factor component, denominator factors⟩).eval
      (environment point) =
      let q := scaledWeightMass factors point
      let dx := if direction = 0 then factors 1 - factors 0 else factors 2 - factors 0
      (factor * (if component = direction then 1 else 0) * q - factor * environment point component * dx) /
        (q * q) := by
  rw [RationalFunction.eval_derivative]
  change ((Sparse.derivative direction (linear factor component)).eval (environment point) *
    (denominator factors).eval (environment point) - (linear factor component).eval (environment point) *
      (Sparse.derivative direction (denominator factors)).eval (environment point)) /
    ((denominator factors).eval (environment point) * (denominator factors).eval (environment point)) = _
  rw [linear_partial, denominator_eval, linear_eval, denominator_partial]

/-- Every actual derivative bank gives the exact four original quotient-rule derivatives. -/
public theorem scaledWeightMap_jacobian (factors : Fin 3 → Rational)
    (expressions : RationalMap.Expressions (scaledWeightMap factors)) (point : Point Rational) :
    let q := scaledWeightMass factors point
    let x := factors 1 - factors 0
    let y := factors 2 - factors 0
    Matrix.RationalFunctions.eval (environment point) expressions.jacobian =
      ⟨(factors 1 * q - factors 1 * point.x * x) / (q * q), -(factors 1 * point.x * y) / (q * q),
        -(factors 2 * point.y * x) / (q * q), (factors 2 * q - factors 2 * point.y * y) / (q * q)⟩ := by
  intro q x y
  have read (direction component : Fin 2) :
      ((expressions.first.get direction).get component).eval (environment point) =
        (RationalFunction.derivative direction (environment (scaledWeightMap factors) component)).eval
          (environment point) := by rw [expressions.first_eq]
  have partialX (direction : Fin 2) :
      ((expressions.first.get direction).get 0).eval (environment point) =
        let dx := if direction = 0 then x else y
        (factors 1 * (if 0 = direction then 1 else 0) * q - factors 1 * point.x * dx) / (q * q) := by
    rw [read direction 0]
    change (RationalFunction.derivative direction ⟨linear (factors 1) 0, denominator factors⟩).eval
      (environment point) = _
    rw [scaledWeightPartial, environment_zero]
  have partialY (direction : Fin 2) :
      ((expressions.first.get direction).get 1).eval (environment point) =
        let dx := if direction = 0 then x else y
        (factors 2 * (if 1 = direction then 1 else 0) * q - factors 2 * point.y * dx) / (q * q) := by
    rw [read direction 1]
    change (RationalFunction.derivative direction ⟨linear (factors 2) 1, denominator factors⟩).eval
      (environment point) = _
    rw [scaledWeightPartial, environment_one]
  have distinct₀ : (0 : Fin 2) ≠ 1 := by decide +kernel
  have distinct₁ : (1 : Fin 2) ≠ 0 := by decide +kernel
  rw [expressions.jacobian_eq]
  apply Matrix.ext
  · have paid := partialX 0
    rw [ite_eq_left rfl, ite_eq_left rfl, mul_one] at paid
    exact paid
  · have paid := partialX 1
    rw [ite_eq_right distinct₁, ite_eq_right distinct₀, mul_zero, zero_mul] at paid
    exact paid.trans (congrArg (· / (q * q)) (by ring1))
  · have paid := partialY 0
    rw [ite_eq_left rfl, ite_eq_right distinct₁, mul_zero, zero_mul] at paid
    exact paid.trans (congrArg (· / (q * q)) (by ring1))
  · have paid := partialY 1
    rw [ite_eq_right distinct₁, ite_eq_left rfl, mul_one] at paid
    exact paid

/-- The signed Jacobian scales by the product of all original factors divided by the cubed normalizer. -/
public theorem scaledWeightMap_determinant (factors : Fin 3 → Rational)
    (expressions : RationalMap.Expressions (scaledWeightMap factors)) (point : Point Rational)
    (mass : scaledWeightMass factors point ≠ 0) :
    expressions.determinant.eval (environment point) =
      factors 0 * factors 1 * factors 2 / scaledWeightMass factors point ^ 3 := by
  let q := scaledWeightMass factors point
  let x := factors 1 - factors 0
  let y := factors 2 - factors 0
  have second := mul_ne_zero_direct mass mass
  have fourth := mul_ne_zero_direct second second
  have third := pow_ne_zero_direct q mass 3
  rw [expressions.determinant_eval point (scaledWeightMap_defined factors point mass),
    scaledWeightMap_jacobian]
  change (factors 1 * q - factors 1 * point.x * x) / (q * q) *
    ((factors 2 * q - factors 2 * point.y * y) / (q * q)) -
    (-(factors 1 * point.x * y) / (q * q) * (-(factors 2 * point.y * x) / (q * q))) =
      factors 0 * factors 1 * factors 2 / q ^ 3
  apply mul_right_cancel_of_ne fourth
  calc
    _ = ((factors 1 * q - factors 1 * point.x * x) / (q * q) * (q * q)) *
        ((factors 2 * q - factors 2 * point.y * y) / (q * q) * (q * q)) -
        (-(factors 1 * point.x * y) / (q * q) * (q * q)) *
          (-(factors 2 * point.y * x) / (q * q) * (q * q)) := by ring1
    _ = factors 0 * factors 1 * factors 2 * q := by
      repeat rw [div_mul_cancel_of_ne _ _ second]
      unfold q x y scaledWeightMass
      ring1
    _ = (factors 0 * factors 1 * factors 2 / q ^ 3 * q ^ 3) * q := by
      rw [div_mul_cancel_of_ne _ _ third]
    _ = _ := by ring1

end Purelib.Geometry.Surfaces.Triangulation.AffineCut
