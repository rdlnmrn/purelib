module

public import Purelib.Geometry.Triangles.Radial
import Purelib.RationalFunctions.Multivariate.Differential
import Purelib.Tactic.Ring

/-!
# Overlaps of cyclic radial triangle coordinates

The two rational maps express the next and previous barycentric origins in
the original radial square. Their displayed denominators identify the genuine
overlap domains. A collapsed image remains distinct from inverse-Jacobian
admission at the two excluded square corners.
-/

public section

namespace Purelib.Geometry.Triangles.Radial.Cyclic

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)

/-- The next-origin radial scale is the original remaining barycentric mass. -/
private def nextScale : RationalFunction 2 :=
  RationalFunction.sub (RationalFunction.constant 1)
    (RationalFunction.mul (RationalFunction.coordinate 0) (RationalFunction.coordinate 1))

/-- The next-origin chord numerator is the original first barycentric coordinate. -/
private def nextNumerator : RationalFunction 2 :=
  RationalFunction.mul (RationalFunction.coordinate 0)
    (RationalFunction.sub (RationalFunction.constant 1) (RationalFunction.coordinate 1))

/-- The previous-origin chord numerator is the original omitted barycentric coordinate. -/
private def previousNumerator : RationalFunction 2 :=
  RationalFunction.sub (RationalFunction.constant 1) (RationalFunction.coordinate 0)

/-- The previous-origin radial scale is the other original remaining barycentric mass. -/
private def previousScale : RationalFunction 2 :=
  RationalFunction.add previousNumerator
    (RationalFunction.mul (RationalFunction.coordinate 0) (RationalFunction.coordinate 1))

/-- Express the next cyclic barycentric origin in the original retained radial coordinates.

The original scale expression is shared by the first coordinate and the
second coordinate's divisor. Its nonzero reading is required for domain and
derivative laws; the rational map does not assert admission at a collapsed
overlap endpoint.
-/
def next : RationalMap := ⟨nextScale, RationalFunction.div nextNumerator nextScale⟩

/-- Express the previous cyclic barycentric origin in the original retained radial coordinates.

Both coordinates use the same remaining-mass expression. Its genuine
nonzero domain is retained separately from the executable coordinate values.
-/
def previous : RationalMap := ⟨previousScale, RationalFunction.div previousNumerator previousScale⟩

/-- The two polynomial next-origin operands are defined throughout the parameter plane. -/
private theorem next_domains (point : Point Rational) :
    nextScale.Defined (Point.environment point) ∧ nextNumerator.Defined (Point.environment point) := by
  have coordinate (index : Fin 2) : (RationalFunction.coordinate index).Defined (Point.environment point) :=
    RationalFunction.defined_ofPolynomial _ _
  have unit := RationalFunction.defined_constant (Point.environment point) 1
  exact ⟨RationalFunction.defined_sub _ _ _ unit
    (RationalFunction.defined_mul _ _ _ (coordinate 0) (coordinate 1)),
    RationalFunction.defined_mul _ _ _ (coordinate 0)
      (RationalFunction.defined_sub _ _ _ unit (coordinate 1))⟩

/-- The two polynomial previous-origin operands are defined throughout the parameter plane. -/
private theorem previous_domains (point : Point Rational) :
    previousScale.Defined (Point.environment point) ∧ previousNumerator.Defined (Point.environment point) := by
  have coordinate (index : Fin 2) : (RationalFunction.coordinate index).Defined (Point.environment point) :=
    RationalFunction.defined_ofPolynomial _ _
  have numerator : previousNumerator.Defined (Point.environment point) :=
    RationalFunction.defined_sub _ _ _ (RationalFunction.defined_constant _ 1) (coordinate 0)
  exact ⟨RationalFunction.defined_add _ _ _ numerator
    (RationalFunction.defined_mul _ _ _ (coordinate 0) (coordinate 1)), numerator⟩

/-- The next retained radial mass reads its original scalar polynomial. -/
private theorem next_scale (point : Point Rational) :
    nextScale.eval (Point.environment point) = 1 - point.x * point.y := by
  have unit := RationalFunction.defined_constant (Point.environment point) 1
  have coordinate (index : Fin 2) : (RationalFunction.coordinate index).Defined (Point.environment point) :=
    RationalFunction.defined_ofPolynomial _ _
  have product := RationalFunction.defined_mul _ _ _ (coordinate 0) (coordinate 1)
  dsimp only [nextScale]
  rewrite [RationalFunction.eval_sub _ _ _ unit product, RationalFunction.eval_constant, RationalFunction.eval_mul,
    RationalFunction.eval_coordinate, RationalFunction.eval_coordinate,
    Point.environment_zero, Point.environment_one]
  rfl

/-- The next retained chord numerator reads its original scalar polynomial. -/
private theorem next_numerator (point : Point Rational) :
    nextNumerator.eval (Point.environment point) = point.x * (1 - point.y) := by
  have unit := RationalFunction.defined_constant (Point.environment point) 1
  have coordinate : (RationalFunction.coordinate (1 : Fin 2)).Defined (Point.environment point) :=
    RationalFunction.defined_ofPolynomial _ _
  dsimp only [nextNumerator]
  rewrite [RationalFunction.eval_mul, RationalFunction.eval_coordinate,
    RationalFunction.eval_sub _ _ _ unit coordinate, RationalFunction.eval_constant, RationalFunction.eval_coordinate,
    Point.environment_zero, Point.environment_one]
  rfl

/-- The previous retained radial mass reads its original scalar polynomial. -/
private theorem previous_scale (point : Point Rational) :
    previousScale.eval (Point.environment point) = 1 - point.x + point.x * point.y := by
  have unit := RationalFunction.defined_constant (Point.environment point) 1
  have coordinate (index : Fin 2) : (RationalFunction.coordinate index).Defined (Point.environment point) :=
    RationalFunction.defined_ofPolynomial _ _
  have numerator := RationalFunction.defined_sub _ _ _ unit (coordinate 0)
  have product := RationalFunction.defined_mul _ _ _ (coordinate 0) (coordinate 1)
  dsimp only [previousScale, previousNumerator]
  rewrite [RationalFunction.eval_add _ _ _ numerator product,
    RationalFunction.eval_sub _ _ _ unit (coordinate 0), RationalFunction.eval_constant,
    RationalFunction.eval_mul, RationalFunction.eval_coordinate, RationalFunction.eval_coordinate,
    Point.environment_zero, Point.environment_one]
  rfl

/-- The previous retained chord numerator reads its original scalar polynomial. -/
private theorem previous_numerator (point : Point Rational) :
    previousNumerator.eval (Point.environment point) = 1 - point.x := by
  have unit := RationalFunction.defined_constant (Point.environment point) 1
  have coordinate : (RationalFunction.coordinate (0 : Fin 2)).Defined (Point.environment point) :=
    RationalFunction.defined_ofPolynomial _ _
  dsimp only [previousNumerator]
  rewrite [RationalFunction.eval_sub _ _ _ unit coordinate, RationalFunction.eval_constant,
    RationalFunction.eval_coordinate, Point.environment_zero]
  rfl

/-- Nonzero actual remaining barycentric mass defines the complete next-origin overlap map. -/
theorem next_defined (point : Point Rational) (nonzero : 1 - point.x * point.y ≠ 0) : next.Defined point :=
  ⟨(next_domains point).1, RationalFunction.defined_div _ _ _ (next_domains point).2
    ((next_scale point).trans_ne nonzero)⟩

/-- Nonzero actual remaining barycentric mass defines the complete previous-origin overlap map. -/
theorem previous_defined (point : Point Rational) (nonzero : 1 - point.x + point.x * point.y ≠ 0) :
    previous.Defined point :=
  ⟨(previous_domains point).1, RationalFunction.defined_div _ _ _ (previous_domains point).2
    ((previous_scale point).trans_ne nonzero)⟩

/-- The genuine next-origin overlap reads its two original rational coordinates. -/
theorem next_eval (point : Point Rational) (nonzero : 1 - point.x * point.y ≠ 0) :
    next.eval point = ⟨1 - point.x * point.y, point.x * (1 - point.y) / (1 - point.x * point.y)⟩ := by
  apply Point.ext
  · exact next_scale point
  · change (RationalFunction.div nextNumerator nextScale).eval (Point.environment point) = _
    rewrite [RationalFunction.eval_div _ _ _ (next_domains point).1
      ((next_scale point).trans_ne nonzero), next_numerator, next_scale]
    rfl

/-- The genuine previous-origin overlap reads its two original rational coordinates. -/
theorem previous_eval (point : Point Rational) (nonzero : 1 - point.x + point.x * point.y ≠ 0) :
    previous.eval point = ⟨1 - point.x + point.x * point.y,
      (1 - point.x) / (1 - point.x + point.x * point.y)⟩ := by
  apply Point.ext
  · exact previous_scale point
  · change (RationalFunction.div previousNumerator previousScale).eval (Point.environment point) = _
    rewrite [RationalFunction.eval_div _ _ _ (previous_domains point).1
      ((previous_scale point).trans_ne nonzero), previous_numerator, previous_scale]
    rfl

/-- The next overlap is the original radial preimage of the genuine next cyclic barycentric coordinates. -/
theorem next_image (point : Point Rational) (nonzero : 1 - point.x * point.y ≠ 0) :
    Radial.map.eval (next.eval point) = ⟨1 - point.x, point.x * (1 - point.y)⟩ := by
  rewrite [next_eval point nonzero, Radial.eval]
  have cancel := Fraction.Field.div_mul_cancel_of_ne (point.x * (1 - point.y)) _ nonzero
  apply Point.ext
  · change (1 - point.x * point.y) * (1 - point.x * (1 - point.y) / (1 - point.x * point.y)) = _
    calc
      _ = 1 - point.x * point.y -
          (point.x * (1 - point.y) / (1 - point.x * point.y)) * (1 - point.x * point.y) := by ring1
      _ = _ := by rewrite [cancel]; ring1
  · exact (Fraction.Field.mul_comm _ _).trans cancel

/-- The previous overlap is the original radial preimage of the genuine previous cyclic barycentric coordinates. -/
theorem previous_image (point : Point Rational) (nonzero : 1 - point.x + point.x * point.y ≠ 0) :
    Radial.map.eval (previous.eval point) = ⟨point.x * point.y, 1 - point.x⟩ := by
  rewrite [previous_eval point nonzero, Radial.eval]
  have cancel := Fraction.Field.div_mul_cancel_of_ne (1 - point.x) _ nonzero
  apply Point.ext
  · change (1 - point.x + point.x * point.y) *
      (1 - (1 - point.x) / (1 - point.x + point.x * point.y)) = _
    calc
      _ = 1 - point.x + point.x * point.y -
          ((1 - point.x) / (1 - point.x + point.x * point.y)) *
            (1 - point.x + point.x * point.y) := by ring1
      _ = _ := by rewrite [cancel]; ring1
  · exact (Fraction.Field.mul_comm _ _).trans cancel

/-- A retained coordinate polynomial has its genuine denominator domain at every original point. -/
private theorem coordinate_defined (point : Point Rational) (index : Fin 2) :
    (RationalFunction.coordinate index).Defined (Point.environment point) :=
  RationalFunction.defined_ofPolynomial _ _

/-- The actual partial of the next remaining mass differentiates its original coordinate product. -/
private theorem next_scale_derivative (point : Point Rational) (direction : Fin 2) :
    (nextScale.derivative direction).eval (Point.environment point) =
      -((if (0 : Fin 2) = direction then 1 else 0) * point.y +
        point.x * (if (1 : Fin 2) = direction then 1 else 0)) := by
  have unit := RationalFunction.defined_constant (Point.environment point) 1
  have product := RationalFunction.defined_mul _ _ _ (coordinate_defined point 0) (coordinate_defined point 1)
  dsimp only [nextScale]
  rewrite [RationalFunction.derivative_eval_sub _ _ _ _ unit product,
    RationalFunction.derivative_eval_constant,
    RationalFunction.derivative_eval_mul _ _ _ _ (coordinate_defined point 0) (coordinate_defined point 1),
    RationalFunction.derivative_eval_coordinate, RationalFunction.derivative_eval_coordinate,
    RationalFunction.eval_coordinate, RationalFunction.eval_coordinate,
    Point.environment_zero, Point.environment_one]
  ring1

/-- The actual partial of the next chord numerator uses the same two retained coordinate atoms. -/
private theorem next_numerator_derivative (point : Point Rational) (direction : Fin 2) :
    (nextNumerator.derivative direction).eval (Point.environment point) =
      (if (0 : Fin 2) = direction then 1 else 0) * (1 - point.y) -
        point.x * (if (1 : Fin 2) = direction then 1 else 0) := by
  have unit := RationalFunction.defined_constant (Point.environment point) 1
  have complement := RationalFunction.defined_sub _ _ _ unit (coordinate_defined point 1)
  dsimp only [nextNumerator]
  rewrite [RationalFunction.derivative_eval_mul _ _ _ _ (coordinate_defined point 0) complement,
    RationalFunction.derivative_eval_sub _ _ _ _ unit (coordinate_defined point 1),
    RationalFunction.derivative_eval_constant,
    RationalFunction.derivative_eval_coordinate, RationalFunction.derivative_eval_coordinate,
    RationalFunction.eval_sub _ _ _ unit (coordinate_defined point 1),
    RationalFunction.eval_constant, RationalFunction.eval_coordinate, RationalFunction.eval_coordinate,
    Point.environment_zero, Point.environment_one]
  ring1

/-- The actual previous chord partial differentiates its original omitted barycentric coordinate. -/
private theorem previous_numerator_derivative (point : Point Rational) (direction : Fin 2) :
    (previousNumerator.derivative direction).eval (Point.environment point) =
      -(if (0 : Fin 2) = direction then 1 else 0) := by
  dsimp only [previousNumerator]
  rewrite [RationalFunction.derivative_eval_sub _ _ _ _
    (RationalFunction.defined_constant _ 1) (coordinate_defined point 0),
    RationalFunction.derivative_eval_constant, RationalFunction.derivative_eval_coordinate]
  ring1

/-- The actual previous remaining-mass partial retains its original numerator and coordinate product. -/
private theorem previous_scale_derivative (point : Point Rational) (direction : Fin 2) :
    (previousScale.derivative direction).eval (Point.environment point) =
      -(if (0 : Fin 2) = direction then 1 else 0) +
        (if (0 : Fin 2) = direction then 1 else 0) * point.y +
          point.x * (if (1 : Fin 2) = direction then 1 else 0) := by
  have product := RationalFunction.defined_mul _ _ _ (coordinate_defined point 0) (coordinate_defined point 1)
  dsimp only [previousScale]
  rewrite [RationalFunction.derivative_eval_add _ _ _ _ (previous_domains point).2 product,
    previous_numerator_derivative,
    RationalFunction.derivative_eval_mul _ _ _ _ (coordinate_defined point 0) (coordinate_defined point 1),
    RationalFunction.derivative_eval_coordinate, RationalFunction.derivative_eval_coordinate,
    RationalFunction.eval_coordinate, RationalFunction.eval_coordinate,
    Point.environment_zero, Point.environment_one]
  ring1

/-- Every supplied next-overlap derivative bank reads the actual quotient-rule Jacobian.

The original map and its supplied expression cache remain unchanged. The
same nonzero remaining mass justifies both quotient partials; the displayed
matrix is derived from their retained original coordinate atoms.
-/
theorem next_jacobian (expressions : RationalMap.Expressions next) (point : Point Rational)
    (nonzero : 1 - point.x * point.y ≠ 0) :
    Matrix.RationalFunctions.eval (Point.environment point) expressions.jacobian =
      let mass := 1 - point.x * point.y
      ⟨-point.y, -point.x, (1 - point.y) / (mass * mass),
        point.x * (point.x - 1) / (mass * mass)⟩ := by
  rewrite [expressions.jacobian_eq]
  apply Matrix.ext
  all_goals
    change ((expressions.first.get _).get _).eval (Point.environment point) = _
    rewrite [expressions.first_eq]
    first | rewrite [Point.environment_zero] | rewrite [Point.environment_one]
  · change (nextScale.derivative 0).eval (Point.environment point) = _
    rewrite [next_scale_derivative]
    simp only [-eq_self, -iff_self, ite_eq_left (show (0 : Fin 2) = 0 from rfl),
      ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
    ring1
  · change (nextScale.derivative 1).eval (Point.environment point) = _
    rewrite [next_scale_derivative]
    simp only [-eq_self, -iff_self, ite_eq_right (by decide : (0 : Fin 2) ≠ 1),
      ite_eq_left (show (1 : Fin 2) = 1 from rfl)]
    ring1
  · change ((RationalFunction.div nextNumerator nextScale).derivative 0).eval
      (Point.environment point) = _
    rewrite [RationalFunction.derivative_eval_div _ _ _ _ (next_domains point).2 (next_domains point).1
      ((next_scale point).trans_ne nonzero), next_numerator_derivative, next_scale_derivative,
      next_numerator, next_scale]
    simp only [-eq_self, -iff_self, ite_eq_left (show (0 : Fin 2) = 0 from rfl),
      ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
    apply congrArg (fun value : Rational => value /
      ((1 - point.x * point.y) * (1 - point.x * point.y)))
    ring1
  · change ((RationalFunction.div nextNumerator nextScale).derivative 1).eval
      (Point.environment point) = _
    rewrite [RationalFunction.derivative_eval_div _ _ _ _ (next_domains point).2 (next_domains point).1
      ((next_scale point).trans_ne nonzero), next_numerator_derivative, next_scale_derivative,
      next_numerator, next_scale]
    simp only [-eq_self, -iff_self, ite_eq_right (by decide : (0 : Fin 2) ≠ 1),
      ite_eq_left (show (1 : Fin 2) = 1 from rfl)]
    apply congrArg (fun value : Rational => value /
      ((1 - point.x * point.y) * (1 - point.x * point.y)))
    ring1

/-- Every supplied previous-overlap derivative bank reads its actual quotient-rule Jacobian.

Both original numerator and remaining-mass owners are retained. Their same
genuine denominator domain derives the four matrix entries without assuming
an inverse map or any source-form identity.
-/
theorem previous_jacobian (expressions : RationalMap.Expressions previous) (point : Point Rational)
    (nonzero : 1 - point.x + point.x * point.y ≠ 0) :
    Matrix.RationalFunctions.eval (Point.environment point) expressions.jacobian =
      let mass := 1 - point.x + point.x * point.y
      ⟨point.y - 1, point.x, -point.y / (mass * mass),
        point.x * (point.x - 1) / (mass * mass)⟩ := by
  rewrite [expressions.jacobian_eq]
  apply Matrix.ext
  all_goals
    change ((expressions.first.get _).get _).eval (Point.environment point) = _
    rewrite [expressions.first_eq]
    first | rewrite [Point.environment_zero] | rewrite [Point.environment_one]
  · change (previousScale.derivative 0).eval (Point.environment point) = _
    rewrite [previous_scale_derivative]
    simp only [-eq_self, -iff_self, ite_eq_left (show (0 : Fin 2) = 0 from rfl),
      ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
    ring1
  · change (previousScale.derivative 1).eval (Point.environment point) = _
    rewrite [previous_scale_derivative]
    simp only [-eq_self, -iff_self, ite_eq_right (by decide : (0 : Fin 2) ≠ 1),
      ite_eq_left (show (1 : Fin 2) = 1 from rfl)]
    ring1
  · change ((RationalFunction.div previousNumerator previousScale).derivative 0).eval
      (Point.environment point) = _
    rewrite [RationalFunction.derivative_eval_div _ _ _ _ (previous_domains point).2 (previous_domains point).1
      ((previous_scale point).trans_ne nonzero), previous_numerator_derivative, previous_scale_derivative,
      previous_numerator, previous_scale]
    simp only [-eq_self, -iff_self, ite_eq_left (show (0 : Fin 2) = 0 from rfl),
      ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
    apply congrArg (fun value : Rational => value /
      ((1 - point.x + point.x * point.y) * (1 - point.x + point.x * point.y)))
    ring1
  · change ((RationalFunction.div previousNumerator previousScale).derivative 1).eval
      (Point.environment point) = _
    rewrite [RationalFunction.derivative_eval_div _ _ _ _ (previous_domains point).2 (previous_domains point).1
      ((previous_scale point).trans_ne nonzero), previous_numerator_derivative, previous_scale_derivative,
      previous_numerator, previous_scale]
    simp only [-eq_self, -iff_self, ite_eq_right (by decide : (0 : Fin 2) ≠ 1),
      ite_eq_left (show (1 : Fin 2) = 1 from rfl)]
    apply congrArg (fun value : Rational => value /
      ((1 - point.x + point.x * point.y) * (1 - point.x + point.x * point.y)))
    ring1

/-- The ordered second partial of the next mass retains both coordinate-product occurrences. -/
private theorem next_scale_second (point : Point Rational) (outer inner : Fin 2) :
    ((nextScale.derivative inner).derivative outer).eval (Point.environment point) =
      -((if (0 : Fin 2) = inner then 1 else 0) * (if (1 : Fin 2) = outer then 1 else 0) +
        (if (0 : Fin 2) = outer then 1 else 0) * (if (1 : Fin 2) = inner then 1 else 0)) := by
  have product := RationalFunction.defined_mul _ _ _ (coordinate_defined point 0) (coordinate_defined point 1)
  dsimp only [nextScale]
  rewrite [RationalFunction.derivative_eval_second_sub _ _ _ _ _
    (RationalFunction.defined_constant _ 1) product,
    RationalFunction.derivative_eval_second_constant,
    RationalFunction.derivative_eval_second_mul _ _ _ _ _ (coordinate_defined point 0) (coordinate_defined point 1),
    RationalFunction.derivative_eval_second_coordinate, RationalFunction.derivative_eval_second_coordinate,
    RationalFunction.derivative_eval_coordinate, RationalFunction.derivative_eval_coordinate,
    RationalFunction.derivative_eval_coordinate, RationalFunction.derivative_eval_coordinate]
  ring1

/-- The ordered second partial of the next numerator has the same two signed product occurrences. -/
private theorem next_numerator_second (point : Point Rational) (outer inner : Fin 2) :
    ((nextNumerator.derivative inner).derivative outer).eval (Point.environment point) =
      -((if (0 : Fin 2) = inner then 1 else 0) * (if (1 : Fin 2) = outer then 1 else 0) +
        (if (0 : Fin 2) = outer then 1 else 0) * (if (1 : Fin 2) = inner then 1 else 0)) := by
  have unit := RationalFunction.defined_constant (Point.environment point) 1
  have complement := RationalFunction.defined_sub _ _ _ unit (coordinate_defined point 1)
  dsimp only [nextNumerator]
  rewrite [RationalFunction.derivative_eval_second_mul _ _ _ _ _ (coordinate_defined point 0) complement,
    RationalFunction.derivative_eval_second_coordinate,
    RationalFunction.derivative_eval_second_sub _ _ _ _ _ unit (coordinate_defined point 1),
    RationalFunction.derivative_eval_second_constant, RationalFunction.derivative_eval_second_coordinate,
    RationalFunction.derivative_eval_sub _ _ _ _ unit (coordinate_defined point 1),
    RationalFunction.derivative_eval_sub _ _ _ _ unit (coordinate_defined point 1),
    RationalFunction.derivative_eval_constant, RationalFunction.derivative_eval_constant,
    RationalFunction.derivative_eval_coordinate, RationalFunction.derivative_eval_coordinate,
    RationalFunction.derivative_eval_coordinate, RationalFunction.derivative_eval_coordinate]
  ring1

/-- The original previous numerator has zero actual second partial in both ordered directions. -/
private theorem previous_numerator_second (point : Point Rational) (outer inner : Fin 2) :
    ((previousNumerator.derivative inner).derivative outer).eval (Point.environment point) = 0 := by
  dsimp only [previousNumerator]
  rewrite [RationalFunction.derivative_eval_second_sub _ _ _ _ _
    (RationalFunction.defined_constant _ 1) (coordinate_defined point 0),
    RationalFunction.derivative_eval_second_constant, RationalFunction.derivative_eval_second_coordinate]
  ring1

/-- The previous remaining mass has the two actual positive mixed coordinate partials. -/
private theorem previous_scale_second (point : Point Rational) (outer inner : Fin 2) :
    ((previousScale.derivative inner).derivative outer).eval (Point.environment point) =
      (if (0 : Fin 2) = inner then 1 else 0) * (if (1 : Fin 2) = outer then 1 else 0) +
        (if (0 : Fin 2) = outer then 1 else 0) * (if (1 : Fin 2) = inner then 1 else 0) := by
  have product := RationalFunction.defined_mul _ _ _ (coordinate_defined point 0) (coordinate_defined point 1)
  dsimp only [previousScale]
  rewrite [RationalFunction.derivative_eval_second_add _ _ _ _ _ (previous_domains point).2 product,
    previous_numerator_second,
    RationalFunction.derivative_eval_second_mul _ _ _ _ _ (coordinate_defined point 0) (coordinate_defined point 1),
    RationalFunction.derivative_eval_second_coordinate, RationalFunction.derivative_eval_second_coordinate,
    RationalFunction.derivative_eval_coordinate, RationalFunction.derivative_eval_coordinate,
    RationalFunction.derivative_eval_coordinate, RationalFunction.derivative_eval_coordinate]
  ring1

/-- The genuine second quotient rule combines over its original nonzero cubic denominator. -/
private theorem quotient_second (n nx ny nxy q qx qy qxy : Rational) (nonzero : q ≠ 0) :
    nxy * q⁻¹ + ny * (-qx / (q * q)) +
      (nx * (-qy / (q * q)) + n * ((qx * qy + qy * qx - q * qxy) / (q * q * q))) =
        (nxy * (q * q) - ny * qx * q - nx * qy * q + n * (qx * qy + qy * qx - q * qxy)) /
          (q * q * q) := by
  have square := Fraction.Field.mul_ne_zero_direct nonzero nonzero
  have cube := Fraction.Field.mul_ne_zero_direct square nonzero
  apply Fraction.Field.mul_right_cancel_of_ne cube
  calc
    _ = nxy * (q⁻¹ * q) * (q * q) + ny * ((-qx / (q * q)) * (q * q)) * q +
        (nx * ((-qy / (q * q)) * (q * q)) * q +
          n * (((qx * qy + qy * qx - q * qxy) / (q * q * q)) * (q * q * q))) := by ring1
    _ = nxy * (q * q) - ny * qx * q - nx * qy * q + n * (qx * qy + qy * qx - q * qxy) := by
      rewrite [Fraction.Field.inv_mul_cancel q nonzero,
        Fraction.Field.div_mul_cancel_of_ne _ _ square, Fraction.Field.div_mul_cancel_of_ne _ _ square,
        Fraction.Field.div_mul_cancel_of_ne _ _ cube]
      ring1
    _ = _ := (Fraction.Field.div_mul_cancel_of_ne _ _ cube).symm

/-- Every supplied next-overlap second-derivative bank reads the genuine ordered quotient partials.

The two displayed matrices differentiate the same retained first bank in
the radial and chord directions. Their common cubic denominator is justified
by the original remaining-mass domain, including the mixed partials.
-/
theorem next_jacobian_derivative (expressions : RationalMap.Expressions next) (point : Point Rational)
    (nonzero : 1 - point.x * point.y ≠ 0) (direction : Fin 2) :
    Matrix.RationalFunctions.eval (Point.environment point) (expressions.jacobianDerivatives.get direction) =
      let mass := 1 - point.x * point.y
      if direction = 0 then
        ⟨0, -1, (2 * point.y * (1 - point.y)) / (mass * mass * mass),
          (2 * point.x - 1 - point.x * point.y) / (mass * mass * mass)⟩
      else
        ⟨-1, 0, (2 * point.x - 1 - point.x * point.y) / (mass * mass * mass),
          (2 * point.x * point.x * (point.x - 1)) / (mass * mass * mass)⟩ := by
  have positions : ∀ index : Fin 2, index = 0 ∨ index = 1 := by decide
  rcases positions direction with rfl | rfl
  all_goals
    simp only [-eq_self, -iff_self, ite_eq_left (show (0 : Fin 2) = 0 from rfl),
      ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
    rewrite [expressions.jacobianDerivatives_eq]
    apply Matrix.ext
  all_goals
    change (((expressions.second.get _).get _).get _).eval (Point.environment point) = _
    rewrite [expressions.second_original]
    first | rewrite [Point.environment_zero] | rewrite [Point.environment_one]
  · change ((nextScale.derivative 0).derivative 0).eval (Point.environment point) = _
    rewrite [next_scale_second]
    simp only [-eq_self, -iff_self, ite_eq_left (show (0 : Fin 2) = 0 from rfl),
      ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
    ring1
  · change ((nextScale.derivative 1).derivative 0).eval (Point.environment point) = _
    rewrite [next_scale_second]
    simp only [-eq_self, -iff_self, ite_eq_left (show (0 : Fin 2) = 0 from rfl),
      ite_eq_left (show (1 : Fin 2) = 1 from rfl), ite_eq_right (by decide : (0 : Fin 2) ≠ 1),
      ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
    ring1
  · change (((RationalFunction.div nextNumerator nextScale).derivative 0).derivative 0).eval
      (Point.environment point) = _
    rewrite [RationalFunction.derivative_eval_second_div _ _ _ _ _ (next_domains point).2
      (next_domains point).1 ((next_scale point).trans_ne nonzero),
      next_numerator_second, next_scale_second]
    repeat rewrite [next_numerator_derivative]
    repeat rewrite [next_scale_derivative]
    rewrite [next_numerator, next_scale]
    simp only [-eq_self, -iff_self, ite_eq_left (show (0 : Fin 2) = 0 from rfl),
      ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
    rewrite [quotient_second _ _ _ _ _ _ _ _ nonzero]
    apply congrArg (fun value : Rational => value /
      ((1 - point.x * point.y) * (1 - point.x * point.y) * (1 - point.x * point.y)))
    ring1

  · change (((RationalFunction.div nextNumerator nextScale).derivative 1).derivative 0).eval
      (Point.environment point) = _
    rewrite [RationalFunction.derivative_eval_second_div _ _ _ _ _ (next_domains point).2
      (next_domains point).1 ((next_scale point).trans_ne nonzero),
      next_numerator_second, next_scale_second]
    repeat rewrite [next_numerator_derivative]
    repeat rewrite [next_scale_derivative]
    rewrite [next_numerator, next_scale]
    simp only [-eq_self, -iff_self, ite_eq_left (show (0 : Fin 2) = 0 from rfl),
      ite_eq_left (show (1 : Fin 2) = 1 from rfl), ite_eq_right (by decide : (0 : Fin 2) ≠ 1),
      ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
    rewrite [quotient_second _ _ _ _ _ _ _ _ nonzero]
    apply congrArg (fun value : Rational => value /
      ((1 - point.x * point.y) * (1 - point.x * point.y) * (1 - point.x * point.y)))
    ring1

  · change ((nextScale.derivative 0).derivative 1).eval (Point.environment point) = _
    rewrite [next_scale_second]
    simp only [-eq_self, -iff_self, ite_eq_left (show (0 : Fin 2) = 0 from rfl),
      ite_eq_left (show (1 : Fin 2) = 1 from rfl), ite_eq_right (by decide : (0 : Fin 2) ≠ 1),
      ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
    ring1
  · change ((nextScale.derivative 1).derivative 1).eval (Point.environment point) = _
    rewrite [next_scale_second]
    simp only [-eq_self, -iff_self, ite_eq_left (show (1 : Fin 2) = 1 from rfl),
      ite_eq_right (by decide : (0 : Fin 2) ≠ 1)]
    ring1
  · change (((RationalFunction.div nextNumerator nextScale).derivative 0).derivative 1).eval
      (Point.environment point) = _
    rewrite [RationalFunction.derivative_eval_second_div _ _ _ _ _ (next_domains point).2
      (next_domains point).1 ((next_scale point).trans_ne nonzero),
      next_numerator_second, next_scale_second]
    repeat rewrite [next_numerator_derivative]
    repeat rewrite [next_scale_derivative]
    rewrite [next_numerator, next_scale]
    simp only [-eq_self, -iff_self, ite_eq_left (show (0 : Fin 2) = 0 from rfl),
      ite_eq_left (show (1 : Fin 2) = 1 from rfl), ite_eq_right (by decide : (0 : Fin 2) ≠ 1),
      ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
    rewrite [quotient_second _ _ _ _ _ _ _ _ nonzero]
    apply congrArg (fun value : Rational => value /
      ((1 - point.x * point.y) * (1 - point.x * point.y) * (1 - point.x * point.y)))
    ring1

  · change (((RationalFunction.div nextNumerator nextScale).derivative 1).derivative 1).eval
      (Point.environment point) = _
    rewrite [RationalFunction.derivative_eval_second_div _ _ _ _ _ (next_domains point).2
      (next_domains point).1 ((next_scale point).trans_ne nonzero),
      next_numerator_second, next_scale_second]
    repeat rewrite [next_numerator_derivative]
    repeat rewrite [next_scale_derivative]
    rewrite [next_numerator, next_scale]
    simp only [-eq_self, -iff_self, ite_eq_left (show (1 : Fin 2) = 1 from rfl),
      ite_eq_right (by decide : (0 : Fin 2) ≠ 1)]
    rewrite [quotient_second _ _ _ _ _ _ _ _ nonzero]
    apply congrArg (fun value : Rational => value /
      ((1 - point.x * point.y) * (1 - point.x * point.y) * (1 - point.x * point.y)))
    ring1

/-- Every supplied previous-overlap second-derivative bank reads its original ordered quotient partials.

The same omitted-barycentric numerator and remaining-mass denominator
derive both directional matrices. No inverse-Jacobian admission or
pointwise-to-derivative inference is assumed.
-/
theorem previous_jacobian_derivative (expressions : RationalMap.Expressions previous) (point : Point Rational)
    (nonzero : 1 - point.x + point.x * point.y ≠ 0) (direction : Fin 2) :
    Matrix.RationalFunctions.eval (Point.environment point) (expressions.jacobianDerivatives.get direction) =
      let mass := 1 - point.x + point.x * point.y
      if direction = 0 then
        ⟨0, 1, (2 * point.y * (point.y - 1)) / (mass * mass * mass),
          (point.x - 1 + point.x * point.y) / (mass * mass * mass)⟩
      else
        ⟨1, 0, (point.x - 1 + point.x * point.y) / (mass * mass * mass),
          (-2 * point.x * point.x * (point.x - 1)) / (mass * mass * mass)⟩ := by
  have positions : ∀ index : Fin 2, index = 0 ∨ index = 1 := by decide
  rcases positions direction with rfl | rfl
  all_goals
    simp only [-eq_self, -iff_self, ite_eq_left (show (0 : Fin 2) = 0 from rfl),
      ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
    rewrite [expressions.jacobianDerivatives_eq]
    apply Matrix.ext
  all_goals
    change (((expressions.second.get _).get _).get _).eval (Point.environment point) = _
    rewrite [expressions.second_original]
    first | rewrite [Point.environment_zero] | rewrite [Point.environment_one]
  · change ((previousScale.derivative 0).derivative 0).eval (Point.environment point) = _
    rewrite [previous_scale_second]
    simp only [-eq_self, -iff_self, ite_eq_left (show (0 : Fin 2) = 0 from rfl),
      ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
    ring1
  · change ((previousScale.derivative 1).derivative 0).eval (Point.environment point) = _
    rewrite [previous_scale_second]
    simp only [-eq_self, -iff_self, ite_eq_left (show (0 : Fin 2) = 0 from rfl),
      ite_eq_left (show (1 : Fin 2) = 1 from rfl), ite_eq_right (by decide : (0 : Fin 2) ≠ 1),
      ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
    ring1
  · change (((RationalFunction.div previousNumerator previousScale).derivative 0).derivative 0).eval
      (Point.environment point) = _
    rewrite [RationalFunction.derivative_eval_second_div _ _ _ _ _ (previous_domains point).2
      (previous_domains point).1 ((previous_scale point).trans_ne nonzero),
      previous_numerator_second, previous_scale_second]
    repeat rewrite [previous_numerator_derivative]
    repeat rewrite [previous_scale_derivative]
    rewrite [previous_numerator, previous_scale]
    simp only [-eq_self, -iff_self, ite_eq_left (show (0 : Fin 2) = 0 from rfl),
      ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
    rewrite [quotient_second _ _ _ _ _ _ _ _ nonzero]
    apply congrArg (fun value : Rational => value /
      ((1 - point.x + point.x * point.y) * (1 - point.x + point.x * point.y) *
        (1 - point.x + point.x * point.y)))
    ring1

  · change (((RationalFunction.div previousNumerator previousScale).derivative 1).derivative 0).eval
      (Point.environment point) = _
    rewrite [RationalFunction.derivative_eval_second_div _ _ _ _ _ (previous_domains point).2
      (previous_domains point).1 ((previous_scale point).trans_ne nonzero),
      previous_numerator_second, previous_scale_second]
    repeat rewrite [previous_numerator_derivative]
    repeat rewrite [previous_scale_derivative]
    rewrite [previous_numerator, previous_scale]
    simp only [-eq_self, -iff_self, ite_eq_left (show (0 : Fin 2) = 0 from rfl),
      ite_eq_left (show (1 : Fin 2) = 1 from rfl), ite_eq_right (by decide : (0 : Fin 2) ≠ 1),
      ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
    rewrite [quotient_second _ _ _ _ _ _ _ _ nonzero]
    apply congrArg (fun value : Rational => value /
      ((1 - point.x + point.x * point.y) * (1 - point.x + point.x * point.y) *
        (1 - point.x + point.x * point.y)))
    ring1

  · change ((previousScale.derivative 0).derivative 1).eval (Point.environment point) = _
    rewrite [previous_scale_second]
    simp only [-eq_self, -iff_self, ite_eq_left (show (0 : Fin 2) = 0 from rfl),
      ite_eq_left (show (1 : Fin 2) = 1 from rfl), ite_eq_right (by decide : (0 : Fin 2) ≠ 1),
      ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
    ring1
  · change ((previousScale.derivative 1).derivative 1).eval (Point.environment point) = _
    rewrite [previous_scale_second]
    simp only [-eq_self, -iff_self, ite_eq_left (show (1 : Fin 2) = 1 from rfl),
      ite_eq_right (by decide : (0 : Fin 2) ≠ 1)]
    ring1
  · change (((RationalFunction.div previousNumerator previousScale).derivative 0).derivative 1).eval
      (Point.environment point) = _
    rewrite [RationalFunction.derivative_eval_second_div _ _ _ _ _ (previous_domains point).2
      (previous_domains point).1 ((previous_scale point).trans_ne nonzero),
      previous_numerator_second, previous_scale_second]
    repeat rewrite [previous_numerator_derivative]
    repeat rewrite [previous_scale_derivative]
    rewrite [previous_numerator, previous_scale]
    simp only [-eq_self, -iff_self, ite_eq_left (show (0 : Fin 2) = 0 from rfl),
      ite_eq_left (show (1 : Fin 2) = 1 from rfl), ite_eq_right (by decide : (0 : Fin 2) ≠ 1),
      ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
    rewrite [quotient_second _ _ _ _ _ _ _ _ nonzero]
    apply congrArg (fun value : Rational => value /
      ((1 - point.x + point.x * point.y) * (1 - point.x + point.x * point.y) *
        (1 - point.x + point.x * point.y)))
    ring1

  · change (((RationalFunction.div previousNumerator previousScale).derivative 1).derivative 1).eval
      (Point.environment point) = _
    rewrite [RationalFunction.derivative_eval_second_div _ _ _ _ _ (previous_domains point).2
      (previous_domains point).1 ((previous_scale point).trans_ne nonzero),
      previous_numerator_second, previous_scale_second]
    repeat rewrite [previous_numerator_derivative]
    repeat rewrite [previous_scale_derivative]
    rewrite [previous_numerator, previous_scale]
    simp only [-eq_self, -iff_self, ite_eq_left (show (1 : Fin 2) = 1 from rfl),
      ite_eq_right (by decide : (0 : Fin 2) ≠ 1)]
    rewrite [quotient_second _ _ _ _ _ _ _ _ nonzero]
    apply congrArg (fun value : Rational => value /
      ((1 - point.x + point.x * point.y) * (1 - point.x + point.x * point.y) *
        (1 - point.x + point.x * point.y)))
    ring1

/-- A displayed second-row quotient factors its actual determinant by the same nonzero mass. -/
private theorem divided_row (a b c d mass scale : Rational) (nonzero : mass ≠ 0)
    (numerator : a * d - b * c = scale * mass) :
    a * (d / (mass * mass)) - b * (c / (mass * mass)) = scale / mass := by
  have square := Fraction.Field.mul_ne_zero_direct nonzero nonzero
  apply Fraction.Field.mul_right_cancel_of_ne square
  calc
    _ = ((d / (mass * mass)) * (mass * mass)) * a -
        ((c / (mass * mass)) * (mass * mass)) * b := by ring1
    _ = a * d - b * c := by
      rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ square,
        Fraction.Field.div_mul_cancel_of_ne _ _ square]
      ring1
    _ = scale * mass := numerator
    _ = (scale / mass) * (mass * mass) := by
      rewrite [← Fraction.mul_assoc, Fraction.Field.div_mul_cancel_of_ne _ _ nonzero]
      rfl

/-- The next overlap's retained formal determinant is the original radial scale divided by its remaining mass. -/
theorem next_determinant (expressions : RationalMap.Expressions next) (point : Point Rational)
    (nonzero : 1 - point.x * point.y ≠ 0) :
    expressions.determinant.eval (Point.environment point) = point.x / (1 - point.x * point.y) := by
  rewrite [expressions.determinant_eval point (next_defined point nonzero), next_jacobian expressions point nonzero]
  change (-point.y) * (point.x * (point.x - 1) /
    ((1 - point.x * point.y) * (1 - point.x * point.y))) -
      (-point.x) * ((1 - point.y) / ((1 - point.x * point.y) * (1 - point.x * point.y))) = _
  exact divided_row _ _ _ _ _ _ nonzero (by ring1)

/-- The previous overlap's retained formal determinant uses its same actual radial scale ratio. -/
theorem previous_determinant (expressions : RationalMap.Expressions previous) (point : Point Rational)
    (nonzero : 1 - point.x + point.x * point.y ≠ 0) :
    expressions.determinant.eval (Point.environment point) = point.x / (1 - point.x + point.x * point.y) := by
  rewrite [expressions.determinant_eval point (previous_defined point nonzero),
    previous_jacobian expressions point nonzero]
  change (point.y - 1) * (point.x * (point.x - 1) /
    ((1 - point.x + point.x * point.y) * (1 - point.x + point.x * point.y))) -
      point.x * (-point.y / ((1 - point.x + point.x * point.y) * (1 - point.x + point.x * point.y))) = _
  exact divided_row _ _ _ _ _ _ nonzero (by ring1)

/-- A nonzero actual scale ratio admits the supplied next-overlap inverse-Jacobian cache. -/
theorem next_admitted (expressions : RationalMap.Expressions next) (point : Point Rational)
    (scaleNonzero : point.x ≠ 0) (massNonzero : 1 - point.x * point.y ≠ 0) :
    expressions.Admitted point := by
  refine ⟨next_defined point massNonzero, ?_⟩
  rewrite [next_determinant expressions point massNonzero]
  intro zero
  have multiplied := congrArg (fun value : Rational => value * (1 - point.x * point.y)) zero
  exact scaleNonzero ((Fraction.Field.div_mul_cancel_of_ne _ _ massNonzero).symm.trans
    (multiplied.trans (Fraction.Field.zero_mul_direct _)))

/-- A nonzero actual scale ratio admits the supplied previous-overlap inverse-Jacobian cache. -/
theorem previous_admitted (expressions : RationalMap.Expressions previous) (point : Point Rational)
    (scaleNonzero : point.x ≠ 0) (massNonzero : 1 - point.x + point.x * point.y ≠ 0) :
    expressions.Admitted point := by
  refine ⟨previous_defined point massNonzero, ?_⟩
  rewrite [previous_determinant expressions point massNonzero]
  intro zero
  have multiplied := congrArg (fun value : Rational => value * (1 - point.x + point.x * point.y)) zero
  exact scaleNonzero ((Fraction.Field.div_mul_cancel_of_ne _ _ massNonzero).symm.trans
    (multiplied.trans (Fraction.Field.zero_mul_direct _)))

/-- The next overlap excludes the original terminal square corner from its actual denominator domain. -/
theorem next_corner_excluded : ¬ next.Defined ⟨1, 1⟩ := by
  intro actual
  exact actual.2 (by decide)

/-- The previous overlap excludes the original initial square corner from its actual denominator domain. -/
theorem previous_corner_excluded : ¬ previous.Defined ⟨1, 0⟩ := by
  intro actual
  exact actual.2 (by decide)

/-- The supplied next-overlap Jacobian composes with the same original radial Jacobian.

The actual nonzero remaining-mass domain justifies the finite quotient
cancellations. Both supplied formal expression banks remain operands.
-/
theorem next_radial_jacobian (expressions : RationalMap.Expressions next)
    (radial : RationalMap.Expressions Radial.map) (point : Point Rational)
    (nonzero : 1 - point.x * point.y ≠ 0) :
    Matrix.mul
        (Matrix.RationalFunctions.eval (Point.environment (next.eval point)) radial.jacobian)
        (Matrix.RationalFunctions.eval (Point.environment point) expressions.jacobian) =
      Matrix.mul (⟨-1, -1, 1, 0⟩ : Matrix Rational)
        (Matrix.RationalFunctions.eval (Point.environment point) radial.jacobian) := by
  have jacobian := next_jacobian expressions point nonzero
  rewrite [next_eval point nonzero, jacobian]
  repeat rewrite [Radial.jacobian]
  let radius := point.x
  let time := point.y
  let mass : Rational := 1 - radius * time
  let inverse := mass⁻¹
  have cancel : mass * inverse = 1 := Fraction.Field.mul_inv_cancel mass nonzero
  apply Matrix.ext
  · dsimp only [Matrix.mul]
    simp only [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.inv_mul_direct]
    calc
      _ = (-1) + (mass * inverse - 1) *
          (time * inverse + time - inverse - 1) := by ring1
      _ = (-1) := by rewrite [cancel]; ring1
      _ = _ := by ring1
  · dsimp only [Matrix.mul]
    simp only [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.inv_mul_direct]
    calc
      _ = (0) + (mass * inverse - 1) *
          (-radius * radius * inverse + radius * inverse + radius) := by ring1
      _ = (0) := by rewrite [cancel]; ring1
      _ = _ := by ring1
  · dsimp only [Matrix.mul]
    simp only [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.inv_mul_direct]
    calc
      _ = (-time + 1) + (mass * inverse - 1) *
          (-time * inverse - time + inverse + 1) := by ring1
      _ = (-time + 1) := by rewrite [cancel]; ring1
      _ = _ := by ring1
  · dsimp only [Matrix.mul]
    simp only [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.inv_mul_direct]
    calc
      _ = (-radius) + (mass * inverse - 1) *
          (radius * radius * inverse - radius * inverse - radius) := by ring1
      _ = (-radius) := by rewrite [cancel]; ring1
      _ = _ := by ring1

/-- Genuine supplied next-overlap second jets satisfy the original radial product variation.

All first and second banks retain their actual map indices. The finite
quotient identities use the same nonzero remaining mass; no pointwise image
equation is differentiated and no new derivative bank is constructed.
-/
theorem next_radial_variation (expressions : RationalMap.Expressions next)
    (radial : RationalMap.Expressions Radial.map) (point : Point Rational)
    (nonzero : 1 - point.x * point.y ≠ 0) (direction : Fin 2) :
    Matrix.add
        (Matrix.mul
          (Matrix.add
            (Matrix.scalarScale
              (((expressions.first.get direction).get 0).eval (Point.environment point))
              (Matrix.RationalFunctions.eval (Point.environment (next.eval point))
                (radial.jacobianDerivatives.get 0)))
            (Matrix.scalarScale
              (((expressions.first.get direction).get 1).eval (Point.environment point))
              (Matrix.RationalFunctions.eval (Point.environment (next.eval point))
                (radial.jacobianDerivatives.get 1))))
          (Matrix.RationalFunctions.eval (Point.environment point) expressions.jacobian))
        (Matrix.mul
          (Matrix.RationalFunctions.eval (Point.environment (next.eval point))
            radial.jacobian)
          (Matrix.RationalFunctions.eval (Point.environment point)
            (expressions.jacobianDerivatives.get direction))) =
      Matrix.mul (⟨-1, -1, 1, 0⟩ : Matrix Rational)
        (Matrix.RationalFunctions.eval (Point.environment point)
          (radial.jacobianDerivatives.get direction)) := by
  have directions : direction = 0 ∨ direction = 1 :=
    (by decide : ∀ d : Fin 2, d = 0 ∨ d = 1) direction
  rcases directions with rfl | rfl
  · have jacobian := next_jacobian expressions point nonzero
    have variation := next_jacobian_derivative expressions point nonzero 0
    have evaluated := next_eval point nonzero
    let radius := point.x
    let time := point.y
    let mass : Rational := 1 - radius * time
    let inverse := mass⁻¹
    have cancel : mass * inverse = 1 := Fraction.Field.mul_inv_cancel mass nonzero
    have first := jacobian
    rewrite [expressions.jacobian_eq] at first
    have aa := congrArg Matrix.a first
    change ((expressions.first.get 0).get 0).eval
      (Point.environment point) = -time at aa
    have ac := congrArg Matrix.c first
    change ((expressions.first.get 0).get 1).eval
      (Point.environment point) = (1 - time) / (mass * mass) at ac
    rewrite [evaluated, jacobian, variation, aa, ac]
    repeat rewrite [Radial.jacobian]
    repeat rewrite [Radial.jacobianDerivative]
    simp only [-eq_self, -iff_self, ite_eq_left (show (0 : Fin 2) = 0 from rfl),
      ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
    apply Matrix.ext
    · dsimp only [Matrix.mul, Matrix.add, Matrix.scalarScale]
      simp only [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.inv_mul_direct]
      calc
        _ = (0) + (mass * inverse - 1) *
            (2 * time * time * inverse * inverse - 2 * time * inverse * inverse) := by ring1
        _ = (0) := by rewrite [cancel]; ring1
        _ = _ := by ring1
    · dsimp only [Matrix.mul, Matrix.add, Matrix.scalarScale]
      simp only [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.inv_mul_direct]
      calc
        _ = (0) + (mass * inverse - 1) *
            (radius * time * inverse * inverse - 2 * radius * inverse * inverse - radius * inverse +
            inverse * inverse + inverse + 1) := by ring1
        _ = (0) := by rewrite [cancel]; ring1
        _ = _ := by ring1
    · dsimp only [Matrix.mul, Matrix.add, Matrix.scalarScale]
      simp only [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.inv_mul_direct]
      calc
        _ = (0) + (mass * inverse - 1) *
            (-2 * time * time * inverse * inverse + 2 * time * inverse * inverse) := by ring1
        _ = (0) := by rewrite [cancel]; ring1
        _ = _ := by ring1
    · dsimp only [Matrix.mul, Matrix.add, Matrix.scalarScale]
      simp only [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.inv_mul_direct]
      calc
        _ = (-1) + (mass * inverse - 1) *
            (-radius * time * inverse * inverse + 2 * radius * inverse * inverse + radius * inverse -
            inverse * inverse - inverse - 1) := by ring1
        _ = (-1) := by rewrite [cancel]; ring1
        _ = _ := by ring1
  · have jacobian := next_jacobian expressions point nonzero
    have variation := next_jacobian_derivative expressions point nonzero 1
    have evaluated := next_eval point nonzero
    let radius := point.x
    let time := point.y
    let mass : Rational := 1 - radius * time
    let inverse := mass⁻¹
    have cancel : mass * inverse = 1 := Fraction.Field.mul_inv_cancel mass nonzero
    have first := jacobian
    rewrite [expressions.jacobian_eq] at first
    have ab := congrArg Matrix.b first
    change ((expressions.first.get 1).get 0).eval
      (Point.environment point) = -radius at ab
    have ad := congrArg Matrix.d first
    change ((expressions.first.get 1).get 1).eval
      (Point.environment point) = radius * (radius - 1) / (mass * mass) at ad
    rewrite [evaluated, jacobian, variation, ab, ad]
    repeat rewrite [Radial.jacobian]
    repeat rewrite [Radial.jacobianDerivative]
    simp only [-eq_self, -iff_self, ite_eq_left (show (0 : Fin 2) = 0 from rfl),
      ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
    apply Matrix.ext
    · dsimp only [Matrix.mul, Matrix.add, Matrix.scalarScale]
      simp only [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.inv_mul_direct]
      calc
        _ = (0) + (mass * inverse - 1) *
            (radius * time * inverse * inverse - 2 * radius * inverse * inverse - radius * inverse +
            inverse * inverse + inverse + 1) := by ring1
        _ = (0) := by rewrite [cancel]; ring1
        _ = _ := by ring1
    · dsimp only [Matrix.mul, Matrix.add, Matrix.scalarScale]
      simp only [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.inv_mul_direct]
      calc
        _ = (0) + (mass * inverse - 1) *
            (-2 * radius * radius * radius * inverse * inverse + 2 * radius * radius * inverse * inverse) := by ring1
        _ = (0) := by rewrite [cancel]; ring1
        _ = _ := by ring1
    · dsimp only [Matrix.mul, Matrix.add, Matrix.scalarScale]
      simp only [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.inv_mul_direct]
      calc
        _ = (-1) + (mass * inverse - 1) *
            (-radius * time * inverse * inverse + 2 * radius * inverse * inverse + radius * inverse -
            inverse * inverse - inverse - 1) := by ring1
        _ = (-1) := by rewrite [cancel]; ring1
        _ = _ := by ring1
    · dsimp only [Matrix.mul, Matrix.add, Matrix.scalarScale]
      simp only [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.inv_mul_direct]
      calc
        _ = (0) + (mass * inverse - 1) *
            (2 * radius * radius * radius * inverse * inverse - 2 * radius * radius * inverse * inverse) := by ring1
        _ = (0) := by rewrite [cancel]; ring1
        _ = _ := by ring1

/-- The supplied previous-overlap Jacobian composes with the same original radial Jacobian.

The actual nonzero remaining-mass domain justifies the finite quotient
cancellations. Both supplied formal expression banks remain operands.
-/
theorem previous_radial_jacobian (expressions : RationalMap.Expressions previous)
    (radial : RationalMap.Expressions Radial.map) (point : Point Rational)
    (nonzero : 1 - point.x + point.x * point.y ≠ 0) :
    Matrix.mul
        (Matrix.RationalFunctions.eval (Point.environment (previous.eval point)) radial.jacobian)
        (Matrix.RationalFunctions.eval (Point.environment point) expressions.jacobian) =
      Matrix.mul (⟨0, 1, -1, -1⟩ : Matrix Rational)
        (Matrix.RationalFunctions.eval (Point.environment point) radial.jacobian) := by
  have jacobian := previous_jacobian expressions point nonzero
  rewrite [previous_eval point nonzero, jacobian]
  repeat rewrite [Radial.jacobian]
  let radius := point.x
  let time := point.y
  let mass : Rational := 1 - radius + radius * time
  let inverse := mass⁻¹
  have cancel : mass * inverse = 1 := Fraction.Field.mul_inv_cancel mass nonzero
  apply Matrix.ext
  · dsimp only [Matrix.mul]
    simp only [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.inv_mul_direct]
    calc
      _ = (time) + (mass * inverse - 1) *
          (time * inverse + 1) := by ring1
      _ = (time) := by rewrite [cancel]; ring1
      _ = _ := by ring1
  · dsimp only [Matrix.mul]
    simp only [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.inv_mul_direct]
    calc
      _ = (radius) + (mass * inverse - 1) *
          (-radius * radius * inverse + radius * inverse) := by ring1
      _ = (radius) := by rewrite [cancel]; ring1
      _ = _ := by ring1
  · dsimp only [Matrix.mul]
    simp only [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.inv_mul_direct]
    calc
      _ = (-1) + (mass * inverse - 1) *
          (-time * inverse - 1) := by ring1
      _ = (-1) := by rewrite [cancel]; ring1
      _ = _ := by ring1
  · dsimp only [Matrix.mul]
    simp only [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.inv_mul_direct]
    calc
      _ = (0) + (mass * inverse - 1) *
          (radius * radius * inverse - radius * inverse) := by ring1
      _ = (0) := by rewrite [cancel]; ring1
      _ = _ := by ring1

/-- Genuine supplied previous-overlap second jets satisfy the original radial product variation.

All first and second banks retain their actual map indices. The finite
quotient identities use the same nonzero remaining mass; no pointwise image
equation is differentiated and no new derivative bank is constructed.
-/
theorem previous_radial_variation (expressions : RationalMap.Expressions previous)
    (radial : RationalMap.Expressions Radial.map) (point : Point Rational)
    (nonzero : 1 - point.x + point.x * point.y ≠ 0) (direction : Fin 2) :
    Matrix.add
        (Matrix.mul
          (Matrix.add
            (Matrix.scalarScale
              (((expressions.first.get direction).get 0).eval (Point.environment point))
              (Matrix.RationalFunctions.eval (Point.environment (previous.eval point))
                (radial.jacobianDerivatives.get 0)))
            (Matrix.scalarScale
              (((expressions.first.get direction).get 1).eval (Point.environment point))
              (Matrix.RationalFunctions.eval (Point.environment (previous.eval point))
                (radial.jacobianDerivatives.get 1))))
          (Matrix.RationalFunctions.eval (Point.environment point) expressions.jacobian))
        (Matrix.mul
          (Matrix.RationalFunctions.eval (Point.environment (previous.eval point))
            radial.jacobian)
          (Matrix.RationalFunctions.eval (Point.environment point)
            (expressions.jacobianDerivatives.get direction))) =
      Matrix.mul (⟨0, 1, -1, -1⟩ : Matrix Rational)
        (Matrix.RationalFunctions.eval (Point.environment point)
          (radial.jacobianDerivatives.get direction)) := by
  have directions : direction = 0 ∨ direction = 1 :=
    (by decide : ∀ d : Fin 2, d = 0 ∨ d = 1) direction
  rcases directions with rfl | rfl
  · have jacobian := previous_jacobian expressions point nonzero
    have variation := previous_jacobian_derivative expressions point nonzero 0
    have evaluated := previous_eval point nonzero
    let radius := point.x
    let time := point.y
    let mass : Rational := 1 - radius + radius * time
    let inverse := mass⁻¹
    have cancel : mass * inverse = 1 := Fraction.Field.mul_inv_cancel mass nonzero
    have first := jacobian
    rewrite [expressions.jacobian_eq] at first
    have aa := congrArg Matrix.a first
    change ((expressions.first.get 0).get 0).eval
      (Point.environment point) = time - 1 at aa
    have ac := congrArg Matrix.c first
    change ((expressions.first.get 0).get 1).eval
      (Point.environment point) = -time / (mass * mass) at ac
    rewrite [evaluated, jacobian, variation, aa, ac]
    repeat rewrite [Radial.jacobian]
    repeat rewrite [Radial.jacobianDerivative]
    simp only [-eq_self, -iff_self, ite_eq_left (show (0 : Fin 2) = 0 from rfl),
      ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
    apply Matrix.ext
    · dsimp only [Matrix.mul, Matrix.add, Matrix.scalarScale]
      simp only [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.inv_mul_direct]
      calc
        _ = (0) + (mass * inverse - 1) *
            (-2 * time * time * inverse * inverse + 2 * time * inverse * inverse) := by ring1
        _ = (0) := by rewrite [cancel]; ring1
        _ = _ := by ring1
    · dsimp only [Matrix.mul, Matrix.add, Matrix.scalarScale]
      simp only [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.inv_mul_direct]
      calc
        _ = (1) + (mass * inverse - 1) *
            (-radius * time * inverse * inverse - radius * inverse * inverse - radius * inverse + inverse
            * inverse + inverse) := by ring1
        _ = (1) := by rewrite [cancel]; ring1
        _ = _ := by ring1
    · dsimp only [Matrix.mul, Matrix.add, Matrix.scalarScale]
      simp only [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.inv_mul_direct]
      calc
        _ = (0) + (mass * inverse - 1) *
            (2 * time * time * inverse * inverse - 2 * time * inverse * inverse) := by ring1
        _ = (0) := by rewrite [cancel]; ring1
        _ = _ := by ring1
    · dsimp only [Matrix.mul, Matrix.add, Matrix.scalarScale]
      simp only [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.inv_mul_direct]
      calc
        _ = (0) + (mass * inverse - 1) *
            (radius * time * inverse * inverse + radius * inverse * inverse + radius * inverse - inverse
            * inverse - inverse) := by ring1
        _ = (0) := by rewrite [cancel]; ring1
        _ = _ := by ring1
  · have jacobian := previous_jacobian expressions point nonzero
    have variation := previous_jacobian_derivative expressions point nonzero 1
    have evaluated := previous_eval point nonzero
    let radius := point.x
    let time := point.y
    let mass : Rational := 1 - radius + radius * time
    let inverse := mass⁻¹
    have cancel : mass * inverse = 1 := Fraction.Field.mul_inv_cancel mass nonzero
    have first := jacobian
    rewrite [expressions.jacobian_eq] at first
    have ab := congrArg Matrix.b first
    change ((expressions.first.get 1).get 0).eval
      (Point.environment point) = radius at ab
    have ad := congrArg Matrix.d first
    change ((expressions.first.get 1).get 1).eval
      (Point.environment point) = radius * (radius - 1) / (mass * mass) at ad
    rewrite [evaluated, jacobian, variation, ab, ad]
    repeat rewrite [Radial.jacobian]
    repeat rewrite [Radial.jacobianDerivative]
    simp only [-eq_self, -iff_self, ite_eq_left (show (0 : Fin 2) = 0 from rfl),
      ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
    apply Matrix.ext
    · dsimp only [Matrix.mul, Matrix.add, Matrix.scalarScale]
      simp only [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.inv_mul_direct]
      calc
        _ = (1) + (mass * inverse - 1) *
            (-radius * time * inverse * inverse - radius * inverse * inverse - radius * inverse + inverse
            * inverse + inverse) := by ring1
        _ = (1) := by rewrite [cancel]; ring1
        _ = _ := by ring1
    · dsimp only [Matrix.mul, Matrix.add, Matrix.scalarScale]
      simp only [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.inv_mul_direct]
      calc
        _ = (0) + (mass * inverse - 1) *
            (2 * radius * radius * radius * inverse * inverse - 2 * radius * radius * inverse * inverse) := by ring1
        _ = (0) := by rewrite [cancel]; ring1
        _ = _ := by ring1
    · dsimp only [Matrix.mul, Matrix.add, Matrix.scalarScale]
      simp only [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.inv_mul_direct]
      calc
        _ = (0) + (mass * inverse - 1) *
            (radius * time * inverse * inverse + radius * inverse * inverse + radius * inverse - inverse
            * inverse - inverse) := by ring1
        _ = (0) := by rewrite [cancel]; ring1
        _ = _ := by ring1
    · dsimp only [Matrix.mul, Matrix.add, Matrix.scalarScale]
      simp only [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.inv_mul_direct]
      calc
        _ = (0) + (mass * inverse - 1) *
            (-2 * radius * radius * radius * inverse * inverse + 2 * radius * radius * inverse * inverse) := by ring1
        _ = (0) := by rewrite [cancel]; ring1
        _ = _ := by ring1

end Purelib.Geometry.Triangles.Radial.Cyclic
