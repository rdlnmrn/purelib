module

public import Purelib.Geometry.Plane.Point.RationalMap
public import Purelib.Geometry.Plane.Point.Vector.Matrix
public import Purelib.Geometry.Triangles.Containment
public import Purelib.Geometry.Plane.Point.Affine
import Purelib.RationalFunctions.Multivariate.Differential
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring
import Purelib.Polynomial.Multivariate.Sparse.Ring

/-!
# Original rational affine coordinate maps

The original matrix and translation construct the two original rational
coordinate owners. Every supplied derivative bank reads that same matrix;
the computed original matrix inverse gives genuine inverse coordinates.
No replacement point or affine-map record is introduced.
-/

public section

namespace Purelib.Geometry.Plane.Point.RationalMap.Affine

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Point.Vector (transform displacement opposite)

/-- Construct the original rational coordinate map from its supplied matrix and translation.

Both coordinates retain the original rational constant and coordinate
expressions. Construction does not invert or replace the supplied matrix.
-/
@[expose] def ofMatrix (matrix : Matrix2 Rational) (offset : Point Rational) : RationalMap :=
  ⟨RationalFunction.add
      (RationalFunction.add (RationalFunction.mul (RationalFunction.constant matrix.a) (RationalFunction.coordinate 0))
        (RationalFunction.mul (RationalFunction.constant matrix.b) (RationalFunction.coordinate 1)))
      (RationalFunction.constant offset.x),
    RationalFunction.add
      (RationalFunction.add (RationalFunction.mul (RationalFunction.constant matrix.c) (RationalFunction.coordinate 0))
        (RationalFunction.mul (RationalFunction.constant matrix.d) (RationalFunction.coordinate 1)))
      (RationalFunction.constant offset.y)⟩

/-- The original scalar affine expression retains whole-plane denominator evidence. -/
private theorem coordinate_defined (first second constant : Rational) (point : Point Rational) :
    (RationalFunction.add
      (RationalFunction.add (RationalFunction.mul (RationalFunction.constant first) (RationalFunction.coordinate 0))
        (RationalFunction.mul (RationalFunction.constant second) (RationalFunction.coordinate 1)))
      (RationalFunction.constant constant)).Defined (Point.environment point) :=
  RationalFunction.defined_add _ _ _ (RationalFunction.defined_add _ _ _
    (RationalFunction.defined_mul _ _ _ (RationalFunction.defined_constant _ _)
      (RationalFunction.defined_ofPolynomial _ _))
    (RationalFunction.defined_mul _ _ _ (RationalFunction.defined_constant _ _)
      (RationalFunction.defined_ofPolynomial _ _)))
    (RationalFunction.defined_constant _ _)

/-- The same original affine coordinate expressions are defined on the entire rational plane. -/
theorem defined (matrix : Matrix2 Rational) (offset point : Point Rational) :
    (ofMatrix matrix offset).Defined point :=
  ⟨coordinate_defined _ _ _ point, coordinate_defined _ _ _ point⟩

/-- The original rational coordinate evaluation reads the supplied matrix action and translation. -/
theorem eval (matrix : Matrix2 Rational) (offset point : Point Rational) :
    (ofMatrix matrix offset).eval point =
      Point.Affine.translationPoint offset.x offset.y (transform matrix point) := by
  apply Point.ext
  all_goals
    dsimp only [RationalMap.eval, ofMatrix, Point.Affine.translationPoint, transform]
    rewrite [RationalFunction.eval_add, RationalFunction.eval_add,
      RationalFunction.eval_mul, RationalFunction.eval_mul,
      RationalFunction.eval_constant, RationalFunction.eval_constant, RationalFunction.eval_constant,
      RationalFunction.eval_coordinate, RationalFunction.eval_coordinate,
      Point.environment_zero, Point.environment_one]
    rfl
  all_goals exact RationalFunction.defined_ofPolynomial _ _

open Purelib.Geometry.Plane.Point.Affine (translationPoint affineCombination)
open Purelib.Geometry.Plane.Point.Vector (scale)

/-- Affine maps preserve an original normalized weighted combination of two points. -/
theorem eval_scaleCombination (matrix : Matrix2 Rational) (offset first last : Point Rational)
    (a b : Rational) (nonzero : a + b ≠ 0) :
    (ofMatrix matrix offset).eval (scale (a + b)⁻¹ (affineCombination a first b last)) =
      scale (a + b)⁻¹ (affineCombination a ((ofMatrix matrix offset).eval first)
        b ((ofMatrix matrix offset).eval last)) := by
  let weight := (a + b)⁻¹
  have unit : weight * (a + b) = 1 := Fraction.Field.inv_mul_cancel _ nonzero
  have translation (value : Rational) : value = weight * (a + b) * value := by
    rw [unit, Fraction.Field.one_mul]
  rw [eval, eval, eval]
  apply Point.ext
  · dsimp only [translationPoint, transform, scale, affineCombination]
    conv_lhs => rw [translation offset.x]
    ring1
  · dsimp only [translationPoint, transform, scale, affineCombination]
    conv_lhs => rw [translation offset.y]
    ring1

/-- The actual affine image displacement is the same matrix applied to the original endpoint displacement. -/
theorem transform_displacement (matrix : Matrix2 Rational) (offset : Point Rational)
    {map : RationalMap} (original : map = ofMatrix matrix offset) (first second : Point Rational) :
    transform matrix (displacement first second) = displacement (map.eval first) (map.eval second) := by
  rewrite [original]
  repeat rewrite [eval]
  apply Point.ext <;>
    dsimp only [transform, displacement, Point.Affine.translationPoint] <;> ring1

/-- The genuine quotient derivative of an original scalar affine expression reads its coordinate coefficient. -/
private theorem coordinate_derivative (first second constant : Rational) (point : Point Rational)
    (direction : Fin 2) :
    ((RationalFunction.add
      (RationalFunction.add (RationalFunction.mul (RationalFunction.constant first) (RationalFunction.coordinate 0))
        (RationalFunction.mul (RationalFunction.constant second) (RationalFunction.coordinate 1)))
      (RationalFunction.constant constant)).derivative direction).eval (Point.environment point) =
      if direction = 0 then first else second := by
  have firstDefined := RationalFunction.defined_mul (Point.environment point)
    (RationalFunction.constant first) (RationalFunction.coordinate 0)
    (RationalFunction.defined_constant _ _) (RationalFunction.defined_ofPolynomial _ _)
  have secondDefined := RationalFunction.defined_mul (Point.environment point)
    (RationalFunction.constant second) (RationalFunction.coordinate 1)
    (RationalFunction.defined_constant _ _) (RationalFunction.defined_ofPolynomial _ _)
  rewrite [RationalFunction.derivative_eval_add _ _ _ _
    (RationalFunction.defined_add _ _ _ firstDefined secondDefined) (RationalFunction.defined_constant _ _),
    RationalFunction.derivative_eval_add _ _ _ _ firstDefined secondDefined,
    RationalFunction.derivative_eval_mul direction (Point.environment point)
      (RationalFunction.constant first) (RationalFunction.coordinate 0)
      (RationalFunction.defined_constant _ _) (RationalFunction.defined_ofPolynomial _ _),
    RationalFunction.derivative_eval_mul direction (Point.environment point)
      (RationalFunction.constant second) (RationalFunction.coordinate 1)
      (RationalFunction.defined_constant _ _) (RationalFunction.defined_ofPolynomial _ _),
    RationalFunction.derivative_eval_constant, RationalFunction.derivative_eval_constant,
    RationalFunction.derivative_eval_constant, RationalFunction.eval_constant, RationalFunction.eval_constant,
    RationalFunction.derivative_eval_coordinate, RationalFunction.derivative_eval_coordinate]
  have positions : ∀ direction : Fin 2, direction = 0 ∨ direction = 1 := by decide
  rcases positions direction with rfl | rfl
  · simp only [-eq_self, -iff_self, ite_eq_left (show (0 : Fin 2) = 0 from rfl),
    ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
    ring1
  · simp only [-eq_self, -iff_self, ite_eq_right (by decide : (1 : Fin 2) ≠ 0),
    ite_eq_right (by decide : (0 : Fin 2) ≠ 1),
      ite_eq_left (show (1 : Fin 2) = 1 from rfl)]
    ring1

/-- Any supplied original affine derivative bank reads precisely the original matrix at every original point. -/
theorem jacobian (matrix : Matrix2 Rational) (offset : Point Rational)
    {map : RationalMap} (original : map = ofMatrix matrix offset)
    (expressions : Expressions map) (point : Point Rational) :
    Matrix2.RationalFunctions.eval (Point.environment point) expressions.jacobian = matrix := by
  cases original
  rewrite [expressions.jacobian_eq]
  apply Matrix2.ext
  · change ((expressions.first.get 0).get 0).eval (Point.environment point) = matrix.a
    rewrite [expressions.first_eq, Point.environment_zero]
    exact coordinate_derivative matrix.a matrix.b offset.x point 0
  · change ((expressions.first.get 1).get 0).eval (Point.environment point) = matrix.b
    rewrite [expressions.first_eq, Point.environment_zero]
    exact coordinate_derivative matrix.a matrix.b offset.x point 1
  · change ((expressions.first.get 0).get 1).eval (Point.environment point) = matrix.c
    rewrite [expressions.first_eq, Point.environment_one]
    exact coordinate_derivative matrix.c matrix.d offset.y point 0
  · change ((expressions.first.get 1).get 1).eval (Point.environment point) = matrix.d
    rewrite [expressions.first_eq, Point.environment_one]
    exact coordinate_derivative matrix.c matrix.d offset.y point 1

/-- The actual ordered second quotient partials of the original scalar affine expression vanish. -/
private theorem coordinate_second (first second constant : Rational) (point : Point Rational)
    (direction previous : Fin 2) :
    (((RationalFunction.add
      (RationalFunction.add (RationalFunction.mul (RationalFunction.constant first) (RationalFunction.coordinate 0))
        (RationalFunction.mul (RationalFunction.constant second) (RationalFunction.coordinate 1)))
      (RationalFunction.constant constant)).derivative previous).derivative direction).eval
        (Point.environment point) = 0 := by
  have firstDefined := RationalFunction.defined_mul (Point.environment point)
    (RationalFunction.constant first) (RationalFunction.coordinate 0)
    (RationalFunction.defined_constant _ _) (RationalFunction.defined_ofPolynomial _ _)
  have secondDefined := RationalFunction.defined_mul (Point.environment point)
    (RationalFunction.constant second) (RationalFunction.coordinate 1)
    (RationalFunction.defined_constant _ _) (RationalFunction.defined_ofPolynomial _ _)
  rewrite [RationalFunction.derivative_eval_second_add _ _ _ _ _
    (RationalFunction.defined_add _ _ _ firstDefined secondDefined) (RationalFunction.defined_constant _ _),
    RationalFunction.derivative_eval_second_add _ _ _ _ _ firstDefined secondDefined,
    RationalFunction.derivative_eval_second_mul direction previous (Point.environment point)
      (RationalFunction.constant first) (RationalFunction.coordinate 0)
      (RationalFunction.defined_constant _ _) (RationalFunction.defined_ofPolynomial _ _),
    RationalFunction.derivative_eval_second_mul direction previous (Point.environment point)
      (RationalFunction.constant second) (RationalFunction.coordinate 1)
      (RationalFunction.defined_constant _ _) (RationalFunction.defined_ofPolynomial _ _)]
  repeat rewrite [RationalFunction.derivative_eval_second_constant]
  repeat rewrite [RationalFunction.derivative_eval_second_coordinate]
  repeat rewrite [RationalFunction.derivative_eval_constant]
  ring1

/-- Every original ordered affine second-partial cache has actual value zero by the genuine quotient rules. -/
theorem second (matrix : Matrix2 Rational) (offset : Point Rational)
    {map : RationalMap} (original : map = ofMatrix matrix offset) (expressions : Expressions map)
    (point : Point Rational) (direction previous component : Fin 2) :
    (((expressions.second.get direction).get previous).get component).eval (Point.environment point) = 0 := by
  cases original
  rewrite [expressions.second_original]
  have positions : ∀ index : Fin 2, index = 0 ∨ index = 1 := by decide
  rcases positions component with rfl | rfl
  · rewrite [Point.environment_zero]
    exact coordinate_second matrix.a matrix.b offset.x point direction previous
  · rewrite [Point.environment_one]
    exact coordinate_second matrix.c matrix.d offset.y point direction previous

/-- The actual retained coordinate partial of the same original affine Jacobian is the zero matrix. -/
theorem jacobian_derivative (matrix : Matrix2 Rational) (offset : Point Rational)
    {map : RationalMap} (original : map = ofMatrix matrix offset) (expressions : Expressions map)
    (point : Point Rational) (direction : Fin 2) :
    Matrix2.RationalFunctions.eval (Point.environment point) (expressions.jacobianDerivatives.get direction) =
      ⟨0, 0, 0, 0⟩ := by
  rewrite [expressions.jacobianDerivatives_eq]
  apply Matrix2.ext
  · exact second matrix offset original expressions point direction 0 0
  · exact second matrix offset original expressions point direction 1 0
  · exact second matrix offset original expressions point direction 0 1
  · exact second matrix offset original expressions point direction 1 1

/-- The supplied original affine determinant expression reads the same original matrix determinant everywhere. -/
theorem determinant (matrix : Matrix2 Rational) (offset : Point Rational)
    {map : RationalMap} (original : map = ofMatrix matrix offset)
    (expressions : Expressions map) (point : Point Rational) :
    expressions.determinant.eval (Point.environment point) = Matrix2.determinant matrix := by
  cases original
  exact (expressions.determinant_eval point (defined matrix offset point)).trans
    (congrArg Matrix2.determinant (jacobian matrix offset rfl expressions point))

/-- An original invertible matrix constructs whole-plane admission of its same affine derivative bank. -/
theorem admitted (matrix : Matrix2.Invertible Rational) (offset : Point Rational)
    {map : RationalMap} (original : map = ofMatrix matrix.matrix offset)
    (expressions : Expressions map) (point : Point Rational) :
    expressions.Admitted point := by
  cases original
  refine ⟨defined matrix.matrix offset point, ?_⟩
  rewrite [determinant matrix.matrix offset rfl]
  exact matrix.determinantNonzero

/-- The original affine image cache reads the same original matrix at every admitted point. -/
theorem differential_jacobian (matrix : Matrix2 Rational) (offset point : Point Rational)
    {map : RationalMap} (original : map = ofMatrix matrix offset)
    {expressions : Expressions map} {admitted : expressions.Admitted point}
    (data : Differential expressions point admitted) : data.jacobian = matrix :=
  data.jacobian_eq.trans (jacobian matrix offset original expressions point)

/-- The same original affine coordinate map transports original nonnegative barycentric membership. -/
theorem contains_image (matrix : Matrix2 Rational) (offset : Point Rational)
    {point first second third : Point Rational} (member : Triangles.LiesOnTriangle point first second third) :
    Triangles.LiesOnTriangle ((ofMatrix matrix offset).eval point)
      ((ofMatrix matrix offset).eval first) ((ofMatrix matrix offset).eval second)
      ((ofMatrix matrix offset).eval third) := by
  rewrite [eval, eval, eval, eval]
  exact member.affine matrix offset

/-- The genuine inverse matrix recovers every original source coordinate after the original affine map. -/
theorem inverse_after (matrix : Matrix2.Invertible Rational) (offset point : Point Rational) :
    (ofMatrix matrix.inverse.matrix (transform matrix.inverse.matrix (opposite offset))).eval
      ((ofMatrix matrix.matrix offset).eval point) = point := by
  rewrite [eval, eval]
  have linear :
      Point.Affine.translationPoint (transform matrix.inverse.matrix (opposite offset)).x
        (transform matrix.inverse.matrix (opposite offset)).y
        (transform matrix.inverse.matrix (Point.Affine.translationPoint offset.x offset.y
          (transform matrix.matrix point))) =
      transform matrix.inverse.matrix (transform matrix.matrix point) := by
    apply Point.ext <;> dsimp only [Point.Affine.translationPoint, transform, opposite] <;> ring1
  exact linear.trans (Point.Vector.transform_inverse_after matrix point)

/-- The original affine map recovers every target coordinate after its genuine original inverse map. -/
theorem after_inverse (matrix : Matrix2.Invertible Rational) (offset point : Point Rational) :
    (ofMatrix matrix.matrix offset).eval
      ((ofMatrix matrix.inverse.matrix (transform matrix.inverse.matrix (opposite offset))).eval point) = point := by
  rewrite [eval, eval]
  have linear :
      Point.Affine.translationPoint offset.x offset.y
        (transform matrix.matrix (Point.Affine.translationPoint
          (transform matrix.inverse.matrix (opposite offset)).x
          (transform matrix.inverse.matrix (opposite offset)).y
          (transform matrix.inverse.matrix point))) =
      Point.Affine.translationPoint offset.x offset.y
        (transform matrix.matrix (transform matrix.inverse.matrix (displacement offset point))) := by
    apply Point.ext <;> dsimp only [Point.Affine.translationPoint, transform, opposite, displacement] <;> ring1
  rewrite [linear, Point.Vector.transform_after_inverse]
  apply Point.ext <;> dsimp only [Point.Affine.translationPoint, displacement] <;> ring1

/-- Both actual affine coordinate caches retain their original unit denominator polynomial. -/
theorem coordinate_denominator (matrix : Matrix2 Rational) (offset : Point Rational) (component : Fin 2) :
    (Point.environment (ofMatrix matrix offset) component).denominator = Sparse.constant 1 := by
  refine Fin.cases ?_ (fun tail => Fin.cases ?_ (fun empty => nomatch empty) tail) component
  all_goals
    dsimp only [Point.environment, ofMatrix, RationalFunction.add, RationalFunction.mul,
      RationalFunction.constant, RationalFunction.coordinate, RationalFunction.ofPolynomial]
    change (((1 * 1) * (1 * 1)) * 1 : Sparse Rational 2) = 1
    ring1

end Purelib.Geometry.Plane.Point.RationalMap.Affine
