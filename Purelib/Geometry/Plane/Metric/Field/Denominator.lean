module

public import Purelib.Geometry.Plane.Metric.Field.Admission
public import Purelib.Geometry.Plane.Metric.Curvature.Expressions
public import Purelib.Geometry.Rational.Box.Basic
import Purelib.Geometry.Plane.Point.Basic
import Purelib.Geometry.Plane.Point.BoxBounds
import Purelib.Geometry.Plane.Point.Determinant
import Purelib.Geometry.Plane.Metric.Bounds
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Field
import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.Polynomial.Multivariate.Rational.Bounds
import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.RationalFunctions.Multivariate.Reciprocal.Bounds
import Purelib.Tactic.Ring

/-! # Literal denominator floors for the selected metric's connection and curvature -/

namespace Purelib.Geometry.Plane.Metric.Field

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Fraction.Order.Field (div_le_iff_pos div_pos_direct)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (environment)
open Purelib.Geometry.Plane.Point.Determinant (positionDeterminant)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.RationalFunctions.Multivariate (RationalFunction)

/-- A positive squared floor for the actual denominator of a rational quotient on the original domain. -/
public abbrev DenominatorFloor (domain : Point Rational → Prop) (input : RationalFunction 2) :=
  FloorOn domain (fun point => input.denominator.eval (environment point) ^ 2)

/-- A positive floor for the square of the actual retained scalar polynomial. -/
private abbrev PolynomialFloor (domain : Point Rational → Prop) (input : Sparse Rational 2) :=
  FloorOn domain (fun point => input.eval (environment point) ^ 2)

namespace DenominatorFloor

variable {domain : Point Rational → Prop} {left right input : RationalFunction 2}

/-- Bound the exact retained quotient square from its denominator floor on the domain.

The enclosing box bounds the original polynomial numerator at domain points.
The denominator certificate is used only on those same points.
-/
public def squareCeiling (floor : DenominatorFloor domain input) (ambient : Box)
    (enclosed : ∀ point, domain point → ambient.Contains ⟨point.x, point.y⟩) :
    {upper : Rational // 0 ≤ upper ∧ ∀ point, domain point → input.eval (environment point) ^ 2 ≤ upper} := by
  let numerator := Sparse.Bounds.bounds input.numerator ambient.coordinateSqBound
  let upper := max 0 (numerator.value / floor.val)
  refine ⟨upper, Basic.le_max_left _ _, ?_⟩
  intro point inside
  have polynomial := Sparse.Bounds.value_sq_le input.numerator _ ambient.coordinateSqBound_nonneg
    (environment point) (point.environment_sq_le_coordinateSqBound ambient (enclosed point inside))
  exact (input.value_square_le (environment point) floor.val numerator.value floor.property.1
    (floor.property.2 point inside) polynomial).trans (Basic.le_max_right _ _)

/-- Bound the absolute quotient by a positive rational ceiling on the same original domain. -/
public def magnitudeCeiling (floor : DenominatorFloor domain input) (ambient : Box)
    (enclosed : ∀ point, domain point → ambient.Contains ⟨point.x, point.y⟩) :
    {upper : Rational // 0 < upper ∧
      ∀ point, domain point → Fraction.abs (input.eval (environment point)) ≤ upper} := by
  let squared := floor.squareCeiling ambient enclosed
  let upper := max 1 squared.val
  have oneLower : (1 : Rational) ≤ upper := Basic.le_max_left _ _
  have positive : 0 < upper := (show (0 : Rational) < 1 by decide +kernel).trans_le oneLower
  refine ⟨upper, positive, ?_⟩
  intro point inside
  apply Arithmetic.nonnegative_le_of_sq_le_sq positive.le
  rw [Bounds.Abs.abs_sq_direct]
  calc
    input.eval (environment point) ^ 2 ≤ squared.val := squared.property.2 point inside
    _ ≤ upper := Basic.le_max_right _ _
    _ = 1 * upper := (one_mul upper).symm
    _ ≤ upper ^ 2 :=
      (Arithmetic.mul_le_mul_of_nonneg_right_direct oneLower positive.le).trans_eq (by ring1)

/-- The literal sparse product has the product of the original positive squared floors. -/
private def product {first last : Sparse Rational 2} (a : PolynomialFloor domain first)
    (b : PolynomialFloor domain last) : PolynomialFloor domain (Sparse.mul first last) := by
  refine ⟨a.val * b.val, Arithmetic.mul_pos_direct a.property.1 b.property.1, ?_⟩
  intro point inside
  change a.val * b.val ≤ (Sparse.mul first last).eval (environment point) ^ 2
  rewrite [Sparse.eval_mul, Fraction.Field.mul_pow_direct]
  exact Arithmetic.mul_le_mul_direct (a.property.2 point inside) (b.property.2 point inside)
    b.property.1.le (Arithmetic.sq_nonneg_direct _)

/-- Multiplication retains both original quotient denominators as a literal product. -/
private def mul (a : DenominatorFloor domain left) (b : DenominatorFloor domain right) :
    DenominatorFloor domain (left.mul right) := product a b

/-- Addition retains both original quotient denominators as a literal product. -/
private def add (a : DenominatorFloor domain left) (b : DenominatorFloor domain right) :
    DenominatorFloor domain (left.add right) := product a b

/-- Subtraction retains both original quotient denominators as a literal product. -/
private def sub (a : DenominatorFloor domain left) (b : DenominatorFloor domain right) :
    DenominatorFloor domain (left.sub right) := product a b

/-- Quotient-rule differentiation squares the original unreduced denominator. -/
public def derivative (floor : DenominatorFloor domain input) (direction : Fin 2) :
    DenominatorFloor domain (input.derivative direction) := product floor floor

/-- A genuine positive reading floor yields a positive square floor on its original numerator. -/
private def numerator (denominator : DenominatorFloor domain input)
    (value : FloorOn domain (fun point => input.eval (environment point))) :
    PolynomialFloor domain input.numerator := by
  refine ⟨value.val ^ 2 * denominator.val,
    Arithmetic.mul_pos_direct (Arithmetic.pow_pos_direct value.property.1 2) denominator.property.1, ?_⟩
  intro point inside
  have domain : input.Defined (environment point) := by
    intro zero
    have floor := denominator.property.2 point inside
    change denominator.val ≤ input.denominator.eval (environment point) ^ 2 at floor
    change input.denominator.eval (environment point) = 0 at zero
    rewrite [zero, show (0 : Rational) ^ 2 = 0 by decide +kernel] at floor
    exact lt_irrefl _ (denominator.property.1.trans_le floor)
  change value.val ^ 2 * denominator.val ≤ input.numerator.eval (environment point) ^ 2
  rewrite [input.numerator_eval (environment point) domain, Fraction.Field.mul_pow_direct]
  exact Arithmetic.mul_le_mul_direct
    (Arithmetic.pow_le_pow_direct value.property.1.le (value.property.2 point inside) 2)
    (denominator.property.2 point inside) denominator.property.1.le (Arithmetic.sq_nonneg_direct _)

/-- Division multiplies the dividend's denominator by the divisor's original numerator. -/
private def div (a : DenominatorFloor domain left) (b : PolynomialFloor domain right.numerator) :
    DenominatorFloor domain (left.div right) := product a b

/-- A scalar constant keeps its coefficient square on the entire original region. -/
private def scalar (value : Rational) (positive : 0 < value) :
    PolynomialFloor domain (Sparse.constant value) :=
  ⟨value ^ 2, Arithmetic.pow_pos_direct positive 2, fun point _ => by
    change value ^ 2 ≤ (Sparse.constant value).eval (environment point) ^ 2
    rewrite [Sparse.eval_constant]
    exact Basic.le_refl _⟩

/-- The original constant quotient has the denominator of one, including at coefficient zero. -/
private def constant (value : Rational) : DenominatorFloor domain (RationalFunction.constant value) :=
  scalar 1 (by decide +kernel)

/-- A positive squared floor pays the original quotient's domain at every retained point. -/
private theorem definedAt (floor : DenominatorFloor domain input) (point : Point Rational)
    (inside : domain point) : input.Defined (environment point) :=
  input.defined_of_square_lower _ _ floor.property.1 (floor.property.2 point inside)

end DenominatorFloor

namespace Admission

variable {domain : Point Rational → Prop} {metric : Field}

/-- The literal determinant expression uses the three original coefficient denominator floors. -/
public def determinantDenominator (saved : Admission metric domain) :
    DenominatorFloor domain metric.determinant :=
  DenominatorFloor.sub (DenominatorFloor.mul saved.xxDenominator saved.yyDenominator)
    (DenominatorFloor.mul saved.xyDenominator saved.xyDenominator)

/-- Bound the original metric trace throughout the domain using its two admitted diagonal entries. -/
public def traceCeiling (saved : Admission metric domain) (ambient : Box)
    (enclosed : ∀ point, domain point → ambient.Contains ⟨point.x, point.y⟩) :
    {upper : Rational // 0 < upper ∧ ∀ point, domain point → (metric.formAt point).matrix.trace ≤ upper} := by
  let first := DenominatorFloor.magnitudeCeiling saved.xxDenominator ambient enclosed
  let last := DenominatorFloor.magnitudeCeiling saved.yyDenominator ambient enclosed
  refine ⟨first.val + last.val,
    Arithmetic.add_pos_of_pos_of_nonneg_direct first.property.1 last.property.1.le, ?_⟩
  intro point inside
  have leMagnitude (value : Rational) : value ≤ Fraction.abs value :=
    Basic.le_max_left value (-value)
  change metric.xx.eval (environment point) + metric.yy.eval (environment point) ≤ first.val + last.val
  exact Arithmetic.add_le_add_direct
    ((leMagnitude _).trans (first.property.2 point inside))
    ((leMagnitude _).trans (last.property.2 point inside))

/-- The exact original first metric numerator is uniformly separated from zero. -/
public def firstNumerator (saved : Admission metric domain) :
    FloorOn domain (fun point => metric.xx.numerator.eval (environment point) ^ 2) :=
  DenominatorFloor.numerator saved.xxDenominator saved.first

/-- Retain all three original denominator floors of a symmetric coefficient field. -/
private abbrev FieldFloors (domain : Point Rational → Prop) (field : Field) :=
  DenominatorFloor domain field.xx × DenominatorFloor domain field.xy × DenominatorFloor domain field.yy

/-- The original metric denominator floors already certify its three stored entries. -/
private def fieldFloors (saved : Admission metric domain) : FieldFloors domain metric :=
  ⟨saved.xxDenominator, saved.xyDenominator, saved.yyDenominator⟩

/-- Differentiate all three original coefficient expressions with their original floor products. -/
private def derivativeFloors {field : Field} (floors : FieldFloors domain field) (direction : Fin 2) :
    FieldFloors domain (field.differentiate direction) :=
  ⟨floors.1.derivative direction, floors.2.1.derivative direction, floors.2.2.derivative direction⟩

/-- A rational linear combination retains all original constituent denominators. -/
private def linearCombinationFloors {a b : RationalFunction 2} {left right : Field}
    (aFloor : DenominatorFloor domain a) (bFloor : DenominatorFloor domain b)
    (leftFloors : FieldFloors domain left) (rightFloors : FieldFloors domain right) :
    FieldFloors domain (Field.linearCombination a b left right) :=
  ⟨(aFloor.mul leftFloors.1).add (bFloor.mul rightFloors.1),
    (aFloor.mul leftFloors.2.1).add (bFloor.mul rightFloors.2.1),
    (aFloor.mul leftFloors.2.2).add (bFloor.mul rightFloors.2.2)⟩

variable {partials : Field.Expressions metric} {connection : Connection.Expressions metric partials}

/-- The actual connection determinant has the positive squared numerator floor of the original metric determinant. -/
private def determinantNumerator (saved : Admission metric domain)
    (expressions : Connection.Expressions metric partials) :
    PolynomialFloor domain expressions.determinant.numerator := by
  have savedDenominator : DenominatorFloor domain expressions.determinant := by
    rewrite [expressions.determinant_eq]
    exact saved.determinantDenominator
  let bound : FloorOn domain (fun point => expressions.determinant.eval (environment point)) :=
    ⟨saved.determinant.val, saved.determinant.property.1, fun point inside =>
      (saved.determinant.property.2 point inside).trans_eq
        (expressions.determinant_eval point (saved.defined point inside)).symm⟩
  exact DenominatorFloor.numerator savedDenominator bound

/-- Each inverse entry consumes the actual determinant numerator floor. -/
private def inverseFloors (saved : Admission metric domain)
    (expressions : Connection.Expressions metric partials)
    (numerator : PolynomialFloor domain expressions.determinant.numerator) :
    FieldFloors domain expressions.inverse := by
  rewrite [expressions.inverse_eq]
  exact ⟨DenominatorFloor.div saved.yyDenominator numerator, DenominatorFloor.div saved.xyDenominator numerator,
    DenominatorFloor.div saved.xxDenominator numerator⟩

/-- Each first-kind entry consumes the actual first partials and the original constant denominator. -/
private def loweredFloors (saved : Admission metric domain) (expressions : Connection.Expressions metric partials)
    (index : Fin 2) : FieldFloors domain (expressions.lowered.get index) := by
  let first (axis : Fin 2) : FieldFloors domain (partials.first.get axis) := by
    rewrite [partials.first_eq]
    exact derivativeFloors saved.fieldFloors axis
  let dx := first 0
  let dy := first 1
  let constant : DenominatorFloor domain (RationalFunction.constant 2) :=
    DenominatorFloor.scalar 1 (by decide +kernel)
  let numerator : PolynomialFloor domain (RationalFunction.constant 2).numerator :=
    DenominatorFloor.scalar 2 (by decide +kernel)
  rewrite [expressions.lowered_eq]
  unfold Connection.Expressions.firstKind
  split
  · exact ⟨dx.1.div numerator, dy.1.div numerator, ((constant.mul dy.2.1).sub dx.2.2).div numerator⟩
  · exact ⟨((constant.mul dx.2.1).sub dy.1).div numerator, dx.2.2.div numerator, dy.2.2.div numerator⟩

/-- Raise each retained first-kind field with the exact three denominator floors of the original inverse. -/
private def raisedFloors (expressions : Connection.Expressions metric partials)
    (inverse : FieldFloors domain expressions.inverse) (first : FieldFloors domain (expressions.lowered.get 0))
    (last : FieldFloors domain (expressions.lowered.get 1)) (index : Fin 2) :
    FieldFloors domain (expressions.coefficients.get index) := by
  rewrite [expressions.coefficients_eq]
  unfold Connection.Expressions.raise
  split
  · exact linearCombinationFloors inverse.1 inverse.2.1 first last
  · exact linearCombinationFloors inverse.2.1 inverse.2.2 first last

/-- Cache denominator floor inputs for both raised coordinate fields. -/
private def coefficientFloors (saved : Admission metric domain)
    (expressions : Connection.Expressions metric partials)
    (numerator : PolynomialFloor domain expressions.determinant.numerator) :
    (index : Fin 2) → FieldFloors domain (expressions.coefficients.get index) :=
  let inverse := inverseFloors saved expressions numerator
  let first := loweredFloors saved expressions 0
  let last := loweredFloors saved expressions 1
  raisedFloors expressions inverse first last

/-- Insert the original fixed direction twice in the literal symmetric coefficient expression. -/
private def directionalQuadrance (field : Field) (direction : Point Rational) : RationalFunction 2 :=
  let a := (RationalFunction.constant (direction.x ^ 2)).mul field.xx
  let b := (RationalFunction.constant (2 * direction.x * direction.y)).mul field.xy
  let c := (RationalFunction.constant (direction.y ^ 2)).mul field.yy
  (a.add b).add c

/-- The fixed directional reading retains all of its original coefficient denominator floors. -/
private def directionalFloor {field : Field} (floors : FieldFloors domain field) (direction : Point Rational) :
    DenominatorFloor domain (directionalQuadrance field direction) :=
  (((DenominatorFloor.constant _).mul floors.1).add ((DenominatorFloor.constant _).mul floors.2.1)).add
    ((DenominatorFloor.constant _).mul floors.2.2)

/-- The fixed directional quotient reads the original quadratic form at the actual physical point. -/
private theorem directionalQuadrance_eval {field : Field} (floors : FieldFloors domain field)
    (direction point : Point Rational) (inside : domain point) :
    (directionalQuadrance field direction).eval (environment point) = (field.formAt point).quadrance direction := by
  let a := (RationalFunction.constant (direction.x ^ 2)).mul field.xx
  let b := (RationalFunction.constant (2 * direction.x * direction.y)).mul field.xy
  let c := (RationalFunction.constant (direction.y ^ 2)).mul field.yy
  let fa : DenominatorFloor domain a := (DenominatorFloor.constant _).mul floors.1
  let fb : DenominatorFloor domain b := (DenominatorFloor.constant _).mul floors.2.1
  let fc : DenominatorFloor domain c := (DenominatorFloor.constant _).mul floors.2.2
  change ((a.add b).add c).eval (environment point) = _
  rw [RationalFunction.eval_add _ _ _ ((fa.add fb).definedAt point inside) (fc.definedAt point inside),
    RationalFunction.eval_add _ _ _ (fa.definedAt point inside) (fb.definedAt point inside)]
  simp only [a, b, c, RationalFunction.eval_mul, RationalFunction.eval_constant,
    Field.formAt, Gram.quadrance, Gram.pairing, Gram.ofCoefficients_matrix]
  ring1

/-- The fixed original nonzero direction has a uniform positive quadrance floor.

The admitted determinant times the squared coordinate length pays the
trace-scaled quadrance. A trace ceiling on the original domain gives
the same positive floor everywhere.
-/
private def positiveQuadrance (saved : Admission metric domain) (direction : Point Rational)
    (nonzero : direction ≠ ⟨0, 0⟩) (ambient : Box)
    (enclosed : ∀ point, domain point → ambient.Contains ⟨point.x, point.y⟩) :
    FloorOn domain (fun point => (metric.formAt point).quadrance direction) := by
  let norm := direction.x ^ 2 + direction.y ^ 2
  have normPositive : 0 < norm := by
    dsimp only [norm]
    by_cases first : direction.x = 0
    · have last : direction.y ≠ 0 := fun zero => nonzero (Point.ext first zero)
      rw [first, show (0 : Rational) ^ 2 = 0 by decide +kernel, Fraction.Field.zero_add]
      exact Arithmetic.exact_rational_sq_pos last
    · exact Arithmetic.add_pos_of_pos_of_nonneg_direct (Arithmetic.exact_rational_sq_pos first)
        (Arithmetic.sq_nonneg_direct _)
  let trace := saved.traceCeiling ambient enclosed
  refine ⟨saved.determinantLower * norm / trace.val,
    div_pos_direct (Arithmetic.mul_pos_direct saved.determinant.property.1 normPositive) trace.property.1, ?_⟩
  intro point inside
  let form := metric.formAt point
  have quad := form.quadrance_pos (saved.admitted point inside).2 direction nonzero
  apply (div_le_iff_pos trace.property.1).mpr
  calc
    saved.determinantLower * norm ≤ form.determinant * norm :=
      Arithmetic.mul_le_mul_of_nonneg_right_direct (saved.determinant.property.2 point inside) normPositive.le
    _ ≤ form.trace * form.quadrance direction := form.determinant_squares_le_trace_quadrance direction
    _ ≤ trace.val * form.quadrance direction :=
      Arithmetic.mul_le_mul_of_nonneg_right_direct (trace.property.2 point inside) quad.le
    _ = form.quadrance direction * trace.val := Fraction.Field.mul_comm _ _

/-- Retain the original unweighted geodesic quotient of a straight directed side.

The two raised connection fields supply the exact acceleration
contraction for the fixed velocity. The original metric quadrance pays
the divisor on the admitted physical domain, using the same original
metric, coefficient caches and actual field direction.
-/
public def affineGeodesicQuotient (saved : Admission metric domain)
    (expressions : Connection.Expressions metric partials) (direction : Point Rational)
    (nonzero : direction ≠ ⟨0, 0⟩) (ambient : Box)
    (enclosed : ∀ point, domain point → ambient.Contains ⟨point.x, point.y⟩) :
    {source : (quotient : RationalFunction 2) × DenominatorFloor domain quotient //
      ∀ point, domain point → source.1.eval (environment point) =
        positionDeterminant direction (expressions.covariantDerivative point direction direction ⟨0, 0⟩) /
          (metric.formAt point).quadrance direction} := by
  let fields := coefficientFloors saved expressions (determinantNumerator saved expressions)
  let first := directionalQuadrance (expressions.coefficients.get 0) direction
  let last := directionalQuadrance (expressions.coefficients.get 1) direction
  let a := (RationalFunction.constant direction.x).mul last
  let b := (RationalFunction.constant direction.y).mul first
  let numerator := a.sub b
  let denominator := directionalQuadrance metric direction
  let fa : DenominatorFloor domain a := (DenominatorFloor.constant _).mul (directionalFloor (fields 1) direction)
  let fb : DenominatorFloor domain b := (DenominatorFloor.constant _).mul (directionalFloor (fields 0) direction)
  let fd := directionalFloor saved.fieldFloors direction
  let norm := saved.positiveQuadrance direction nonzero ambient enclosed
  let bounded : FloorOn domain (fun point => denominator.eval (environment point)) :=
    ⟨norm.val, norm.property.1, fun point inside =>
      (norm.property.2 point inside).trans_eq
        (directionalQuadrance_eval saved.fieldFloors direction point inside).symm⟩
  refine ⟨⟨numerator.div denominator, (fa.sub fb).div (fd.numerator bounded)⟩, ?_⟩
  intro point inside
  change (numerator.div denominator).eval (environment point) = _
  rw [RationalFunction.eval_div _ _ _ (fd.definedAt point inside) (bounded.property.1.trans_le
    (bounded.property.2 point inside)).ne', directionalQuadrance_eval saved.fieldFloors direction point inside]
  have actual : numerator.eval (environment point) =
      positionDeterminant direction (expressions.covariantDerivative point direction direction ⟨0, 0⟩) := by
    change (a.sub b).eval (environment point) = _
    rw [RationalFunction.eval_sub _ _ _ (fa.definedAt point inside) (fb.definedAt point inside)]
    simp only [a, b, RationalFunction.eval_mul, RationalFunction.eval_constant]
    rw [directionalQuadrance_eval (fields 1) direction point inside,
      directionalQuadrance_eval (fields 0) direction point inside]
    simp only [Connection.Expressions.covariantDerivative, Connection.Expressions.along, Connection.formMatrix,
      Matrix.add, Matrix.scalarScale, Field.coefficientMatrix, positionDeterminant,
      Field.formAt, Gram.quadrance, Gram.pairing, Gram.ofCoefficients_matrix]
    simp only [-eq_self, -iff_self, ite_eq_left (show (0 : Fin 2).val = 0 from rfl),
      ite_eq_right (by decide +kernel : (1 : Fin 2).val ≠ 0)]
    ring1
  rw [actual]

set_option genInjectivity false in
/-- Retain all four original quotient denominator floors of a coordinate matrix. -/
private structure MatrixFloors (domain : Point Rational → Prop) (matrix : Matrix (RationalFunction 2)) where
  /-- The denominator floor of the upper-left matrix entry. -/
  a : DenominatorFloor domain matrix.a
  /-- The denominator floor of the upper-right matrix entry. -/
  b : DenominatorFloor domain matrix.b
  /-- The denominator floor of the lower-left matrix entry. -/
  c : DenominatorFloor domain matrix.c
  /-- The denominator floor of the lower-right matrix entry. -/
  d : DenominatorFloor domain matrix.d

/-- Read the four selected floors in the two original coordinate forms. -/
private def formFloors {first last : Field} (a : FieldFloors domain first) (b : FieldFloors domain last)
    (direction : Fin 2) :
    MatrixFloors domain (Connection.formMatrix first.matrixExpressions last.matrixExpressions direction) := by
  unfold Connection.formMatrix
  split
  · exact ⟨a.1, a.2.1, b.1, b.2.1⟩
  · exact ⟨a.2.1, a.2.2, b.2.1, b.2.2⟩

/-- The actual retained curvature connection forms read the same original raised fields. -/
private def forms (curvature : Curvature.Expressions connection)
    (coefficients : (index : Fin 2) → FieldFloors domain (connection.coefficients.get index)) (direction : Fin 2) :
    MatrixFloors domain (curvature.forms.get direction) := by
  rewrite [curvature.forms_eq]
  exact formFloors (coefficients 0) (coefficients 1) direction

/-- The original form derivatives consume the exact floors of the two differentiated fields. -/
private def formDerivatives (curvature : Curvature.Expressions connection)
    (coefficients : (index : Fin 2) → FieldFloors domain (connection.coefficients.get index)) (axis direction : Fin 2) :
    MatrixFloors domain ((curvature.derivatives.get axis).get direction) := by
  rewrite [curvature.derivatives_eq, connection.derivatives_eq axis 0, connection.derivatives_eq axis 1]
  exact formFloors (derivativeFloors (coefficients 0) axis) (derivativeFloors (coefficients 1) axis) direction

/-- The actual lower-left connection coefficient retains a positive denominator floor. -/
public def connectionDenominator (saved : Admission metric domain)
    (curvature : Curvature.Expressions connection) (direction : Fin 2) :
    DenominatorFloor domain (curvature.forms.get direction).c :=
  (forms curvature (coefficientFloors saved connection (determinantNumerator saved connection)) direction).c

/-- Dividing the actual lower-left connection coefficient by the first metric entry retains both floors. -/
public def normalizedConnectionDenominator (saved : Admission metric domain)
    (curvature : Curvature.Expressions connection) (direction : Fin 2) :
    DenominatorFloor domain ((curvature.forms.get direction).c.div metric.xx) :=
  (saved.connectionDenominator curvature direction).div saved.firstNumerator

/-- The original coordinate matrix product retains the two actual products in every entry. -/
private def matrixMul {left right : Matrix (RationalFunction 2)}
    (a : MatrixFloors domain left) (b : MatrixFloors domain right) : MatrixFloors domain (Matrix.mul left right) :=
  ⟨(a.a.mul b.a).add (a.b.mul b.c),
    (a.a.mul b.b).add (a.b.mul b.d),
    (a.c.mul b.a).add (a.d.mul b.c),
    (a.c.mul b.b).add (a.d.mul b.d)⟩

/-- The original pointwise matrix difference keeps the actual paired quotient denominators. -/
private def matrixSub {left right : Matrix (RationalFunction 2)}
    (a : MatrixFloors domain left) (b : MatrixFloors domain right) : MatrixFloors domain (Matrix.sub left right) :=
  ⟨a.a.sub b.a, a.b.sub b.b, a.c.sub b.c, a.d.sub b.d⟩

/-- The original curvature matrix consumes its actual ordered forms and their mixed derivatives. -/
private def curvatureMatrix (curvature : Curvature.Expressions connection)
    (coefficients : (index : Fin 2) → FieldFloors domain (connection.coefficients.get index)) :
    MatrixFloors domain curvature.matrix := by
  let horizontal := forms curvature coefficients 0
  let vertical := forms curvature coefficients 1
  let exterior := matrixSub (formDerivatives curvature coefficients 0 1) (formDerivatives curvature coefficients 1 0)
  let products := matrixSub (matrixMul horizontal vertical) (matrixMul vertical horizontal)
  rewrite [curvature.matrix_eq]
  exact ⟨exterior.a.add products.a, exterior.b.add products.b,
    exterior.c.add products.c, exterior.d.add products.d⟩

/-- The original Gaussian curvature retains a positive bound on its literal squared denominator.

The two retained curvature-matrix entries and the original metric entries
give the sectional numerator's quotient domain. The actual determinant
numerator supplies the denominator factor for the final quotient.
-/
public def gaussianDenominator (saved : Admission metric domain)
    (curvature : Curvature.Expressions connection) : DenominatorFloor domain curvature.gaussian := by
  let determinant := determinantNumerator saved connection
  let matrix := curvatureMatrix curvature (coefficientFloors saved connection determinant)
  rewrite [curvature.gaussian_eq]
  exact ((DenominatorFloor.mul saved.xxDenominator matrix.b).add
    (DenominatorFloor.mul saved.xyDenominator matrix.d)).div determinant

end Admission

end Purelib.Geometry.Plane.Metric.Field
