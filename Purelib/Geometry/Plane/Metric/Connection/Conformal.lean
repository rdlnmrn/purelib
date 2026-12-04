module
public import Purelib.RationalFunctions.Curve.Product

public import Purelib.Geometry.Plane.Metric.Field.Conformal
public import Purelib.Geometry.Plane.Metric.Curvature
public import Purelib.Geometry.Rational.Plane.Turn.Differential
import Purelib.Geometry.Plane.Metric.Connection.Differential
import Purelib.Data.Rat.Fraction.Field
import Purelib.RationalFunctions.Multivariate.Differential
import Purelib.LinearAlgebra.Coordinates2.Matrix
import Purelib.Tactic.Ring

/-!
# Actual connection and curvature of original conformal fields

The original scalar coefficient and its actual partials determine the retained
Levi–Civita forms and their variations. Every comparison consumes the original
metric inverse, first/second banks and differentiated connection caches.
-/

public section

namespace Purelib.Geometry.Plane.Metric.Connection.Conformal

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Rational.Plane

/-- The actual conformal connection scalar from the original coefficient and its matching coordinate partial. -/
@[expose] def slope (coefficient : RationalFunction 2) (point : Point Rational) (direction : Fin 2) : Rational :=
  (coefficient.derivative direction).eval (Point.environment point) *
    (coefficient.eval (Point.environment point))⁻¹ / 2

/-- The quotient variation of that same original conformal connection scalar. -/
@[expose] def slopeVariation (coefficient : RationalFunction 2) (point : Point Rational)
    (outer inner : Fin 2) : Rational :=
  (((coefficient.derivative inner).derivative outer).eval (Point.environment point) *
      (coefficient.eval (Point.environment point))⁻¹ -
    (coefficient.derivative inner).eval (Point.environment point) *
      (coefficient.derivative outer).eval (Point.environment point) *
      (coefficient.eval (Point.environment point))⁻¹ * (coefficient.eval (Point.environment point))⁻¹) / 2

variable {coefficient : RationalFunction 2} {point : Point Rational}
variable {admitted : (Field.conformal coefficient).Admitted point}
variable {data : Field.Differential (Field.conformal coefficient) point admitted}

/-- The supplied inverse cache reads the original coefficient's scalar reciprocal. -/
private theorem inverse_readback : data.inverse =
    let reciprocal := (coefficient.eval (Point.environment point))⁻¹
    ⟨reciprocal, 0, 0, reciprocal⟩ := by
  rewrite [data.inverse_eq, data.form_eq]
  exact Field.Conformal.inverse coefficient point admitted

/-- The original supplied first partial bank reads its scalar partial on both axes. -/
private theorem first_readback (direction : Fin 2) : data.first.get direction =
    let value := (coefficient.derivative direction).eval (Point.environment point)
    ⟨value, 0, 0, value⟩ :=
  (data.first_original direction).trans (Field.Conformal.derivative coefficient point direction)

/-- The original second partial bank retains its same ordered scalar partial. -/
private theorem second_readback (outer inner : Fin 2) : (data.second.get outer).get inner =
    let value := ((coefficient.derivative inner).derivative outer).eval (Point.environment point)
    ⟨value, 0, 0, value⟩ :=
  (data.second_original outer inner).trans (Field.Conformal.secondDerivative coefficient point outer inner)

/-- Conformal Koszul half-sums reduce to the two diagonal-partial matrices.

The inputs are scalar readings of the two original diagonal partials.
Each half-sum uses zero for the corresponding mixed coefficient.
-/
private theorem koszul_half_sums (x y : Rational) (component : Fin 2) :
    (if component.val = 0 then (⟨x / 2, y / 2, y / 2, (2 * 0 - x) / 2⟩ : Matrix Rational)
      else ⟨(2 * 0 - y) / 2, x / 2, x / 2, y / 2⟩) =
    (if component.val = 0 then ⟨x / 2, y / 2, y / 2, -(x / 2)⟩
      else ⟨-(y / 2), x / 2, x / 2, y / 2⟩) := by
  have half_negative (value : Rational) : (2 * 0 - value) / 2 = -(value / 2) := by
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    ring1
  by_cases first : component.val = 0
  · simp only [-eq_self, -iff_self, ite_eq_left first]
    exact Matrix.ext rfl rfl rfl (half_negative x)
  · simp only [-eq_self, -iff_self, ite_eq_right first]
    exact Matrix.ext (half_negative y) rfl rfl rfl

/-- The actual original first-kind coefficients read the conformal Koszul half-sums. -/
private theorem lowered_readback (connection : Connection data) (component : Fin 2) :
    connection.lowered.get component =
      let x := (coefficient.derivative 0).eval (Point.environment point)
      let y := (coefficient.derivative 1).eval (Point.environment point)
      if component.val = 0 then ⟨x / 2, y / 2, y / 2, -(x / 2)⟩
      else ⟨-(y / 2), x / 2, x / 2, y / 2⟩ := by
  rewrite [connection.lowered_eq, Connection.firstKind, first_readback 0, first_readback 1]
  exact koszul_half_sums ((coefficient.derivative 0).eval (Point.environment point))
    ((coefficient.derivative 1).eval (Point.environment point)) component

/-- The actual original first-kind variation consumes the same second partial bank. -/
private theorem lowered_variation (direction component : Fin 2) :
    Connection.firstKindDerivative data direction component =
      let x := ((coefficient.derivative 0).derivative direction).eval (Point.environment point)
      let y := ((coefficient.derivative 1).derivative direction).eval (Point.environment point)
      if component.val = 0 then ⟨x / 2, y / 2, y / 2, -(x / 2)⟩
      else ⟨-(y / 2), x / 2, x / 2, y / 2⟩ := by
  rewrite [Connection.firstKindDerivative, second_readback direction 0, second_readback direction 1]
  exact koszul_half_sums (((coefficient.derivative 0).derivative direction).eval (Point.environment point))
    (((coefficient.derivative 1).derivative direction).eval (Point.environment point)) component

/-- A scalar inverse-product variation uniquely determines its same reciprocal variation. -/
private theorem reciprocal_variation (value scalarVariation variation : Rational) (nonzero : value ≠ 0)
    (relation : value * variation + scalarVariation * value⁻¹ = 0) :
    variation = -scalarVariation * value⁻¹ * value⁻¹ := by
  have cancel := Fraction.Field.mul_inv_cancel value nonzero
  apply Fraction.Field.mul_right_cancel_of_ne nonzero
  calc
    _ = (value * variation + scalarVariation * value⁻¹) - scalarVariation * value⁻¹ := by ring1
    _ = -scalarVariation * value⁻¹ := by rewrite [relation]; ring1
    _ = (-scalarVariation * value⁻¹) * (value * value⁻¹) := by rewrite [cancel]; ring1
    _ = _ := by ring1

/-- The original computed inverse variation is the matching reciprocal variation on both axes. -/
private theorem inverse_variation (direction : Fin 2) : data.inverseDerivative direction =
    let value := coefficient.eval (Point.environment point)
    let scalarVariation := (coefficient.derivative direction).eval (Point.environment point)
    ⟨-scalarVariation * value⁻¹ * value⁻¹, 0, 0, -scalarVariation * value⁻¹ * value⁻¹⟩ := by
  have relation := data.mul_inverse_derivative direction
  rewrite [data.form_eq, Field.Conformal.formAt, first_readback, inverse_readback] at relation
  have a := congrArg Matrix.a relation
  have b := congrArg Matrix.b relation
  have c := congrArg Matrix.c relation
  have d := congrArg Matrix.d relation
  dsimp only [Gram.ofCoefficients, Gram.ofMatrix, Matrix.add, Matrix.mul] at a b c d
  have nonzero := (Field.Conformal.coefficient_positive coefficient point admitted).ne'
  apply Matrix.ext
  · apply reciprocal_variation _ _ _ nonzero
    calc
      _ = coefficient.eval (Point.environment point) * (data.inverseDerivative direction).a +
          0 * (data.inverseDerivative direction).c +
          ((coefficient.derivative direction).eval (Point.environment point) *
          (coefficient.eval (Point.environment point))⁻¹ + 0 * 0) := by ring1
      _ = 0 := a
  · apply Fraction.Field.mul_right_cancel_of_ne nonzero
    calc
      _ = coefficient.eval (Point.environment point) * (data.inverseDerivative direction).b +
          0 * (data.inverseDerivative direction).d +
          ((coefficient.derivative direction).eval (Point.environment point) * 0 + 0 *
          (coefficient.eval (Point.environment point))⁻¹) := by ring1
      _ = _ := b.trans (by ring1)
  · apply Fraction.Field.mul_right_cancel_of_ne nonzero
    calc
      _ = 0 * (data.inverseDerivative direction).a + coefficient.eval (Point.environment point) *
          (data.inverseDerivative direction).c +
          (0 * (coefficient.eval (Point.environment point))⁻¹ +
          (coefficient.derivative direction).eval (Point.environment point) * 0) := by ring1
      _ = _ := c.trans (by ring1)
  · apply reciprocal_variation _ _ _ nonzero
    calc
      _ = 0 * (data.inverseDerivative direction).b + coefficient.eval (Point.environment point) *
          (data.inverseDerivative direction).d +
          (0 * 0 + (coefficient.derivative direction).eval (Point.environment point) *
          (coefficient.eval (Point.environment point))⁻¹) := by ring1
      _ = 0 := d

/-- The actual original raised coefficient cache is the conformal connection slope matrix. -/
theorem coefficients (connection : Connection data) (component : Fin 2) :
    connection.coefficients.get component =
      let x := slope coefficient point 0
      let y := slope coefficient point 1
      if component.val = 0 then ⟨x, y, y, -x⟩ else ⟨-y, x, x, y⟩ := by
  rewrite [connection.coefficients_eq, Connection.raise, inverse_readback,
    lowered_readback connection 0, lowered_readback connection 1]
  by_cases first : component.val = 0
  · simp only [-eq_self, -iff_self, ite_eq_left first,
      ite_eq_left (show (0 : Fin 2).val = 0 from rfl), ite_eq_right (by decide : (1 : Fin 2).val ≠ 0)]
    apply Matrix.ext <;> dsimp only [Matrix.add, Matrix.scalarScale, slope] <;>
      simp only [Fraction.Field.div_eq_mul_inv_direct] <;> ring1
  · simp only [-eq_self, -iff_self, ite_eq_right first,
      ite_eq_left (show (0 : Fin 2).val = 0 from rfl), ite_eq_right (by decide : (1 : Fin 2).val ≠ 0)]
    apply Matrix.ext <;> dsimp only [Matrix.add, Matrix.scalarScale, slope] <;>
      simp only [Fraction.Field.div_eq_mul_inv_direct] <;> ring1

/-- The actual differentiated original coefficient formula reads the same slope variations. -/
theorem coefficients_variation (connection : Connection data) (direction component : Fin 2) :
    connection.derivativeFormula direction component =
      let x := slopeVariation coefficient point direction 0
      let y := slopeVariation coefficient point direction 1
      if component.val = 0 then ⟨x, y, y, -x⟩ else ⟨-y, x, x, y⟩ := by
  rewrite [Connection.derivativeFormula, inverse_variation, inverse_readback,
    lowered_readback connection 0, lowered_readback connection 1,
    lowered_variation direction 0, lowered_variation direction 1]
  by_cases first : component.val = 0
  · simp only [-eq_self, -iff_self, ite_eq_left first,
      ite_eq_left (show (0 : Fin 2).val = 0 from rfl), ite_eq_right (by decide : (1 : Fin 2).val ≠ 0)]
    apply Matrix.ext <;> dsimp only [Matrix.add, Matrix.scalarScale, slopeVariation] <;>
      simp only [Fraction.Field.div_eq_mul_inv_direct] <;> ring1
  · simp only [-eq_self, -iff_self, ite_eq_right first,
      ite_eq_left (show (0 : Fin 2).val = 0 from rfl), ite_eq_right (by decide : (1 : Fin 2).val ≠ 0)]
    apply Matrix.ext <;> dsimp only [Matrix.add, Matrix.scalarScale, slopeVariation] <;>
      simp only [Fraction.Field.div_eq_mul_inv_direct] <;> ring1

variable {partials : Field.Expressions (Field.conformal coefficient)}
variable {expressions : Connection.Expressions (Field.conformal coefficient) partials}
variable {retained : data.expressions = partials} {connection : Connection data}
variable {differential : Connection.Differential expressions data retained connection}

/-- The actual retained coordinate connection form reads the original conformal slopes. -/
theorem forms (differential : Connection.Differential expressions data retained connection) (direction : Fin 2) :
    differential.forms.get direction =
      let x := slope coefficient point 0
      let y := slope coefficient point 1
      if direction.val = 0 then ⟨x, y, -y, x⟩ else ⟨y, -x, x, y⟩ := by
  rewrite [differential.forms_eq, coefficients connection 0, coefficients connection 1]
  dsimp only [Connection.formMatrix]
  by_cases first : direction.val = 0
  · simp only [-eq_self, -iff_self, ite_eq_left first,
      ite_eq_left (show (0 : Fin 2).val = 0 from rfl), ite_eq_right (by decide : (1 : Fin 2).val ≠ 0)]
    rfl
  · simp only [-eq_self, -iff_self, ite_eq_right first,
      ite_eq_left (show (0 : Fin 2).val = 0 from rfl), ite_eq_right (by decide : (1 : Fin 2).val ≠ 0)]
    rfl

/-- The actual retained coordinate form derivative reads the same original slope variations. -/
theorem forms_variation (differential : Connection.Differential expressions data retained connection)
    (outer inner : Fin 2) : differential.formDerivative outer inner =
      let x := slopeVariation coefficient point outer 0
      let y := slopeVariation coefficient point outer 1
      if inner.val = 0 then ⟨x, y, -y, x⟩ else ⟨y, -x, x, y⟩ := by
  dsimp only [Connection.Differential.formDerivative]
  rewrite [differential.derivative_eq outer 0, differential.derivative_eq outer 1,
    coefficients_variation connection outer 0, coefficients_variation connection outer 1]
  dsimp only [Connection.formMatrix]
  by_cases first : inner.val = 0
  · simp only [-eq_self, -iff_self, ite_eq_left first,
      ite_eq_left (show (0 : Fin 2).val = 0 from rfl), ite_eq_right (by decide : (1 : Fin 2).val ≠ 0)]
    rfl
  · simp only [-eq_self, -iff_self, ite_eq_right first,
      ite_eq_left (show (0 : Fin 2).val = 0 from rfl), ite_eq_right (by decide : (1 : Fin 2).val ≠ 0)]
    rfl

/-- The original conformal curvature cache has the alternating matrix determined by its actual scalar variations. -/
theorem curvature_matrix (curvature : Curvature differential) : curvature.matrix =
    let value := slopeVariation coefficient point 0 0 + slopeVariation coefficient point 1 1
    ⟨0, -value, value, 0⟩ := by
  have mixed : slopeVariation coefficient point 0 1 = slopeVariation coefficient point 1 0 := by
    dsimp only [slopeVariation]
    rewrite [RationalFunction.derivative_eval_commute 0 1 (Point.environment point) coefficient]
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    ring1
  rewrite [curvature.matrix_eq, Curvature.matrixFormula, forms_variation differential 0 1,
    forms_variation differential 1 0, forms differential 0, forms differential 1]
  simp only [-eq_self, -iff_self,
    ite_eq_left (show (0 : Fin 2).val = 0 from rfl), ite_eq_right (by decide : (1 : Fin 2).val ≠ 0)]
  apply Matrix.ext
  · dsimp only [Matrix.add, Matrix.sub, Matrix.mul]
    rewrite [mixed]
    ring1
  · dsimp only [Matrix.add, Matrix.sub, Matrix.mul]
    ring1
  · dsimp only [Matrix.add, Matrix.sub, Matrix.mul]
    ring1
  · dsimp only [Matrix.add, Matrix.sub, Matrix.mul]
    rewrite [mixed]
    ring1

/-- The original Gaussian curvature satisfies its conformal density-cubed formula.

The left side uses the actual retained Gaussian scalar. The right side reads
only the same original scalar coefficient's genuine first and second partials;
no logarithm derivative or assumed curvature value is used.
-/
theorem gaussian_mul_cube (curvature : Curvature differential) :
    curvature.gaussian * (coefficient.eval (Point.environment point) *
      coefficient.eval (Point.environment point) * coefficient.eval (Point.environment point)) =
    (((coefficient.derivative 0).eval (Point.environment point) *
        (coefficient.derivative 0).eval (Point.environment point) +
      (coefficient.derivative 1).eval (Point.environment point) *
        (coefficient.derivative 1).eval (Point.environment point)) -
      coefficient.eval (Point.environment point) *
        (((coefficient.derivative 0).derivative 0).eval (Point.environment point) +
          ((coefficient.derivative 1).derivative 1).eval (Point.environment point))) / 2 := by
  have value := curvature.gaussian_mul_determinant
  rewrite [data.form_eq, Field.Conformal.formAt, curvature_matrix] at value
  dsimp only [Gram.ofCoefficients, Gram.ofMatrix, Matrix.determinant] at value
  have nonzero := (Field.Conformal.coefficient_positive coefficient point admitted).ne'
  have cancel := Fraction.Field.mul_inv_cancel _ nonzero
  calc
    _ = (curvature.gaussian * (coefficient.eval (Point.environment point) *
        coefficient.eval (Point.environment point) - 0 * 0)) * coefficient.eval (Point.environment point) := by ring1
    _ = (coefficient.eval (Point.environment point) *
        -(slopeVariation coefficient point 0 0 + slopeVariation coefficient point 1 1) + 0 * 0) *
        coefficient.eval (Point.environment point) := congrArg
          (fun result => result * coefficient.eval (Point.environment point)) value
    _ = (((coefficient.derivative 0).eval (Point.environment point) *
          (coefficient.derivative 0).eval (Point.environment point) +
        (coefficient.derivative 1).eval (Point.environment point) *
          (coefficient.derivative 1).eval (Point.environment point)) *
        (coefficient.eval (Point.environment point) * (coefficient.eval (Point.environment point))⁻¹) *
        (coefficient.eval (Point.environment point) * (coefficient.eval (Point.environment point))⁻¹) -
        coefficient.eval (Point.environment point) *
          (((coefficient.derivative 0).derivative 0).eval (Point.environment point) +
            ((coefficient.derivative 1).derivative 1).eval (Point.environment point)) *
          (coefficient.eval (Point.environment point) * (coefficient.eval (Point.environment point))⁻¹)) / 2 := by
      dsimp only [slopeVariation]
      simp only [Fraction.Field.div_eq_mul_inv_direct]
      ring1
    _ = _ := by
      rewrite [cancel]
      simp only [Fraction.Field.div_eq_mul_inv_direct]
      ring1

/-- The actual retained connection of a constant conformal coefficient has zero coordinate forms. -/
theorem constant_forms {scalar : Rational} {point : Point Rational}
    {admitted : (Field.conformal (RationalFunction.constant scalar)).Admitted point}
    {data : Field.Differential (Field.conformal (RationalFunction.constant scalar)) point admitted}
    (connection : Connection data) (direction : Fin 2) :
    Connection.formMatrix (connection.coefficients.get 0) (connection.coefficients.get 1) direction =
      ⟨0, 0, 0, 0⟩ := by
  rewrite [coefficients connection 0, coefficients connection 1]
  dsimp only [slope, Connection.formMatrix]
  simp only [-eq_self, -iff_self, RationalFunction.derivative_eval_constant,
    ite_eq_left (show (0 : Fin 2).val = 0 by rfl), ite_eq_right (show ¬ (1 : Fin 2).val = 0 by decide)]
  split <;> apply Matrix.ext <;> simp only [Fraction.Field.div_eq_mul_inv_direct] <;> ring1

/-- Contracting the actual retained conformal forms gives a scalar dilation and rotation matrix. -/
private theorem along_matrix (connection : Connection data) (velocity : Point Rational) :
    connection.along velocity =
      let x := slope coefficient point 0
      let y := slope coefficient point 1
      ⟨velocity.x * x + velocity.y * y, velocity.x * y - velocity.y * x,
        -(velocity.x * y - velocity.y * x), velocity.x * x + velocity.y * y⟩ := by
  dsimp only [Connection.along]
  rewrite [coefficients connection 0, coefficients connection 1]
  dsimp only [Connection.formMatrix]
  simp only [-eq_self, -iff_self,
    ite_eq_left (show (0 : Fin 2).val = 0 from rfl), ite_eq_right (by decide : (1 : Fin 2).val ≠ 0)]
  apply Matrix.ext <;> dsimp only [Matrix.add, Matrix.scalarScale] <;> ring1

/-- The angular form of an actual conformal covariant derivative adds the original connection contraction.

The original field value is nonzero in the same coordinate pair. Its actual
derivative and velocity remain supplied; the retained connection matrices
contribute their rotational scalar, while their radial scalar cancels.
-/
theorem angular_covariantDerivative (connection : Connection data)
    (velocity value derivative : Point Rational)
    (nonzero : (⟨value.x, value.y⟩ : Pair Rational 1) ≠ 0) :
    Turn.Differential.eta (⟨value.x, value.y⟩ : Pair Rational 1)
        ⟨(connection.covariantDerivative velocity value derivative).x,
          (connection.covariantDerivative velocity value derivative).y⟩ =
      Turn.Differential.eta (⟨value.x, value.y⟩ : Pair Rational 1) ⟨derivative.x, derivative.y⟩ -
        velocity.x * slope coefficient point 1 + velocity.y * slope coefficient point 0 := by
  have normNonzero := Turn.Differential.denominator_nonzero (by decide : (0 : Rational) < 1)
    (⟨value.x, value.y⟩ : Pair Rational 1) nonzero
  have norm : (⟨value.x, value.y⟩ : Pair Rational 1).norm = value.x * value.x + value.y * value.y := by
    change value.x * value.x + 1 * value.y * value.y = _
    ring1
  rewrite [norm] at normNonzero
  dsimp only [Connection.covariantDerivative]
  rewrite [along_matrix]
  dsimp only [Turn.Differential.eta, Pair.norm]
  have denominator : value.x * value.x + 1 * value.y * value.y =
      value.x * value.x + value.y * value.y := by ring1
  rewrite [denominator]
  simp only [Fraction.Field.div_eq_mul_inv_direct]
  calc
    _ = (value.x * derivative.y - value.y * derivative.x) *
          (value.x * value.x + value.y * value.y)⁻¹ +
        (-velocity.x * slope coefficient point 1 + velocity.y * slope coefficient point 0) *
          ((value.x * value.x + value.y * value.y) *
            (value.x * value.x + value.y * value.y)⁻¹) := by ring1
    _ = _ := by
      rewrite [Fraction.Field.mul_inv_cancel _ normNonzero]
      ring1

end Purelib.Geometry.Plane.Metric.Connection.Conformal

namespace Purelib.Geometry.Plane.Metric.Connection.Conformal

open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Curve (RationalCurve)

/-- A genuine scalar product jet removes the same actual conformal connection's dilation.

The metric coefficient and its original differential remain unchanged. The
supplied scalar value and first jet agree with its actual dilation, and the
two original denominator domains justify the saved product's point and
formal derivative. No parallel equation or square-coefficient index is assumed.
-/
theorem normalized_product_tangent
    {coefficient : RationalFunction 2} {point : Point Rational}
    {admitted : (Field.conformal coefficient).Admitted point}
    {data : Field.Differential (Field.conformal coefficient) point admitted}
    (connection : Connection data) (velocity : Point Rational)
    (scalar field : RationalCurve) (scalarDifferential : scalar.Differential)
    (fieldDifferential : field.Differential) (productDifferential : (scalar.mul field).Differential)
    (time : Rational) (scalarDefined : scalar.denominatorAt time ≠ 0) (fieldDefined : field.denominatorAt time ≠ 0)
    (factor derivative : Rational) (scalarValue : scalar.point time = (⟨factor, 0⟩ : Canonical))
    (scalarJet : scalarDifferential.tangent time = (⟨derivative, 0⟩ : Canonical))
    (derivativeOriginal : derivative = factor *
      (velocity.x * slope coefficient point 0 + velocity.y * slope coefficient point 1)) :
    let actual := connection.covariantDerivative velocity
      ⟨(field.point time).re, (field.point time).im⟩
      ⟨(fieldDifferential.tangent time).re, (fieldDifferential.tangent time).im⟩
    (⟨factor * actual.x, factor * actual.y⟩ : Canonical) =
      productDifferential.tangent time +
        (⟨0, (connection.along velocity).c⟩ : Canonical) * (scalar.mul field).point time := by
  have productJet := scalarDifferential.tangent_mul fieldDifferential productDifferential time
    scalarDefined fieldDefined
  have productValue := scalar.point_mul field time scalarDefined fieldDefined
  rewrite [scalarValue, scalarJet] at productJet
  rewrite [scalarValue] at productValue
  dsimp only
  rewrite [Connection.covariantDerivative, along_matrix connection velocity, productJet, productValue,
    derivativeOriginal]
  apply Canonical.ext
  all_goals
    simp only [Gaussian.Basic.mul_re, Gaussian.Basic.mul_im, Gaussian.Basic.add_re, Gaussian.Basic.add_im]
    ring1

end Purelib.Geometry.Plane.Metric.Connection.Conformal
