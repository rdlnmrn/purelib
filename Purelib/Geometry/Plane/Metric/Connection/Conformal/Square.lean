module

public import Purelib.Geometry.Plane.Metric.Connection.Conformal
public import Purelib.RationalFunctions.Curve.Differential
import Purelib.RationalFunctions.Multivariate.Differential
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-!
# Normalized connection of rational square-conformal metrics

The original rational factor determines the metric coefficient by its actual
product. The supplied Levi–Civita cache and original curve differential give
the dilation and rotation coefficients. Multiplying a coordinate vector by
the same factor removes the dilation term by the genuine product rule.
-/

public section

namespace Purelib.Geometry.Plane.Metric.Connection.Conformal.Square

open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane.Metric renaming Gram → GramForm

/-- The directional derivative of the original rational scale, using its actual coordinate partials. -/
@[expose] def variation (scale : RationalFunction 2) (point velocity : Point Rational) : Rational :=
  (scale.derivative 0).eval (Point.environment point) * velocity.x +
    (scale.derivative 1).eval (Point.environment point) * velocity.y

/-- The normalized rotation coefficient of the original square-conformal connection. -/
@[expose] def angular (scale : RationalFunction 2) (point velocity : Point Rational) : Rational :=
  ((scale.derivative 0).eval (Point.environment point) * velocity.y -
    (scale.derivative 1).eval (Point.environment point) * velocity.x) /
      scale.eval (Point.environment point)

/-- The actual product-rule derivative of the scale times an original vector field. -/
@[expose] def normalizedDerivative (scale : RationalFunction 2) (point velocity value derivative : Point Rational) :
    Point Rational :=
  let factor := scale.eval (Point.environment point)
  let slope := variation scale point velocity
  ⟨factor * derivative.x + slope * value.x, factor * derivative.y + slope * value.y⟩

/-- The original square coefficient has its true logarithmic half-slope without taking a square root. -/
theorem slope (scale : RationalFunction 2) (point : Point Rational) (direction : Fin 2)
    (defined : scale.Defined (Point.environment point))
    (nonzero : scale.eval (Point.environment point) ≠ 0) :
    Conformal.slope (RationalFunction.mul scale scale) point direction =
      (scale.derivative direction).eval (Point.environment point) /
        scale.eval (Point.environment point) := by
  dsimp only [Conformal.slope]
  rewrite [RationalFunction.derivative_eval_mul _ _ _ _ defined defined,
    RationalFunction.eval_mul, Fraction.Field.inv_mul_direct]
  have cancel := Fraction.Field.mul_inv_cancel _ nonzero
  simp only [Fraction.Field.div_eq_mul_inv_direct]
  calc
    _ = ((scale.derivative direction).eval (Point.environment point) *
        (scale.eval (Point.environment point))⁻¹) *
        (scale.eval (Point.environment point) * (scale.eval (Point.environment point))⁻¹) *
          (2 * (2 : Rational)⁻¹) := by ring1
    _ = _ := by rewrite [cancel, show 2 * (2 : Rational)⁻¹ = 1 by decide]; ring1

variable {scale : RationalFunction 2} {point : Point Rational}
variable {admitted : (Field.conformal (RationalFunction.mul scale scale)).Admitted point}
variable {data : Field.Differential (Field.conformal (RationalFunction.mul scale scale)) point admitted}

/-- The supplied connection contracts to its derived dilation and alternating rotation matrix. -/
theorem along (connection : Connection data) (velocity : Point Rational)
    (defined : scale.Defined (Point.environment point))
    (nonzero : scale.eval (Point.environment point) ≠ 0) :
    connection.along velocity =
      let dilation := variation scale point velocity / scale.eval (Point.environment point)
      let rotation := angular scale point velocity
      ⟨dilation, -rotation, rotation, dilation⟩ := by
  rewrite [Connection.along, Conformal.coefficients connection 0, Conformal.coefficients connection 1,
    slope scale point 0 defined nonzero, slope scale point 1 defined nonzero]
  dsimp only [Connection.formMatrix, variation, angular, Matrix.add, Matrix.scalarScale]
  simp only [-eq_self, -iff_self, ite_eq_left (show (0 : Fin 2).val = 0 from rfl),
    ite_eq_right (show (1 : Fin 2).val ≠ 0 by decide), Fraction.Field.div_eq_mul_inv_direct]
  apply Matrix.ext <;> ring1

/-- Multiplication by the original metric scale removes the actual connection's dilation term.

The derivative on the right is the product rule for the same scale and vector.
The remaining alternating action has the coefficient derived from the actual
original partial and connection caches; no parallel equation is an input.
-/
theorem normalized_covariantDerivative (connection : Connection data)
    (velocity value derivative : Point Rational)
    (defined : scale.Defined (Point.environment point))
    (nonzero : scale.eval (Point.environment point) ≠ 0) :
    let factor := scale.eval (Point.environment point)
    let normalized := normalizedDerivative scale point velocity value derivative
    let rotation := angular scale point velocity
    let actual := connection.covariantDerivative velocity value derivative
    (⟨factor * actual.x, factor * actual.y⟩ : Point Rational) =
      ⟨normalized.x - rotation * (factor * value.y),
        normalized.y + rotation * (factor * value.x)⟩ := by
  dsimp only [Connection.covariantDerivative]
  rewrite [along connection velocity defined nonzero]
  have cancel := Fraction.Field.mul_inv_cancel _ nonzero
  dsimp only [normalizedDerivative]
  simp only [Fraction.Field.div_eq_mul_inv_direct]
  apply Point.ext
  · calc
      _ = scale.eval (Point.environment point) * derivative.x +
          (variation scale point velocity * value.x) *
            (scale.eval (Point.environment point) * (scale.eval (Point.environment point))⁻¹) -
          angular scale point velocity * (scale.eval (Point.environment point) * value.y) := by ring1
      _ = _ := by rewrite [cancel]; ring1
  · calc
      _ = scale.eval (Point.environment point) * derivative.y +
          (variation scale point velocity * value.y) *
            (scale.eval (Point.environment point) * (scale.eval (Point.environment point))⁻¹) +
          angular scale point velocity * (scale.eval (Point.environment point) * value.x) := by ring1
      _ = _ := by rewrite [cancel]; ring1

/-- The original square-conformal connection commutes with a retained constant Gaussian factor.

The original metric and connection caches derive the dilation/rotation matrix.
Constant complex multiplication commutes with that actual matrix, and the
same factor multiplies the supplied genuine coordinate derivative.
-/
theorem covariantDerivative_mul (connection : Connection data) (velocity : Point Rational)
    (factor value derivative : Canonical)
    (defined : scale.Defined (Point.environment point))
    (nonzero : scale.eval (Point.environment point) ≠ 0) :
    connection.covariantDerivative velocity
      ⟨(factor * value).re, (factor * value).im⟩
      ⟨(factor * derivative).re, (factor * derivative).im⟩ =
        let actual := connection.covariantDerivative velocity ⟨value.re, value.im⟩ ⟨derivative.re, derivative.im⟩
        (⟨(factor * (⟨actual.x, actual.y⟩ : Canonical)).re,
          (factor * (⟨actual.x, actual.y⟩ : Canonical)).im⟩ : Point Rational) := by
  dsimp only [Connection.covariantDerivative]
  rewrite [along connection velocity defined nonzero]
  dsimp only
  simp only [Gaussian.Basic.mul_re, Gaussian.Basic.mul_im]
  apply Point.ext <;> ring1

/-- Read the normalized coefficient along the same original rational curve and its supplied quotient tangent. -/
@[expose] def curveAngular (scale : RationalFunction 2) {curve : RationalCurve}
    (differential : curve.Differential) (time : Rational) : Rational :=
  let position := curve.point time
  let velocity := differential.tangent time
  angular scale ⟨position.re, position.im⟩ ⟨velocity.re, velocity.im⟩

namespace Gram

/-- The normalized connection coefficient retains the actual fixed Gram determinant parameter.

The same supplied scale partials and original constant Gram entries give
this rational form. Its denominator is the original positive determinant;
no orthonormal frame or square-root normalization is introduced.
-/
@[expose] def angular (form : GramForm Rational) (scale : RationalFunction 2)
    (point velocity : Point Rational) : Rational :=
  let x := (scale.derivative 0).eval (Point.environment point) / scale.eval (Point.environment point)
  let y := (scale.derivative 1).eval (Point.environment point) / scale.eval (Point.environment point)
  ((form.matrix.b * x - form.matrix.a * y) * velocity.x +
    (form.matrix.d * x - form.matrix.b * y) * velocity.y) / form.determinant

/-- The same fixed-Gram alternating generator is skew for the original metric matrix. -/
private theorem compatible (form : GramForm Rational) (scalar dilation rotation : Rational) :
    let matrix : Matrix Rational :=
      ⟨dilation - form.matrix.b * rotation, -form.matrix.d * rotation,
        form.matrix.a * rotation, dilation + form.matrix.b * rotation⟩
    Matrix.add (Matrix.mul matrix.transpose (Matrix.scalarScale scalar form.matrix))
      (Matrix.mul (Matrix.scalarScale scalar form.matrix) matrix) =
        Matrix.scalarScale (2 * scalar * dilation) form.matrix := by
  dsimp only
  rewrite [show form.matrix = ⟨form.matrix.a, form.matrix.b, form.matrix.b, form.matrix.d⟩ from
    Matrix.ext rfl rfl form.symmetric rfl]
  apply Matrix.ext <;> dsimp only [Matrix.add, Matrix.mul, Matrix.transpose, Matrix.scalarScale] <;> ring1

/-- The two actual Gram-normalized scalar generators obey the original coordinate torsion incidences. -/
private theorem torsion (form : GramForm Rational) (nonzero : form.determinant ≠ 0) (x y : Rational) :
    let first := (form.matrix.b * x - form.matrix.a * y) / form.determinant
    let second := (form.matrix.d * x - form.matrix.b * y) / form.determinant
    (-form.matrix.d * first = y - form.matrix.b * second ∧
      x + form.matrix.b * first = form.matrix.a * second) := by
  dsimp only
  have first := Fraction.Field.div_mul_cancel_of_ne
    (form.matrix.b * x - form.matrix.a * y) form.determinant nonzero
  have second := Fraction.Field.div_mul_cancel_of_ne
    (form.matrix.d * x - form.matrix.b * y) form.determinant nonzero
  constructor
  · apply Fraction.Field.mul_right_cancel_of_ne nonzero
    calc
      _ = -form.matrix.d *
          (((form.matrix.b * x - form.matrix.a * y) / form.determinant) * form.determinant) := by ring1
      _ = -form.matrix.d * (form.matrix.b * x - form.matrix.a * y) := congrArg (-form.matrix.d * ·) first
      _ = y * form.determinant - form.matrix.b * (form.matrix.d * x - form.matrix.b * y) := by
        rewrite [form.determinant_coordinate]; ring1
      _ = y * form.determinant - form.matrix.b *
          (((form.matrix.d * x - form.matrix.b * y) / form.determinant) * form.determinant) :=
        congrArg (fun value => y * form.determinant - form.matrix.b * value) second.symm
      _ = _ := by ring1
  · apply Fraction.Field.mul_right_cancel_of_ne nonzero
    calc
      _ = x * form.determinant + form.matrix.b *
          (((form.matrix.b * x - form.matrix.a * y) / form.determinant) * form.determinant) := by ring1
      _ = x * form.determinant + form.matrix.b * (form.matrix.b * x - form.matrix.a * y) :=
        congrArg (fun value => x * form.determinant + form.matrix.b * value) first
      _ = form.matrix.a * (form.matrix.d * x - form.matrix.b * y) := by
        rewrite [form.determinant_coordinate]; ring1
      _ = form.matrix.a *
          (((form.matrix.d * x - form.matrix.b * y) / form.determinant) * form.determinant) :=
        congrArg (form.matrix.a * ·) second.symm
      _ = _ := by ring1

variable {form : GramForm Rational} {scale : RationalFunction 2} {point : Point Rational}
variable {admitted : (Field.conformalGram form (RationalFunction.mul scale scale)).Admitted point}
variable {data : Field.Differential (Field.conformalGram form (RationalFunction.mul scale scale)) point admitted}

/-- The original scalar-Gram metric caches derive its two genuine coordinate connection generators. -/
private theorem forms (connection : Connection data) (positive : form.Positive)
    (defined : scale.Defined (Point.environment point)) (nonzero : scale.eval (Point.environment point) ≠ 0) :
    let x := (scale.derivative 0).eval (Point.environment point) / scale.eval (Point.environment point)
    let y := (scale.derivative 1).eval (Point.environment point) / scale.eval (Point.environment point)
    let first := (form.matrix.b * x - form.matrix.a * y) / form.determinant
    let second := (form.matrix.d * x - form.matrix.b * y) / form.determinant
    Connection.formMatrix (connection.coefficients.get 0) (connection.coefficients.get 1) 0 =
      ⟨x - form.matrix.b * first, -form.matrix.d * first, form.matrix.a * first, x + form.matrix.b * first⟩ ∧
    Connection.formMatrix (connection.coefficients.get 0) (connection.coefficients.get 1) 1 =
      ⟨y - form.matrix.b * second, -form.matrix.d * second, form.matrix.a * second, y + form.matrix.b * second⟩ := by
  let value := scale.eval (Point.environment point)
  let x := (scale.derivative 0).eval (Point.environment point) / value
  let y := (scale.derivative 1).eval (Point.environment point) / value
  let first := (form.matrix.b * x - form.matrix.a * y) / form.determinant
  let second := (form.matrix.d * x - form.matrix.b * y) / form.determinant
  have incidences := torsion form positive.2.ne' x y
  have metric : data.form.matrix = Matrix.scalarScale (value * value) form.matrix := by
    rewrite [data.form_eq, Field.ConformalGram.formAt, RationalFunction.eval_mul]
    apply Matrix.ext
    · rfl
    · rfl
    · change value * value * form.matrix.b = value * value * form.matrix.c
      rewrite [form.symmetric]; rfl
    · rfl
  have firstBank (direction : Fin 2) : data.first.get direction =
      Matrix.scalarScale (2 * value * (scale.derivative direction).eval (Point.environment point)) form.matrix := by
    rewrite [data.first_original, Field.ConformalGram.derivative form (RationalFunction.mul scale scale) point
      (RationalFunction.defined_mul _ _ _ defined defined),
      RationalFunction.derivative_eval_mul _ _ _ _ defined defined]
    apply Matrix.ext <;> dsimp only [Matrix.scalarScale] <;> ring1
  have payment (derivative : Rational) : (value * value) * (derivative / value) = value * derivative := by
    change (value * value) * (derivative * value⁻¹) = value * derivative
    calc
      _ = (value * derivative) * (value * value⁻¹) := by ring1
      _ = _ := by rewrite [Fraction.Field.mul_inv_cancel value nonzero, Fraction.Field.mul_one_direct]; rfl
  apply connection.forms_eq_of_compatible
    ⟨x - form.matrix.b * first, -form.matrix.d * first, form.matrix.a * first, x + form.matrix.b * first⟩
    ⟨y - form.matrix.b * second, -form.matrix.d * second, form.matrix.a * second, y + form.matrix.b * second⟩
    incidences.1 incidences.2
  · rewrite [metric, compatible, firstBank]
    apply congrArg (fun factor : Rational => Matrix.scalarScale factor form.matrix)
    calc
      _ = 2 * (value * (scale.derivative 0).eval (Point.environment point)) := by ring1
      _ = 2 * ((value * value) * ((scale.derivative 0).eval (Point.environment point) / value)) :=
        congrArg (2 * ·) (payment ((scale.derivative 0).eval (Point.environment point))).symm
      _ = _ := by dsimp only [x]; ring1
  · rewrite [metric, compatible, firstBank]
    apply congrArg (fun factor : Rational => Matrix.scalarScale factor form.matrix)
    calc
      _ = 2 * (value * (scale.derivative 1).eval (Point.environment point)) := by ring1
      _ = 2 * ((value * value) * ((scale.derivative 1).eval (Point.environment point) / value)) :=
        congrArg (2 * ·) (payment ((scale.derivative 1).eval (Point.environment point))).symm
      _ = _ := by dsimp only [y]; ring1

/-- The same supplied scalar-Gram connection contracts to dilation plus its actual determinant-parameter generator.

The original metric and first partial caches determine the connection by
metric compatibility and torsion uniqueness. The scale domain and original
positive Gram determinant justify only the displayed rational cancellations.
-/
theorem along (connection : Connection data) (positive : form.Positive)
    (velocity : Point Rational) (defined : scale.Defined (Point.environment point))
    (nonzero : scale.eval (Point.environment point) ≠ 0) :
    connection.along velocity =
      let dilation := variation scale point velocity / scale.eval (Point.environment point)
      let rotation := angular form scale point velocity
      ⟨dilation - form.matrix.b * rotation, -form.matrix.d * rotation,
        form.matrix.a * rotation, dilation + form.matrix.b * rotation⟩ := by
  have original := forms connection positive defined nonzero
  rewrite [Connection.along]
  dsimp only
  rewrite [original.1, original.2]
  dsimp only [variation, angular, Matrix.add, Matrix.scalarScale]
  simp only [Fraction.Field.div_eq_mul_inv_direct]
  apply Matrix.ext <;> ring1

/-- The original fixed-Gram frame removes the same scale's dilation from the actual covariant derivative.

The coordinate pair is the original Gram turn at its first axis, retaining
parameter `form.determinant`. Multiplication by the supplied scale gives
its actual metric normalization; the genuine connection coefficient acts
through the same quadratic pair multiplication, including cross terms.
-/
theorem normalized_covariantDerivative (connection : Connection data) (positive : form.Positive)
    (velocity value derivative : Point Rational) (defined : scale.Defined (Point.environment point))
    (nonzero : scale.eval (Point.environment point) ≠ 0) :
    let factor := scale.eval (Point.environment point)
    let actual := connection.covariantDerivative velocity value derivative
    let normalized := Conformal.Square.normalizedDerivative scale point velocity value derivative
    form.turn ⟨1, 0⟩ ⟨factor * actual.x, factor * actual.y⟩ =
      form.turn ⟨1, 0⟩ normalized +
        (⟨0, angular form scale point velocity⟩ : Pair Rational form.determinant) *
          Pair.scale factor (form.turn ⟨1, 0⟩ value) := by
  let factor := scale.eval (Point.environment point)
  let dilation := variation scale point velocity / factor
  let rotation := angular form scale point velocity
  have cancellation : factor * dilation = variation scale point velocity := by
    change factor * (variation scale point velocity / factor) = _
    change factor * (variation scale point velocity * factor⁻¹) = _
    calc
      _ = variation scale point velocity * (factor * factor⁻¹) := by ring1
      _ = _ := by rewrite [Fraction.Field.mul_inv_cancel factor nonzero, Fraction.Field.mul_one_direct]; rfl
  dsimp only [Connection.covariantDerivative]
  rewrite [along connection positive velocity defined nonzero]
  dsimp only [Conformal.Square.normalizedDerivative, GramForm.turn, GramForm.pairing,
    Point.Determinant.positionDeterminant]
  rewrite [form.symmetric]
  have addZero (value : Rational) : value + 0 = value := by ring1
  have subZero (value : Rational) : value - 0 = value := by ring1
  have zeroSub (value : Rational) : 0 - value = -value := by ring1
  apply Pair.ext
  all_goals
    simp only [-eq_self, -iff_self, Pair.add_re, Pair.add_im, Pair.mul_re, Pair.mul_im,
      Pair.scale, Fraction.Field.mul_one_direct, Fraction.Field.one_mul,
      Fraction.Field.mul_zero_direct, Fraction.Field.zero_mul_direct,
      Fraction.Field.zero_add, addZero, subZero, zeroSub]
  · change form.matrix.a * (factor *
        (derivative.x + (dilation - form.matrix.b * rotation) * value.x + (-form.matrix.d * rotation) * value.y)) +
      form.matrix.b * (factor *
        (derivative.y + form.matrix.a * rotation * value.x + (dilation + form.matrix.b * rotation) * value.y)) =
      form.matrix.a * (factor * derivative.x + variation scale point velocity * value.x) +
        form.matrix.b * (factor * derivative.y + variation scale point velocity * value.y) -
          form.determinant * rotation * (factor * value.y)
    calc
      _ = form.matrix.a * factor * derivative.x + form.matrix.b * factor * derivative.y +
          (factor * dilation) * (form.matrix.a * value.x + form.matrix.b * value.y) -
          (form.matrix.a * form.matrix.d - form.matrix.b * form.matrix.b) * rotation * factor * value.y := by ring1
      _ = _ := by rewrite [cancellation, form.determinant_coordinate]; ring1
  · change factor *
        (derivative.y + form.matrix.a * rotation * value.x + (dilation + form.matrix.b * rotation) * value.y) =
      factor * derivative.y + variation scale point velocity * value.y +
        rotation * (factor * (form.matrix.a * value.x + form.matrix.b * value.y))
    calc
      _ = factor * derivative.y + (factor * dilation) * value.y +
          rotation * factor * (form.matrix.a * value.x + form.matrix.b * value.y) := by ring1
      _ = _ := by rewrite [cancellation]; ring1

end Gram

end Purelib.Geometry.Plane.Metric.Connection.Conformal.Square
