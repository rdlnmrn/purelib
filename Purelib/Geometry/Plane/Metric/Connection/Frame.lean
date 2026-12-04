module
import Purelib.Data.Rat.Bounds.Square
import Purelib.Geometry.Plane.Metric.Bounds
public import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field

public import Purelib.Geometry.Plane.Metric.Connection
public import Purelib.Geometry.Plane.Metric.Frame
public import Purelib.Geometry.Plane.Metric.Field.DeterminantFactor.Frame
import Purelib.Geometry.Plane.Metric.Connection.Scaled
import Purelib.RationalFunctions.Multivariate.Differential
import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.Geometry.Rational.Plane.Turn.Differential
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-!
# Differentiating retained rational metric frames

The same metric first bank and connection give the actual coordinate-frame
variation along a supplied velocity. A nonzero field's turning keeps its
original quadratic parameter and splits into its covariant quotient and
the retained connection contraction. No coordinate map is required.
-/

public section

namespace Purelib.Geometry.Plane.Metric.Connection.Frame

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data.Rat
open Purelib.Geometry.Rational.Plane
open Purelib.LinearAlgebra.Coordinates2 (Matrix)

variable {metric : Field} {point : Point Rational} {admitted : metric.Admitted point}
variable {data : Field.Differential metric point admitted} {parameter : Rational}

/-- Vary the original coordinate frame using its same metric first bank and connection trace.

The original frame supplies its density as the last matrix entry. Both
metric entries differentiate along the supplied velocity, and the genuine
connection determines the density trace term. The original metric and
frame owners remain unchanged.
-/
@[expose] def variation (connection : Connection data)
    {parameterMap : Pair.ParameterMap Rational data.form.determinant parameter}
    (frame : Gram.Frame data.form parameterMap (⟨1, 0⟩ : Point Rational))
    (velocity : Point Rational) : Matrix Rational :=
  let metricVariation := data.firstVariation velocity
  ⟨metricVariation.a, metricVariation.b, 0, frame.map.matrix.d * (connection.along velocity).trace⟩

/-- The supplied actual metric and density contractions give the finite coordinate frame-turning correction. -/
private theorem turningCorrection (a b c lambda p q dp dq source : Rational)
    (form variation : Matrix Rational) (aNonzero : a ≠ 0) (sourceNonzero : source ≠ 0)
    (source_eq : source = a * p * p + 2 * b * p * q + c * q * q)
    (first_eq : variation.a = 2 * (a * form.a + b * form.c))
    (mixed_eq : variation.b = a * form.b + b * form.d + b * form.a + c * form.c) :
    ((a * p + b * q) * (lambda * (form.a + form.d) * q + lambda * dq) -
      (lambda * q) * (variation.a * p + variation.b * q + a * dp + b * dq)) / (a * source) =
      (lambda / source) *
        (form.c * p * p + (form.d - form.a) * p * q - form.b * q * q + p * dq - q * dp) -
      (lambda / a) * form.c := by
  have nonzero := Fraction.Field.mul_ne_zero_direct aNonzero sourceNonzero
  apply Fraction.Field.mul_right_cancel_of_ne nonzero
  calc
    _ = (a * p + b * q) * (lambda * (form.a + form.d) * q + lambda * dq) -
        (lambda * q) * (variation.a * p + variation.b * q + a * dp + b * dq) :=
      Fraction.Field.div_mul_cancel_of_ne _ _ nonzero
    _ = lambda * a *
        (form.c * p * p + (form.d - form.a) * p * q - form.b * q * q + p * dq - q * dp) -
        lambda * source * form.c := by
      rewrite [first_eq, mixed_eq, source_eq]
      ring1
    _ = ((lambda / source) * source) * a *
        (form.c * p * p + (form.d - form.a) * p * q - form.b * q * q + p * dq - q * dp) -
        ((lambda / a) * a) * source * form.c := by
      rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ sourceNonzero,
        Fraction.Field.div_mul_cancel_of_ne _ _ aNonzero]
      rfl
    _ = _ := by ring1

/-- The same metric frame splits a nonzero field's actual turning into its covariant and connection terms.

The field and its derivative retain their original coordinates. Metric
compatibility supplies the frame variation for the actual velocity; the
frame's pairing identity supplies the denominator. All axes and the
original quadratic parameter are retained, without a path or integral
relation as an input.
-/
theorem turning (connection : Connection data)
    (parameterMap : Pair.ParameterMap Rational data.form.determinant parameter)
    (frame : Gram.Frame data.form parameterMap (⟨1, 0⟩ : Point Rational))
    (velocity value derivative : Point Rational) (nonzero : value ≠ ⟨0, 0⟩) :
    let position := Point.Vector.transform frame.map.matrix value
    let variation := Point.Vector.transform (variation connection frame velocity) value
    let tangent := Point.Vector.transform frame.map.matrix derivative
    Turn.Differential.eta (⟨position.x, position.y⟩ : Pair Rational parameter)
      ⟨variation.x + tangent.x, variation.y + tangent.y⟩ =
      (frame.map.matrix.d / data.form.quadrance value) *
        Point.Determinant.positionDeterminant value
          (connection.covariantDerivative velocity value derivative) -
      (frame.map.matrix.d / data.form.matrix.a) *
        (connection.along velocity).c := by
  have matrix : frame.map.matrix =
      ⟨data.form.matrix.a, data.form.matrix.b, 0, frame.map.matrix.d⟩ := by
    have original := frame.first_axis_matrix
    exact original.trans (Matrix.ext rfl rfl rfl (congrArg Matrix.d original).symm)
  have quadrance : frame.quadrance = data.form.matrix.a := by
    rewrite [frame.quadrance_eq]
    dsimp only [Gram.quadrance, Gram.pairing]
    ring1
  have norm : (⟨(Point.Vector.transform frame.map.matrix value).x,
      (Point.Vector.transform frame.map.matrix value).y⟩ : Pair Rational parameter).norm =
      data.form.matrix.a * data.form.quadrance value := by
    apply (frame.pairing value value).trans
    exact congrArg (fun scale : Rational => scale * data.form.quadrance value) quadrance
  have sourceValue : data.form.quadrance value =
      data.form.matrix.a * value.x * value.x +
        2 * data.form.matrix.b * value.x * value.y + data.form.matrix.d * value.y * value.y := by
    dsimp only [Gram.quadrance, Gram.pairing]
    rewrite [data.form.symmetric]
    ring1
  have compatibility : data.firstVariation velocity =
      Matrix.add (Matrix.mul (connection.along velocity).transpose data.form.matrix)
        (Matrix.mul data.form.matrix (connection.along velocity)) := by
    dsimp only [Field.Differential.firstVariation]
    rewrite [connection.form_metric_compatibility 0, connection.form_metric_compatibility 1]
    apply Matrix.ext
    all_goals dsimp only [Connection.along, Matrix.add, Matrix.mul, Matrix.transpose, Matrix.scalarScale]
    all_goals ring1
  have first := congrArg Matrix.a compatibility
  have mixed := congrArg Matrix.b compatibility
  dsimp only [Matrix.add, Matrix.mul, Matrix.transpose] at first mixed
  rewrite [data.form.symmetric] at first
  have firstVariation : (data.firstVariation velocity).a =
      2 * (data.form.matrix.a * (connection.along velocity).a +
        data.form.matrix.b * (connection.along velocity).c) :=
    first.trans (by ring1)
  have mixedVariation : (data.firstVariation velocity).b =
      data.form.matrix.a * (connection.along velocity).b +
        data.form.matrix.b * (connection.along velocity).d +
        data.form.matrix.b * (connection.along velocity).a +
        data.form.matrix.d * (connection.along velocity).c :=
    mixed.trans (by ring1)
  have calculation := turningCorrection data.form.matrix.a data.form.matrix.b
    data.form.matrix.d frame.map.matrix.d value.x value.y derivative.x derivative.y
    (data.form.quadrance value) (connection.along velocity)
    (data.firstVariation velocity) data.positive.1.ne'
    (data.form.quadrance_pos data.positive value nonzero).ne'
    sourceValue firstVariation mixedVariation
  dsimp only
  dsimp only [Turn.Differential.eta]
  rewrite [norm]
  dsimp only [variation, Point.Vector.transform]
  rewrite [matrix]
  dsimp only [Point.Vector.transform, Matrix.trace]
  apply Eq.trans (b :=
    ((data.form.matrix.a * value.x + data.form.matrix.b * value.y) *
        (frame.map.matrix.d * ((connection.along velocity).a +
          (connection.along velocity).d) * value.y +
          frame.map.matrix.d * derivative.y) - frame.map.matrix.d * value.y *
        ((data.firstVariation velocity).a * value.x +
          (data.firstVariation velocity).b * value.y +
          data.form.matrix.a * derivative.x + data.form.matrix.b * derivative.y)) /
      (data.form.matrix.a * data.form.quadrance value))
  · apply congrArg (fun numerator : Rational => numerator /
      (data.form.matrix.a * data.form.quadrance value))
    ring1
  · apply calculation.trans
    dsimp only [Point.Determinant.positionDeterminant, Connection.covariantDerivative,
      Connection.along]
    ring1

/-- Metric-compatible scalar contractions give both components of the original moving-frame residual. -/
private theorem covariant_components (a b c density parameter p q dp dq : Rational)
    (form first : Matrix Rational) (aNonzero : a ≠ 0)
    (determinant : a * c - b * b = parameter * density * density)
    (first_eq : first.a = 2 * (a * form.a + b * form.c))
    (mixed_eq : first.b = a * form.b + b * form.d + b * form.a + c * form.c) :
    let rate := first.a / (2 * a)
    let angular := density / a * form.c
    (⟨a * (dp + form.a * p + form.b * q) + b * (dq + form.c * p + form.d * q),
      density * (dq + form.c * p + form.d * q)⟩ : Point Rational) =
      ⟨first.a * p + first.b * q + a * dp + b * dq - rate * (a * p + b * q) -
          parameter * angular * (density * q),
        density * form.trace * q + density * dq - rate * (density * q) + angular * (a * p + b * q)⟩ := by
  let rate := first.a / (2 * a)
  let angular := density / a * form.c
  have rateScaled : rate * a = first.a / 2 := by
    apply Fraction.Field.mul_right_cancel_of_ne (show (2 : Rational) ≠ 0 by decide)
    calc
      _ = (first.a / (2 * a)) * (2 * a) := by dsimp only [rate]; ring1
      _ = first.a := Fraction.Field.div_mul_cancel_of_ne _ _
        (Fraction.Field.mul_ne_zero_direct (by decide) aNonzero)
      _ = (first.a / 2) * 2 := (Fraction.Field.div_mul_cancel_of_ne _ _ (by decide)).symm
  have half : first.a / 2 = a * form.a + b * form.c := by
    apply Fraction.Field.mul_right_cancel_of_ne (show (2 : Rational) ≠ 0 by decide)
    calc
      _ = first.a := Fraction.Field.div_mul_cancel_of_ne _ _ (by decide)
      _ = 2 * (a * form.a + b * form.c) := first_eq
      _ = _ := by ring1
  have angularScaled : angular * a = density * form.c := by
    calc
      _ = ((density / a) * a) * form.c := by dsimp only [angular]; ring1
      _ = density * form.c := congrArg (fun value : Rational => value * form.c)
        (Fraction.Field.div_mul_cancel_of_ne _ _ aNonzero)
  dsimp only
  change (⟨_, _⟩ : Point Rational) = ⟨_ - rate * _ - parameter * angular * _,
    _ - rate * _ + angular * _⟩
  apply Point.ext
  · apply Fraction.Field.mul_right_cancel_of_ne aNonzero
    apply Eq.symm
    calc
      _ = (first.a * p + first.b * q + a * dp + b * dq) * a -
          (rate * a) * (a * p + b * q) - parameter * (angular * a) * density * q := by ring1
      _ = (a * (dp + form.a * p + form.b * q) + b * (dq + form.c * p + form.d * q)) * a +
          (a * c - b * b - parameter * density * density) * form.c * q := by
        rewrite [rateScaled, angularScaled, half, first_eq, mixed_eq]
        ring1
      _ = _ := by rewrite [determinant]; ring1
  · apply Fraction.Field.mul_right_cancel_of_ne aNonzero
    apply Eq.symm
    calc
      _ = (density * form.trace * q + density * dq) * a -
          (rate * a) * density * q + (angular * a) * (a * p + b * q) := by ring1
      _ = _ := by
        rewrite [rateScaled, angularScaled, half]
        dsimp only [Matrix.trace]
        ring1

/-- A varying retained frame gives the full covariant vector, including its genuine radial and angular rates.

The original metric first bank and connection compatibility derive the
radial coefficient. The same supplied parameter map supplies the density
and determinant identity, while the original frame variation retains the
actual velocity. No square root or parallel-field equation is assumed.
-/
theorem covariantDerivative (connection : Connection data)
    (parameterMap : Pair.ParameterMap Rational data.form.determinant parameter)
    (frame : Gram.Frame data.form parameterMap (⟨1, 0⟩ : Point Rational))
    (velocity value derivative : Point Rational) :
    let position := Point.Vector.transform frame.map.matrix value
    let variation := Point.Vector.transform (variation connection frame velocity) value
    let tangent := Point.Vector.transform frame.map.matrix derivative
    let radial := (data.firstVariation velocity).a / (2 * data.form.matrix.a)
    let angular := (frame.map.matrix.d / data.form.matrix.a) * (connection.along velocity).c
    Point.Vector.transform frame.map.matrix (connection.covariantDerivative velocity value derivative) =
      ⟨variation.x + tangent.x - radial * position.x - parameter * angular * position.y,
        variation.y + tangent.y - radial * position.y + angular * position.x⟩ := by
  have matrix : frame.map.matrix =
      ⟨data.form.matrix.a, data.form.matrix.b, 0, frame.map.matrix.d⟩ := by
    have original := frame.first_axis_matrix
    exact original.trans (Matrix.ext rfl rfl rfl (congrArg Matrix.d original).symm)
  have compatibility : data.firstVariation velocity =
      Matrix.add (Matrix.mul (connection.along velocity).transpose data.form.matrix)
        (Matrix.mul data.form.matrix (connection.along velocity)) := by
    dsimp only [Field.Differential.firstVariation]
    rewrite [connection.form_metric_compatibility 0, connection.form_metric_compatibility 1]
    apply Matrix.ext
    all_goals dsimp only [Connection.along, Matrix.add, Matrix.mul, Matrix.transpose, Matrix.scalarScale]
    all_goals ring1
  have first := congrArg Matrix.a compatibility
  have mixed := congrArg Matrix.b compatibility
  dsimp only [Matrix.add, Matrix.mul, Matrix.transpose] at first mixed
  rewrite [data.form.symmetric] at first
  have firstVariation : (data.firstVariation velocity).a =
      2 * (data.form.matrix.a * (connection.along velocity).a +
        data.form.matrix.b * (connection.along velocity).c) := first.trans (by ring1)
  have mixedVariation : (data.firstVariation velocity).b =
      data.form.matrix.a * (connection.along velocity).b +
        data.form.matrix.b * (connection.along velocity).d +
        data.form.matrix.b * (connection.along velocity).a +
        data.form.matrix.d * (connection.along velocity).c := mixed.trans (by ring1)
  have determinant : data.form.matrix.a * data.form.matrix.d - data.form.matrix.b * data.form.matrix.b =
      parameter * frame.map.matrix.d * frame.map.matrix.d := by
    have coordinates : data.form.determinant =
        data.form.matrix.a * data.form.matrix.d - data.form.matrix.b * data.form.matrix.b :=
      data.form.determinant_coordinate
    have density := congrArg Matrix.d frame.first_axis_matrix
    exact coordinates.symm.trans (parameterMap.parameter_eq.trans (by rewrite [density]; ring1))
  have actual := covariant_components data.form.matrix.a data.form.matrix.b data.form.matrix.d
    frame.map.matrix.d parameter value.x value.y derivative.x derivative.y (connection.along velocity)
    (data.firstVariation velocity) data.positive.1.ne' determinant firstVariation mixedVariation
  dsimp only
  rewrite [matrix]
  dsimp only [Point.Vector.transform, variation, Connection.covariantDerivative]
  convert actual using 1 <;> apply Point.ext <;> ring1

/-- The full retained-frame residual has exactly the original covariant metric norm in first-axis units.

Both the radial and angular terms remain in the same quadratic parameter.
The actual frame pairing and full vector identity give the norm; no
nonzero field, target error, period or curvature balance is required.
-/
theorem covariantDerivative_norm (connection : Connection data)
    (parameterMap : Pair.ParameterMap Rational data.form.determinant parameter)
    (frame : Gram.Frame data.form parameterMap (⟨1, 0⟩ : Point Rational))
    (velocity value derivative : Point Rational) :
    let position := Point.Vector.transform frame.map.matrix value
    let variation := Point.Vector.transform (variation connection frame velocity) value
    let tangent := Point.Vector.transform frame.map.matrix derivative
    let radial := (data.firstVariation velocity).a / (2 * data.form.matrix.a)
    let angular := (frame.map.matrix.d / data.form.matrix.a) * (connection.along velocity).c
    (⟨variation.x + tangent.x - radial * position.x - parameter * angular * position.y,
      variation.y + tangent.y - radial * position.y + angular * position.x⟩ : Pair Rational parameter).norm =
      data.form.matrix.a * data.form.quadrance (connection.covariantDerivative velocity value derivative) := by
  have actual := covariantDerivative connection parameterMap frame velocity value derivative
  have quadrance : frame.quadrance = data.form.matrix.a := by
    rewrite [frame.quadrance_eq]
    dsimp only [Gram.quadrance, Gram.pairing]
    ring1
  have norm := frame.pairing (connection.covariantDerivative velocity value derivative)
    (connection.covariantDerivative velocity value derivative)
  rewrite [quadrance] at norm
  dsimp only at actual ⊢
  have coordinates := congrArg (fun position : Point Rational =>
    (⟨position.x, position.y⟩ : Pair Rational parameter).norm) actual
  exact coordinates.symm.trans norm

end Purelib.Geometry.Plane.Metric.Connection.Frame

public section

namespace Purelib.Geometry.Plane.Metric.Connection.Frame

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Fraction.Order
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Rational.Plane
open Purelib.LinearAlgebra.Coordinates2 (Matrix)

variable {metric : Field} {point : Point Rational} {admitted : metric.Admitted point}
  {data : Field.Differential metric point admitted} {parameter : Rational}

/-- The full physical covariant residual bounds the actual signed frame-turning discrepancy.

The same retained frame, metric first jets and connection determine both
coefficients. The determinant factor and actual field quadrance remain
explicit. The metric pairing-determinant identity bounds the angular
projection by the complete residual, including its radial component.
-/
theorem turning_defect_sq_le (connection : Connection data)
    (parameterMap : Pair.ParameterMap Rational data.form.determinant parameter)
    (frame : Gram.Frame data.form parameterMap (⟨1, 0⟩ : Point Rational))
    (velocity value derivative : Point Rational) (nonzero : value ≠ ⟨0, 0⟩) :
    let position := Point.Vector.transform frame.map.matrix value
    let variation := Point.Vector.transform (variation connection frame velocity) value
    let tangent := Point.Vector.transform frame.map.matrix derivative
    parameter * data.form.quadrance value *
      (Turn.Differential.eta (⟨position.x, position.y⟩ : Pair Rational parameter)
        ⟨variation.x + tangent.x, variation.y + tangent.y⟩ +
          frame.map.matrix.d / data.form.matrix.a * (connection.along velocity).c) ^ 2 ≤
      data.form.quadrance (connection.covariantDerivative velocity value derivative) := by
  let residual := connection.covariantDerivative velocity value derivative
  let quadrance := data.form.quadrance value
  let area := Point.Determinant.positionDeterminant value residual
  let density := frame.map.matrix.d
  have positive : 0 < quadrance := data.form.quadrance_pos data.positive value nonzero
  have cancel : quadrance * quadrance⁻¹ = 1 := Fraction.Field.mul_inv_cancel _ positive.ne'
  have frameDensity := congrArg Matrix.d frame.first_axis_matrix
  change density = parameterMap.factor at frameDensity
  have determinant : data.form.determinant = parameter * density * density :=
    parameterMap.parameter_eq.trans (by rewrite [frameDensity]; ring1)
  have pairing := data.form.pairing_determinant value residual
  have upper : data.form.determinant * area ^ 2 ≤ quadrance * data.form.quadrance residual :=
    (show data.form.determinant * area ^ 2 = 0 + data.form.determinant * area ^ 2 by ring1).trans_le
      ((Arithmetic.add_le_add_right_direct
        (Arithmetic.sq_nonneg_direct (data.form.pairing value residual))
        (data.form.determinant * area ^ 2)).trans_eq pairing)
  have quotient : data.form.determinant * area ^ 2 / quadrance ≤ data.form.quadrance residual :=
    (Field.div_le_iff_pos positive).mpr (upper.trans_eq (Fraction.Field.mul_comm _ _))
  have splitting := turning connection parameterMap frame velocity value derivative nonzero
  dsimp only at splitting ⊢
  rewrite [splitting]
  have scalar (omega : Rational) :
      parameter * quadrance * (density / quadrance * area - omega + omega) ^ 2 =
        data.form.determinant * area ^ 2 / quadrance := by
    rewrite [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct, determinant]
    calc
      _ = (parameter * density * density * area ^ 2 * quadrance⁻¹) * (quadrance * quadrance⁻¹) := by ring1
      _ = _ := by rewrite [cancel]; ring1
  exact (scalar _).trans_le quotient

end Purelib.Geometry.Plane.Metric.Connection.Frame

public section

namespace Purelib.Geometry.Plane.Metric.Connection.Frame

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Fraction.Order
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Rational.Plane

variable {metric : Field} {point : Point Rational} {admitted : metric.Admitted point}
  {data : Field.Differential metric point admitted} {parameter : Rational}

/-- A weighted physical residual and a genuine metric floor pay the signed interval coefficient discrepancy.

The original signed width multiplies both coefficients. Squaring supplies
the nonnegative weight, so no division by width or orientation assumption
is used. Only the positive quadratic parameter and actual field floor
normalize the physical residual into coefficient units.
-/
theorem turning_coefficient_sq_le (connection : Connection data)
    (parameterMap : Pair.ParameterMap Rational data.form.determinant parameter)
    (frame : Gram.Frame data.form parameterMap (⟨1, 0⟩ : Point Rational))
    (velocity value derivative : Point Rational) (nonzero : value ≠ ⟨0, 0⟩)
    (width floor allowance : Rational) (parameterPositive : 0 < parameter) (floorPositive : 0 < floor)
    (fieldFloor : floor ≤ data.form.quadrance value)
    (residualPaid : width ^ 2 * data.form.quadrance
      (connection.covariantDerivative velocity value derivative) ≤ allowance) :
    let position := Point.Vector.transform frame.map.matrix value
    let variation := Point.Vector.transform (variation connection frame velocity) value
    let tangent := Point.Vector.transform frame.map.matrix derivative
    (width * (Turn.Differential.eta (⟨position.x, position.y⟩ : Pair Rational parameter)
      ⟨variation.x + tangent.x, variation.y + tangent.y⟩ +
        frame.map.matrix.d / data.form.matrix.a * (connection.along velocity).c)) ^ 2 ≤
      allowance / (parameter * floor) := by
  let position := Point.Vector.transform frame.map.matrix value
  let variation := Point.Vector.transform (variation connection frame velocity) value
  let tangent := Point.Vector.transform frame.map.matrix derivative
  let discrepancy := Turn.Differential.eta (⟨position.x, position.y⟩ : Pair Rational parameter)
    ⟨variation.x + tangent.x, variation.y + tangent.y⟩ +
      frame.map.matrix.d / data.form.matrix.a * (connection.along velocity).c
  have actual := turning_defect_sq_le connection parameterMap frame velocity value derivative nonzero
  have floorBound := Arithmetic.mul_le_mul_of_nonneg_right_direct
    (Arithmetic.mul_le_mul_of_nonneg_left_direct fieldFloor parameterPositive.le)
      (Arithmetic.sq_nonneg_direct discrepancy)
  have weighted := Arithmetic.mul_le_mul_of_nonneg_left_direct (floorBound.trans actual)
    (Arithmetic.sq_nonneg_direct width)
  apply (Field.le_div_iff_pos (Arithmetic.mul_pos_direct parameterPositive floorPositive)).mpr
  exact (show (width * discrepancy) ^ 2 * (parameter * floor) =
    width ^ 2 * (parameter * floor * discrepancy ^ 2) by ring1).trans_le
      (weighted.trans residualPaid)

/-- The genuine weighted covariant residual pays the two signed source coefficients in Gaussian units.

The connection and negative framed-field angular coefficients keep the
same original signed width. Actual metric and field floors normalize the
complete physical residual, including both radial and angular components.
No programme, coefficient equality, integral or output comparison is an input.
-/
theorem turning_source_normSq_le (connection : Connection data)
    (parameterMap : Pair.ParameterMap Rational data.form.determinant parameter)
    (frame : Gram.Frame data.form parameterMap (⟨1, 0⟩ : Point Rational))
    (velocity value derivative : Point Rational) (nonzero : value ≠ ⟨0, 0⟩)
    (width floor allowance : Rational) (parameterPositive : 0 < parameter) (floorPositive : 0 < floor)
    (fieldFloor : floor ≤ data.form.quadrance value)
    (residualPaid : width ^ 2 * data.form.quadrance
      (connection.covariantDerivative velocity value derivative) ≤ allowance) :
    let position := Point.Vector.transform frame.map.matrix value
    let variation := Point.Vector.transform (variation connection frame velocity) value
    let tangent := Point.Vector.transform frame.map.matrix derivative
    let omega := frame.map.matrix.d / data.form.matrix.a * (connection.along velocity).c
    Norm.Basic.normSq ((⟨width * omega, 0⟩ : Canonical) -
      ⟨-width * Turn.Differential.eta (⟨position.x, position.y⟩ : Pair Rational parameter)
        ⟨variation.x + tangent.x, variation.y + tangent.y⟩, 0⟩) ≤ allowance / (parameter * floor) := by
  have actual := turning_coefficient_sq_le connection parameterMap frame velocity value derivative nonzero
    width floor allowance parameterPositive floorPositive fieldFloor residualPaid
  have scalar (width omega eta : Rational) :
      Norm.Basic.normSq ((⟨width * omega, 0⟩ : Canonical) - ⟨-width * eta, 0⟩) =
        (width * (eta + omega)) ^ 2 := by
    rewrite [Norm.Basic.normSq_eq_canonical]
    dsimp only [Canonical.normSq]
    simp only [Basic.sub_re, Basic.sub_im]
    ring1
  exact (scalar _ _ _).trans_le actual

end Purelib.Geometry.Plane.Metric.Connection.Frame

public section

namespace Purelib.Geometry.Plane.Metric.Connection.Frame

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.Algebra.Quadratic (Pair)

variable {metric : Field} {point : Point Rational} {admitted : metric.Admitted point}
  {data : Field.Differential metric point admitted} {parameter : Rational}

/-- Signed velocity scaling scales the same retained metric-frame first variation.

The original metric differential, parameter map, frame and connection
coefficients remain fixed. The scalar may be zero; no inverse parameter,
frame reconstruction or vanishing radial rate is required.
-/
theorem variation_scale (connection : Connection data)
    {parameterMap : Pair.ParameterMap Rational data.form.determinant parameter}
    (frame : Gram.Frame data.form parameterMap (⟨1, 0⟩ : Point Rational))
    (factor : Rational) (velocity : Point Rational) :
    variation connection frame ⟨factor * velocity.x, factor * velocity.y⟩ =
      Matrix.scalarScale factor (variation connection frame velocity) := by
  apply Matrix.ext <;>
    dsimp only [variation, Field.Differential.firstVariation, Connection.along,
      Matrix.add, Matrix.scalarScale, Matrix.trace] <;> ring1

end Purelib.Geometry.Plane.Metric.Connection.Frame

public section

namespace Purelib.Geometry.Plane.Metric.Connection.Frame

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Metric
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.Algebra.Quadratic (Pair)

variable {metric : Field} {point : Point Rational} {admitted : metric.Admitted point}
  {data : Field.Differential metric point admitted} {parameter : Rational} {density : RationalFunction 2}

/-- The original canonical coframe's full directional first jet is the same retained numeric frame variation.

The supplied determinant factor, genuine density domain and original
metric first bank derive all four entries. The same connection trace
supplies the density derivative, while the supplied parameter map and
frame keep their actual density equation and cached matrix.
-/
theorem variation_of_expressions (factor : Field.DeterminantFactor.Factorization metric parameter density)
    (connection : Connection data)
    (parameterMap : Pair.ParameterMap Rational data.form.determinant parameter)
    (frame : Gram.Frame data.form parameterMap (⟨1, 0⟩ : Point Rational))
    (densityOriginal : parameterMap.factor = density.eval (Point.environment point))
    (densityDefined : density.Defined (Point.environment point)) (velocity : Point Rational) :
    Matrix.add
      (Matrix.scalarScale velocity.x (Matrix.RationalFunctions.eval (Point.environment point)
        (Matrix.map (RationalFunction.derivative 0) (Field.DeterminantFactor.frameExpressions metric density))))
      (Matrix.scalarScale velocity.y (Matrix.RationalFunctions.eval (Point.environment point)
        (Matrix.map (RationalFunction.derivative 1) (Field.DeterminantFactor.frameExpressions metric density)))) =
      variation connection frame velocity := by
  have component (direction : Fin 2) :
      Matrix.RationalFunctions.eval (Point.environment point)
        (Matrix.map (RationalFunction.derivative direction) (Field.DeterminantFactor.frameExpressions metric density)) =
        (⟨(data.first.get direction).a, (data.first.get direction).b, 0,
          density.eval (Point.environment point) *
            (Connection.formMatrix (connection.coefficients.get 0)
              (connection.coefficients.get 1) direction).trace⟩ : Matrix Rational) := by
    apply Matrix.ext
    · exact (congrArg Matrix.a (data.first_original direction)).symm
    · exact (congrArg Matrix.b (data.first_original direction)).symm
    · exact RationalFunction.derivative_eval_constant direction _ 0
    · exact Scaled.density_derivative factor data connection densityDefined direction
  have actualDensity := (congrArg Matrix.d frame.first_axis_matrix).trans densityOriginal
  rewrite [component 0, component 1]
  dsimp only [variation, Field.Differential.firstVariation, Connection.along,
    Matrix.add, Matrix.scalarScale, Matrix.trace]
  rewrite [actualDensity]
  apply Matrix.ext
  · rfl
  · rfl
  · ring1
  · ring1

end Purelib.Geometry.Plane.Metric.Connection.Frame

namespace Purelib.Geometry.Plane.Metric.Connection.Frame

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Algebra.Field
open Purelib.Geometry.Rational.Plane
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.RationalFunctions.Multivariate (RationalFunction)

/-- A positive triangular density gives its actual turning denominator and both independent density defects.

Metric compatibility and the original frame-turning calculation identify
both residual terms. Positivity and the nonzero original vector exclude
zero from the actual triangular denominator without a square-factor law.
-/
private theorem density_turning_scalar {metric : Field} {point : Point Rational}
    {admitted : metric.Admitted point} {data : Field.Differential metric point admitted}
    (connection : Connection data) (density densityVariation : Rational) (positive : 0 < density)
    (velocity value derivative : Point Rational) (nonzero : value ≠ ⟨0, 0⟩) :
    let position : Pair Rational 1 :=
      ⟨data.form.matrix.a * value.x + data.form.matrix.b * value.y, density * value.y⟩
    let tangent : Pair Rational 1 :=
      ⟨(data.firstVariation velocity).a * value.x + (data.firstVariation velocity).b * value.y +
        data.form.matrix.a * derivative.x + data.form.matrix.b * derivative.y,
        densityVariation * value.y + density * derivative.y⟩
    Turn.Differential.eta position tangent + (density / data.form.matrix.a) * (connection.along velocity).c =
      (density * data.form.matrix.a * Point.Determinant.positionDeterminant value
          (connection.covariantDerivative velocity value derivative) +
        (density / data.form.matrix.a) * (connection.along velocity).c *
          (density ^ 2 - data.form.determinant) * value.y ^ 2 +
        (densityVariation - density * (connection.along velocity).trace) * position.re * value.y) /
        position.norm := by
  let position : Pair Rational 1 :=
    ⟨data.form.matrix.a * value.x + data.form.matrix.b * value.y, density * value.y⟩
  have positionNonzero : position ≠ 0 := by
    intro zero
    have last := congrArg (fun pair : Pair Rational 1 => pair.im) zero
    change density * value.y = 0 at last
    have valueY := ExplicitField.eq_zero_of_mul_eq_zero_left positive.ne' last
    have first := congrArg (fun pair : Pair Rational 1 => pair.re) zero
    change data.form.matrix.a * value.x + data.form.matrix.b * value.y = 0 at first
    rewrite [valueY, Fraction.Field.mul_zero_direct] at first
    have stripped : data.form.matrix.a * value.x = 0 :=
      (show data.form.matrix.a * value.x = data.form.matrix.a * value.x + 0 by ring1).trans first
    have valueX := ExplicitField.eq_zero_of_mul_eq_zero_left data.positive.1.ne' stripped
    exact nonzero (Point.ext valueX valueY)
  have denominator := (Pair.norm_pos (by decide : (0 : Rational) < 1) position positionNonzero).ne'
  have compatibility : data.firstVariation velocity =
      Matrix.add (Matrix.mul (connection.along velocity).transpose data.form.matrix)
        (Matrix.mul data.form.matrix (connection.along velocity)) := by
    dsimp only [Field.Differential.firstVariation]
    rewrite [connection.form_metric_compatibility 0, connection.form_metric_compatibility 1]
    apply Matrix.ext
    all_goals dsimp only [Connection.along, Matrix.add, Matrix.mul, Matrix.transpose, Matrix.scalarScale]
    all_goals ring1
  have first := congrArg Matrix.a compatibility
  have mixed := congrArg Matrix.b compatibility
  dsimp only [Matrix.add, Matrix.mul, Matrix.transpose] at first mixed
  rewrite [data.form.symmetric] at first
  have firstVariation : (data.firstVariation velocity).a =
      2 * (data.form.matrix.a * (connection.along velocity).a +
        data.form.matrix.b * (connection.along velocity).c) := first.trans (by ring1)
  have mixedVariation : (data.firstVariation velocity).b =
      data.form.matrix.a * (connection.along velocity).b +
        data.form.matrix.b * (connection.along velocity).d +
        data.form.matrix.b * (connection.along velocity).a +
        data.form.matrix.d * (connection.along velocity).c := mixed.trans (by ring1)
  have sourceValue : data.form.quadrance value =
      data.form.matrix.a * value.x * value.x + 2 * data.form.matrix.b * value.x * value.y +
        data.form.matrix.d * value.y * value.y := by
    dsimp only [Gram.quadrance, Gram.pairing]
    rewrite [data.form.symmetric]
    ring1
  have calculation := turningCorrection data.form.matrix.a data.form.matrix.b data.form.matrix.d density
    value.x value.y derivative.x derivative.y (data.form.quadrance value) (connection.along velocity)
    (data.firstVariation velocity) data.positive.1.ne'
    (data.form.quadrance_pos data.positive value nonzero).ne' sourceValue firstVariation mixedVariation
  have cleared := congrArg (fun number : Rational => number * (data.form.matrix.a * data.form.quadrance value))
    calculation
  rewrite [Fraction.Field.div_mul_cancel_of_ne _ _
    (Fraction.Field.mul_ne_zero_direct data.positive.1.ne'
      (data.form.quadrance_pos data.positive value nonzero).ne')] at cleared
  have right :
      ((density / data.form.quadrance value) *
          ((connection.along velocity).c * value.x * value.x +
            ((connection.along velocity).d - (connection.along velocity).a) * value.x * value.y -
            (connection.along velocity).b * value.y * value.y + value.x * derivative.y - value.y * derivative.x) -
        (density / data.form.matrix.a) * (connection.along velocity).c) *
          (data.form.matrix.a * data.form.quadrance value) =
        density * data.form.matrix.a * Point.Determinant.positionDeterminant value
          (connection.covariantDerivative velocity value derivative) -
            density * data.form.quadrance value * (connection.along velocity).c := by
    calc
      _ = ((density / data.form.quadrance value) * data.form.quadrance value) * data.form.matrix.a *
          Point.Determinant.positionDeterminant value
            (connection.covariantDerivative velocity value derivative) -
          ((density / data.form.matrix.a) * data.form.matrix.a) * data.form.quadrance value *
            (connection.along velocity).c := by
        dsimp only [Point.Determinant.positionDeterminant, Connection.covariantDerivative,
          Point.Vector.transform]
        ring1
      _ = _ := by
        rewrite [Fraction.Field.div_mul_cancel_of_ne _ _
          (data.form.quadrance_pos data.positive value nonzero).ne',
          Fraction.Field.div_mul_cancel_of_ne _ _ data.positive.1.ne']
        rfl
  have numerator := cleared.trans right
  have norm : position.norm = data.form.matrix.a * data.form.quadrance value +
      (density ^ 2 - data.form.determinant) * value.y ^ 2 := by
    rewrite [data.form.quadrance_completed_square]
    dsimp only [position, Pair.norm]
    ring1
  dsimp only
  change Turn.Differential.eta position _ + _ = _
  apply Fraction.Field.mul_right_cancel_of_ne denominator
  rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ denominator]
  dsimp only [Turn.Differential.eta]
  have split (x y z : Rational) : (x + y) * z = x * z + y * z := by ring1
  rewrite [split, Fraction.Field.div_mul_cancel_of_ne _ _ denominator]
  have cancel := Fraction.Field.div_mul_cancel_of_ne density data.form.matrix.a data.positive.1.ne'
  calc
    _ =
      ((data.form.matrix.a * value.x + data.form.matrix.b * value.y) *
          (density * ((connection.along velocity).a + (connection.along velocity).d) * value.y +
            density * derivative.y) - density * value.y *
          ((data.firstVariation velocity).a * value.x + (data.firstVariation velocity).b * value.y +
            data.form.matrix.a * derivative.x + data.form.matrix.b * derivative.y)) +
        (densityVariation - density * (connection.along velocity).trace) * position.re * value.y +
        (density / data.form.matrix.a) * (connection.along velocity).c * position.norm := by
      dsimp only [position, Matrix.trace]
      ring1
    _ = _ := by
      rewrite [numerator, norm]
      have scaled := congrArg
        (fun number : Rational => number * data.form.quadrance value * (connection.along velocity).c) cancel
      calc
        _ =
          density * data.form.matrix.a * Point.Determinant.positionDeterminant value
              (connection.covariantDerivative velocity value derivative) +
            (density / data.form.matrix.a) * (connection.along velocity).c *
              (density ^ 2 - data.form.determinant) * value.y ^ 2 +
            (densityVariation - density * (connection.along velocity).trace) * position.re * value.y +
            (((density / data.form.matrix.a) * data.form.matrix.a) * data.form.quadrance value *
              (connection.along velocity).c - density * data.form.quadrance value *
                (connection.along velocity).c) := by ring1
        _ = _ := by rewrite [scaled]; ring1

/-- An arbitrary retained positive density's genuine first jet splits turning with both exact density residuals.

The two supplied partial expressions retain their original formal derivative
equations. The denominator is the actual Euclidean squared triangular-frame
norm. No determinant factor or parameter map replaces it by the metric
quadrance; both square and first-jet density defects remain in the result.
-/
theorem density_turning {metric : Field} {point : Point Rational} {admitted : metric.Admitted point}
    {data : Field.Differential metric point admitted} (connection : Connection data)
    (density densityX densityY : RationalFunction 2)
    (densityXOriginal : densityX = density.derivative 0) (densityYOriginal : densityY = density.derivative 1)
    (_densityDefined : density.Defined (Point.environment point))
    (positive : 0 < density.eval (Point.environment point))
    (velocity value derivative : Point Rational) (nonzero : value ≠ ⟨0, 0⟩) :
    let q := density.eval (Point.environment point)
    let qdot := velocity.x * densityX.eval (Point.environment point) +
      velocity.y * densityY.eval (Point.environment point)
    let position : Pair Rational 1 := ⟨data.form.matrix.a * value.x + data.form.matrix.b * value.y, q * value.y⟩
    let tangent : Pair Rational 1 :=
      ⟨(data.firstVariation velocity).a * value.x + (data.firstVariation velocity).b * value.y +
        data.form.matrix.a * derivative.x + data.form.matrix.b * derivative.y,
        qdot * value.y + q * derivative.y⟩
    Turn.Differential.eta position tangent + (q / data.form.matrix.a) * (connection.along velocity).c =
      (q * data.form.matrix.a * Point.Determinant.positionDeterminant value
          (connection.covariantDerivative velocity value derivative) +
        (q / data.form.matrix.a) * (connection.along velocity).c *
          (q ^ 2 - data.form.determinant) * value.y ^ 2 +
        (qdot - q * (connection.along velocity).trace) * position.re * value.y) / position.norm := by
  cases densityXOriginal
  cases densityYOriginal
  exact density_turning_scalar connection _ _ positive velocity value derivative nonzero

section

open Fraction.Order

/-- Both original connection-row coefficients and the actual metric speed bound their contraction. -/
private theorem connection_contraction_sq_le {metric : Field} {point : Point Rational}
    {admitted : metric.Admitted point} {data : Field.Differential metric point admitted}
    (connection : Connection data) (velocity : Point Rational) :
    (connection.along velocity).c ^ 2 ≤
      ((connection.coefficients.get 1).a ^ 2 + (connection.coefficients.get 1).c ^ 2) *
        (data.form.matrix.a + data.form.matrix.d) * data.form.quadrance velocity / data.form.determinant := by
  have dot := Bounds.Square.dot_sq_le_product_sums
    (connection.coefficients.get 1).a (connection.coefficients.get 1).c velocity.x velocity.y
  have weighted := Arithmetic.mul_le_mul_of_nonneg_left_direct
    (data.form.determinant_squares_le_trace_quadrance velocity)
    ((show (0 : Rational) = 0 + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct (Arithmetic.sq_nonneg_direct (connection.coefficients.get 1).a)
        (Arithmetic.sq_nonneg_direct (connection.coefficients.get 1).c)))
  dsimp only [Gram.trace] at weighted
  apply (Field.le_div_iff_pos data.positive.2).mpr
  have contracted : (connection.along velocity).c =
      (connection.coefficients.get 1).a * velocity.x + (connection.coefficients.get 1).c * velocity.y := by
    change velocity.x * (connection.coefficients.get 1).a + velocity.y * (connection.coefficients.get 1).c = _
    ring1
  rewrite [contracted]
  exact (Arithmetic.mul_le_mul_of_nonneg_right_direct dot data.positive.2.le).trans
    ((show _ =
      ((connection.coefficients.get 1).a ^ 2 + (connection.coefficients.get 1).c ^ 2) *
        (data.form.determinant * (velocity.x ^ 2 + velocity.y ^ 2)) by ring1).trans_le
      (weighted.trans_eq (by ring1)))

/-- The actual triangular norm retains its square defect in the intrinsic angular comparison.

Both density expressions are the genuine first partials of the same retained
positive density. The signed comparison includes the norm mismatch term;
no determinant factor replaces the actual denominator by metric quadrance.
-/
theorem density_turning_comparison {metric : Field} {point : Point Rational}
    {admitted : metric.Admitted point} {data : Field.Differential metric point admitted}
    (connection : Connection data) (density densityX densityY : RationalFunction 2)
    (densityXOriginal : densityX = density.derivative 0) (densityYOriginal : densityY = density.derivative 1)
    (densityDefined : density.Defined (Point.environment point))
    (positive : 0 < density.eval (Point.environment point))
    (velocity value derivative : Point Rational) (nonzero : value ≠ ⟨0, 0⟩) :
    let q := density.eval (Point.environment point)
    let qdot := velocity.x * densityX.eval (Point.environment point) +
      velocity.y * densityY.eval (Point.environment point)
    let position : Pair Rational 1 := ⟨data.form.matrix.a * value.x + data.form.matrix.b * value.y, q * value.y⟩
    let tangent : Pair Rational 1 :=
      ⟨(data.firstVariation velocity).a * value.x + (data.firstVariation velocity).b * value.y +
        data.form.matrix.a * derivative.x + data.form.matrix.b * derivative.y,
        qdot * value.y + q * derivative.y⟩
    let intrinsic := q * Point.Determinant.positionDeterminant value
      (connection.covariantDerivative velocity value derivative) / data.form.quadrance value
    let omega := (q / data.form.matrix.a) * (connection.along velocity).c
    position.norm - data.form.matrix.a * data.form.quadrance value =
        (q ^ 2 - data.form.determinant) * value.y ^ 2 ∧
      Turn.Differential.eta position tangent + omega - intrinsic =
        ((q ^ 2 - data.form.determinant) * value.y ^ 2 * (omega - intrinsic) +
          (qdot - q * (connection.along velocity).trace) * position.re * value.y) / position.norm := by
  dsimp only
  let q := density.eval (Point.environment point)
  let qdot := velocity.x * densityX.eval (Point.environment point) +
    velocity.y * densityY.eval (Point.environment point)
  let position : Pair Rational 1 := ⟨data.form.matrix.a * value.x + data.form.matrix.b * value.y, q * value.y⟩
  have norm : position.norm = data.form.matrix.a * data.form.quadrance value +
      (q ^ 2 - data.form.determinant) * value.y ^ 2 := by
    rewrite [data.form.quadrance_completed_square]
    dsimp only [position, Pair.norm]
    ring1
  have normPositive : 0 < position.norm := by
    apply Pair.norm_pos (by decide : (0 : Rational) < 1)
    intro zero
    have last := congrArg (fun pair : Pair Rational 1 => pair.im) zero
    change q * value.y = 0 at last
    have valueY := ExplicitField.eq_zero_of_mul_eq_zero_left positive.ne' last
    have first := congrArg (fun pair : Pair Rational 1 => pair.re) zero
    change data.form.matrix.a * value.x + data.form.matrix.b * value.y = 0 at first
    rewrite [valueY, Fraction.Field.mul_zero_direct] at first
    have stripped : data.form.matrix.a * value.x = 0 :=
      (show data.form.matrix.a * value.x = data.form.matrix.a * value.x + 0 by ring1).trans first
    exact nonzero (Point.ext
      (ExplicitField.eq_zero_of_mul_eq_zero_left data.positive.1.ne' stripped) valueY)
  refine ⟨?_, ?_⟩
  · change position.norm - _ = _
    rewrite [norm]
    ring1
  · have actual := density_turning connection density densityX densityY densityXOriginal densityYOriginal
      densityDefined positive velocity value derivative nonzero
    dsimp only at actual
    rewrite [actual]
    change (_ / position.norm - _) = _ / position.norm
    apply Fraction.Field.mul_right_cancel_of_ne normPositive.ne'
    have split (a b c : Rational) : (a - b) * c = a * c - b * c := by ring1
    rewrite [split, Fraction.Field.div_mul_cancel_of_ne _ _ normPositive.ne',
      Fraction.Field.div_mul_cancel_of_ne _ _ normPositive.ne', norm]
    have cancel := Fraction.Field.div_mul_cancel_of_ne
      (q * Point.Determinant.positionDeterminant value
        (connection.covariantDerivative velocity value derivative)) (data.form.quadrance value)
      (data.form.quadrance_pos data.positive value nonzero).ne'
    calc
      _ = ((q ^ 2 - data.form.determinant) * value.y ^ 2 *
          ((q / data.form.matrix.a) * (connection.along velocity).c -
            q * Point.Determinant.positionDeterminant value
              (connection.covariantDerivative velocity value derivative) / data.form.quadrance value) +
          (qdot - q * (connection.along velocity).trace) * position.re * value.y) +
        data.form.matrix.a *
          (q * Point.Determinant.positionDeterminant value
              (connection.covariantDerivative velocity value derivative) -
            (q * Point.Determinant.positionDeterminant value
              (connection.covariantDerivative velocity value derivative) / data.form.quadrance value) *
                data.form.quadrance value) := by dsimp only [q, qdot, position]; ring1
      _ = _ := by rewrite [cancel]; ring1

/-- Three independent signed-width payments bound the genuine angular-plus-connection coefficient.

The complete covariant residual, density square defect and genuine density
first-jet defect have separate allowances. The original metric speed and
both retained connection coefficients bound the connection contraction.
Only a supplied positive floor on the actual triangular norm normalizes the
bound; no exact determinant factor or interval orientation is required.
-/
theorem density_turning_coefficient_sq_le {metric : Field} {point : Point Rational}
    {admitted : metric.Admitted point} {data : Field.Differential metric point admitted}
    (connection : Connection data) (density densityX densityY : RationalFunction 2)
    (densityXOriginal : densityX = density.derivative 0) (densityYOriginal : densityY = density.derivative 1)
    (densityDefined : density.Defined (Point.environment point))
    (positive : 0 < density.eval (Point.environment point))
    (velocity value derivative : Point Rational) (nonzero : value ≠ ⟨0, 0⟩)
    (width normFloor residualAllowance squareAllowance jetAllowance : Rational)
    (normFloorPositive : 0 < normFloor)
    (normBound : normFloor ≤ (⟨data.form.matrix.a * value.x + data.form.matrix.b * value.y,
      density.eval (Point.environment point) * value.y⟩ : Pair Rational 1).norm)
    (residualPaid : width ^ 2 * data.form.quadrance
      (connection.covariantDerivative velocity value derivative) ≤ residualAllowance)
    (squarePaid : width ^ 2 * (density.eval (Point.environment point) ^ 2 - data.form.determinant) ^ 2 ≤
      squareAllowance)
    (jetPaid : width ^ 2 *
      (velocity.x * densityX.eval (Point.environment point) + velocity.y * densityY.eval (Point.environment point) -
        density.eval (Point.environment point) * (connection.along velocity).trace) ^ 2 ≤ jetAllowance) :
    let q := density.eval (Point.environment point)
    let qdot := velocity.x * densityX.eval (Point.environment point) +
      velocity.y * densityY.eval (Point.environment point)
    let position : Pair Rational 1 := ⟨data.form.matrix.a * value.x + data.form.matrix.b * value.y, q * value.y⟩
    let tangent : Pair Rational 1 :=
      ⟨(data.firstVariation velocity).a * value.x + (data.firstVariation velocity).b * value.y +
        data.form.matrix.a * derivative.x + data.form.matrix.b * derivative.y,
        qdot * value.y + q * derivative.y⟩
    (width * (Turn.Differential.eta position tangent +
      (q / data.form.matrix.a) * (connection.along velocity).c)) ^ 2 ≤
      3 * (q ^ 2 * data.form.matrix.a ^ 2 * data.form.quadrance value * residualAllowance / data.form.determinant +
        (q / data.form.matrix.a) ^ 2 * value.y ^ 4 *
          (((connection.coefficients.get 1).a ^ 2 + (connection.coefficients.get 1).c ^ 2) *
            (data.form.matrix.a + data.form.matrix.d) * data.form.quadrance velocity /
            data.form.determinant) * squareAllowance +
        position.re ^ 2 * value.y ^ 2 * jetAllowance) / normFloor ^ 2 := by
  let q := density.eval (Point.environment point)
  let qdot := velocity.x * densityX.eval (Point.environment point) +
    velocity.y * densityY.eval (Point.environment point)
  let position : Pair Rational 1 := ⟨data.form.matrix.a * value.x + data.form.matrix.b * value.y, q * value.y⟩
  let area := Point.Determinant.positionDeterminant value
    (connection.covariantDerivative velocity value derivative)
  let first := width * q * data.form.matrix.a * area
  let second := width * (q / data.form.matrix.a) * (connection.along velocity).c *
    (q ^ 2 - data.form.determinant) * value.y ^ 2
  let third := width * (qdot - q * (connection.along velocity).trace) * position.re * value.y
  have areaBound : data.form.determinant * area ^ 2 ≤ data.form.quadrance value *
      data.form.quadrance (connection.covariantDerivative velocity value derivative) := by
    have actual := data.form.pairing_determinant value
      (connection.covariantDerivative velocity value derivative)
    exact (show _ = 0 + data.form.determinant * area ^ 2 by ring1).trans_le
      ((Arithmetic.add_le_add_right_direct (Arithmetic.sq_nonneg_direct _) _).trans_eq actual)
  have mainBound : first ^ 2 ≤
      q ^ 2 * data.form.matrix.a ^ 2 * data.form.quadrance value * residualAllowance /
        data.form.determinant := by
    have weighted := Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Arithmetic.mul_le_mul_of_nonneg_left_direct areaBound (Arithmetic.sq_nonneg_direct width))
      (Arithmetic.mul_nonneg_direct (Arithmetic.sq_nonneg_direct q)
        (Arithmetic.sq_nonneg_direct data.form.matrix.a))
    have paid := Arithmetic.mul_le_mul_of_nonneg_left_direct residualPaid
      (Arithmetic.mul_nonneg_direct
        (Arithmetic.mul_nonneg_direct (Arithmetic.sq_nonneg_direct q)
          (Arithmetic.sq_nonneg_direct data.form.matrix.a))
        (data.form.quadrance_pos data.positive value nonzero).le)
    apply (Field.le_div_iff_pos data.positive.2).mpr
    exact (show first ^ 2 * data.form.determinant =
      q ^ 2 * data.form.matrix.a ^ 2 * (width ^ 2 * (data.form.determinant * area ^ 2)) by
        dsimp only [first]; ring1).trans_le
      (weighted.trans ((show _ =
        (q ^ 2 * data.form.matrix.a ^ 2 * data.form.quadrance value) *
          (width ^ 2 * data.form.quadrance (connection.covariantDerivative velocity value derivative)) by
            ring1).trans_le paid))
  have contraction := connection_contraction_sq_le connection velocity
  have squareBound : second ^ 2 ≤ (q / data.form.matrix.a) ^ 2 * value.y ^ 4 *
      (((connection.coefficients.get 1).a ^ 2 + (connection.coefficients.get 1).c ^ 2) *
        (data.form.matrix.a + data.form.matrix.d) * data.form.quadrance velocity /
            data.form.determinant) * squareAllowance := by
    have paid := Arithmetic.mul_le_mul_of_nonneg_left_direct squarePaid
      (Arithmetic.sq_nonneg_direct (connection.along velocity).c)
    have nonnegative := (Arithmetic.mul_nonneg_direct (Arithmetic.sq_nonneg_direct width)
      (Arithmetic.sq_nonneg_direct (q ^ 2 - data.form.determinant))).trans squarePaid
    have bounded := paid.trans (Arithmetic.mul_le_mul_of_nonneg_right_direct contraction nonnegative)
    have weight := Arithmetic.mul_nonneg_direct (Arithmetic.sq_nonneg_direct (q / data.form.matrix.a))
      (show 0 ≤ value.y ^ 4 from
        (Arithmetic.sq_nonneg_direct (value.y ^ 2)).trans_eq (by ring1))
    exact (show second ^ 2 = ((q / data.form.matrix.a) ^ 2 * value.y ^ 4) *
      ((connection.along velocity).c ^ 2 * (width ^ 2 * (q ^ 2 - data.form.determinant) ^ 2)) by
        dsimp only [second]; ring1).trans_le
      ((Arithmetic.mul_le_mul_of_nonneg_left_direct bounded weight).trans_eq (by ring1))
  have jetBound : third ^ 2 ≤ position.re ^ 2 * value.y ^ 2 * jetAllowance := by
    have weighted := Arithmetic.mul_le_mul_of_nonneg_left_direct jetPaid
      (Arithmetic.mul_nonneg_direct (Arithmetic.sq_nonneg_direct position.re)
        (Arithmetic.sq_nonneg_direct value.y))
    exact (show third ^ 2 = (position.re ^ 2 * value.y ^ 2) *
      (width ^ 2 * (qdot - q * (connection.along velocity).trace) ^ 2) by
        dsimp only [third]; ring1).trans_le weighted
  have combined := (Bounds.Square.Boundary.add_sq_le_three first second third).trans
    (Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct mainBound squareBound) jetBound)
      (by decide : (0 : Rational) ≤ 3))
  have actual := density_turning connection density densityX densityY densityXOriginal densityYOriginal
    densityDefined positive velocity value derivative nonzero
  dsimp only at actual ⊢
  rewrite [actual]
  have denominatorPositive : 0 < position.norm := normFloorPositive.trans_le normBound
  have denominatorSquared : 0 < normFloor ^ 2 :=
    (Arithmetic.mul_pos_direct normFloorPositive normFloorPositive).trans_eq (by ring1)
  have floorSquared : normFloor ^ 2 ≤ position.norm ^ 2 :=
    (show normFloor ^ 2 = normFloor * normFloor by ring1).trans_le
      ((Arithmetic.mul_le_mul_direct normBound normBound normFloorPositive.le denominatorPositive.le).trans_eq
        (by ring1))
  apply (Field.le_div_iff_pos denominatorSquared).mpr
  have weighted := Arithmetic.mul_le_mul_of_nonneg_left_direct floorSquared
    (Arithmetic.sq_nonneg_direct (width * ((q * data.form.matrix.a * area +
      (q / data.form.matrix.a) * (connection.along velocity).c * (q ^ 2 - data.form.determinant) * value.y ^ 2 +
        (qdot - q * (connection.along velocity).trace) * position.re * value.y) / position.norm)))
  apply weighted.trans
  have cancel := Fraction.Field.div_mul_cancel_of_ne
    (q * data.form.matrix.a * area + (q / data.form.matrix.a) * (connection.along velocity).c *
      (q ^ 2 - data.form.determinant) * value.y ^ 2 +
        (qdot - q * (connection.along velocity).trace) * position.re * value.y)
    position.norm denominatorPositive.ne'
  have identity :
      (width * ((q * data.form.matrix.a * area + (q / data.form.matrix.a) * (connection.along velocity).c *
        (q ^ 2 - data.form.determinant) * value.y ^ 2 +
          (qdot - q * (connection.along velocity).trace) * position.re * value.y) / position.norm)) ^ 2 *
        position.norm ^ 2 = (first + second + third) ^ 2 := by
    calc
      _ = (width * (((q * data.form.matrix.a * area +
        (q / data.form.matrix.a) * (connection.along velocity).c * (q ^ 2 - data.form.determinant) * value.y ^ 2 +
          (qdot - q * (connection.along velocity).trace) * position.re * value.y) / position.norm) *
            position.norm)) ^ 2 := by ring1
      _ = _ := by rewrite [cancel]; dsimp only [first, second, third]; ring1
  exact identity.trans_le combined

end

end Purelib.Geometry.Plane.Metric.Connection.Frame
