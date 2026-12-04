module

public import Purelib.Geometry.Plane.Metric.Field
public import Purelib.Geometry.Rational.Plane.Turn.Differential.VariableParameter
import Purelib.Geometry.Plane.Metric.Bounds
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # Native moving-metric angular bounds from the retained point jets -/

namespace Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.Frame

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Field Gram)
open Purelib.Geometry.Rational.Plane
open Purelib.LinearAlgebra.Coordinates2 (Matrix)

/-- Bound a product using the absolute bounds of its actual factors. -/
private theorem product_le {first last firstBound lastBound : Rational}
    (firstPaid : Fraction.abs first ≤ firstBound) (lastPaid : Fraction.abs last ≤ lastBound) :
    Fraction.abs (first * last) ≤ firstBound * lastBound := by
  rw [abs_mul_direct]
  exact Arithmetic.mul_le_mul_direct firstPaid lastPaid (Arithmetic.abs_nonneg_direct _)
    ((Arithmetic.abs_nonneg_direct _).trans firstPaid)

/-- Bound a sum using the absolute bounds of its actual terms. -/
private theorem sum_le {first last firstBound lastBound : Rational}
    (firstPaid : Fraction.abs first ≤ firstBound) (lastPaid : Fraction.abs last ≤ lastBound) :
    Fraction.abs (first + last) ≤ firstBound + lastBound :=
  (abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct firstPaid lastPaid)

/-- Bound a difference using the absolute bounds of its actual terms. -/
private theorem difference_le {first last firstBound lastBound : Rational}
    (firstPaid : Fraction.abs first ≤ firstBound) (lastPaid : Fraction.abs last ≤ lastBound) :
    Fraction.abs (first - last) ≤ firstBound + lastBound := by
  have negative : Fraction.abs (-last) ≤ lastBound := abs_neg_direct last ▸ lastPaid
  rw [Fraction.Arithmetic.sub_eq_add_neg_direct]
  exact sum_le firstPaid negative

/-- The positive first metric entry and trace control the original sheared angular denominator. -/
private theorem shearNorm_floor (form : Gram Rational) (positive : form.Positive) (velocity : Point Rational)
    (speedFloor firstFloor parameterFloor traceUpper : Rational)
    (speedPositive : 0 < speedFloor) (firstPositive : 0 < firstFloor) (parameterPositive : 0 < parameterFloor)
    (speed : speedFloor ≤ velocity.x ^ 2 + velocity.y ^ 2) (first : firstFloor ≤ form.matrix.a)
    (parameter : parameterFloor ≤ form.determinant) (trace : form.trace ≤ traceUpper) :
    let position : Pair Rational form.determinant := ⟨form.matrix.a * velocity.x + form.matrix.b * velocity.y,
      velocity.y⟩
    0 < firstFloor * (parameterFloor * speedFloor / traceUpper) ∧
      firstFloor * (parameterFloor * speedFloor / traceUpper) ≤ position.norm := by
  let position : Pair Rational form.determinant := ⟨form.matrix.a * velocity.x + form.matrix.b * velocity.y,
    velocity.y⟩
  have tracePositive := (form.trace_pos positive).trans_le trace
  have xyNonzero : velocity ≠ ⟨0, 0⟩ := by
    intro zero
    have x := congrArg Point.x zero
    have y := congrArg Point.y zero
    change velocity.x = 0 at x
    change velocity.y = 0 at y
    rw [x, y, show (0 : Rational) ^ 2 + 0 ^ 2 = 0 by decide +kernel] at speed
    exact (speedPositive.trans_le speed).false
  have qPositive := form.quadrance_pos positive velocity xyNonzero
  have firstPaid := Arithmetic.mul_le_mul_direct parameter speed speedPositive.le positive.2.le
  have tracePaid := Arithmetic.mul_le_mul_of_nonneg_right_direct trace qPositive.le
  have paid := firstPaid.trans ((form.determinant_squares_le_trace_quadrance velocity).trans tracePaid)
  have quotient : parameterFloor * speedFloor / traceUpper ≤ form.quadrance velocity :=
    (Field.div_le_iff_pos tracePositive).mpr (paid.trans_eq (by ring1))
  have lowerPositive := Field.div_pos_direct (Arithmetic.mul_pos_direct parameterPositive speedPositive) tracePositive
  have normRead : position.norm = form.matrix.a * form.quadrance velocity := by
    rw [form.quadrance_completed_square]
    dsimp only [position, Pair.norm]
    ring1
  exact ⟨Arithmetic.mul_pos_direct firstPositive lowerPositive,
    (Arithmetic.mul_le_mul_direct first quotient lowerPositive.le positive.1.le).trans_eq normRead.symm⟩

/-- The uniform magnitude bound of the native moving-metric angular coefficient.

The first-row magnitude and first-coordinate derivative bounds, the
determinant derivative bound, and the native tangent and acceleration
bounds all refer to original data. The positive angular denominator floor
uses the same original metric and native tangent.
-/
@[expose] public def nativeAngularMagnitude (metricUpper derivativeUpper determinantDerivativeUpper
    velocityUpper accelerationUpper tangentFloor firstFloor determinantFloor traceUpper : Rational) : Rational :=
  let first := 2 * (metricUpper * velocityUpper)
  let firstJet := 2 * ((2 * (velocityUpper * derivativeUpper)) * velocityUpper) +
    2 * (metricUpper * accelerationUpper)
  let speed := 2 * (velocityUpper * determinantDerivativeUpper)
  let rate := speed / (2 * determinantFloor)
  (first * accelerationUpper + velocityUpper * firstJet + (first * velocityUpper) * rate) /
    (firstFloor * (determinantFloor * tangentFloor / traceUpper))

/-- The same original metric partials bound determinant speed and the native moving-metric angle.

The input ceilings are absolute values on the actual original metric and
curve jets. Their denominator floor is obtained from the original trace,
determinant, first coefficient and native tangent floor.
-/
public theorem nativeAngularMagnitude_le {metric : Field} {point : Point Rational} {admitted : metric.Admitted point}
    (data : Field.Differential metric point admitted) (velocity acceleration : Point Rational)
    (metricUpper derivativeUpper determinantDerivativeUpper velocityUpper accelerationUpper
      tangentFloor firstFloor determinantFloor traceUpper : Rational)
    (tangentPositive : 0 < tangentFloor) (firstPositive : 0 < firstFloor) (determinantPositive : 0 < determinantFloor)
    (tangentBound : tangentFloor ≤ velocity.x ^ 2 + velocity.y ^ 2)
    (firstBound : firstFloor ≤ data.form.matrix.a) (determinantBound : determinantFloor ≤ data.form.determinant)
    (traceBound : data.form.matrix.a + data.form.matrix.d ≤ traceUpper)
    (rowBounds : Fraction.abs data.form.matrix.a ≤ metricUpper ∧ Fraction.abs data.form.matrix.b ≤ metricUpper)
    (derivativeBounds : ∀ index, Fraction.abs (data.first.get index).a ≤ derivativeUpper ∧
      Fraction.abs (data.first.get index).b ≤ derivativeUpper)
    (determinantDerivativeBounds : ∀ index,
      Fraction.abs (data.determinantDerivative index) ≤ determinantDerivativeUpper)
    (velocityBounds : Fraction.abs velocity.x ≤ velocityUpper ∧ Fraction.abs velocity.y ≤ velocityUpper)
    (accelerationBounds : Fraction.abs acceleration.x ≤ accelerationUpper ∧
      Fraction.abs acceleration.y ≤ accelerationUpper) :
    let parameter := data.form.determinant
    let row := data.form.matrix
    let variation := data.firstVariation velocity
    let position : Pair Rational parameter := ⟨row.a * velocity.x + row.b * velocity.y, velocity.y⟩
    let tangent : Pair Rational parameter :=
      ⟨variation.a * velocity.x + variation.b * velocity.y +
        (row.a * acceleration.x + row.b * acceleration.y), acceleration.y⟩
    let parameterTangent := velocity.x * data.determinantDerivative 0 + velocity.y * data.determinantDerivative 1
    Fraction.abs parameterTangent ≤ 2 * (velocityUpper * determinantDerivativeUpper) ∧
      Fraction.abs (Turn.Differential.VariableParameter.eta position tangent parameterTangent) ≤
        nativeAngularMagnitude metricUpper derivativeUpper determinantDerivativeUpper velocityUpper accelerationUpper
          tangentFloor firstFloor determinantFloor traceUpper := by
  let row := data.form.matrix
  let parameter := data.form.determinant
  let variation := data.firstVariation velocity
  let position : Pair Rational parameter := ⟨row.a * velocity.x + row.b * velocity.y, velocity.y⟩
  let tangent : Pair Rational parameter := ⟨variation.a * velocity.x + variation.b * velocity.y +
    (row.a * acceleration.x + row.b * acceleration.y), acceleration.y⟩
  let speed := velocity.x * data.determinantDerivative 0 + velocity.y * data.determinantDerivative 1
  let speedUpper := 2 * (velocityUpper * determinantDerivativeUpper)
  let floor := firstFloor * (determinantFloor * tangentFloor / traceUpper)
  let first := 2 * (metricUpper * velocityUpper)
  let firstJet := 2 * ((2 * (velocityUpper * derivativeUpper)) * velocityUpper) +
    2 * (metricUpper * accelerationUpper)
  let rate := speedUpper / (2 * determinantFloor)
  have speedPaid : Fraction.abs speed ≤ speedUpper :=
    (sum_le (product_le velocityBounds.1 (determinantDerivativeBounds 0))
      (product_le velocityBounds.2 (determinantDerivativeBounds 1))).trans_eq (by dsimp only [speedUpper]; ring1)
  have firstPaid : Fraction.abs position.re ≤ first :=
    (sum_le (product_le rowBounds.1 velocityBounds.1) (product_le rowBounds.2 velocityBounds.2)).trans_eq
      (by dsimp only [first]; ring1)
  have variationA : Fraction.abs variation.a ≤ 2 * (velocityUpper * derivativeUpper) :=
    (sum_le (product_le velocityBounds.1 (derivativeBounds 0).1)
      (product_le velocityBounds.2 (derivativeBounds 1).1)).trans_eq (by ring1)
  have variationB : Fraction.abs variation.b ≤ 2 * (velocityUpper * derivativeUpper) :=
    (sum_le (product_le velocityBounds.1 (derivativeBounds 0).2)
      (product_le velocityBounds.2 (derivativeBounds 1).2)).trans_eq (by ring1)
  have firstJetPaid : Fraction.abs tangent.re ≤ firstJet :=
    (sum_le (sum_le (product_le variationA velocityBounds.1) (product_le variationB velocityBounds.2))
      (sum_le (product_le rowBounds.1 accelerationBounds.1) (product_le rowBounds.2 accelerationBounds.2))).trans_eq
      (by dsimp only [firstJet]; ring1)
  have doubledPositive := Arithmetic.mul_pos_direct (show (0 : Rational) < 2 by decide +kernel) determinantPositive
  have doubled := Arithmetic.mul_le_mul_of_nonneg_left_direct determinantBound
    (show (0 : Rational) ≤ 2 by decide +kernel)
  have ratePaid : Fraction.abs (speed / (2 * parameter)) ≤ rate := by
    have parameterInv := Field.inv_pos_direct (doubledPositive.trans_le doubled)
    rw [Fraction.Field.div_eq_mul_inv_direct, abs_mul_direct, abs_of_nonnegative parameterInv.le]
    exact (Arithmetic.mul_le_mul_of_nonneg_right_direct speedPaid parameterInv.le).trans
      (Field.div_le_div_of_nonneg_left_direct
        ((Arithmetic.abs_nonneg_direct _).trans speedPaid) doubledPositive doubled)
  have numeratorPaid := sum_le
    (difference_le (product_le firstPaid accelerationBounds.2) (product_le velocityBounds.2 firstJetPaid))
    (product_le (product_le firstPaid velocityBounds.2) ratePaid)
  have denominatorPaid := shearNorm_floor data.form data.positive velocity tangentFloor firstFloor determinantFloor
    traceUpper tangentPositive firstPositive determinantPositive tangentBound firstBound determinantBound traceBound
  have denominatorInv := Field.inv_pos_direct (denominatorPaid.1.trans_le denominatorPaid.2)
  refine ⟨speedPaid, ?_⟩
  change Fraction.abs (Turn.Differential.VariableParameter.eta position tangent speed) ≤ _
  dsimp only [Turn.Differential.VariableParameter.eta]
  rw [Fraction.Field.div_eq_mul_inv_direct, abs_mul_direct, abs_of_nonnegative denominatorInv.le]
  exact (Arithmetic.mul_le_mul_of_nonneg_right_direct numeratorPaid denominatorInv.le).trans
    (Field.div_le_div_of_nonneg_left_direct ((Arithmetic.abs_nonneg_direct _).trans numeratorPaid)
      denominatorPaid.1 denominatorPaid.2)

end Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.Frame
