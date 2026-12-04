module

public import Purelib.Geometry.Plane.Metric.Turning
public import Purelib.Geometry.Plane.Point.Affine
import Purelib.Geometry.Plane.Metric.Positive
import Purelib.Algebra.Field.ExplicitField
import Purelib.Geometry.Rational.Plane.Turn.Differential.VariableParameter
public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod.Observation
public import Purelib.Integration.Partition.Interval.Reading
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # Rational period comparison for turning at one fixed Gram form -/

namespace Purelib.Geometry.Plane.Metric.Gram

open Purelib.Algebra.Quadratic (Pair)
open Purelib.Algebra.Field (ExplicitField)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Rational.Plane.Turn
open Point.Affine (affineCombination)
open Point.Determinant (positionDeterminant)
open Purelib.Integration.Partition renaming Interval → Cell
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

public section

/-- Use one retained rational period scale in the original Gram turn coordinates of a vector.

The base and vector determine a pair in the original Gram determinant.
The same quadrature supplies the vertical scale, and the resulting pair is
read in the Euclidean parameter.
-/
@[expose] def calibratedDirection (grid : Quadrature) (form : Gram Rational)
    (base vector : Point Rational) : Pair Rational 1 :=
  let coordinates := form.turn base vector
  ⟨coordinates.re, (grid.density form.determinant / grid.read 1) * coordinates.im⟩

/-- The actual rational period scale for a positive determinant is positive. -/
theorem calibratedScale_positive (grid : Quadrature) {parameter : Rational} (positive : 0 < parameter) :
    0 < grid.density parameter / grid.read 1 := by
  have reference := (by decide +kernel : (0 : Rational) < 1).trans_le grid.one_le_read_one
  have ceiling := Arithmetic.add_pos_of_pos_of_nonneg_direct
    (by decide +kernel : (0 : Rational) < 1) positive.le
  have numerator := (Field.div_pos_direct positive ceiling).trans_le
    (grid.density_lower positive (Basic.le_refl _) (Basic.le_refl _))
  exact Field.div_pos_direct numerator reference

/-- A nonzero original vector has a nonzero calibrated image from a nonzero metric base. -/
theorem calibratedDirection_nonzero (grid : Quadrature) (form : Gram Rational) (positive : form.Positive)
    (base vector : Point Rational) (baseNonzero : base ≠ ⟨0, 0⟩) (nonzero : vector ≠ ⟨0, 0⟩) :
    form.calibratedDirection grid base vector ≠ 0 := by
  intro zero
  let scale := grid.density form.determinant / grid.read 1
  have real : (form.turn base vector).re = 0 := congrArg Pair.re zero
  have imaginary : scale * (form.turn base vector).im = 0 := congrArg Pair.im zero
  have imag := ExplicitField.eq_zero_of_mul_eq_zero_left (calibratedScale_positive grid positive.2).ne' imaginary
  exact form.turn_ne_zero positive base vector baseNonzero nonzero (Pair.ext real imag)

/-- A fixed calibrated Gram frame commutes with the original affine combinations. -/
theorem calibratedDirection_affine (grid : Quadrature) (form : Gram Rational) (base left right : Point Rational)
    (first last : Rational) :
    form.calibratedDirection grid base (affineCombination first left last right) =
      Pair.scale first (form.calibratedDirection grid base left) +
        Pair.scale last (form.calibratedDirection grid base right) := by
  apply Pair.ext <;>
    dsimp only [calibratedDirection, turn, pairing, affineCombination, positionDeterminant, Pair.scale, Pair.add_re,
      Pair.add_im] <;>
    ring1

/-- The calibrated determinant retains the rational period scale and the original base quadrance.

Both factors are positive for a positive original form and nonzero base.
Consequently the original orientation tests at a shared vertex can be
used unchanged in the calibrated Euclidean plane.
-/
theorem calibratedDirection_determinant (grid : Quadrature) (form : Gram Rational)
    (base left right : Point Rational) :
    let first := form.calibratedDirection grid base left
    let last := form.calibratedDirection grid base right
    first.re * last.im - first.im * last.re =
      (grid.density form.determinant / grid.read 1 * form.quadrance base) * positionDeterminant left right := by
  let scale := grid.density form.determinant / grid.read 1
  change (form.turn base left).re * (scale * (form.turn base right).im) -
    (scale * (form.turn base left).im) * (form.turn base right).re = _
  calc
    _ = scale * ((form.turn base left).re * (form.turn base right).im -
      (form.turn base right).re * (form.turn base left).im) := by ring1
    _ = _ := by rw [form.turn_determinant]; ring1

/-- The same period grid bounds the fixed-metric turning coefficient against its calibrated Euclidean image.

The bound uses the supplied determinant range and the original turning
coefficient. The point and base must be nonzero. The fixed form contributes
no derivative term, and no independent lower bound on the image norm is
needed.
-/
theorem calibrated_turningForm_error_le (grid : Quadrature) (domain : Interval.Bounds)
    (domainPositive : 0 < domain.lower) (containsOne : domain.Contains 1)
    (form : Gram Rational) (positive : form.Positive) (inside : domain.Contains form.determinant)
    (base position tangent : Point Rational) (baseNonzero : base ≠ ⟨0, 0⟩) (nonzero : position ≠ ⟨0, 0⟩) :
    let scale := grid.density form.determinant / grid.read 1
    let allowance := (1 / 2 : Rational) ^ grid.depth * Quadrature.squareScale domain domain.lower
    Fraction.abs (Differential.eta (form.calibratedDirection grid base position)
        (form.calibratedDirection grid base tangent) - scale * form.turningForm position tangent) ≤
      Fraction.abs (form.turningForm position tangent) * allowance * (2 * (1 + domain.upper)) := by
  let parameter := form.determinant
  let reference := grid.read 1
  let period := grid.read parameter
  let scale := grid.density parameter / reference
  let allowance := (1 / 2 : Rational) ^ grid.depth * Quadrature.squareScale domain domain.lower
  let original := form.turningForm position tangent
  let source := form.turn base position
  let sourceTangent := form.turn base tangent
  have referencePositive := (by decide +kernel : (0 : Rational) < 1).trans_le grid.one_le_read_one
  have upperPositive := positive.2.trans_le inside.2
  have ceilingPositive := Arithmetic.add_pos_of_pos_of_nonneg_direct
    (by decide +kernel : (0 : Rational) < 1) upperPositive.le
  have periodLower := grid.read_lower positive.2 inside.2
  have periodPositive := (Field.inv_pos_direct ceilingPositive).trans_le periodLower
  have scalePositive : 0 < scale := calibratedScale_positive grid positive.2
  have paid := grid.parameter_square_to_one_error domain domainPositive containsOne inside
  have scaleSquare := grid.calibrated_density_square_error positive.2.le paid
  have squarePaid : Fraction.abs (scale * scale - parameter) ≤ parameter * allowance := by
    rw [show scale * scale = scale ^ 2 by ring1]
    exact scaleSquare
  have derivativePaid : Fraction.abs ((0 : Rational) - scale * (0 / (2 * parameter))) ≤ 0 := by
    rw [Fraction.Field.zero_div_direct, show (0 : Rational) - scale * 0 = 0 by ring1]
    decide +kernel
  have framed := Differential.VariableParameter.verticalScale_relativeError_le positive.2 source sourceTangent
    (form.turn_ne_zero positive base position baseNonzero nonzero) 0 scale 0 scalePositive 0
    (parameter * allowance) derivativePaid squarePaid
  have tangentImage :
      (⟨sourceTangent.re, scale * sourceTangent.im + 0 * source.im⟩ : Pair Rational 1) =
        form.calibratedDirection grid base tangent := by
    apply Pair.ext
    · rfl
    · change scale * sourceTangent.im + 0 * source.im = scale * sourceTangent.im
      ring1
  dsimp only at framed
  rw [tangentImage, Differential.VariableParameter.eta_fixed, ← form.turningForm_eq_eta positive base position
    tangent baseNonzero, Fraction.Field.zero_add] at framed
  have quotientPaid : parameter / scale ≤ 2 * (1 + domain.upper) := by
    have inversePaid := Field.inv_le_inv_of_pos_direct (Field.inv_pos_direct ceilingPositive) periodLower
    rw [ExplicitField.inverse_inverse_nonzero ceilingPositive.ne'] at inversePaid
    have same : parameter / scale = reference * period⁻¹ := by
      change parameter / (parameter * period / reference) = _
      rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct,
        Fraction.Field.inv_mul_direct, Fraction.Field.inv_mul_direct,
        ExplicitField.inverse_inverse_nonzero referencePositive.ne']
      calc
        _ = (parameter * parameter⁻¹) * (reference * period⁻¹) := by ring1
        _ = _ := by rw [Fraction.Field.mul_inv_cancel parameter positive.2.ne', Fraction.Field.one_mul]
    rw [same]
    exact Arithmetic.mul_le_mul_direct grid.read_one_le_two inversePaid
      (Field.inv_pos_direct periodPositive).le (by decide +kernel)
  have left : Fraction.abs original * (parameter * allowance) / scale =
      (Fraction.abs original * allowance) * (parameter / scale) := by
    rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
    ring1
  have allowanceNonnegative : 0 ≤ allowance := Arithmetic.mul_nonneg_direct
    (Arithmetic.pow_nonneg_direct (by decide +kernel) _)
    (Quadrature.squareScale_nonnegative domain domainPositive (Basic.le_refl _))
  exact framed.trans (left.trans_le (Arithmetic.mul_le_mul_of_nonneg_left_direct quotientPaid
    (Arithmetic.mul_nonneg_direct (Arithmetic.abs_nonneg_direct original) allowanceNonnegative)))

/-- The same tagged clock pays the original weighted Gram turning reading and its calibrated Euclidean reading.

The original density stays inside the original rational tags. Only the
Euclidean reference quarter is divided out. The supplied bound is on the
original fixed-form coefficient at those same tags.
-/
theorem calibrated_taggedTurning_error_le (grid : Quadrature) (domain : Interval.Bounds)
    (domainPositive : 0 < domain.lower) (containsOne : domain.Contains 1)
    (form : Gram Rational) (positive : form.Positive) (inside : domain.Contains form.determinant)
    (base : Point Rational) (baseNonzero : base ≠ ⟨0, 0⟩)
    (position tangent : Rational → Point Rational) {cells : List Cell} (chain : Cell.Chain 0 1 cells)
    (ordered : ∀ cell ∈ cells, cell.start ≤ cell.finish)
    (nonzero : ∀ cell ∈ cells, position cell.start ≠ ⟨0, 0⟩) {magnitude : Rational}
    (bounded : ∀ cell ∈ cells, Fraction.abs (form.turningForm (position cell.start) (tangent cell.start)) ≤
      magnitude) :
    let framed := fun time => Differential.eta (form.calibratedDirection grid base (position time))
      (form.calibratedDirection grid base (tangent time))
    let original := fun time => grid.density form.determinant * form.turningForm (position time) (tangent time)
    let allowance := (1 / 2 : Rational) ^ grid.depth * Quadrature.squareScale domain domain.lower
    Fraction.abs (Cell.taggedReading cells framed - Cell.taggedReading cells original / grid.read 1) ≤
      magnitude * allowance * (2 * (1 + domain.upper)) := by
  let framed := fun time => Differential.eta (form.calibratedDirection grid base (position time))
    (form.calibratedDirection grid base (tangent time))
  let original := fun time => grid.density form.determinant * form.turningForm (position time) (tangent time)
  let allowance := (1 / 2 : Rational) ^ grid.depth * Quadrature.squareScale domain domain.lower
  have allowanceNonnegative : 0 ≤ allowance := Arithmetic.mul_nonneg_direct
    (Arithmetic.pow_nonneg_direct (by decide +kernel) _)
    (Quadrature.squareScale_nonnegative domain domainPositive (Basic.le_refl _))
  have ceilingPositive := Arithmetic.add_pos_of_pos_of_nonneg_direct
    (by decide +kernel : (0 : Rational) < 1) (positive.2.le.trans inside.2)
  have ceilingNonnegative := Arithmetic.mul_nonneg_direct (by decide +kernel : (0 : Rational) ≤ 2) ceilingPositive.le
  have paid := chain.weightedReading_sub_le ordered (fun cell => framed cell.start)
    (fun cell => original cell.start / grid.read 1) (fun cell belongs => by
      have pointwise := form.calibrated_turningForm_error_le grid domain domainPositive containsOne
        positive inside base (position cell.start) (tangent cell.start) baseNonzero (nonzero cell belongs)
      change Fraction.abs (framed cell.start -
        (grid.density form.determinant / grid.read 1) * form.turningForm (position cell.start) (tangent cell.start)) ≤ _
        at pointwise
      have originalTag : original cell.start / grid.read 1 =
          (grid.density form.determinant / grid.read 1) * form.turningForm (position cell.start) (tangent cell.start) :=
        by dsimp only [original]; simp only [Fraction.Field.div_eq_mul_inv_direct]; ring1
      rw [originalTag]
      exact pointwise.trans (Arithmetic.mul_le_mul_of_nonneg_right_direct
        (Arithmetic.mul_le_mul_of_nonneg_right_direct (bounded cell belongs) allowanceNonnegative) ceilingNonnegative))
  change Fraction.abs (Cell.taggedReading cells framed -
    Cell.taggedReading cells (fun time => original time / grid.read 1)) ≤ _ at paid
  rw [Cell.taggedReading_div, show (1 : Rational) - 0 = 1 by decide +kernel, Fraction.Field.one_mul] at paid
  exact paid

end

end Purelib.Geometry.Plane.Metric.Gram
