module

public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.Frame
public import Purelib.Geometry.Rational.Plane.Turn.Differential.Chord
import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Euler.Chain.PeriodFrame.Side
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod.Expression
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod.Observation
import Purelib.Algebra.Quadratic.Pair.Norm.Positive
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # Rational calibration of the original implicit trim frame -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.Differential

open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Rational.Plane
open Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs (PeriodFrame)
open Purelib.Integration.Partition renaming Interval → Cell
open Purelib.LinearAlgebra.Coordinates3 (Matrix3)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature densityDerivative)

variable {first last : Vector3 Rational} {firstHessian lastHessian : Matrix3 Rational} {clock : Bool}
  (motion : Differential first last firstHessian lastHessian clock)

/-- The rational vertical scale of the original graph frame. -/
private def frameScale (grid : Quadrature) (determinant : Rational) : Rational :=
  grid.density determinant / grid.read 1

/-- The vertical scale derivative uses the same retained period tags and original determinant derivative. -/
private def frameScaleRate (grid : Quadrature) (determinant speed : Rational) : Rational :=
  (grid.read 1)⁻¹ * Cell.taggedReading grid.cells (densityDerivative determinant) * speed

/-- The actual calibrated frame ray and its derivative in the original normalized clock.

The vertical coordinate uses the determinant density from the same
finite rational quarter-period grid. Its derivative uses that grid's
product-rule reading and the original determinant derivative.
-/
public def calibratedFrameJet (grid : Quadrature) : Pair Rational 1 × Pair Rational 1 :=
  let determinant := areaDeterminant first
  let scale := frameScale grid determinant
  let rate := frameScaleRate grid determinant motion.areaDeterminantRate
  let ray := motion.frameRay
  let tangent := motion.frameRayRate
  (⟨ray.re, scale * ray.im⟩, ⟨tangent.re, scale * tangent.im + rate * ray.im⟩)

/-- The calibrated signed angular rate uses the ordinary rational turning form. -/
public def calibratedAngular (grid : Quadrature) (forward : Bool) : Rational :=
  let jet := motion.calibratedFrameJet grid
  directed forward (Turn.Differential.eta jet.1 jet.2) * (grid.read 1 / grid.fullTurnDenominator)

/-- The calibrated angular error uses the original determinant speed and original unweighted angular rate. -/
public def angularCalibrationFee (grid : Quadrature) (domain : Interval.Bounds) : Rational :=
  (1 / 2 : Rational) ^ grid.depth *
    PeriodFrame.sideComparisonBudget domain (Fraction.abs motion.areaDeterminantRate)
      (Fraction.abs motion.angularRate) * (grid.read 1 / grid.fullTurnDenominator)

/-- The original velocity norm gives a nonzero first-axis frame direction. -/
private theorem frameRay_ne_zero (regular : first.s ≠ 0) : motion.frameRay ≠ 0 := by
  have one : (0 : Rational) < 1 := by decide +kernel
  have e : (0 : Rational) < 1 + (slope first).x ^ 2 := by
    have floor := Arithmetic.add_le_add_direct (show (1 : Rational) ≤ 1 from le_rfl)
      (Arithmetic.sq_nonneg_direct (slope first).x)
    exact one.trans_le ((show (1 : Rational) = 1 + 0 by decide +kernel).trans_le floor)
  have normPositive : 0 < motion.frameRay.norm := by
    rw [motion.frameNorm regular]
    exact Arithmetic.mul_pos_direct e (one.trans_le motion.velocityQuadrance_floor)
  intro vanishes
  have zeroNorm : (0 : Pair Rational (areaDeterminant first)).norm = 0 := by
    change (0 : Rational) * 0 + areaDeterminant first * 0 * 0 = 0
    ring1
  exact normPositive.ne' ((congrArg Pair.norm vanishes).trans zeroNorm)

/-- Reversing the same clock sign preserves the magnitude between two rates in the same units. -/
private theorem directedDifference (forward : Bool) (first last scale : Rational) (nonnegative : 0 ≤ scale) :
    Fraction.abs (directed forward first * scale - directed forward last * scale) =
      Fraction.abs (first - last) * scale := by
  cases forward
  · change Fraction.abs (-first * scale - -last * scale) = _
    rw [show -first * scale - -last * scale = -((first - last) * scale) by ring1, Bounds.Abs.abs_neg_direct,
      Bounds.Abs.abs_mul_direct, Bounds.Abs.abs_of_nonnegative nonnegative]
  · change Fraction.abs (first * scale - last * scale) = _
    rw [show first * scale - last * scale = (first - last) * scale by ring1, Bounds.Abs.abs_mul_direct,
      Bounds.Abs.abs_of_nonnegative nonnegative]

/-- The original signed angular reading and its calibrated rational frame agree up to the period-grid error.

The same original two-equation jet is used for both rates. The bound
works for either direction of its normalized physical clock.
-/
public theorem abs_calibratedAngular_sub_le (regular : first.s ≠ 0) (grid : Quadrature) (forward : Bool)
    (domain : Interval.Bounds) (positive : 0 < domain.lower) (containsOne : domain.Contains 1)
    (covered : domain.Contains (areaDeterminant first)) :
    Fraction.abs (motion.calibratedAngular grid forward - motion.periodAngular grid forward) ≤
      motion.angularCalibrationFee grid domain := by
  let d := areaDeterminant first
  let speed := motion.areaDeterminantRate
  let q := grid.read 1
  let scale := frameScale grid d
  let scaleRate := frameScaleRate grid d speed
  let ray := motion.calibratedFrameJet grid
  let factor := q / grid.fullTurnDenominator
  have qPositive : 0 < q := (show (0 : Rational) < 1 by decide +kernel).trans_le grid.one_le_read_one
  have denominatorPositive : 0 < grid.fullTurnDenominator :=
    (show (0 : Rational) < 4 by decide +kernel).trans_le grid.four_le_fullTurnDenominator
  have factorPositive : 0 < factor := Field.div_pos_direct qPositive denominatorPositive
  have scaleRead : scale = q⁻¹ * grid.density d := by
    unfold scale frameScale q
    rw [Fraction.Field.div_eq_mul_inv_direct, mul_comm]
  have derivativeRead :
      Fraction.abs (scaleRate - scale * (speed / (2 * d))) ≤ Fraction.abs (q⁻¹ * speed / 2) *
        ((1 / 2 : Rational) ^ grid.depth * ((domain.lower / 2)⁻¹ ^ 2 * (5 + 3 * d))) := by
    rw [scaleRead]
    exact grid.derivativeRatio_error_le (positive.trans_le covered.1) q⁻¹ speed
      (grid.parameter_law_error positive containsOne.1 covered.1)
  have paid : Fraction.abs (Turn.Differential.eta ray.1 ray.2 - scale * motion.angularRate) ≤
      (1 / 2 : Rational) ^ grid.depth *
        PeriodFrame.sideComparisonBudget domain (Fraction.abs speed) (Fraction.abs motion.angularRate) :=
    PeriodFrame.calibratedEta_error_le grid domain positive containsOne covered motion.frameRay motion.frameRayRate
      (motion.frameRay_ne_zero regular) speed scaleRate _ _ le_rfl le_rfl derivativeRead
  have scaled (value : Rational) : (scale * value) * factor =
      value * (grid.density d / grid.fullTurnDenominator) := by
    rw [scaleRead]
    simp only [factor, Fraction.Field.div_eq_mul_inv_direct]
    calc
      _ = (q⁻¹ * q) * (value * (grid.density d * grid.fullTurnDenominator⁻¹)) := by ring1
      _ = _ := by rw [Fraction.Field.inv_mul_cancel q qPositive.ne', Fraction.Field.one_mul]
  have directedScale : motion.periodAngular grid forward = directed forward (scale * motion.angularRate) * factor := by
    rw [motion.periodAngular_read]
    cases forward
    · change -motion.angularRate * (grid.density d / grid.fullTurnDenominator) =
        -(scale * motion.angularRate) * factor
      rw [show -(scale * motion.angularRate) = scale * (-motion.angularRate) by ring1, scaled]
    · exact (scaled motion.angularRate).symm
  unfold calibratedAngular angularCalibrationFee
  rw [directedScale, directedDifference _ _ _ _ factorPositive.le]
  exact Arithmetic.mul_le_mul_of_nonneg_right_direct paid factorPositive.le

/-- The calibrated frame ray keeps its horizontal component and positively scales its vertical component. -/
public theorem calibratedFrameRay_eq (grid : Quadrature) :
    (motion.calibratedFrameJet grid).1 =
      ⟨motion.frameRay.re, (grid.density (areaDeterminant first) / grid.read 1) * motion.frameRay.im⟩ := (rfl)

/-- Positive vertical rescaling preserves a nonzero original ray. -/
private theorem scaledFrame_ne_zero {parameter : Rational} (ray : Pair Rational parameter)
    (scale : Rational) (scaleNonzero : scale ≠ 0) (rayNonzero : ray ≠ 0) :
    (⟨ray.re, scale * ray.im⟩ : Pair Rational 1) ≠ 0 := by
  intro vanishes
  have re : ray.re = 0 := congrArg Pair.re vanishes
  have im : scale * ray.im = 0 := congrArg Pair.im vanishes
  have zeroIm := Fraction.mul_left_cancel_of_nonzero scaleNonzero
    (im.trans (Fraction.Field.mul_zero_direct scale).symm)
  exact rayNonzero (Pair.ext re zeroIm)

/-- The original velocity and positive determinant exclude zero in its calibrated frame. -/
public theorem calibratedFrameRay_norm_pos (regular : first.s ≠ 0) (grid : Quadrature)
    (positive : 0 < areaDeterminant first) : 0 < (motion.calibratedFrameJet grid).1.norm := by
  let d := areaDeterminant first
  let q := grid.read 1
  let scale := grid.density d / q
  have qPositive : 0 < q := (show (0 : Rational) < 1 by decide +kernel).trans_le grid.one_le_read_one
  have denominator : 0 < 1 + d := Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide +kernel) positive.le
  have densityFloor : d / (1 + d) ≤ grid.density d :=
    grid.density_lower (parameter := d) (lower := d) (upper := d) positive le_rfl le_rfl
  have densityPositive : 0 < grid.density d := (Field.div_pos_direct positive denominator).trans_le densityFloor
  have scalePositive : 0 < scale := Field.div_pos_direct densityPositive qPositive
  rw [motion.calibratedFrameRay_eq]
  exact Pair.norm_pos (by decide +kernel) _ (scaledFrame_ne_zero motion.frameRay scale scalePositive.ne'
    (motion.frameRay_ne_zero regular))

/-- Read the affine chord from the original calibrated frame ray in full-turn units. -/
public def calibratedChord (grid clockGrid : Quadrature) (forward : Bool) (finish : Pair Rational 1) : Rational :=
  let firstRay := (motion.calibratedFrameJet grid).1
  directed forward (Turn.Differential.chordReading firstRay finish clockGrid) *
    (grid.read 1 / grid.fullTurnDenominator)

/-- The original frame-chord allowance uses its actual secant, norm variation, and certified floor. -/
public def calibratedChordFeeAt (grid : Quadrature) (width : Rational)
    (finish : Pair Rational 1) (floor : Rational) : Rational :=
  let jet := motion.calibratedFrameJet grid
  let nominal := Pair.scale width jet.2
  (Turn.Differential.chordJetFee jet.1 finish nominal floor +
    Turn.Differential.chordVariationFee jet.1 finish floor) * (grid.read 1 / grid.fullTurnDenominator)

/-- The short-chord allowance uses the exact original starting norm as its floor. -/
public def calibratedChordFee (grid : Quadrature) (width : Rational) (finish : Pair Rational 1) : Rational :=
  motion.calibratedChordFeeAt grid width finish (motion.calibratedFrameJet grid).1.norm

/-- The chord reading uses the same cached starting frame and signed full-turn weight. -/
public theorem calibratedChord_read (grid clockGrid : Quadrature) (forward : Bool) (finish : Pair Rational 1) :
    motion.calibratedChord grid clockGrid forward finish =
      directed forward (Turn.Differential.chordReading (motion.calibratedFrameJet grid).1 finish clockGrid) *
        (grid.read 1 / grid.fullTurnDenominator) := (rfl)

/-- Read the chord fee from the same cached frame, weighted original jet and supplied common floor. -/
public theorem calibratedChordFeeAt_read (grid : Quadrature) (width : Rational)
    (finish : Pair Rational 1) (floor : Rational) :
    motion.calibratedChordFeeAt grid width finish floor =
      let jet := motion.calibratedFrameJet grid
      let nominal := Pair.scale width jet.2
      (Turn.Differential.chordJetFee jet.1 finish nominal floor +
        Turn.Differential.chordVariationFee jet.1 finish floor) * (grid.read 1 / grid.fullTurnDenominator) := (rfl)

/-- The chord fee uses the same cached frame and its weighted nominal derivative. -/
public theorem calibratedChordFee_read (grid : Quadrature) (width : Rational) (finish : Pair Rational 1) :
    motion.calibratedChordFee grid width finish =
      let jet := motion.calibratedFrameJet grid
      let nominal := Pair.scale width jet.2
      let floor := jet.1.norm
      (Turn.Differential.chordJetFee jet.1 finish nominal floor +
        Turn.Differential.chordVariationFee jet.1 finish floor) * (grid.read 1 / grid.fullTurnDenominator) := (rfl)

/-- Pay the original weighted angular tag by the affine chord at a certified common norm floor.

The separate period-grid discrepancy reads the original determinant.
The secant and variation allowances use the same actual certified floor.
-/
public theorem abs_calibratedChord_sub_le_of_floor (regular : first.s ≠ 0) (grid clockGrid : Quadrature)
    (forward : Bool) (width : Rational) (nonnegative : 0 ≤ width) (finish : Pair Rational 1)
    (domain : Interval.Bounds) (positive : 0 < domain.lower) (containsOne : domain.Contains 1)
    (covered : domain.Contains (areaDeterminant first)) {floor : Rational} (floorPositive : 0 < floor)
    (originalFloor : floor ≤ (motion.calibratedFrameJet grid).1.norm)
    (bounded : ∀ time : Rational, 0 ≤ time → time ≤ 1 →
      floor / 4 ≤ (Turn.Differential.chordPoint (motion.calibratedFrameJet grid).1 finish time).norm) :
    Fraction.abs (motion.calibratedChord grid clockGrid forward finish - width * motion.periodAngular grid forward) ≤
      motion.calibratedChordFeeAt grid width finish floor + width * motion.angularCalibrationFee grid domain := by
  let jet := motion.calibratedFrameJet grid
  let start := jet.1
  let nominal := Pair.scale width jet.2
  let factor := grid.read 1 / grid.fullTurnDenominator
  let chord := Turn.Differential.chordReading start finish clockGrid
  let sample := Turn.Differential.eta start nominal
  let calibrated := motion.calibratedAngular grid forward
  let original := motion.periodAngular grid forward
  let step := motion.calibratedChord grid clockGrid forward finish
  have factorPositive : 0 < factor := Field.div_pos_direct
    ((show (0 : Rational) < 1 by decide +kernel).trans_le grid.one_le_read_one)
    ((show (0 : Rational) < 4 by decide +kernel).trans_le grid.four_le_fullTurnDenominator)
  have source := Turn.Differential.chordReading_sub_eta_le_of_floor start finish clockGrid nominal
    floorPositive originalFloor bounded
  have readSample : width * calibrated = directed forward sample * factor := by
    unfold calibrated sample nominal calibratedAngular
    rw [Turn.Differential.tangent_scale]
    cases forward
    · change width * (-Turn.Differential.eta jet.1 jet.2 * factor) =
        -(width * Turn.Differential.eta jet.1 jet.2) * factor
      ring1
    · change width * (Turn.Differential.eta jet.1 jet.2 * factor) =
        (width * Turn.Differential.eta jet.1 jet.2) * factor
      ring1
  have chordPaid : Fraction.abs (step - width * calibrated) ≤ motion.calibratedChordFeeAt grid width finish floor := by
    rw [readSample]
    change Fraction.abs (directed forward chord * factor - directed forward sample * factor) ≤ _
    rw [directedDifference _ _ _ _ factorPositive.le]
    exact Arithmetic.mul_le_mul_of_nonneg_right_direct source factorPositive.le
  have calibrationPaid := motion.abs_calibratedAngular_sub_le regular grid forward domain positive containsOne covered
  change Fraction.abs (step - width * original) ≤ _
  rw [show step - width * original = (step - width * calibrated) + width * (calibrated - original) by ring1]
  apply (Bounds.Abs.abs_add_le_direct _ _).trans
  rw [Bounds.Abs.abs_mul_direct, Bounds.Abs.abs_of_nonnegative nonnegative]
  exact Arithmetic.add_le_add_direct chordPaid (Arithmetic.mul_le_mul_of_nonneg_left_direct calibrationPaid nonnegative)

/-- Pay an original weighted angular tag using its calibrated affine ray chord.

The result keeps the period-grid discrepancy and the actual chord
discrepancy as separate allowances. The endpoint distance check pays
the whole rational affine chord at any chosen chord quadrature depth.
-/
public theorem abs_calibratedChord_sub_le (regular : first.s ≠ 0) (grid clockGrid : Quadrature)
    (forward : Bool) (width : Rational) (nonnegative : 0 ≤ width) (finish : Pair Rational 1)
    (domain : Interval.Bounds) (positive : 0 < domain.lower) (containsOne : domain.Contains 1)
    (covered : domain.Contains (areaDeterminant first))
    (near : (Turn.Differential.chordIncrement (motion.calibratedFrameJet grid).1 finish).norm ≤
      (motion.calibratedFrameJet grid).1.norm / 4) :
    Fraction.abs (motion.calibratedChord grid clockGrid forward finish - width * motion.periodAngular grid forward) ≤
      motion.calibratedChordFee grid width finish + width * motion.angularCalibrationFee grid domain := by
  have floor := motion.calibratedFrameRay_norm_pos regular grid (positive.trans_le covered.1)
  exact motion.abs_calibratedChord_sub_le_of_floor regular grid clockGrid forward width nonnegative finish
    domain positive containsOne covered floor le_rfl (Turn.Differential.chordPoint_norm_lower _ _ le_rfl near)

end Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.Differential
