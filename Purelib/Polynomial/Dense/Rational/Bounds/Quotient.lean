module

public import Purelib.Polynomial.Dense.Rational.Bounds.Lipschitz
public import Purelib.Polynomial.Dense.Rational.Bounds.Taylor
import Purelib.Polynomial.Dense.Derivative
import Purelib.Data.Rat.Interval.ConvexCombination
import Purelib.Data.Rat.Bounds.Square
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-!
# Finite bounds for original polynomial quotients

The original numerator, positive squared denominator floor and paired Horner
caches determine the actual quotient and its finite variation estimates.
The constants consume supplied original bound caches; readers do not refold
polynomial coefficients or choose a replacement denominator owner.
-/

public section

namespace Purelib.Polynomial.Dense.Rational.Bounds.Quotient

open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)

/-- A true positive squared-value floor excludes a zero denominator at that same point. -/
private theorem floor_ne_zero {value floor : Rational} (positive : 0 < floor) (lower : floor ≤ value ^ 2) :
    value ≠ 0 := by
  intro zero
  rewrite [zero] at lower
  have impossible : (0 : Rational) < 0 := positive.trans_le (lower.trans_eq (by decide))
  exact impossible.2 impossible.1

/-- Squared cross-products are bounded by the same four actual squared-factor budgets. -/
private theorem alternating_sq_le (a b c d A B C D : Rational)
    (aBound : a ^ 2 ≤ A) (bBound : b ^ 2 ≤ B) (cBound : c ^ 2 ≤ C) (dBound : d ^ 2 ≤ D) :
    (a * b - c * d) ^ 2 ≤ 2 * (A * B + C * D) := by
  have first := Arithmetic.mul_le_mul_direct aBound bBound
    (Arithmetic.sq_nonneg_direct b) ((Arithmetic.sq_nonneg_direct a).trans aBound)
  have second := Arithmetic.mul_le_mul_direct cBound dBound
    (Arithmetic.sq_nonneg_direct d) ((Arithmetic.sq_nonneg_direct c).trans cBound)
  have sum := Purelib.Data.Rat.Bounds.Square.add_sq_le_two (a * b) (-(c * d))
  have identity : (a * b + -(c * d)) ^ 2 = (a * b - c * d) ^ 2 := by ring1
  rewrite [identity] at sum
  have same : 2 * ((a * b) ^ 2 + (-(c * d)) ^ 2) =
      2 * (a ^ 2 * b ^ 2 + c ^ 2 * d ^ 2) := by ring1
  exact (sum.trans_eq same).trans (Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Arithmetic.add_le_add_direct first second) (by decide : (0 : Rational) ≤ 2))

/-- Positive actual squared-denominator floors bound the same original scalar quotient. -/
private theorem division_sq_le (numerator denominator floor upper : Rational)
    (positive : 0 < floor) (lower : floor ≤ denominator ^ 2) (bounded : numerator ^ 2 ≤ upper) :
    (numerator / denominator) ^ 2 ≤ upper / floor := by
  have same : (numerator / denominator) ^ 2 = numerator ^ 2 / denominator ^ 2 := by
    rewrite [pow_two, pow_two, pow_two, Fraction.Field.div_mul_div_direct]
    rfl
  rewrite [same]
  exact (Field.divide_mono bounded (positive.trans_le lower)).trans
    (Field.div_le_div_of_nonneg_left_direct
      ((Arithmetic.sq_nonneg_direct numerator).trans bounded) positive lower)

/-- The actual paired numerator/denominator caches give this squared quotient-difference factor. -/
@[expose] def differenceBound (numerator denominator : Bounds.Horner) (floor : Rational) : Rational :=
  2 * (numerator.slope * denominator.value + numerator.value * denominator.slope) / (floor * floor)

/-- Nonnegative original Horner components give a nonnegative squared quotient secant scale. -/
theorem differenceBound_nonnegative (numerator denominator : Bounds.Horner) (floor : Rational)
    (positive : 0 < floor) (numeratorValue : 0 ≤ numerator.value) (numeratorSlope : 0 ≤ numerator.slope)
    (denominatorValue : 0 ≤ denominator.value) (denominatorSlope : 0 ≤ denominator.slope) :
    0 ≤ differenceBound numerator denominator floor := by
  exact Field.div_nonneg_direct
    (Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 2)
      (Arithmetic.add_le_add_direct
        (Arithmetic.mul_nonneg_direct numeratorSlope denominatorValue)
        (Arithmetic.mul_nonneg_direct numeratorValue denominatorSlope)))
    (Arithmetic.mul_pos_direct positive positive).le

/-- True scalar numerator and denominator bounds pay the same retained quotient secant scale.

The four readings retain both actual endpoints, and the original Horner
objects retain their value and slope budgets. Genuine numerator/denominator
secant bounds and positive squared denominator floors derive the quotient
discrepancy; no quotient or metric variation is supplied as a premise.
-/
theorem difference_sq_le_of_bounds (firstNumerator firstDenominator lastNumerator lastDenominator
    distance : Rational) (numeratorBounds denominatorBounds : Bounds.Horner)
    (floor : Rational) (floorPositive : 0 < floor)
    (firstFloor : floor ≤ firstDenominator ^ 2) (secondFloor : floor ≤ lastDenominator ^ 2)
    (numeratorValue : lastNumerator ^ 2 ≤ numeratorBounds.value)
    (denominatorValue : lastDenominator ^ 2 ≤ denominatorBounds.value)
    (numeratorDifference : (firstNumerator - lastNumerator) ^ 2 ≤ numeratorBounds.slope * distance)
    (denominatorDifference : (firstDenominator - lastDenominator) ^ 2 ≤ denominatorBounds.slope * distance) :
    (firstNumerator / firstDenominator - lastNumerator / lastDenominator) ^ 2 ≤
      differenceBound numeratorBounds denominatorBounds floor * distance := by
  have cross := alternating_sq_le (firstNumerator - lastNumerator) lastDenominator
    lastNumerator (firstDenominator - lastDenominator)
    _ _ _ _ numeratorDifference denominatorValue numeratorValue denominatorDifference
  have rearranged : (firstNumerator - lastNumerator) * lastDenominator -
      lastNumerator * (firstDenominator - lastDenominator) =
      firstNumerator * lastDenominator - lastNumerator * firstDenominator := by ring1
  rewrite [rearranged] at cross
  have productFloor : floor * floor ≤ (firstDenominator * lastDenominator) ^ 2 :=
    (Arithmetic.mul_le_mul_direct firstFloor secondFloor floorPositive.le
      (Arithmetic.sq_nonneg_direct (firstDenominator))).trans_eq (by ring1)
  have paid := division_sq_le _ _ _ _ (Arithmetic.mul_pos_direct floorPositive floorPositive) productFloor cross
  rewrite [Fraction.Field.div_sub_div_direct _ _ _ _
    (floor_ne_zero floorPositive firstFloor) (floor_ne_zero floorPositive secondFloor)]
  exact paid.trans_eq (by
    dsimp only [differenceBound]
    rewrite [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
    ring1)

/-- Genuine finite Horner estimates and the true positive denominator floor bound the actual quotient differences.

Both supplied bound objects retain their exact original coefficient-fold
identities. The denominator floor retains its genuine whole-interval proof.
The finite quotient identity supplies the secant relation.
-/
theorem difference_sq_le (numerator denominator : CoordinatePolynomial) (interval : Interval.Bounds)
    (numeratorBounds denominatorBounds : Bounds.Horner)
    (numerator_original : numeratorBounds = Lipschitz.denseHornerSqBounds numerator interval)
    (denominator_original : denominatorBounds = Lipschitz.denseHornerSqBounds denominator interval)
    (floor : Rational) (floorPositive : 0 < floor)
    (lower : ∀ point, interval.Contains point → floor ≤ denominator.eval point ^ 2) {x y : Rational}
    (xInside : interval.Contains x) (yInside : interval.Contains y) :
    (numerator.eval x / denominator.eval x - numerator.eval y / denominator.eval y) ^ 2 ≤
      differenceBound numeratorBounds denominatorBounds floor * (x - y) ^ 2 := by
  have firstFloor : floor ≤ denominator.eval x ^ 2 :=
    lower x xInside
  have secondFloor : floor ≤ denominator.eval y ^ 2 :=
    lower y yInside
  have numeratorValue : numerator.eval y ^ 2 ≤ numeratorBounds.value := by
    rewrite [numerator_original]
    exact Lipschitz.eval_sq_le numerator interval yInside
  have denominatorValue : denominator.eval y ^ 2 ≤ denominatorBounds.value := by
    rewrite [denominator_original]
    exact Lipschitz.eval_sq_le denominator interval yInside
  have numeratorDifference : (numerator.eval x - numerator.eval y) ^ 2 ≤
      numeratorBounds.slope * (x - y) ^ 2 := by
    rewrite [numerator_original]
    exact Lipschitz.eval_sub_sq_le numerator interval xInside yInside
  have denominatorDifference : (denominator.eval x - denominator.eval y) ^ 2 ≤
      denominatorBounds.slope * (x - y) ^ 2 := by
    rewrite [denominator_original]
    exact Lipschitz.eval_sub_sq_le denominator interval xInside yInside
  exact difference_sq_le_of_bounds (numerator.eval x) (denominator.eval x)
    (numerator.eval y) (denominator.eval y) ((x - y) ^ 2) numeratorBounds denominatorBounds floor
    floorPositive firstFloor secondFloor numeratorValue denominatorValue numeratorDifference denominatorDifference

/-- The supplied value/derivative caches give this squared quotient-tangent factor. -/
def tangentBound (numerator denominator numeratorDerivative denominatorDerivative : Bounds.Horner)
    (floor : Rational) : Rational :=
  2 * (numeratorDerivative.value * denominator.value + numerator.value * denominatorDerivative.value) /
    (floor * floor)

/-- The actual retained formal derivative tables give a genuine squared quotient-tangent bound.

The strict denominator floor and all four paired coefficient-fold caches
remain original inputs. Both derivative-table identities bind this numerical
reading to the original numerator and denominator, rather than a supplied
or assumed differential estimate.
-/
theorem tangent_sq_le (numerator denominator numeratorDerivative denominatorDerivative : CoordinatePolynomial)
    (interval : Interval.Bounds)
    (numeratorDerivative_original : numeratorDerivative = Derivative.derivative numerator)
    (denominatorDerivative_original : denominatorDerivative = Derivative.derivative denominator)
    (numeratorBounds denominatorBounds numeratorDerivativeBounds denominatorDerivativeBounds : Bounds.Horner)
    (numerator_original : numeratorBounds = Lipschitz.denseHornerSqBounds numerator interval)
    (denominator_original : denominatorBounds = Lipschitz.denseHornerSqBounds denominator interval)
    (numeratorDerivativeBounds_original :
      numeratorDerivativeBounds = Lipschitz.denseHornerSqBounds numeratorDerivative interval)
    (denominatorDerivativeBounds_original :
      denominatorDerivativeBounds = Lipschitz.denseHornerSqBounds denominatorDerivative interval)
    (floor : Rational) (floorPositive : 0 < floor)
    (lower : ∀ point, interval.Contains point → floor ≤ denominator.eval point ^ 2) {x : Rational}
    (inside : interval.Contains x) :
    (((Derivative.derivative numerator).eval x * denominator.eval x -
      numerator.eval x * (Derivative.derivative denominator).eval x) / denominator.eval x ^ 2) ^ 2 ≤
        tangentBound numeratorBounds denominatorBounds numeratorDerivativeBounds denominatorDerivativeBounds floor := by
  have numeratorValue : numerator.eval x ^ 2 ≤ numeratorBounds.value := by
    rewrite [numerator_original]
    exact Lipschitz.eval_sq_le numerator interval inside
  have denominatorValue : denominator.eval x ^ 2 ≤ denominatorBounds.value := by
    rewrite [denominator_original]
    exact Lipschitz.eval_sq_le denominator interval inside
  have numeratorTangent : (Derivative.derivative numerator).eval x ^ 2 ≤ numeratorDerivativeBounds.value := by
    rewrite [← numeratorDerivative_original, numeratorDerivativeBounds_original]
    exact Lipschitz.eval_sq_le numeratorDerivative interval inside
  have denominatorTangent : (Derivative.derivative denominator).eval x ^ 2 ≤ denominatorDerivativeBounds.value := by
    rewrite [← denominatorDerivative_original, denominatorDerivativeBounds_original]
    exact Lipschitz.eval_sq_le denominatorDerivative interval inside
  have pointFloor : floor ≤ denominator.eval x ^ 2 := lower x inside
  have squaredFloor : floor * floor ≤ (denominator.eval x ^ 2) ^ 2 :=
    (Arithmetic.mul_le_mul_direct pointFloor pointFloor floorPositive.le
      (Arithmetic.sq_nonneg_direct (denominator.eval x))).trans_eq (by ring1)
  exact division_sq_le _ _ _ _ (Arithmetic.mul_pos_direct floorPositive floorPositive) squaredFloor
    (alternating_sq_le _ _ _ _ _ _ _ _ numeratorTangent denominatorValue numeratorValue denominatorTangent)

/-- The original quotient has this exact quadratic remainder over its same three denominator factors. -/
private theorem quotient_remainder (nx ny dx dy nt dt width : Rational)
    (firstNonzero : dx ≠ 0) (secondNonzero : dy ≠ 0) :
    nx / dx - ny / dy - ((nt * dy - ny * dt) / dy ^ 2) * width =
      (((nx - ny - nt * width) * dy - ny * (dx - dy - dt * width)) * dy -
        (nt * dy - ny * dt) * width * (dx - dy)) / (dx * dy * dy) := by
  have denominatorNonzero := Fraction.Field.mul_ne_zero_direct
    (Fraction.Field.mul_ne_zero_direct firstNonzero secondNonzero) secondNonzero
  have squaredNonzero := Fraction.Field.mul_ne_zero_direct secondNonzero secondNonzero
  have firstCancel := Fraction.Field.div_mul_cancel_of_ne nx dx firstNonzero
  have secondCancel := Fraction.Field.div_mul_cancel_of_ne ny dy secondNonzero
  have tangentCancel := Fraction.Field.div_mul_cancel_of_ne (nt * dy - ny * dt) (dy * dy) squaredNonzero
  have resultCancel := Fraction.Field.div_mul_cancel_of_ne
    (((nx - ny - nt * width) * dy - ny * (dx - dy - dt * width)) * dy -
      (nt * dy - ny * dt) * width * (dx - dy)) (dx * dy * dy) denominatorNonzero
  rewrite [pow_two]
  apply Fraction.Field.mul_right_cancel_of_ne denominatorNonzero
  calc
    _ = (nx / dx * dx) * dy * dy - (ny / dy * dy) * dx * dy -
        (((nt * dy - ny * dt) / (dy * dy)) * (dy * dy)) * width * dx := by ring1
    _ = nx * dy * dy - ny * dx * dy - (nt * dy - ny * dt) * width * dx := by
      rewrite [firstCancel, secondCancel, tangentCancel]
      rfl
    _ = ((nx - ny - nt * width) * dy - ny * (dx - dy - dt * width)) * dy -
        (nt * dy - ny * dt) * width * (dx - dy) := by ring1
    _ = _ := resultCancel.symm

/-- Actual retained value, slope, derivative and polynomial Taylor caches give this quotient remainder factor. -/
def remainderBound (numerator denominator numeratorDerivative denominatorDerivative : Bounds.Horner)
    (numeratorTaylor denominatorTaylor floor : Rational) : Rational :=
  2 * (2 * (numeratorTaylor * denominator.value + numerator.value * denominatorTaylor) * denominator.value +
    2 * (numeratorDerivative.value * denominator.value + numerator.value * denominatorDerivative.value) *
      denominator.slope) / (floor * floor * floor)

/-- The same nonnegative retained Horner and Taylor budgets give a nonnegative quotient remainder ceiling. -/
theorem remainderBound_nonnegative (numerator denominator numeratorDerivative denominatorDerivative : Bounds.Horner)
    (numeratorTaylor denominatorTaylor floor : Rational) (floorPositive : 0 < floor)
    (numeratorValue : 0 ≤ numerator.value) (denominatorValue : 0 ≤ denominator.value)
    (denominatorSlope : 0 ≤ denominator.slope)
    (numeratorDerivativeValue : 0 ≤ numeratorDerivative.value)
    (denominatorDerivativeValue : 0 ≤ denominatorDerivative.value)
    (numeratorTaylorNonnegative : 0 ≤ numeratorTaylor) (denominatorTaylorNonnegative : 0 ≤ denominatorTaylor) :
    0 ≤ remainderBound numerator denominator numeratorDerivative denominatorDerivative
      numeratorTaylor denominatorTaylor floor := by
  have addNonnegative {a b : Rational} (first : 0 ≤ a) (second : 0 ≤ b) : 0 ≤ a + b :=
    (show (0 : Rational) = 0 + 0 by ring1).trans_le (Arithmetic.add_le_add_direct first second)
  dsimp only [remainderBound]
  apply Field.div_nonneg_direct
  · apply Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 2)
    apply addNonnegative
    · exact Arithmetic.mul_nonneg_direct
        (Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 2)
          (addNonnegative
            (Arithmetic.mul_nonneg_direct numeratorTaylorNonnegative denominatorValue)
            (Arithmetic.mul_nonneg_direct numeratorValue denominatorTaylorNonnegative))) denominatorValue
    · exact Arithmetic.mul_nonneg_direct
        (Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 2)
          (addNonnegative
            (Arithmetic.mul_nonneg_direct numeratorDerivativeValue denominatorValue)
            (Arithmetic.mul_nonneg_direct numeratorValue denominatorDerivativeValue))) denominatorSlope
  · exact (Arithmetic.mul_pos_direct (Arithmetic.mul_pos_direct floorPositive floorPositive) floorPositive).le

/-- Genuine finite Taylor estimates and the same positive denominator floor pay the actual quotient remainder.

All four original paired Horner caches and both scalar polynomial Taylor
bounds are supplied with their actual construction equations. The quotient
remainder follows from the two original polynomial remainders and the
original denominator secant. No desired quotient remainder estimate is input.
-/
theorem remainder_sq_le (numerator denominator numeratorDerivative denominatorDerivative : CoordinatePolynomial)
    (interval : Interval.Bounds)
    (numeratorDerivative_original : numeratorDerivative = Derivative.derivative numerator)
    (denominatorDerivative_original : denominatorDerivative = Derivative.derivative denominator)
    (numeratorBounds denominatorBounds numeratorDerivativeBounds denominatorDerivativeBounds : Bounds.Horner)
    (numerator_original : numeratorBounds = Lipschitz.denseHornerSqBounds numerator interval)
    (denominator_original : denominatorBounds = Lipschitz.denseHornerSqBounds denominator interval)
    (numeratorDerivativeBounds_original :
      numeratorDerivativeBounds = Lipschitz.denseHornerSqBounds numeratorDerivative interval)
    (denominatorDerivativeBounds_original :
      denominatorDerivativeBounds = Lipschitz.denseHornerSqBounds denominatorDerivative interval)
    (numeratorTaylor denominatorTaylor : Rational)
    (numeratorTaylor_original : numeratorTaylor = Taylor.taylorRemainderBound numerator interval)
    (denominatorTaylor_original : denominatorTaylor = Taylor.taylorRemainderBound denominator interval)
    (floor : Rational) (floorPositive : 0 < floor)
    (lower : ∀ point, interval.Contains point → floor ≤ denominator.eval point ^ 2) {x y : Rational}
    (xInside : interval.Contains x) (yInside : interval.Contains y) :
    (numerator.eval x / denominator.eval x - numerator.eval y / denominator.eval y -
      (((Derivative.derivative numerator).eval y * denominator.eval y -
        numerator.eval y * (Derivative.derivative denominator).eval y) / denominator.eval y ^ 2) * (x - y)) ^ 2 ≤
      remainderBound numeratorBounds denominatorBounds numeratorDerivativeBounds denominatorDerivativeBounds
        numeratorTaylor denominatorTaylor floor * (x - y) ^ 4 := by
  let width := x - y
  let numeratorError := numerator.eval x - numerator.eval y - (Derivative.derivative numerator).eval y * width
  let denominatorError := denominator.eval x - denominator.eval y -
    (Derivative.derivative denominator).eval y * width
  let tangentNumerator := (Derivative.derivative numerator).eval y * denominator.eval y -
    numerator.eval y * (Derivative.derivative denominator).eval y
  have numeratorErrorBound : numeratorError ^ 2 ≤ numeratorTaylor * width ^ 4 := by
    rewrite [numeratorTaylor_original]
    exact Taylor.taylor_error_sq_le numerator xInside yInside
  have denominatorErrorBound : denominatorError ^ 2 ≤ denominatorTaylor * width ^ 4 := by
    rewrite [denominatorTaylor_original]
    exact Taylor.taylor_error_sq_le denominator xInside yInside
  have numeratorValue : numerator.eval y ^ 2 ≤ numeratorBounds.value := by
    rewrite [numerator_original]
    exact Lipschitz.eval_sq_le numerator interval yInside
  have denominatorValue : denominator.eval y ^ 2 ≤ denominatorBounds.value := by
    rewrite [denominator_original]
    exact Lipschitz.eval_sq_le denominator interval yInside
  have numeratorTangent : (Derivative.derivative numerator).eval y ^ 2 ≤ numeratorDerivativeBounds.value := by
    rewrite [← numeratorDerivative_original, numeratorDerivativeBounds_original]
    exact Lipschitz.eval_sq_le numeratorDerivative interval yInside
  have denominatorTangent : (Derivative.derivative denominator).eval y ^ 2 ≤ denominatorDerivativeBounds.value := by
    rewrite [← denominatorDerivative_original, denominatorDerivativeBounds_original]
    exact Lipschitz.eval_sq_le denominatorDerivative interval yInside
  have denominatorDifference : (denominator.eval x - denominator.eval y) ^ 2 ≤
      denominatorBounds.slope * width ^ 2 := by
    rewrite [denominator_original]
    exact Lipschitz.eval_sub_sq_le denominator interval xInside yInside
  have firstError : (numeratorError * denominator.eval y - numerator.eval y * denominatorError) ^ 2 ≤
      2 * (numeratorTaylor * denominatorBounds.value + numeratorBounds.value * denominatorTaylor) * width ^ 4 :=
    (alternating_sq_le _ _ _ _ _ _ _ _ numeratorErrorBound denominatorValue numeratorValue
      denominatorErrorBound).trans_eq (by ring1)
  have tangentBound : tangentNumerator ^ 2 ≤
      2 * (numeratorDerivativeBounds.value * denominatorBounds.value +
        numeratorBounds.value * denominatorDerivativeBounds.value) :=
    alternating_sq_le _ _ _ _ _ _ _ _ numeratorTangent denominatorValue numeratorValue denominatorTangent
  have tangentMovement : (tangentNumerator * width) ^ 2 ≤
      (2 * (numeratorDerivativeBounds.value * denominatorBounds.value +
        numeratorBounds.value * denominatorDerivativeBounds.value)) * width ^ 2 := by
    have multiplied := Arithmetic.mul_le_mul_of_nonneg_right_direct tangentBound
      (Arithmetic.sq_nonneg_direct width)
    exact (show (tangentNumerator * width) ^ 2 = tangentNumerator ^ 2 * width ^ 2 by ring1).trans_le multiplied
  have combined := alternating_sq_le _ _ _ _ _ _ _ _ firstError denominatorValue
    tangentMovement denominatorDifference
  have firstFloor : floor ≤ denominator.eval x ^ 2 :=
    lower x xInside
  have secondFloor : floor ≤ denominator.eval y ^ 2 :=
    lower y yInside
  have squaredFloor : floor * floor ≤ denominator.eval y ^ 2 * denominator.eval y ^ 2 :=
    Arithmetic.mul_le_mul_direct secondFloor secondFloor floorPositive.le
      (Arithmetic.sq_nonneg_direct (denominator.eval y))
  have cubedFloor : floor * (floor * floor) ≤ (denominator.eval x * denominator.eval y * denominator.eval y) ^ 2 :=
    (Arithmetic.mul_le_mul_direct firstFloor squaredFloor
      (Arithmetic.mul_nonneg_direct floorPositive.le floorPositive.le)
      (Arithmetic.sq_nonneg_direct (denominator.eval x))).trans_eq (by ring1)
  have paid := division_sq_le _ _ _ _
    (Arithmetic.mul_pos_direct floorPositive (Arithmetic.mul_pos_direct floorPositive floorPositive))
    cubedFloor combined
  have sameDenominator : floor * (floor * floor) = floor * floor * floor := by ring1
  rewrite [sameDenominator] at paid
  rewrite [quotient_remainder _ _ _ _ _ _ _ (floor_ne_zero floorPositive (lower x xInside))
    (floor_ne_zero floorPositive (lower y yInside))]
  exact paid.trans_eq (by
    dsimp only [remainderBound]
    rewrite [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
    ring1)

/-- Read the actual quotient in a finite normalized coordinate on its original retained interval.

The supplied factor is a cached reciprocal of twice the chart radius.
The actual numerator, denominator and source interval remain inputs; this
reader constructs no polynomial, derivative or reciprocal approximation.
-/
def normalize (numerator denominator : CoordinatePolynomial) (interval : Interval.Bounds)
    (radius factor time : Rational) : Rational :=
  let original := interval.lower + (interval.upper - interval.lower) * time
  factor * (numerator.eval original / denominator.eval original + radius)

/-- Read the genuine normalized formal quotient tangent from the same original derivative tables.

The interval width and supplied scalar normalization act on the actual
quotient rule. Both derivative polynomials are retained original caches;
no derivative constructor or chart normalization is computed by this reader.
-/
def normalizeTangent (numerator denominator numeratorDerivative denominatorDerivative : CoordinatePolynomial)
    (interval : Interval.Bounds) (factor time : Rational) : Rational :=
  let original := interval.lower + (interval.upper - interval.lower) * time
  let pivot := denominator.eval original
  factor * (interval.upper - interval.lower) *
    ((pivot * numeratorDerivative.eval original - numerator.eval original * denominatorDerivative.eval original) /
      pivot ^ 2)

/-- The normalized quotient reads its same original interval point and cached scalar action. -/
theorem normalize_eq (numerator denominator : CoordinatePolynomial) (interval : Interval.Bounds)
    (radius factor time : Rational) :
    normalize numerator denominator interval radius factor time =
      factor * (numerator.eval (interval.lower + (interval.upper - interval.lower) * time) /
        denominator.eval (interval.lower + (interval.upper - interval.lower) * time) + radius) := by
  exact Eq.trans (show normalize numerator denominator interval radius factor time =
    factor * (numerator.eval (interval.lower + (interval.upper - interval.lower) * time) /
      denominator.eval (interval.lower + (interval.upper - interval.lower) * time) + radius) from rfl) (Eq.refl _)

/-- The original affine interval point stays in its same retained closed interval at every unit parameter. -/
private theorem normalizePoint_inside (interval : Interval.Bounds) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    interval.Contains (interval.lower + (interval.upper - interval.lower) * time) := by
  have original := Purelib.Geometry.Rational.Box.coordinate_between
    ⟨Basic.le_refl interval.lower, interval.valid⟩ ⟨interval.valid, Basic.le_refl interval.upper⟩ ⟨lower, upper⟩
  rewrite [show interval.lower + time * (interval.upper - interval.lower) =
    interval.lower + (interval.upper - interval.lower) * time by ring1] at original
  exact original

/-- A genuine symmetric quotient range gives the actual normalized unit-domain law.

The scalar factor retains its original reciprocal equation. The supplied
range concerns actual quotient values over the same original interval,
independently of any integral, source or winding comparison.
-/
theorem normalize_inside (numerator denominator : CoordinatePolynomial) (interval : Interval.Bounds)
    (radius factor : Rational) (radiusPositive : 0 < radius) (factor_original : factor = 1 / (2 * radius))
    (range : ∀ point, interval.Contains point →
      -radius ≤ numerator.eval point / denominator.eval point ∧
        numerator.eval point / denominator.eval point ≤ radius)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    0 ≤ normalize numerator denominator interval radius factor time ∧
      normalize numerator denominator interval radius factor time ≤ 1 := by
  let original := interval.lower + (interval.upper - interval.lower) * time
  have contained := normalizePoint_inside interval time lower upper
  have bounded := range original contained
  have numeratorNonnegative : 0 ≤ numerator.eval original / denominator.eval original + radius :=
    (show (0 : Rational) = -radius + radius by ring1).trans_le
      (Arithmetic.add_le_add_right_direct bounded.1 radius)
  have numeratorBound : numerator.eval original / denominator.eval original + radius ≤ 2 * radius :=
    (Arithmetic.add_le_add_right_direct bounded.2 radius).trans_eq (by ring1)
  have denominatorPositive := Arithmetic.mul_pos_direct (by decide : (0 : Rational) < 2) radiusPositive
  have readback : normalize numerator denominator interval radius factor time =
      (numerator.eval original / denominator.eval original + radius) / (2 * radius) := by
    rewrite [normalize_eq, factor_original]
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    ring1
  rewrite [readback]
  exact ⟨Field.div_nonneg_direct numeratorNonnegative denominatorPositive.le,
    (Field.div_le_iff_pos denominatorPositive).mpr (numeratorBound.trans_eq (by ring1))⟩

/-- Actual quotient derivative budgets bound the same normalized derivative without rebuilding any cache. -/
theorem normalizeTangent_sq_le (numerator denominator numeratorDerivative denominatorDerivative : CoordinatePolynomial)
    (interval : Interval.Bounds)
    (numeratorDerivative_original : numeratorDerivative = Derivative.derivative numerator)
    (denominatorDerivative_original : denominatorDerivative = Derivative.derivative denominator)
    (numeratorBounds denominatorBounds numeratorDerivativeBounds denominatorDerivativeBounds : Bounds.Horner)
    (numerator_original : numeratorBounds = Lipschitz.denseHornerSqBounds numerator interval)
    (denominator_original : denominatorBounds = Lipschitz.denseHornerSqBounds denominator interval)
    (numeratorDerivativeBounds_original :
      numeratorDerivativeBounds = Lipschitz.denseHornerSqBounds numeratorDerivative interval)
    (denominatorDerivativeBounds_original :
      denominatorDerivativeBounds = Lipschitz.denseHornerSqBounds denominatorDerivative interval)
    (floor : Rational) (floorPositive : 0 < floor)
    (lowerBound : ∀ point, interval.Contains point → floor ≤ denominator.eval point ^ 2)
    (factor time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    normalizeTangent numerator denominator numeratorDerivative denominatorDerivative interval factor time ^ 2 ≤
      factor ^ 2 * (interval.upper - interval.lower) ^ 2 *
        tangentBound numeratorBounds denominatorBounds numeratorDerivativeBounds denominatorDerivativeBounds floor := by
  have original := tangent_sq_le numerator denominator numeratorDerivative denominatorDerivative interval
    numeratorDerivative_original denominatorDerivative_original numeratorBounds denominatorBounds
    numeratorDerivativeBounds denominatorDerivativeBounds numerator_original denominator_original
    numeratorDerivativeBounds_original denominatorDerivativeBounds_original floor floorPositive lowerBound
    (normalizePoint_inside interval time lower upper)
  have multiplied := Arithmetic.mul_le_mul_of_nonneg_left_direct original
    (Arithmetic.mul_nonneg_direct (Arithmetic.sq_nonneg_direct factor)
      (Arithmetic.sq_nonneg_direct (interval.upper - interval.lower)))
  exact (show normalizeTangent numerator denominator numeratorDerivative denominatorDerivative
      interval factor time ^ 2 =
    factor ^ 2 * (interval.upper - interval.lower) ^ 2 *
      (((Derivative.derivative numerator).eval (interval.lower + (interval.upper - interval.lower) * time) *
          denominator.eval (interval.lower + (interval.upper - interval.lower) * time) -
        numerator.eval (interval.lower + (interval.upper - interval.lower) * time) *
          (Derivative.derivative denominator).eval (interval.lower + (interval.upper - interval.lower) * time)) /
            denominator.eval (interval.lower + (interval.upper - interval.lower) * time) ^ 2) ^ 2 by
      dsimp only [normalizeTangent]
      rewrite [numeratorDerivative_original, denominatorDerivative_original]
      simp only [Fraction.Field.div_eq_mul_inv_direct]
      ring1).trans_le multiplied

/-- The normalized tangent reads its same original quotient rule and cached scalar action. -/
theorem normalizeTangent_eq (numerator denominator numeratorDerivative denominatorDerivative : CoordinatePolynomial)
    (interval : Interval.Bounds) (factor time : Rational) :
    normalizeTangent numerator denominator numeratorDerivative denominatorDerivative interval factor time =
      let original := interval.lower + (interval.upper - interval.lower) * time
      factor * (interval.upper - interval.lower) *
        ((denominator.eval original * numeratorDerivative.eval original -
          numerator.eval original * denominatorDerivative.eval original) / denominator.eval original ^ 2) := by
  exact Eq.trans (show normalizeTangent numerator denominator numeratorDerivative denominatorDerivative
    interval factor time = _ from rfl) (Eq.refl _)

/-- Actual quotient secants give the normalized map its true squared displacement budget. -/
theorem normalize_sub_sq_le (numerator denominator : CoordinatePolynomial) (interval : Interval.Bounds)
    (numeratorBounds denominatorBounds : Bounds.Horner)
    (numerator_original : numeratorBounds = Lipschitz.denseHornerSqBounds numerator interval)
    (denominator_original : denominatorBounds = Lipschitz.denseHornerSqBounds denominator interval)
    (floor : Rational) (floorPositive : 0 < floor)
    (lowerBound : ∀ point, interval.Contains point → floor ≤ denominator.eval point ^ 2)
    (radius factor x y : Rational) (xLower : 0 ≤ x) (xUpper : x ≤ 1) (yLower : 0 ≤ y) (yUpper : y ≤ 1) :
    (normalize numerator denominator interval radius factor x -
      normalize numerator denominator interval radius factor y) ^ 2 ≤
        factor ^ 2 * differenceBound numeratorBounds denominatorBounds floor *
          (interval.upper - interval.lower) ^ 2 * (x - y) ^ 2 := by
  let first := interval.lower + (interval.upper - interval.lower) * x
  let last := interval.lower + (interval.upper - interval.lower) * y
  have original := difference_sq_le numerator denominator interval numeratorBounds denominatorBounds
    numerator_original denominator_original floor floorPositive lowerBound
    (normalizePoint_inside interval x xLower xUpper) (normalizePoint_inside interval y yLower yUpper)
  have bounded := Arithmetic.mul_le_mul_of_nonneg_left_direct original (Arithmetic.sq_nonneg_direct factor)
  have firstIdentity : (normalize numerator denominator interval radius factor x -
      normalize numerator denominator interval radius factor y) ^ 2 =
        factor ^ 2 * (numerator.eval first / denominator.eval first -
          numerator.eval last / denominator.eval last) ^ 2 := by
    rewrite [normalize_eq, normalize_eq]
    ring1
  have widthIdentity : first - last = (interval.upper - interval.lower) * (x - y) := by
    dsimp only [first, last]
    ring1
  exact firstIdentity.trans_le (bounded.trans_eq (by rewrite [widthIdentity]; ring1))

/-- Actual quotient Taylor errors give the normalized map its genuine fourth-order remainder budget.

The same original derivative and finite Taylor tables remain inputs.
The proof changes only the actual source interval and cached scalar action;
no assumed derivative, refinement, source or integral identity is supplied.
-/
theorem normalize_remainder_sq_le
    (numerator denominator numeratorDerivative denominatorDerivative : CoordinatePolynomial)
    (interval : Interval.Bounds)
    (numeratorDerivative_original : numeratorDerivative = Derivative.derivative numerator)
    (denominatorDerivative_original : denominatorDerivative = Derivative.derivative denominator)
    (numeratorBounds denominatorBounds numeratorDerivativeBounds denominatorDerivativeBounds : Bounds.Horner)
    (numerator_original : numeratorBounds = Lipschitz.denseHornerSqBounds numerator interval)
    (denominator_original : denominatorBounds = Lipschitz.denseHornerSqBounds denominator interval)
    (numeratorDerivativeBounds_original :
      numeratorDerivativeBounds = Lipschitz.denseHornerSqBounds numeratorDerivative interval)
    (denominatorDerivativeBounds_original :
      denominatorDerivativeBounds = Lipschitz.denseHornerSqBounds denominatorDerivative interval)
    (numeratorTaylor denominatorTaylor : Rational)
    (numeratorTaylor_original : numeratorTaylor = Taylor.taylorRemainderBound numerator interval)
    (denominatorTaylor_original : denominatorTaylor = Taylor.taylorRemainderBound denominator interval)
    (floor : Rational) (floorPositive : 0 < floor)
    (lowerBound : ∀ point, interval.Contains point → floor ≤ denominator.eval point ^ 2)
    (radius factor x y : Rational) (xLower : 0 ≤ x) (xUpper : x ≤ 1) (yLower : 0 ≤ y) (yUpper : y ≤ 1) :
    (normalize numerator denominator interval radius factor x -
      normalize numerator denominator interval radius factor y -
        normalizeTangent numerator denominator numeratorDerivative denominatorDerivative
          interval factor y * (x - y)) ^ 2 ≤
      factor ^ 2 * remainderBound numeratorBounds denominatorBounds
        numeratorDerivativeBounds denominatorDerivativeBounds
        numeratorTaylor denominatorTaylor floor * (interval.upper - interval.lower) ^ 4 * (x - y) ^ 4 := by
  let first := interval.lower + (interval.upper - interval.lower) * x
  let last := interval.lower + (interval.upper - interval.lower) * y
  have original := remainder_sq_le numerator denominator numeratorDerivative denominatorDerivative interval
    numeratorDerivative_original denominatorDerivative_original numeratorBounds denominatorBounds
    numeratorDerivativeBounds denominatorDerivativeBounds numerator_original denominator_original
    numeratorDerivativeBounds_original denominatorDerivativeBounds_original numeratorTaylor denominatorTaylor
    numeratorTaylor_original denominatorTaylor_original floor floorPositive lowerBound
    (normalizePoint_inside interval x xLower xUpper) (normalizePoint_inside interval y yLower yUpper)
  have bounded := Arithmetic.mul_le_mul_of_nonneg_left_direct original (Arithmetic.sq_nonneg_direct factor)
  have widthIdentity : first - last = (interval.upper - interval.lower) * (x - y) := by
    dsimp only [first, last]
    ring1
  have errorIdentity :
      (normalize numerator denominator interval radius factor x -
        normalize numerator denominator interval radius factor y -
          normalizeTangent numerator denominator numeratorDerivative denominatorDerivative
          interval factor y * (x - y)) ^ 2 =
      factor ^ 2 * (numerator.eval first / denominator.eval first -
        numerator.eval last / denominator.eval last -
          (((Derivative.derivative numerator).eval last * denominator.eval last -
            numerator.eval last * (Derivative.derivative denominator).eval last) / denominator.eval last ^ 2) *
              (first - last)) ^ 2 := by
    rewrite [normalize_eq, normalize_eq, normalizeTangent_eq]
    rewrite [numeratorDerivative_original, denominatorDerivative_original, widthIdentity]
    dsimp only [first, last]
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    ring1
  exact errorIdentity.trans_le (bounded.trans_eq (by rewrite [widthIdentity]; ring1))

/-- The actual cached normalization restores the same original quotient coordinate exactly. -/
theorem normalize_restore (numerator denominator : CoordinatePolynomial) (interval : Interval.Bounds)
    (radius factor time : Rational) (radiusPositive : 0 < radius) (factor_original : factor = 1 / (2 * radius)) :
    -radius + 2 * radius * normalize numerator denominator interval radius factor time =
      numerator.eval (interval.lower + (interval.upper - interval.lower) * time) /
        denominator.eval (interval.lower + (interval.upper - interval.lower) * time) := by
  let original := interval.lower + (interval.upper - interval.lower) * time
  have nonzero := (Arithmetic.mul_pos_direct (by decide : (0 : Rational) < 2) radiusPositive).ne'
  have cancel : (numerator.eval original / denominator.eval original + radius) / (2 * radius) * (2 * radius) =
      numerator.eval original / denominator.eval original + radius :=
    Fraction.Field.div_mul_cancel_of_ne _ _ nonzero
  rewrite [normalize_eq, factor_original]
  calc
    _ = -radius + ((numerator.eval original / denominator.eval original + radius) /
        (2 * radius) * (2 * radius)) := by
      simp only [Fraction.Field.div_eq_mul_inv_direct]
      ring1
    _ = _ := by rewrite [cancel]; ring1

/-- The genuine normalized derivative pulls the same half-circle kernel back to the actual quotient turning form.

The source interval width, cached normalization scalar and supplied original
formal derivative tables determine both sides. This is a pointwise rational
identity, independent of any source, period, integral or winding assertion.
-/
theorem normalize_kernel (numerator denominator numeratorDerivative denominatorDerivative : CoordinatePolynomial)
    (interval : Interval.Bounds) (radius factor time : Rational)
    (radiusPositive : 0 < radius) (factor_original : factor = 1 / (2 * radius)) :
    (interval.upper - interval.lower) *
        (((denominator.eval (interval.lower + (interval.upper - interval.lower) * time) *
              numeratorDerivative.eval (interval.lower + (interval.upper - interval.lower) * time) -
            numerator.eval (interval.lower + (interval.upper - interval.lower) * time) *
              denominatorDerivative.eval (interval.lower + (interval.upper - interval.lower) * time)) /
          denominator.eval (interval.lower + (interval.upper - interval.lower) * time) ^ 2) /
          (1 + (numerator.eval (interval.lower + (interval.upper - interval.lower) * time) /
            denominator.eval (interval.lower + (interval.upper - interval.lower) * time)) ^ 2)) =
      (2 * radius / (1 + (-radius + 2 * radius *
        normalize numerator denominator interval radius factor time) ^ 2)) *
          normalizeTangent numerator denominator numeratorDerivative denominatorDerivative interval factor time := by
  have nonzero := (Arithmetic.mul_pos_direct (by decide : (0 : Rational) < 2) radiusPositive).ne'
  have scalar : 2 * radius * factor = 1 := by
    rewrite [factor_original]
    exact (show 2 * radius * (1 / (2 * radius)) = 1 / (2 * radius) * (2 * radius) by ring1).trans
      (Fraction.Field.div_mul_cancel_of_ne 1 _ nonzero)
  rewrite [normalize_restore numerator denominator interval radius factor time radiusPositive factor_original,
    normalizeTangent_eq]
  calc
    _ = (2 * radius * factor) * ((interval.upper - interval.lower) *
      (((denominator.eval (interval.lower + (interval.upper - interval.lower) * time) *
            numeratorDerivative.eval (interval.lower + (interval.upper - interval.lower) * time) -
          numerator.eval (interval.lower + (interval.upper - interval.lower) * time) *
            denominatorDerivative.eval (interval.lower + (interval.upper - interval.lower) * time)) /
        denominator.eval (interval.lower + (interval.upper - interval.lower) * time) ^ 2) /
        (1 + (numerator.eval (interval.lower + (interval.upper - interval.lower) * time) /
          denominator.eval (interval.lower + (interval.upper - interval.lower) * time)) ^ 2))) := by
      rewrite [scalar, Fraction.Field.one_mul]
      rfl
    _ = _ := by
      simp only [Fraction.Field.div_eq_mul_inv_direct]
      ring1

namespace Values

set_option genInjectivity false in
/-- Provenance equalities for one polynomial's Horner, derivative-Horner, and Taylor caches on an interval. -/
structure ComponentLaws (polynomial derivative : CoordinatePolynomial) (interval : Interval.Bounds)
    (horner derivativeHorner : Bounds.Horner) (taylor : Rational) : Prop where
  /-- The retained Horner object equals the original finite Horner bound on the interval. -/
  horner_eq : horner = Lipschitz.denseHornerSqBounds polynomial interval
  /-- The retained derivative Horner object equals the original finite Horner bound of the derivative table. -/
  derivativeHorner_eq : derivativeHorner = Lipschitz.denseHornerSqBounds derivative interval
  /-- The retained Taylor scalar equals the original finite Taylor remainder bound on the interval. -/
  taylor_eq : taylor = Taylor.taylorRemainderBound polynomial interval

set_option genInjectivity false in
/-- Retained Horner, derivative-Horner, and Taylor bound caches for one quotient polynomial on an interval. -/
structure Component (polynomial derivative : CoordinatePolynomial) (interval : Interval.Bounds) where
  /-- The retained original polynomial Horner object. -/
  horner : Bounds.Horner
  /-- The retained derivative-table Horner object. -/
  derivativeHorner : Bounds.Horner
  /-- The retained polynomial Taylor remainder bound. -/
  taylor : Rational
  /-- Provenance equalities linking all three caches to their original coefficient folds. -/
  laws : ComponentLaws polynomial derivative interval horner derivativeHorner taylor

end Values

set_option genInjectivity false in
/-- Six original quotient bound objects retain their actual polynomial and interval provenance.

The record pairs the retained numerator and denominator bound components,
each holding its Horner object, derivative-Horner object, scalar Taylor bound,
and exact coefficient-fold provenance. The source polynomials, supplied
derivative tables and interval remain type indices.
No curve, program or mathematical parent is copied into a new nominal owner.
-/
structure Values (numerator denominator numeratorDerivative denominatorDerivative : CoordinatePolynomial)
    (interval : Interval.Bounds) where
  /-- The retained numerator Horner, derivative-Horner, and Taylor caches with provenance. -/
  numeratorSide : Values.Component numerator numeratorDerivative interval
  /-- The retained denominator Horner, derivative-Horner, and Taylor caches with provenance. -/
  denominatorSide : Values.Component denominator denominatorDerivative interval

namespace Values

variable {numerator denominator numeratorDerivative denominatorDerivative : CoordinatePolynomial}
variable {interval : Interval.Bounds}

/-- The retained original numerator Horner object. -/
abbrev numeratorBounds
    (values : Values numerator denominator numeratorDerivative denominatorDerivative interval) :
    Bounds.Horner :=
  values.numeratorSide.horner

/-- The retained numerator object has its genuine original finite Horner provenance. -/
theorem numeratorBounds_original
    (values : Values numerator denominator numeratorDerivative denominatorDerivative interval) :
    values.numeratorBounds = Lipschitz.denseHornerSqBounds numerator interval :=
  values.numeratorSide.laws.horner_eq

/-- The retained original denominator Horner object. -/
abbrev denominatorBounds
    (values : Values numerator denominator numeratorDerivative denominatorDerivative interval) :
    Bounds.Horner :=
  values.denominatorSide.horner

/-- The retained denominator object has its genuine original finite Horner provenance. -/
theorem denominatorBounds_original
    (values : Values numerator denominator numeratorDerivative denominatorDerivative interval) :
    values.denominatorBounds = Lipschitz.denseHornerSqBounds denominator interval :=
  values.denominatorSide.laws.horner_eq

/-- The same retained numerator-derivative Horner object. -/
abbrev numeratorDerivativeBounds
    (values : Values numerator denominator numeratorDerivative denominatorDerivative interval) :
    Bounds.Horner :=
  values.numeratorSide.derivativeHorner

/-- The retained numerator-derivative object reads the same actual original derivative table. -/
theorem numeratorDerivativeBounds_original
    (values : Values numerator denominator numeratorDerivative denominatorDerivative interval) :
    values.numeratorDerivativeBounds = Lipschitz.denseHornerSqBounds numeratorDerivative interval :=
  values.numeratorSide.laws.derivativeHorner_eq

/-- The same retained denominator-derivative Horner object. -/
abbrev denominatorDerivativeBounds
    (values : Values numerator denominator numeratorDerivative denominatorDerivative interval) :
    Bounds.Horner :=
  values.denominatorSide.derivativeHorner

/-- The retained denominator-derivative object reads that same actual original derivative table. -/
theorem denominatorDerivativeBounds_original
    (values : Values numerator denominator numeratorDerivative denominatorDerivative interval) :
    values.denominatorDerivativeBounds = Lipschitz.denseHornerSqBounds denominatorDerivative interval :=
  values.denominatorSide.laws.derivativeHorner_eq

/-- The actual cached numerator Taylor bound from its original coefficient owner. -/
abbrev numeratorTaylor
    (values : Values numerator denominator numeratorDerivative denominatorDerivative interval) :
    Rational :=
  values.numeratorSide.taylor

/-- The retained numerator Taylor scalar has its exact original coefficient-fold equation. -/
theorem numeratorTaylor_original
    (values : Values numerator denominator numeratorDerivative denominatorDerivative interval) :
    values.numeratorTaylor = Taylor.taylorRemainderBound numerator interval :=
  values.numeratorSide.laws.taylor_eq

/-- The actual cached denominator Taylor bound from that same original interval. -/
abbrev denominatorTaylor
    (values : Values numerator denominator numeratorDerivative denominatorDerivative interval) :
    Rational :=
  values.denominatorSide.taylor

/-- The retained denominator Taylor scalar has its exact original coefficient-fold equation. -/
theorem denominatorTaylor_original
    (values : Values numerator denominator numeratorDerivative denominatorDerivative interval) :
    values.denominatorTaylor = Taylor.taylorRemainderBound denominator interval :=
  values.denominatorSide.laws.taylor_eq

/-- Adopt the same six actual quotient-bound caches with their exact original readbacks. -/
def ofBounds (numeratorHorner denominatorHorner numeratorDerivativeHorner denominatorDerivativeHorner : Bounds.Horner)
    (numerator_original : numeratorHorner = Lipschitz.denseHornerSqBounds numerator interval)
    (denominator_original : denominatorHorner = Lipschitz.denseHornerSqBounds denominator interval)
    (numeratorDerivative_original :
      numeratorDerivativeHorner = Lipschitz.denseHornerSqBounds numeratorDerivative interval)
    (denominatorDerivative_original :
      denominatorDerivativeHorner = Lipschitz.denseHornerSqBounds denominatorDerivative interval)
    (numeratorTaylorBound denominatorTaylorBound : Rational)
    (numeratorTaylor_original : numeratorTaylorBound = Taylor.taylorRemainderBound numerator interval)
    (denominatorTaylor_original : denominatorTaylorBound = Taylor.taylorRemainderBound denominator interval) :
    Values numerator denominator numeratorDerivative denominatorDerivative interval :=
  { numeratorSide :=
      { horner := numeratorHorner
        derivativeHorner := numeratorDerivativeHorner
        taylor := numeratorTaylorBound
        laws :=
          { horner_eq := numerator_original
            derivativeHorner_eq := numeratorDerivative_original
            taylor_eq := numeratorTaylor_original } }
    denominatorSide :=
      { horner := denominatorHorner
        derivativeHorner := denominatorDerivativeHorner
        taylor := denominatorTaylorBound
        laws :=
          { horner_eq := denominator_original
            derivativeHorner_eq := denominatorDerivative_original
            taylor_eq := denominatorTaylor_original } } }

/-- Compute each of the six original finite quotient bounds once for the supplied actual tables and interval. -/
def ofPolynomials (numerator denominator numeratorDerivative denominatorDerivative : CoordinatePolynomial)
    (interval : Interval.Bounds) : Values numerator denominator numeratorDerivative denominatorDerivative interval :=
  let numeratorHorner := Lipschitz.denseHornerSqBounds numerator interval
  let denominatorHorner := Lipschitz.denseHornerSqBounds denominator interval
  let numeratorDerivativeHorner := Lipschitz.denseHornerSqBounds numeratorDerivative interval
  let denominatorDerivativeHorner := Lipschitz.denseHornerSqBounds denominatorDerivative interval
  let numeratorTaylorBound := Taylor.taylorRemainderBound numerator interval
  let denominatorTaylorBound := Taylor.taylorRemainderBound denominator interval
  ofBounds numeratorHorner denominatorHorner numeratorDerivativeHorner denominatorDerivativeHorner
    rfl rfl rfl rfl numeratorTaylorBound denominatorTaylorBound rfl rfl

section Adoption

variable (numeratorHorner denominatorHorner numeratorDerivativeHorner denominatorDerivativeHorner : Bounds.Horner)
variable (numerator_original : numeratorHorner = Lipschitz.denseHornerSqBounds numerator interval)
variable (denominator_original : denominatorHorner = Lipschitz.denseHornerSqBounds denominator interval)
variable (numeratorDerivative_original :
  numeratorDerivativeHorner = Lipschitz.denseHornerSqBounds numeratorDerivative interval)
variable (denominatorDerivative_original :
  denominatorDerivativeHorner = Lipschitz.denseHornerSqBounds denominatorDerivative interval)
variable (numeratorTaylorBound denominatorTaylorBound : Rational)
variable (numeratorTaylor_original : numeratorTaylorBound = Taylor.taylorRemainderBound numerator interval)
variable (denominatorTaylor_original : denominatorTaylorBound = Taylor.taylorRemainderBound denominator interval)

/-- Six-cache adoption returns the same supplied numerator Horner object. -/
theorem ofBounds_numeratorBounds :
    (ofBounds numeratorHorner denominatorHorner numeratorDerivativeHorner denominatorDerivativeHorner
      numerator_original denominator_original numeratorDerivative_original denominatorDerivative_original
      numeratorTaylorBound denominatorTaylorBound
      numeratorTaylor_original denominatorTaylor_original).numeratorBounds =
      numeratorHorner := by
  exact Eq.trans rfl rfl

/-- Six-cache adoption returns the same supplied denominator Horner object. -/
theorem ofBounds_denominatorBounds :
    (ofBounds numeratorHorner denominatorHorner numeratorDerivativeHorner denominatorDerivativeHorner
      numerator_original denominator_original numeratorDerivative_original denominatorDerivative_original
      numeratorTaylorBound denominatorTaylorBound
      numeratorTaylor_original denominatorTaylor_original).denominatorBounds =
      denominatorHorner := by
  exact Eq.trans rfl rfl

/-- Six-cache adoption returns the same supplied numerator-derivative Horner object. -/
theorem ofBounds_numeratorDerivativeBounds :
    (ofBounds numeratorHorner denominatorHorner numeratorDerivativeHorner denominatorDerivativeHorner
      numerator_original denominator_original numeratorDerivative_original denominatorDerivative_original
      numeratorTaylorBound denominatorTaylorBound
      numeratorTaylor_original denominatorTaylor_original).numeratorDerivativeBounds =
      numeratorDerivativeHorner := by
  exact Eq.trans rfl rfl

/-- Six-cache adoption returns the same supplied denominator-derivative Horner object. -/
theorem ofBounds_denominatorDerivativeBounds :
    (ofBounds numeratorHorner denominatorHorner numeratorDerivativeHorner denominatorDerivativeHorner
      numerator_original denominator_original numeratorDerivative_original denominatorDerivative_original
      numeratorTaylorBound denominatorTaylorBound
      numeratorTaylor_original denominatorTaylor_original).denominatorDerivativeBounds =
      denominatorDerivativeHorner := by
  exact Eq.trans rfl rfl

/-- Six-cache adoption returns the same supplied numerator Taylor scalar. -/
theorem ofBounds_numeratorTaylor :
    (ofBounds numeratorHorner denominatorHorner numeratorDerivativeHorner denominatorDerivativeHorner
      numerator_original denominator_original numeratorDerivative_original denominatorDerivative_original
      numeratorTaylorBound denominatorTaylorBound
      numeratorTaylor_original denominatorTaylor_original).numeratorTaylor =
      numeratorTaylorBound := by
  exact Eq.trans rfl rfl

/-- Six-cache adoption returns the same supplied denominator Taylor scalar. -/
theorem ofBounds_denominatorTaylor :
    (ofBounds numeratorHorner denominatorHorner numeratorDerivativeHorner denominatorDerivativeHorner
      numerator_original denominator_original numeratorDerivative_original denominatorDerivative_original
      numeratorTaylorBound denominatorTaylorBound
      numeratorTaylor_original denominatorTaylor_original).denominatorTaylor =
      denominatorTaylorBound := by
  exact Eq.trans rfl rfl

end Adoption

end Values

/-- Normalize a genuine asymmetric quotient range with the same original shifted reader.

The radius argument is minus the actual lower endpoint and the supplied
factor is the original reciprocal width. No second normalization operation,
polynomial table or bound cache is constructed.
-/
theorem normalize_between (numerator denominator : CoordinatePolynomial) (interval : Interval.Bounds)
    (lowerValue upperValue factor : Rational) (ordered : lowerValue < upperValue)
    (factor_original : factor = 1 / (upperValue - lowerValue))
    (range : ∀ point, interval.Contains point →
      lowerValue ≤ numerator.eval point / denominator.eval point ∧
        numerator.eval point / denominator.eval point ≤ upperValue)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    0 ≤ normalize numerator denominator interval (-lowerValue) factor time ∧
      normalize numerator denominator interval (-lowerValue) factor time ≤ 1 := by
  let original := interval.lower + (interval.upper - interval.lower) * time
  have contained := normalizePoint_inside interval time lower upper
  have bounded := range original contained
  have widthPositive := Arithmetic.sub_pos_direct ordered
  have reading : normalize numerator denominator interval (-lowerValue) factor time =
      (numerator.eval original / denominator.eval original - lowerValue) / (upperValue - lowerValue) := by
    rewrite [normalize_eq, factor_original]
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    ring1
  rewrite [reading]
  refine ⟨Field.div_nonneg_direct (Arithmetic.sub_nonneg_direct bounded.1) widthPositive.le, ?_⟩
  apply (Field.div_le_iff_pos widthPositive).mpr
  exact (Arithmetic.add_le_add_right_direct bounded.2 (-lowerValue)).trans_eq (by ring1)

/-- The asymmetric positive-range coordinate restores its same original quotient value exactly. -/
theorem normalize_affine_restore (numerator denominator : CoordinatePolynomial) (interval : Interval.Bounds)
    (lowerValue upperValue factor time : Rational) (ordered : lowerValue < upperValue)
    (factor_original : factor = 1 / (upperValue - lowerValue)) :
    lowerValue + (upperValue - lowerValue) *
        normalize numerator denominator interval (-lowerValue) factor time =
      numerator.eval (interval.lower + (interval.upper - interval.lower) * time) /
        denominator.eval (interval.lower + (interval.upper - interval.lower) * time) := by
  have scalar : (upperValue - lowerValue) * factor = 1 := by
    rewrite [factor_original]
    exact (show (upperValue - lowerValue) * (1 / (upperValue - lowerValue)) =
      (1 / (upperValue - lowerValue)) * (upperValue - lowerValue) by ring1).trans
        (Fraction.Field.div_mul_cancel_of_ne 1 _ (Arithmetic.sub_pos_direct ordered).ne')
  rewrite [normalize_eq]
  calc
    _ = lowerValue + ((upperValue - lowerValue) * factor) *
      (numerator.eval (interval.lower + (interval.upper - interval.lower) * time) /
        denominator.eval (interval.lower + (interval.upper - interval.lower) * time) - lowerValue) := by ring1
    _ = _ := by rewrite [scalar]; ring1

/-- The original normalized formal quotient tangent pulls the same positive-line logarithmic kernel back exactly.

The same numerator, denominator, supplied derivative tables and interval
width determine both sides. The statement is a rational coefficient law;
source admission and endpoint integral comparison remain separate.
-/
theorem normalize_logarithmic
    (numerator denominator numeratorDerivative denominatorDerivative : CoordinatePolynomial)
    (interval : Interval.Bounds) (lowerValue upperValue factor time : Rational)
    (ordered : lowerValue < upperValue) (factor_original : factor = 1 / (upperValue - lowerValue)) :
    ((upperValue - lowerValue) / (lowerValue + (upperValue - lowerValue) *
      normalize numerator denominator interval (-lowerValue) factor time)) *
        normalizeTangent numerator denominator numeratorDerivative denominatorDerivative interval factor time =
      (interval.upper - interval.lower) *
        (((denominator.eval (interval.lower + (interval.upper - interval.lower) * time) *
            numeratorDerivative.eval (interval.lower + (interval.upper - interval.lower) * time) -
          numerator.eval (interval.lower + (interval.upper - interval.lower) * time) *
            denominatorDerivative.eval (interval.lower + (interval.upper - interval.lower) * time)) /
          denominator.eval (interval.lower + (interval.upper - interval.lower) * time) ^ 2) /
          (numerator.eval (interval.lower + (interval.upper - interval.lower) * time) /
            denominator.eval (interval.lower + (interval.upper - interval.lower) * time))) := by
  have scalar : (upperValue - lowerValue) * factor = 1 := by
    rewrite [factor_original]
    exact (show (upperValue - lowerValue) * (1 / (upperValue - lowerValue)) =
      (1 / (upperValue - lowerValue)) * (upperValue - lowerValue) by ring1).trans
        (Fraction.Field.div_mul_cancel_of_ne 1 _ (Arithmetic.sub_pos_direct ordered).ne')
  rewrite [normalize_affine_restore numerator denominator interval lowerValue upperValue factor time
    ordered factor_original, normalizeTangent_eq]
  calc
    _ = ((upperValue - lowerValue) * factor) * ((interval.upper - interval.lower) *
      (((denominator.eval (interval.lower + (interval.upper - interval.lower) * time) *
          numeratorDerivative.eval (interval.lower + (interval.upper - interval.lower) * time) -
        numerator.eval (interval.lower + (interval.upper - interval.lower) * time) *
          denominatorDerivative.eval (interval.lower + (interval.upper - interval.lower) * time)) /
        denominator.eval (interval.lower + (interval.upper - interval.lower) * time) ^ 2) /
        (numerator.eval (interval.lower + (interval.upper - interval.lower) * time) /
          denominator.eval (interval.lower + (interval.upper - interval.lower) * time)))) := by
      simp only [Fraction.Field.div_eq_mul_inv_direct]
      ring1
    _ = _ := by
      rewrite [scalar, Fraction.Field.one_mul]
      rfl

/-- The original normalized quotient pulls back its actual positive-parameter slope denominator.

The same polynomial numerator, denominator, formal derivative tables,
interval and reciprocal normalization factor remain operands. This scalar
identity changes neither the quotient map nor its retained tangent data.
-/
theorem normalize_quadratic_kernel
    (numerator denominator numeratorDerivative denominatorDerivative : CoordinatePolynomial)
    (interval : Interval.Bounds) (parameter radius factor time : Rational)
    (radiusPositive : 0 < radius) (factor_original : factor = 1 / (2 * radius)) :
    (interval.upper - interval.lower) *
      (((denominator.eval (interval.lower + (interval.upper - interval.lower) * time) *
            numeratorDerivative.eval (interval.lower + (interval.upper - interval.lower) * time) -
          numerator.eval (interval.lower + (interval.upper - interval.lower) * time) *
            denominatorDerivative.eval (interval.lower + (interval.upper - interval.lower) * time)) /
        denominator.eval (interval.lower + (interval.upper - interval.lower) * time) ^ 2) /
        (1 + parameter * (numerator.eval (interval.lower + (interval.upper - interval.lower) * time) /
          denominator.eval (interval.lower + (interval.upper - interval.lower) * time)) ^ 2)) =
      (2 * radius / (1 + parameter * (-radius + 2 * radius *
        normalize numerator denominator interval radius factor time) ^ 2)) *
        normalizeTangent numerator denominator numeratorDerivative denominatorDerivative interval factor time := by
  have nonzero := (Arithmetic.mul_pos_direct (by decide : (0 : Rational) < 2) radiusPositive).ne'
  have scalar : 2 * radius * factor = 1 := by
    rewrite [factor_original]
    exact (show 2 * radius * (1 / (2 * radius)) = 1 / (2 * radius) * (2 * radius) by ring1).trans
      (Fraction.Field.div_mul_cancel_of_ne 1 _ nonzero)
  rewrite [normalize_restore numerator denominator interval radius factor time radiusPositive factor_original,
    normalizeTangent_eq]
  have rearrange (span numerator kernel : Rational) :
      span * (numerator / kernel) = (2 * radius * factor) * (span * (numerator / kernel)) := by
    rewrite [scalar, Fraction.Field.one_mul]
    rfl
  rewrite [rearrange]
  simp only [Fraction.Field.div_eq_mul_inv_direct]
  ring1

open Purelib.Data.Rat.Bounds.Square (twice_le_twice twice_nonneg)

/-- Enlarging the original nonnegative Horner components enlarges the quotient difference coefficient. -/
theorem differenceBound_le (numerator denominator upperNumerator upperDenominator : Bounds.Horner)
    {floor : Rational} (positive : 0 < floor)
    (n : 0 ≤ numerator.value ∧ 0 ≤ numerator.slope)
    (d : 0 ≤ denominator.value ∧ 0 ≤ denominator.slope)
    (nv : numerator.value ≤ upperNumerator.value) (ns : numerator.slope ≤ upperNumerator.slope)
    (dv : denominator.value ≤ upperDenominator.value) (ds : denominator.slope ≤ upperDenominator.slope) :
    differenceBound numerator denominator floor ≤ differenceBound upperNumerator upperDenominator floor := by
  unfold differenceBound
  apply Fraction.Order.Field.divide_mono _ (Arithmetic.mul_pos_direct positive positive)
  exact twice_le_twice (Arithmetic.add_le_add_direct
    (Arithmetic.mul_le_mul_direct ns dv d.1 (n.2.trans ns))
    (Arithmetic.mul_le_mul_direct nv ds d.2 (n.1.trans nv)))

/-- Enlarging the original nonnegative Horner and Taylor components enlarges the quotient remainder coefficient. -/
theorem remainderBound_le
    (numerator denominator derivativeN derivativeD upperN upperD upperDerivativeN upperDerivativeD : Bounds.Horner)
    (taylorN taylorD upperTaylorN upperTaylorD : Rational)
    {floor : Rational} (positive : 0 < floor)
    (nv : numerator.value ≤ upperN.value) (dv : denominator.value ≤ upperD.value)
    (ds : denominator.slope ≤ upperD.slope)
    (nd : derivativeN.value ≤ upperDerivativeN.value) (dd : derivativeD.value ≤ upperDerivativeD.value)
    (nt : taylorN ≤ upperTaylorN) (dt : taylorD ≤ upperTaylorD)
    (nonnegN : 0 ≤ numerator.value) (nonnegD : 0 ≤ denominator.value)
    (nonnegDs : 0 ≤ denominator.slope)
    (nonnegNd : 0 ≤ derivativeN.value) (nonnegDd : 0 ≤ derivativeD.value)
    (nonnegNt : 0 ≤ taylorN) (nonnegDt : 0 ≤ taylorD) :
    remainderBound numerator denominator derivativeN derivativeD taylorN taylorD floor ≤
      remainderBound upperN upperD upperDerivativeN upperDerivativeD upperTaylorN upperTaylorD floor := by
  unfold remainderBound
  apply Fraction.Order.Field.divide_mono _
    (Arithmetic.mul_pos_direct (Arithmetic.mul_pos_direct positive positive) positive)
  apply twice_le_twice
  apply Arithmetic.add_le_add_direct
  · have order := Arithmetic.add_le_add_direct
      (Arithmetic.mul_le_mul_direct nt dv nonnegD (nonnegNt.trans nt))
      (Arithmetic.mul_le_mul_direct nv dt nonnegDt (nonnegN.trans nv))
    have upperNonnegative : 0 ≤ 2 * (upperTaylorN * upperD.value + upperN.value * upperTaylorD) :=
      twice_nonneg (add_nonneg
        (Arithmetic.mul_nonneg_direct (nonnegNt.trans nt) (nonnegD.trans dv))
        (Arithmetic.mul_nonneg_direct (nonnegN.trans nv) (nonnegDt.trans dt)))
    exact Arithmetic.mul_le_mul_direct (twice_le_twice order) dv nonnegD upperNonnegative
  · have order := Arithmetic.add_le_add_direct
      (Arithmetic.mul_le_mul_direct nd dv nonnegD (nonnegNd.trans nd))
      (Arithmetic.mul_le_mul_direct nv dd nonnegDd (nonnegN.trans nv))
    have upperNonnegative : 0 ≤ 2 * (upperDerivativeN.value * upperD.value + upperN.value * upperDerivativeD.value) :=
      twice_nonneg (add_nonneg
        (Arithmetic.mul_nonneg_direct (nonnegNd.trans nd) (nonnegD.trans dv))
        (Arithmetic.mul_nonneg_direct (nonnegN.trans nv) (nonnegDd.trans dd)))
    exact Arithmetic.mul_le_mul_direct (twice_le_twice order)
      ds nonnegDs upperNonnegative

end Purelib.Polynomial.Dense.Rational.Bounds.Quotient

public section

namespace Purelib.Polynomial.Dense.Rational.Bounds.Quotient.Values

open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)

/-- The actual retained six-cache quotient remainder ceiling is nonnegative at a genuine positive denominator floor.

Every original value, derivative and Taylor component keeps its exact
factory equation. The reader uses those certificates without computing a
new coefficient fold or replacing a numerical cache.
-/
theorem remainder_nonnegative {numerator denominator numeratorDerivative denominatorDerivative : CoordinatePolynomial}
    {interval : Interval.Bounds}
    (values : Values numerator denominator numeratorDerivative denominatorDerivative interval)
    (floor : Rational) (floorPositive : 0 < floor) :
    0 ≤ remainderBound values.numeratorBounds values.denominatorBounds
      values.numeratorDerivativeBounds values.denominatorDerivativeBounds
      values.numeratorTaylor values.denominatorTaylor floor := by
  have first := Lipschitz.denseHornerSqBounds_nonneg numerator interval
  have last := Lipschitz.denseHornerSqBounds_nonneg denominator interval
  have firstJet := Lipschitz.denseHornerSqBounds_nonneg numeratorDerivative interval
  have lastJet := Lipschitz.denseHornerSqBounds_nonneg denominatorDerivative interval
  have firstValue : 0 ≤ values.numeratorBounds.value := by
    rewrite [values.numeratorBounds_original]
    exact first.1
  have lastValue : 0 ≤ values.denominatorBounds.value := by
    rewrite [values.denominatorBounds_original]
    exact last.1
  have lastSlope : 0 ≤ values.denominatorBounds.slope := by
    rewrite [values.denominatorBounds_original]
    exact last.2
  have firstJetValue : 0 ≤ values.numeratorDerivativeBounds.value := by
    rewrite [values.numeratorDerivativeBounds_original]
    exact firstJet.1
  have lastJetValue : 0 ≤ values.denominatorDerivativeBounds.value := by
    rewrite [values.denominatorDerivativeBounds_original]
    exact lastJet.1
  have firstTaylor : 0 ≤ values.numeratorTaylor := by
    rewrite [values.numeratorTaylor_original]
    exact (Taylor.taylorRemainderBound_pos numerator interval).le
  have lastTaylor : 0 ≤ values.denominatorTaylor := by
    rewrite [values.denominatorTaylor_original]
    exact (Taylor.taylorRemainderBound_pos denominator interval).le
  exact Quotient.remainderBound_nonnegative _ _ _ _ _ _ _ floorPositive
    firstValue lastValue lastSlope firstJetValue lastJetValue firstTaylor lastTaylor

/-- Original formal derivative tables and six retained caches bound the actual quotient remainder at its zero center.

Both actual interval points and the same squared denominator floor remain
inputs. The zero numerator value removes only the genuine center value;
all four polynomial owners and the cached formal first jet are retained.
No Horner, Taylor or derivative table is constructed by this reader.
-/
theorem remainder_sq_le_zero {numerator denominator numeratorDerivative denominatorDerivative : CoordinatePolynomial}
    {interval : Interval.Bounds}
    (values : Values numerator denominator numeratorDerivative denominatorDerivative interval)
    (numeratorOriginal : numeratorDerivative = Derivative.derivative numerator)
    (denominatorOriginal : denominatorDerivative = Derivative.derivative denominator)
    (floor : Rational) (floorPositive : 0 < floor)
    (lower : ∀ time, interval.Contains time → floor ≤ denominator.eval time ^ 2)
    (centerInside : interval.Contains 0) (zero : numerator.eval 0 = 0)
    (time : Rational) (inside : interval.Contains time) :
    (numerator.eval time / denominator.eval time -
      ((numeratorDerivative.eval 0 * denominator.eval 0 - numerator.eval 0 * denominatorDerivative.eval 0) /
        denominator.eval 0 ^ 2) * time) ^ 2 ≤
      remainderBound values.numeratorBounds values.denominatorBounds
        values.numeratorDerivativeBounds values.denominatorDerivativeBounds
        values.numeratorTaylor values.denominatorTaylor floor * time ^ 4 := by
  have actual := Quotient.remainder_sq_le numerator denominator numeratorDerivative denominatorDerivative interval
    numeratorOriginal denominatorOriginal
    values.numeratorBounds values.denominatorBounds values.numeratorDerivativeBounds values.denominatorDerivativeBounds
    values.numeratorBounds_original values.denominatorBounds_original
    values.numeratorDerivativeBounds_original values.denominatorDerivativeBounds_original
    values.numeratorTaylor values.denominatorTaylor values.numeratorTaylor_original values.denominatorTaylor_original
    floor floorPositive lower inside centerInside
  have first := congrArg (fun polynomial : CoordinatePolynomial => polynomial.eval 0) numeratorOriginal
  have last := congrArg (fun polynomial : CoordinatePolynomial => polynomial.eval 0) denominatorOriginal
  rewrite [← first, ← last] at actual
  have center : numerator.eval 0 / denominator.eval 0 = 0 := by
    rewrite [zero]
    exact Purelib.Data.Rat.Fraction.Field.zero_div_direct _
  rewrite [center] at actual
  exact (show (numerator.eval time / denominator.eval time -
      ((numeratorDerivative.eval 0 * denominator.eval 0 - numerator.eval 0 * denominatorDerivative.eval 0) /
        denominator.eval 0 ^ 2) * time) ^ 2 =
      (numerator.eval time / denominator.eval time - 0 -
        ((numeratorDerivative.eval 0 * denominator.eval 0 - numerator.eval 0 * denominatorDerivative.eval 0) /
          denominator.eval 0 ^ 2) * (time - 0)) ^ 2 by ring1).trans_le (actual.trans_eq (by ring1))

end Purelib.Polynomial.Dense.Rational.Bounds.Quotient.Values
