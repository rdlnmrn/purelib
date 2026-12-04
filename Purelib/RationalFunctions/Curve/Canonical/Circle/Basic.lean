module
public import Purelib.Data.Gaussian.Constants
import Purelib.Data.Rat.Fraction
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Cast
import Purelib.Data.Gaussian.Field
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Quadratic.Identities
import Purelib.Polynomial.Dense.Evaluation
public import Purelib.RationalFunctions.Curve.Basic
import Purelib.Tactic.Ring
import Purelib.Algebra.Semiring.Normalization

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Dense.Basic (DensePolynomial)

open Purelib.Data
open Purelib.Polynomial
open Purelib.RationalFunctions
open Purelib.Algebra

section
public section

/-!
# Canonical rational line and circle parameterizations

The CCL branch boundaries originate as coordinate lines or centered norm
circles before finite homographic pullback.  These explicit parameterizations
retain that provenance, including a proof that their parameter denominator
never vanishes.  Homographic transformation can subsequently move them into
the original polynomial coordinate.
-/

namespace Purelib.RationalFunctions.Curve.Canonical.Circle

/-- Parameterize the centered circle through a Gaussian base using a finite stereographic chart.

The numerator is base times the pair one minus parameter squared and twice the parameter; the denominator is parameter
squared plus one. The opposite base is the primary chart's exceptional point when the base is nonzero. -/
@[expose] def circle (base : Canonical) : Curve.RationalCurve where
  numerator :=
    ⟨[-base, (Gaussian.Cast.CurveCanonical.ofCoordinate 2 * Gaussian.Constants.imaginaryUnit) * base, base]⟩
  denominator := ⟨[1, 0, 1]⟩

/-- The primary circle numerator is the base times the displayed stereographic direction.

The finite Horner numerator retains the same Gaussian base and stereographic direction at the rational parameter. -/
@[simp] theorem circle_numeratorAt (base : Canonical) (parameter : Rational) :
    (circle base).numeratorAt parameter =
      base * ⟨1 - parameter ^ 2, 2 * parameter⟩ := by
  apply Gaussian.Basic.ext <;>
    simp [circle, Curve.RationalCurve.numeratorAt,
      Gaussian.Cast.Path.ofCoordinate,
      DensePolynomial.eval,
      DensePolynomial.evalCoeffs,
      Gaussian.Constants.imaginaryUnit, Gaussian.Cast.CurveCanonical.ofCoordinate, -sub_zero, -tsub_zero, -neg_sub,
        -eq_self, -iff_self] <;>
    ring1

/-- The primary circle denominator has real part parameter squared plus one. -/
theorem circle_denominatorAt_re
    (base : Canonical) (parameter : Rational) :
    ((circle base).denominatorAt parameter).re = parameter ^ 2 + 1 := by
  change
    (((((0 : Canonical) * ⟨parameter, 0⟩ + 1) *
        ⟨parameter, 0⟩ + 0) * ⟨parameter, 0⟩ + 1).re) =
      parameter ^ 2 + 1
  simp only [Gaussian.Basic.zero_mul,
    Gaussian.Basic.zero_add,
    _root_.one_mul,
    Gaussian.Basic.add_zero,
    Gaussian.Basic.add_re,
    Gaussian.Basic.mul_re,
    Gaussian.Basic.one_re]
  ring1

/-- The primary circle denominator has zero imaginary part. -/
theorem circle_denominatorAt_im
    (base : Canonical) (parameter : Rational) :
    ((circle base).denominatorAt parameter).im = 0 := by
  change
    (((((0 : Canonical) * ⟨parameter, 0⟩ + 1) *
        ⟨parameter, 0⟩ + 0) * ⟨parameter, 0⟩ + 1).im) = 0
  simp only [Gaussian.Basic.zero_mul,
    Gaussian.Basic.zero_add,
    _root_.one_mul,
    Gaussian.Basic.add_zero,
    Gaussian.Basic.add_im,
    Gaussian.Basic.mul_im,
    Gaussian.Basic.one_im]
  ring1

/-- The primary circle denominator is the real Gaussian parameter squared plus one. -/
@[simp] theorem circle_denominatorAt
    (base : Canonical) (parameter : Rational) :
    (circle base).denominatorAt parameter =
      ⟨parameter ^ 2 + 1, 0⟩ :=
  Gaussian.Basic.ext
    (circle_denominatorAt_re base parameter)
    (circle_denominatorAt_im base parameter)

/-- The primary circle denominator is nonzero at every rational parameter. -/
theorem circle_denominator_ne (base : Canonical) (parameter : Rational) :
    (circle base).denominatorAt parameter ≠ 0 := by
  rw [circle_denominatorAt]
  intro denominatorZero
  have realZero := congrArg Gaussian.Basic.re denominatorZero
  have positive : 0 < parameter ^ 2 + 1 :=
    lt_of_le_of_lt
      (Rat.Fraction.Order.Arithmetic.sq_nonneg_direct parameter)
      (by
        have := Rat.Fraction.Order.Arithmetic.add_lt_add_left_direct
          (show (0 : Rational) < 1 by decide) (parameter ^ 2)
        calc
          parameter ^ 2 = parameter ^ 2 + 0 := by ring1
          _ < parameter ^ 2 + 1 := this)
  change parameter ^ 2 + 1 = 0 at realZero
  rw [realZero] at positive
  exact (lt_irrefl 0 positive).elim

/-- The original unit-circle coordinates clear the same positive real denominator. -/
theorem point_coordinates (time : Rational) :
    ((circle 1).point time).re * (time ^ 2 + 1) = 1 - time ^ 2 ∧
      ((circle 1).point time).im * (time ^ 2 + 1) = 2 * time := by
  have cleared := (circle 1).numeratorAt_eq_point_mul_denominatorAt time (circle_denominator_ne _ _)
  rewrite [circle_numeratorAt, circle_denominatorAt, Gaussian.Basic.one_mul] at cleared
  constructor
  · have real := congrArg Gaussian.Basic.re cleared.symm
    change ((circle 1).point time).re * (time ^ 2 + 1) - ((circle 1).point time).im * 0 =
      1 - time ^ 2 at real
    exact (show ((circle 1).point time).re * (time ^ 2 + 1) =
      ((circle 1).point time).re * (time ^ 2 + 1) - ((circle 1).point time).im * 0 by ring1).trans real
  · have imaginary := congrArg Gaussian.Basic.im cleared.symm
    change ((circle 1).point time).re * 0 + ((circle 1).point time).im * (time ^ 2 + 1) =
      2 * time at imaginary
    exact (show ((circle 1).point time).im * (time ^ 2 + 1) =
      ((circle 1).point time).re * 0 + ((circle 1).point time).im * (time ^ 2 + 1) by ring1).trans imaginary

/-- Negating the actual unit-circle parameter conjugates its original quotient point.

The same nonzero stereographic denominator is cleared on both sides.
The finite coordinate identity preserves the original circle owner and
requires no angle, path reversal, branch or winding convention.
-/
theorem unit_point_neg (time : Rational) : (circle 1).point (-time) = ((circle 1).point time).conj := by
  have reflected := point_coordinates (-time)
  have original := point_coordinates time
  have square : (-time) ^ 2 = time ^ 2 := by ring1
  rewrite [square] at reflected
  have nonzero : time ^ 2 + 1 ≠ 0 := by
    intro zero
    apply circle_denominator_ne (1 : Canonical) time
    rewrite [circle_denominatorAt, zero]
    rfl
  apply Gaussian.Basic.ext
  · apply Rat.Fraction.Field.mul_right_cancel_of_ne nonzero
    exact reflected.1.trans original.1.symm
  · apply Rat.Fraction.Field.mul_right_cancel_of_ne nonzero
    change ((circle 1).point (-time)).im * (time ^ 2 + 1) =
      -((circle 1).point time).im * (time ^ 2 + 1)
    calc
      _ = 2 * (-time) := reflected.2
      _ = -(2 * time) := by ring1
      _ = _ := by rewrite [← original.2]; ring1

/-- Every primary-chart point has the same quadrance as the supplied base.

The primary direction and real denominator have equal positive quadrance, so the retained Gaussian quotient preserves
the base quadrance. -/
theorem normSq_circle_point (base : Canonical) (parameter : Rational) :
    Canonical.normSq ((circle base).point parameter) = Canonical.normSq base := by
  let direction : Canonical := ⟨1 - parameter ^ 2, 2 * parameter⟩
  let denominatorValue : Canonical := ⟨parameter ^ 2 + 1, 0⟩
  have directionNorm : Canonical.normSq direction = (parameter ^ 2 + 1) ^ 2 := by
    dsimp only [direction, Canonical.normSq]
    simp only [← pow_two, -eq_self, -iff_self]
    rw [Semiring.Normalization.product_pow]
    have twoSquared : (2 : Rational) ^ 2 = 4 := by decide
    rw [twoSquared]
    calc
      (1 - parameter ^ 2) ^ 2 + 4 * parameter ^ 2 =
          (1 - parameter ^ 2) ^ 2 + 4 * 1 * parameter ^ 2 := by
        rw [Rat.Fraction.Field.mul_one_direct]
      _ = (1 + parameter ^ 2) ^ 2 :=
        Rat.Quadratic.sub_square_add_four_product 1 (parameter ^ 2)
      _ = (parameter ^ 2 + 1) ^ 2 := by
        rw [Rat.Fraction.Field.add_comm]
  have denominatorNorm :
      Canonical.normSq denominatorValue = (parameter ^ 2 + 1) ^ 2 := by
    dsimp only [denominatorValue, Canonical.normSq]
    simp only [← pow_two, -eq_self, -iff_self]
    ring1
  have denominatorNonzero : denominatorValue ≠ 0 := by
    simpa only [circle_denominatorAt] using
      circle_denominator_ne base parameter
  have denominatorNormNonzero : Canonical.normSq denominatorValue ≠ 0 :=
    fun zero => denominatorNonzero ((Canonical.normSq_eq_zero denominatorValue).mp zero)
  have displayedNormNonzero : (parameter ^ 2 + 1) ^ 2 ≠ 0 := by
    rw [← denominatorNorm]
    exact denominatorNormNonzero
  rw [Curve.RationalCurve.point,
    circle_numeratorAt, circle_denominatorAt]
  change Canonical.normSq ((base * direction) * denominatorValue⁻¹) = Canonical.normSq
    base
  rw [Canonical.normSq_mul, Canonical.normSq_mul]
  rw [Canonical.normSq_inv denominatorValue denominatorNonzero,
    directionNorm, denominatorNorm,
    Rat.Fraction.Field.mul_assoc,
    Rat.Fraction.Field.mul_inv_cancel _ displayedNormNonzero,
    Rat.Fraction.Field.mul_one_direct]

/-! ## Reciprocal circle chart -/

/-- Parameterize the same centered circle using its reciprocal stereographic chart.

The numerator is base times the pair parameter squared minus one and twice the parameter, with denominator parameter
squared plus one. Parameter zero gives the primary chart's exceptional point, the negative base. -/
@[expose] def reciprocalCircle (base : Canonical) : Curve.RationalCurve where
  numerator :=
    ⟨[base, (Gaussian.Cast.CurveCanonical.ofCoordinate 2 * Gaussian.Constants.imaginaryUnit) * base, -base]⟩
  denominator := ⟨[1, 0, 1]⟩

/-- The reciprocal circle numerator is the base times the displayed reciprocal direction.

The finite Horner numerator retains the same Gaussian base and reciprocal stereographic direction at the rational
parameter. -/
@[simp] theorem reciprocalCircle_numeratorAt
    (base : Canonical) (parameter : Rational) :
    (reciprocalCircle base).numeratorAt parameter =
      base * ⟨parameter ^ 2 - 1, 2 * parameter⟩ := by
  apply Gaussian.Basic.ext <;>
    simp [reciprocalCircle,
      Curve.RationalCurve.numeratorAt,
      Gaussian.Cast.Path.ofCoordinate,
      DensePolynomial.eval,
      DensePolynomial.evalCoeffs,
      Gaussian.Constants.imaginaryUnit, Gaussian.Cast.CurveCanonical.ofCoordinate, -sub_zero, -tsub_zero, -eq_self,
        -iff_self] <;>
    ring1

/-- The reciprocal circle denominator has real part parameter squared plus one. -/
theorem reciprocalCircle_denominatorAt_re
    (base : Canonical) (parameter : Rational) :
    ((reciprocalCircle base).denominatorAt parameter).re =
      parameter ^ 2 + 1 := by
  change
    (((((0 : Canonical) * ⟨parameter, 0⟩ + 1) *
        ⟨parameter, 0⟩ + 0) * ⟨parameter, 0⟩ + 1).re) =
      parameter ^ 2 + 1
  simp only [Gaussian.Basic.zero_mul,
    Gaussian.Basic.zero_add,
    _root_.one_mul,
    Gaussian.Basic.add_zero,
    Gaussian.Basic.add_re,
    Gaussian.Basic.mul_re,
    Gaussian.Basic.one_re]
  ring1

/-- The reciprocal circle denominator has zero imaginary part. -/
theorem reciprocalCircle_denominatorAt_im
    (base : Canonical) (parameter : Rational) :
    ((reciprocalCircle base).denominatorAt parameter).im = 0 := by
  change
    (((((0 : Canonical) * ⟨parameter, 0⟩ + 1) *
        ⟨parameter, 0⟩ + 0) * ⟨parameter, 0⟩ + 1).im) = 0
  simp only [Gaussian.Basic.zero_mul,
    Gaussian.Basic.zero_add,
    _root_.one_mul,
    Gaussian.Basic.add_zero,
    Gaussian.Basic.add_im,
    Gaussian.Basic.mul_im,
    Gaussian.Basic.one_im]
  ring1

/-- The reciprocal circle denominator is the real Gaussian parameter squared plus one. -/
@[simp] theorem reciprocalCircle_denominatorAt
    (base : Canonical) (parameter : Rational) :
    (reciprocalCircle base).denominatorAt parameter =
      ⟨parameter ^ 2 + 1, 0⟩ :=
  Gaussian.Basic.ext
    (reciprocalCircle_denominatorAt_re base parameter)
    (reciprocalCircle_denominatorAt_im base parameter)

/-- The reciprocal circle denominator is nonzero at every rational parameter. -/
theorem reciprocalCircle_denominator_ne
    (base : Canonical) (parameter : Rational) :
    (reciprocalCircle base).denominatorAt parameter ≠ 0 := by
  rw [reciprocalCircle_denominatorAt]
  intro denominatorZero
  have realZero := congrArg Gaussian.Basic.re
    denominatorZero
  have positive : 0 < parameter ^ 2 + 1 :=
    lt_of_le_of_lt
      (Rat.Fraction.Order.Arithmetic.sq_nonneg_direct parameter)
      (by
        have := Rat.Fraction.Order.Arithmetic.add_lt_add_left_direct
          (show (0 : Rational) < 1 by decide) (parameter ^ 2)
        calc
          parameter ^ 2 = parameter ^ 2 + 0 := by ring1
          _ < parameter ^ 2 + 1 := this)
  change parameter ^ 2 + 1 = 0 at realZero
  rw [realZero] at positive
  exact (lt_irrefl 0 positive).elim

/-- Parameter zero in the reciprocal chart gives the negative base. -/
@[simp] theorem reciprocalCircle_point_zero (base : Canonical) :
    (reciprocalCircle base).point 0 = -base := by
  rw [Curve.RationalCurve.point,
    reciprocalCircle_numeratorAt, reciprocalCircle_denominatorAt]
  change (base * ⟨-1, 0⟩) * (1 : Canonical)⁻¹ = -base
  have inverseOne : (1 : Canonical)⁻¹ = 1 :=
    Gaussian.Field.inv_one_direct
  rw [inverseOne, Gaussian.Basic.mul_one]
  apply Gaussian.Basic.ext <;>
    simp only [Gaussian.Basic.mul_re,
      Gaussian.Basic.mul_im,
      Gaussian.Basic.neg_re,
      Gaussian.Basic.neg_im] <;>
    ring1

/-- Every reciprocal-chart point has the same quadrance as the supplied base.

The reciprocal direction and real denominator have equal positive quadrance, so the retained Gaussian quotient preserves
the base quadrance. -/
theorem normSq_reciprocalCircle_point
    (base : Canonical) (parameter : Rational) :
    Canonical.normSq ((reciprocalCircle base).point parameter) = Canonical.normSq base :=
      by
  let direction : Canonical := ⟨parameter ^ 2 - 1, 2 * parameter⟩
  let denominatorValue : Canonical := ⟨parameter ^ 2 + 1, 0⟩
  have directionNorm : Canonical.normSq direction = (parameter ^ 2 + 1) ^ 2 := by
    dsimp only [direction, Canonical.normSq]
    simp only [← pow_two, -eq_self, -iff_self]
    rw [Semiring.Normalization.product_pow]
    have twoSquared : (2 : Rational) ^ 2 = 4 := by decide
    rw [twoSquared]
    calc
      (parameter ^ 2 - 1) ^ 2 + 4 * parameter ^ 2 =
          (parameter ^ 2 - 1) ^ 2 + 4 * parameter ^ 2 * 1 := by
        rw [Rat.Fraction.Field.mul_one_direct]
      _ = (parameter ^ 2 + 1) ^ 2 :=
        Rat.Quadratic.sub_square_add_four_product (parameter ^ 2) 1
  have denominatorNorm :
      Canonical.normSq denominatorValue = (parameter ^ 2 + 1) ^ 2 := by
    dsimp only [denominatorValue, Canonical.normSq]
    simp only [← pow_two, -eq_self, -iff_self]
    ring1
  have denominatorNonzero : denominatorValue ≠ 0 := by
    simpa only [reciprocalCircle_denominatorAt] using
      reciprocalCircle_denominator_ne base parameter
  have denominatorNormNonzero : Canonical.normSq denominatorValue ≠ 0 :=
    fun zero => denominatorNonzero ((Canonical.normSq_eq_zero denominatorValue).mp zero)
  have displayedNormNonzero : (parameter ^ 2 + 1) ^ 2 ≠ 0 := by
    rw [← denominatorNorm]
    exact denominatorNormNonzero
  rw [Curve.RationalCurve.point,
    reciprocalCircle_numeratorAt, reciprocalCircle_denominatorAt]
  change Canonical.normSq ((base * direction) * denominatorValue⁻¹) = Canonical.normSq
    base
  rw [Canonical.normSq_mul, Canonical.normSq_mul]
  rw [Canonical.normSq_inv denominatorValue denominatorNonzero,
    directionNorm, denominatorNorm,
    Rat.Fraction.Field.mul_assoc,
    Rat.Fraction.Field.mul_inv_cancel _ displayedNormNonzero,
    Rat.Fraction.Field.mul_one_direct]

/-- Each primary-chart point is the base times the corresponding unit-base point. -/
theorem circle_point_scale
    (base : Canonical) (parameter : Rational) :
    (circle base).point parameter =
      base * (circle 1).point parameter := by
  rw [Curve.RationalCurve.point,
    Curve.RationalCurve.point,
    circle_numeratorAt, circle_numeratorAt,
    circle_denominatorAt, circle_denominatorAt]
  rw [_root_.one_mul,
    Gaussian.Basic.mul_assoc]

/-- The original primary circle parameter zero reads its supplied base. -/
theorem circle_point_zero (base : Canonical) : (circle base).point 0 = base := by
  rw [circle_point_scale]
  have unitPoint : (circle 1).point 0 = 1 := by decide
  rw [unitPoint, Gaussian.Basic.mul_one]

/-- The original primary circle parameter one reads the next counterclockwise axis. -/
theorem circle_point_one (base : Canonical) :
    (circle base).point 1 = base * Gaussian.Constants.imaginaryUnit := by
  rw [circle_point_scale]
  have unitPoint : (circle 1).point 1 = Gaussian.Constants.imaginaryUnit := by decide
  rw [unitPoint]

/-- Each reciprocal-chart point is the base times the corresponding unit-base point. -/
theorem reciprocalCircle_point_scale
    (base : Canonical) (parameter : Rational) :
    (reciprocalCircle base).point parameter =
      base * (reciprocalCircle 1).point parameter := by
  rw [Curve.RationalCurve.point,
    Curve.RationalCurve.point,
    reciprocalCircle_numeratorAt, reciprocalCircle_numeratorAt,
    reciprocalCircle_denominatorAt, reciprocalCircle_denominatorAt]
  rw [_root_.one_mul,
    Gaussian.Basic.mul_assoc]

section SmallWindow

open Purelib.Data.Rat
open Fraction.Order

/-- A signed small stereographic window has a quantitative positive real pivot.

The original unit-circle point and its positive denominator retain both
parameter signs, including zero. This scalar floor gives no winding or
positive-cut convention by itself.
-/
theorem point_real_lower (time : Rational) (bound : time ^ 2 ≤ 1 / 9) :
    (4 / 5 : Rational) ≤ ((circle 1).point time).re := by
  have denominatorPositive : 0 < time ^ 2 + 1 :=
    (Arithmetic.add_pos_of_nonneg_of_pos_direct
      (Arithmetic.sq_nonneg_direct time) (by decide))
  apply Arithmetic.le_of_mul_le_mul_right_direct
    (c := time ^ 2 + 1) _ denominatorPositive
  rewrite [(point_coordinates time).1]
  have scaled := Arithmetic.mul_le_mul_of_nonneg_left_direct
    bound (by decide : (0 : Rational) ≤ 9 / 5)
  have paid : (9 / 5 : Rational) * time ^ 2 ≤ 1 / 5 :=
    scaled.trans_eq (by decide)
  have margin := Arithmetic.sub_nonneg_direct paid
  have scalar (square : Rational) :
      (1 - square) - (4 / 5) * (square + 1) = 1 / 5 - (9 / 5) * square := by
    rewrite [show (9 / 5 : Rational) = 1 + 4 / 5 from by decide,
      show (1 / 5 : Rational) = 1 - 4 / 5 from by decide]
    ring1
  exact Arithmetic.le_of_sub_nonneg_direct ((scalar (time ^ 2)).symm ▸ margin)

/-- The same signed small circle window stays inside the original symmetric unit slope interval.

The quadrance-one identity and positive real pivot derive both signed
bounds. No coordinate-sign checker, chart choice or winding value is used.
-/
theorem point_slope_inside (time : Rational) (bound : time ^ 2 ≤ 1 / 9) :
    -1 ≤ ((circle 1).point time).im / ((circle 1).point time).re ∧
      ((circle 1).point time).im / ((circle 1).point time).re ≤ 1 := by
  let point := (circle 1).point time
  have realLower : (4 / 5 : Rational) ≤ point.re := point_real_lower time bound
  have realPositive : 0 < point.re := (by decide : (0 : Rational) < 4 / 5).trans_le realLower
  have realSquare : (16 / 25 : Rational) ≤ point.re ^ 2 :=
    (show (16 / 25 : Rational) = (4 / 5 : Rational) ^ 2 by decide).trans_le
      (Arithmetic.pow_le_pow_direct (by decide : (0 : Rational) ≤ 4 / 5) realLower 2)
  have doubled : (1 : Rational) ≤ 2 * point.re ^ 2 :=
    (by decide : (1 : Rational) ≤ 2 * (16 / 25)).trans
      (Arithmetic.mul_le_mul_of_nonneg_left_direct realSquare (by decide))
  have norm : point.re ^ 2 + point.im ^ 2 = 1 := by
    have original := normSq_circle_point 1 time
    change point.re * point.re + point.im * point.im = 1 at original
    exact (show point.re ^ 2 + point.im ^ 2 = point.re * point.re + point.im * point.im by ring1).trans original
  have compared : point.im ^ 2 ≤ point.re ^ 2 := by
    have paid := Arithmetic.sub_le_sub_right_direct doubled (point.re ^ 2)
    have imaginary : point.im ^ 2 = 1 - point.re ^ 2 :=
      (show point.im ^ 2 = (point.re ^ 2 + point.im ^ 2) - point.re ^ 2 by ring1).trans
        (congrArg (fun value => value - point.re ^ 2) norm)
    exact imaginary.trans_le (paid.trans_eq (by ring1))
  refine ⟨?_, ?_⟩
  · apply (Fraction.Order.Field.le_div_iff_pos realPositive).mpr
    exact (show (-1 : Rational) * point.re = -point.re by ring1).trans_le
      (Arithmetic.neg_le_of_sq_le_sq_direct realPositive.le compared)
  · apply (Fraction.Order.Field.div_le_iff_pos realPositive).mpr
    exact (Arithmetic.le_of_sq_le_sq_direct realPositive.le compared).trans_eq (by ring1)

end SmallWindow

end Purelib.RationalFunctions.Curve.Canonical.Circle

end
