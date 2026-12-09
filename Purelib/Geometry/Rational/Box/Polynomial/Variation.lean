module

public import Purelib.RationalFunctions.Multivariate.Basic
public import Purelib.Polynomial.Multivariate.Sparse
public import Purelib.Polynomial.Bounds.Horner
public import Purelib.Geometry.Rational.Box.Bounds
public import Purelib.Geometry.Plane.Point.Basic
import Purelib.RationalFunctions.Multivariate.Bounds
import Purelib.RationalFunctions.Multivariate.Reciprocal.Bounds
import Purelib.Geometry.Plane.Point.BoxBounds
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Bounds.Square
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # Absolute value and displacement bounds on a rational coefficient box -/

namespace Purelib.Geometry.Rational.Box

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (environment)
open Purelib.Polynomial.Bounds (Horner)
open Purelib.Polynomial.Dense.Rational.Bounds
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Multivariate (RationalFunction)

/-- Absolute magnitude and variation of a reading on its original certified region.

The retained slope bounds secants by the maximum of the two coordinate
movements. The value bounds the original readout at every admitted tag.
-/
public abbrev AbsoluteBoundsOn (region : Canonical → Prop) (read : Canonical → Rational) :=
  {data : Horner // 0 ≤ data.value ∧ 0 ≤ data.slope ∧
    (∀ tag, region tag → Fraction.abs (read tag) ≤ data.value) ∧
    ∀ first last, region first → region last →
      Fraction.abs (read first - read last) ≤
        data.slope * max (Fraction.abs (first.re - last.re)) (Fraction.abs (first.im - last.im))}

/-- The absolute bound on the closed region of the original box. -/
public abbrev AbsoluteBounds (box : Box) (read : Canonical → Rational) := AbsoluteBoundsOn box.Contains read

namespace AbsoluteBoundsOn

variable {region : Canonical → Prop} {read : Canonical → Rational}

/-- The original tag reading has the retained absolute magnitude ceiling. -/
public theorem magnitude (saved : AbsoluteBoundsOn region read) (tag : Canonical) (inside : region tag) :
    Fraction.abs (read tag) ≤ saved.val.value :=
  saved.property.2.2.1 tag inside

/-- The same bound compares arbitrary points of the original region. -/
public theorem secant (saved : AbsoluteBoundsOn region read) (first last : Canonical)
    (firstInside : region first) (lastInside : region last) :
    Fraction.abs (read first - read last) ≤
      saved.val.slope * max (Fraction.abs (first.re - last.re)) (Fraction.abs (first.im - last.im)) :=
  saved.property.2.2.2 first last firstInside lastInside

/-- Within one vertical column the retained slope multiplies only the original ordinate displacement. -/
public theorem vertical (saved : AbsoluteBoundsOn region read) (x y z : Rational)
    (first : region ⟨x, y⟩) (last : region ⟨x, z⟩) :
    Fraction.abs (read ⟨x, y⟩ - read ⟨x, z⟩) ≤ saved.val.slope * Fraction.abs (y - z) := by
  have paid := saved.secant ⟨x, y⟩ ⟨x, z⟩ first last
  change Fraction.abs (read ⟨x, y⟩ - read ⟨x, z⟩) ≤
    saved.val.slope * max (Fraction.abs (x - x)) (Fraction.abs (y - z)) at paid
  rw [show x - x = 0 by ring1, show Fraction.abs 0 = 0 by decide +kernel,
    Basic.max_eq_right (Arithmetic.abs_nonneg_direct _)] at paid
  exact paid

/-- Reuse the original numerical ceilings through an exact identity of the original region readings. -/
public def congr (saved : AbsoluteBoundsOn region read) {other : Canonical → Rational}
    (same : ∀ tag, region tag → read tag = other tag) : AbsoluteBoundsOn region other :=
  ⟨saved.val, saved.property.1, saved.property.2.1,
    fun tag inside => same tag inside ▸ saved.magnitude tag inside,
    fun first last left right => same first left ▸ same last right ▸ saved.secant first last left right⟩

/-- The same retained ceilings apply on a region contained in the original admitted region. -/
public def restrict (saved : AbsoluteBoundsOn region read) {inner : Canonical → Prop}
    (contained : ∀ tag, inner tag → region tag) : AbsoluteBoundsOn inner read :=
  ⟨saved.val, saved.property.1, saved.property.2.1,
    fun tag inside => saved.magnitude tag (contained tag inside),
    fun first last left right => saved.secant first last (contained first left) (contained last right)⟩

/-- Multiply two original readings and their absolute bounds on the same region.

The computed slope is the sum of the two cross products of magnitude
and slope bounds. Both factors are evaluated at the original tags.
-/
public def mul (left : AbsoluteBoundsOn region read) {other : Canonical → Rational}
    (right : AbsoluteBoundsOn region other) : AbsoluteBoundsOn region (fun tag => read tag * other tag) := by
  have leftValue := left.property.1
  have rightValue := right.property.1
  have leftSlope := left.property.2.1
  have rightSlope := right.property.2.1
  refine ⟨⟨left.val.value * right.val.value,
    left.val.slope * right.val.value + left.val.value * right.val.slope⟩,
    Arithmetic.mul_nonneg_direct leftValue rightValue,
    Arithmetic.add_le_add_direct (Arithmetic.mul_nonneg_direct leftSlope rightValue)
      (Arithmetic.mul_nonneg_direct leftValue rightSlope), ?_, ?_⟩
  · intro tag inside
    rw [Bounds.Abs.abs_mul_direct]
    exact (Arithmetic.mul_le_mul_of_nonneg_right_direct (left.magnitude tag inside)
      (Arithmetic.abs_nonneg_direct _)).trans
      (Arithmetic.mul_le_mul_of_nonneg_left_direct (right.magnitude tag inside) leftValue)
  · intro first last firstInside lastInside
    let distance := max (Fraction.abs (first.re - last.re)) (Fraction.abs (first.im - last.im))
    have distanceNonnegative : 0 ≤ distance :=
      (Arithmetic.abs_nonneg_direct _).trans (Basic.le_max_left _ _)
    have leftBound := left.secant first last firstInside lastInside
    have rightBound := right.secant first last firstInside lastInside
    change Fraction.abs (read first - read last) ≤ left.val.slope * distance at leftBound
    change Fraction.abs (other first - other last) ≤ right.val.slope * distance at rightBound
    have split : read first * other first - read last * other last =
        (read first - read last) * other first + read last * (other first - other last) := by ring1
    rw [split]
    calc
      _ ≤ Fraction.abs ((read first - read last) * other first) +
          Fraction.abs (read last * (other first - other last)) := Bounds.Abs.abs_add_le_direct _ _
      _ ≤ (left.val.slope * distance) * right.val.value +
          left.val.value * (right.val.slope * distance) := by
        rw [Bounds.Abs.abs_mul_direct, Bounds.Abs.abs_mul_direct]
        exact Arithmetic.add_le_add_direct
          ((Arithmetic.mul_le_mul_of_nonneg_right_direct leftBound (Arithmetic.abs_nonneg_direct _)).trans
            (Arithmetic.mul_le_mul_of_nonneg_left_direct (right.magnitude first firstInside)
              (Arithmetic.mul_nonneg_direct leftSlope distanceNonnegative)))
          ((Arithmetic.mul_le_mul_of_nonneg_right_direct (left.magnitude last lastInside)
            (Arithmetic.abs_nonneg_direct _)).trans
            (Arithmetic.mul_le_mul_of_nonneg_left_direct rightBound leftValue))
      _ = (left.val.slope * right.val.value + left.val.value * right.val.slope) * distance := by ring1

/-- The product bound retains the exact magnitudes and two cross products of the original slopes. -/
public theorem mul_data (left : AbsoluteBoundsOn region read) {other : Canonical → Rational}
    (right : AbsoluteBoundsOn region other) :
    (left.mul right).val = ⟨left.val.value * right.val.value,
      left.val.slope * right.val.value + left.val.value * right.val.slope⟩ := (rfl)

end AbsoluteBoundsOn

namespace AbsoluteBounds

variable {box : Box} {read : Canonical → Rational}

/-- The original tag reading has the retained absolute magnitude ceiling. -/
public theorem magnitude (saved : AbsoluteBounds box read) (tag : Canonical) (inside : box.Contains tag) :
    Fraction.abs (read tag) ≤ saved.val.value :=
  AbsoluteBoundsOn.magnitude saved tag inside

/-- The same bound compares arbitrary points of the original box. -/
public theorem secant (saved : AbsoluteBounds box read) (first last : Canonical)
    (firstInside : box.Contains first) (lastInside : box.Contains last) :
    Fraction.abs (read first - read last) ≤
      saved.val.slope * max (Fraction.abs (first.re - last.re)) (Fraction.abs (first.im - last.im)) :=
  AbsoluteBoundsOn.secant saved first last firstInside lastInside

/-- Express the original absolute secant bound in squared Euclidean displacement.

The same slope is squared. The maximum coordinate displacement is
bounded by the sum of the two squared coordinate differences.
-/
public theorem secant_sq (saved : AbsoluteBounds box read) (first last : Canonical)
    (firstInside : box.Contains first) (lastInside : box.Contains last) :
    (read first - read last) ^ 2 ≤
      saved.val.slope ^ 2 * ((first.re - last.re) ^ 2 + (first.im - last.im) ^ 2) := by
  let real := first.re - last.re
  let imaginary := first.im - last.im
  have realSquare : (Fraction.abs real) ^ 2 ≤ real ^ 2 + imaginary ^ 2 := by
    rw [Bounds.Abs.abs_sq_direct]
    exact (show real ^ 2 = real ^ 2 + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct (Basic.le_refl _) (Arithmetic.sq_nonneg_direct _))
  have imaginarySquare : (Fraction.abs imaginary) ^ 2 ≤ real ^ 2 + imaginary ^ 2 := by
    rw [Bounds.Abs.abs_sq_direct]
    exact (show imaginary ^ 2 = 0 + imaginary ^ 2 by ring1).trans_le
      (Arithmetic.add_le_add_direct (Arithmetic.sq_nonneg_direct _) (Basic.le_refl _))
  have movement := Bounds.Square.max_sq_le realSquare imaginarySquare
  have absolute := saved.secant first last firstInside lastInside
  have square := Arithmetic.pow_le_pow_direct (Arithmetic.abs_nonneg_direct _) absolute 2
  rw [Bounds.Abs.abs_sq_direct, Fraction.Field.mul_pow_direct] at square
  exact square.trans (Arithmetic.mul_le_mul_of_nonneg_left_direct movement (Arithmetic.sq_nonneg_direct _))

/-- Within one vertical column the retained slope multiplies only the original ordinate displacement. -/
public theorem vertical (saved : AbsoluteBounds box read) (x y z : Rational)
    (first : box.Contains ⟨x, y⟩) (last : box.Contains ⟨x, z⟩) :
    Fraction.abs (read ⟨x, y⟩ - read ⟨x, z⟩) ≤ saved.val.slope * Fraction.abs (y - z) :=
  AbsoluteBoundsOn.vertical saved x y z first last

/-- Reuse the original numerical ceilings through an exact identity of the original box readings. -/
public def congr (saved : AbsoluteBounds box read) {other : Canonical → Rational}
    (same : ∀ tag, box.Contains tag → read tag = other tag) : AbsoluteBounds box other :=
  AbsoluteBoundsOn.congr saved same

/-- Multiply two original readings and their absolute bounds on the same box.

The computed slope is the sum of the two cross products of magnitude
and slope bounds. Both factors are evaluated at the original tags.
-/
public def mul (left : AbsoluteBounds box read) {other : Canonical → Rational}
    (right : AbsoluteBounds box other) : AbsoluteBounds box (fun tag => read tag * other tag) :=
  AbsoluteBoundsOn.mul left right

/-- The product bound retains the exact magnitudes and two cross products of the original slopes. -/
public theorem mul_data (left : AbsoluteBounds box read) {other : Canonical → Rational}
    (right : AbsoluteBounds box other) :
    (left.mul right).val = ⟨left.val.value * right.val.value,
      left.val.slope * right.val.value + left.val.value * right.val.slope⟩ := (rfl)

/-- A nonnegative square bound is paid by the square of the rational bound plus one. -/
private theorem paidSquare (value : Rational) (nonnegative : 0 ≤ value) : value ≤ (value + 1) ^ 2 := by
  have tail : 0 ≤ value ^ 2 + value + 1 :=
    (show (0 : Rational) = 0 + 0 + 0 by decide +kernel).trans_le
      (Arithmetic.add_le_add_direct
        (Arithmetic.add_le_add_direct (Arithmetic.sq_nonneg_direct _) nonnegative) (by decide +kernel))
  exact (show value = value + 0 by ring1).trans_le
    ((Arithmetic.add_le_add_direct (Basic.le_refl value) tail).trans_eq (by ring1))

/-- A rational radius pays the squared diagonal's absolute slope bound.

The result uses the original box diagonal and the retained source slope.
It can feed spatial refinement without selecting a square root.
-/
public theorem squaredDiagonal_paid (saved : AbsoluteBounds box read) :
    saved.val.slope ^ 2 * box.diagonalSq ≤ (saved.val.slope * (box.diagonalSq + 1)) ^ 2 := by
  have paid := Arithmetic.mul_le_mul_of_nonneg_left_direct
    (paidSquare box.diagonalSq box.diagonalSq_nonneg) (Arithmetic.sq_nonneg_direct saved.val.slope)
  exact paid.trans_eq (Fraction.Field.mul_pow_direct _ _ _).symm

/-- A nonnegative bound remains nonnegative after adding one. -/
private theorem nonnegative_inc {value : Rational} (nonnegative : 0 ≤ value) : 0 ≤ value + 1 :=
  (show (0 : Rational) = 0 + 0 by decide +kernel).trans_le
    (Arithmetic.add_le_add_direct nonnegative (by decide +kernel))

/-- Convert paired squared coefficient bounds to absolute rational ceilings. -/
private def ofSquares (region : Canonical → Prop) (read : Canonical → Rational) (data : Horner)
    (nonnegative : 0 ≤ data.value ∧ 0 ≤ data.slope)
    (magnitude : ∀ tag, region tag → (read tag) ^ 2 ≤ data.value)
    (secant : ∀ first last, region first → region last →
      (read first - read last) ^ 2 ≤
        data.slope * (max (Fraction.abs (first.re - last.re)) (Fraction.abs (first.im - last.im))) ^ 2) :
    AbsoluteBoundsOn region read := by
  refine ⟨⟨data.value + 1, data.slope + 1⟩, nonnegative_inc nonnegative.1, nonnegative_inc nonnegative.2, ?_, ?_⟩
  · intro tag inside
    apply Arithmetic.le_of_sq_le_sq_direct (nonnegative_inc nonnegative.1)
    rw [Bounds.Abs.abs_sq_direct]
    exact (magnitude tag inside).trans (paidSquare _ nonnegative.1)
  · intro first last firstInside lastInside
    let distance := max (Fraction.abs (first.re - last.re)) (Fraction.abs (first.im - last.im))
    have distanceNonnegative : 0 ≤ distance :=
      (Arithmetic.abs_nonneg_direct _).trans (Basic.le_max_left _ _)
    change Fraction.abs (read first - read last) ≤ (data.slope + 1) * distance
    apply Arithmetic.le_of_sq_le_sq_direct (Arithmetic.mul_nonneg_direct (nonnegative_inc nonnegative.2)
      distanceNonnegative)
    rw [Bounds.Abs.abs_sq_direct]
    exact (secant first last firstInside lastInside).trans
      ((Arithmetic.mul_le_mul_of_nonneg_right_direct (paidSquare _ nonnegative.2)
        (Arithmetic.sq_nonneg_direct distance)).trans_eq (by ring1))

/-- Each indexed coordinate square is paid by the maximum original absolute coordinate displacement. -/
private theorem environmentDifference (first last : Canonical) (axis : Fin 2) :
    (environment (⟨first.re, first.im⟩ : Point Rational) axis -
        environment (⟨last.re, last.im⟩ : Point Rational) axis) ^ 2 ≤
      (max (Fraction.abs (first.re - last.re)) (Fraction.abs (first.im - last.im))) ^ 2 := by
  change ((if axis.val = 0 then first.re else first.im) -
    (if axis.val = 0 then last.re else last.im)) ^ 2 ≤ _
  by_cases horizontal : axis.val = 0
  · rw [ite_eq_left horizontal, ite_eq_left horizontal]
    exact (Bounds.Abs.abs_sq_direct _).symm.trans_le
      (Arithmetic.pow_le_pow_direct (Arithmetic.abs_nonneg_direct _) (Basic.le_max_left _ _) 2)
  · rw [ite_eq_right horizontal, ite_eq_right horizontal]
    exact (Bounds.Abs.abs_sq_direct _).symm.trans_le
      (Arithmetic.pow_le_pow_direct (Arithmetic.abs_nonneg_direct _) (Basic.le_max_right _ _) 2)

/-- Compute executable original sparse-polynomial magnitude and variation bounds on a box. -/
public def ofPolynomial (polynomial : Sparse Rational 2) (box : Box) :
    AbsoluteBounds box (fun tag => polynomial.eval (environment (⟨tag.re, tag.im⟩ : Point Rational))) := by
  let data := Sparse.Bounds.bounds polynomial box.coordinateSqBound
  refine ofSquares box.Contains _ data (Sparse.Bounds.nonnegative polynomial _ box.coordinateSqBound_nonneg) ?_ ?_
  · intro tag inside
    let point : Point Rational := ⟨tag.re, tag.im⟩
    exact Sparse.Bounds.value_sq_le polynomial _ box.coordinateSqBound_nonneg point.environment
      (point.environment_sq_le_coordinateSqBound box inside)
  · intro first last firstInside lastInside
    let left : Point Rational := ⟨first.re, first.im⟩
    let right : Point Rational := ⟨last.re, last.im⟩
    exact Sparse.Bounds.difference_sq_le polynomial _ _ box.coordinateSqBound_nonneg (Arithmetic.sq_nonneg_direct _)
      left.environment right.environment (left.environment_sq_le_coordinateSqBound box firstInside)
      (right.environment_sq_le_coordinateSqBound box lastInside) (environmentDifference first last)

/-- Compute original quotient magnitude and variation using its finite tables and denominator-square floor.

The denominator floor concerns the quotient's actual coordinates on the
admitted region. The same two coefficient folds bound all values and secants.
-/
private def ofQuotientOn (input : RationalFunction 2) (box : Box) (region : Canonical → Prop)
    (enclosed : ∀ tag, region tag → box.Contains tag) (floor : Rational) (positive : 0 < floor)
    (lower : ∀ tag, region tag → floor ≤ input.denominator.eval
      (environment (⟨tag.re, tag.im⟩ : Point Rational)) ^ 2) :
    AbsoluteBoundsOn region (fun tag => input.eval (environment (⟨tag.re, tag.im⟩ : Point Rational))) := by
  let numerator := Sparse.Bounds.bounds input.numerator box.coordinateSqBound
  let denominator := Sparse.Bounds.bounds input.denominator box.coordinateSqBound
  let data : Horner := ⟨numerator.value / floor, Quotient.differenceBound numerator denominator floor⟩
  have top := Sparse.Bounds.nonnegative input.numerator box.coordinateSqBound box.coordinateSqBound_nonneg
  have bottom := Sparse.Bounds.nonnegative input.denominator box.coordinateSqBound box.coordinateSqBound_nonneg
  refine ofSquares region _ data
    ⟨Field.div_nonneg_direct top.1 positive.le,
      Quotient.differenceBound_nonnegative numerator denominator floor positive top.1 top.2 bottom.1 bottom.2⟩ ?_ ?_
  · intro tag inside
    let point : Point Rational := ⟨tag.re, tag.im⟩
    exact input.value_square_le point.environment floor numerator.value positive (lower tag inside)
      (Sparse.Bounds.value_sq_le input.numerator _ box.coordinateSqBound_nonneg point.environment
        (point.environment_sq_le_coordinateSqBound box (enclosed tag inside)))
  · intro first last firstInside lastInside
    let left : Point Rational := ⟨first.re, first.im⟩
    let right : Point Rational := ⟨last.re, last.im⟩
    exact input.difference_sq_le box.coordinateSqBound _ box.coordinateSqBound_nonneg (Arithmetic.sq_nonneg_direct _)
      numerator denominator rfl rfl floor positive left.environment right.environment (lower first firstInside)
      (lower last lastInside) (left.environment_sq_le_coordinateSqBound box (enclosed first firstInside))
      (right.environment_sq_le_coordinateSqBound box (enclosed last lastInside)) (environmentDifference first last)

/-- Compute original quotient magnitude and variation using its finite tables and denominator-square floor.

The denominator floor concerns the quotient's actual coordinates on the
original box. The same two coefficient folds bound all values and secants.
-/
public def ofQuotient (input : RationalFunction 2) (box : Box) (floor : Rational) (positive : 0 < floor)
    (lower : ∀ tag, box.Contains tag → floor ≤ input.denominator.eval
      (environment (⟨tag.re, tag.im⟩ : Point Rational)) ^ 2) :
    AbsoluteBounds box (fun tag => input.eval (environment (⟨tag.re, tag.im⟩ : Point Rational))) :=
  ofQuotientOn input box box.Contains (fun _ inside => inside) floor positive lower

end AbsoluteBounds

namespace AbsoluteBoundsOn

/-- Compute a quotient bound on the admitted tags using the containing box for polynomial estimates. -/
public def ofQuotient (input : RationalFunction 2) (box : Box) (region : Canonical → Prop)
    (enclosed : ∀ tag, region tag → box.Contains tag) (floor : Rational) (positive : 0 < floor)
    (lower : ∀ tag, region tag → floor ≤ input.denominator.eval
      (environment (⟨tag.re, tag.im⟩ : Point Rational)) ^ 2) :
    AbsoluteBoundsOn region (fun tag => input.eval (environment (⟨tag.re, tag.im⟩ : Point Rational))) :=
  AbsoluteBounds.ofQuotientOn input box region enclosed floor positive lower

end AbsoluteBoundsOn

end Purelib.Geometry.Rational.Box
