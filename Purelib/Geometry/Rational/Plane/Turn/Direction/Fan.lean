module

public import Purelib.Geometry.Rational.Plane.Turn.Direction.Order
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Strict rational rays in overlapping half-open sectors -/

namespace Purelib.Geometry.Rational.Plane.Turn.Direction

open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order

variable {parameter : Rational}

/-- A strictly positive affine near-endpoint sign has an explicit positive radius.

A zero endpoint requires strictly positive slope. A positive endpoint
with negative slope uses its original distance to the zero of that
line. The remaining case uses the full unit radius.
-/
private def positiveRadius (base slope : Rational) (nonnegative : 0 ≤ base)
    (increasing : base = 0 → 0 < slope) :
    {radius : Rational // 0 < radius ∧ ∀ time, 0 < time → time < radius → 0 < base + time * slope} :=
  if negative : slope < 0 then
    let decline := -slope
    have declinePositive : 0 < decline := by
      have positive := Arithmetic.neg_lt_neg_direct negative
      rwa [neg_zero] at positive
    have basePositive : 0 < base := by
      rcases lt_trichotomy base 0 with negativeBase | zero | positive
      · exact False.elim (negativeBase.not_ge nonnegative)
      · exact False.elim (negative.not_ge (increasing zero).le)
      · exact positive
    ⟨base / decline, Field.div_pos_direct basePositive declinePositive, fun time _ small => by
      have paid : time * decline < base := (Field.lt_div_iff_pos declinePositive).mp small
      have actual := Arithmetic.sub_pos_direct paid
      change 0 < base - time * (-slope) at actual
      rw [show base - time * (-slope) = base + time * slope by ring1] at actual
      exact actual⟩
  else
    have slopeNonnegative : 0 ≤ slope := Arithmetic.le_of_not_gt_direct negative
    ⟨1, by decide +kernel, fun time positive _ => by
      rcases lt_trichotomy base 0 with negativeBase | zero | basePositive
      · exact False.elim (negativeBase.not_ge nonnegative)
      · rw [zero, zero_add]
        exact Arithmetic.mul_pos_direct positive (increasing zero)
      · exact Arithmetic.add_pos_of_pos_of_nonneg_direct basePositive
          (Arithmetic.mul_nonneg_direct positive.le slopeNonnegative)⟩

/-- The counterclockwise perturbation of an included sector boundary has positive determinant slope.

The determinant that vanishes at the included boundary has strictly
positive first coefficient. The original positive sector excludes the
antipodal direction when the other determinant is strict.
-/
private theorem included_slope (first last cut : Direction parameter)
    (proper : 0 < cross first last) (inside : 0 < cross cut last)
    (onRay : cross first cut = 0) :
    0 < first.value.re * cut.value.re + first.value.im * cut.value.im := by
  rcases (cross_zero_iff first cut).mp onRay with same | opposite
  · rw [same]
    by_cases realZero : cut.value.re = 0
    · have imagNonzero : cut.value.im ≠ 0 := fun zero => cut.nonzero (Pair.ext realZero zero)
      rw [realZero, zero_mul, zero_add]
      have square : cut.value.im ^ 2 = cut.value.im * cut.value.im := by ring1
      exact (Arithmetic.exact_rational_sq_pos imagNonzero).trans_eq square
    · have realSquare : cut.value.re ^ 2 = cut.value.re * cut.value.re := by ring1
      have imaginarySquare : cut.value.im ^ 2 = cut.value.im * cut.value.im := by ring1
      have realPositive := (Arithmetic.exact_rational_sq_pos realZero).trans_eq realSquare
      have imagNonnegative := (Arithmetic.sq_nonneg_direct cut.value.im).trans_eq imaginarySquare
      exact Arithmetic.add_pos_of_pos_of_nonneg_direct realPositive imagNonnegative
  · have excluded : cross first last = -cross cut last := by
      rw [opposite, cross_reverse last cut.opposite, cross_opposite_right, cross_reverse cut last, neg_neg]
    have negative : -cross cut last < 0 := by
      have actual := Arithmetic.neg_lt_neg_direct inside
      rwa [neg_zero] at actual
    exact False.elim ((proper.trans_eq excluded).not_ge negative.le)

/-- The actual overlap of two half-open proper sectors contains a shared strict rational ray.

The new ray is the included cut plus a positive rational multiple of its
counterclockwise quarter turn. Four affine sign clocks select one common
positive multiplier. Strict incidence is proved against both original
outgoing and backwards incoming rays.
-/
public def strictOverlap (firstInitial firstTerminal lastInitial lastTerminal cut : Direction parameter)
    (firstProper : 0 < cross firstInitial firstTerminal) (lastProper : 0 < cross lastInitial lastTerminal)
    (firstContains : 0 ≤ cross firstInitial cut ∧ 0 < cross cut firstTerminal)
    (lastContains : 0 ≤ cross lastInitial cut ∧ 0 < cross cut lastTerminal) :
    {ray : Pair Rational parameter //
      0 < firstInitial.value.re * ray.im - firstInitial.value.im * ray.re ∧
      0 < ray.re * firstTerminal.value.im - ray.im * firstTerminal.value.re ∧
      0 < lastInitial.value.re * ray.im - lastInitial.value.im * ray.re ∧
      0 < ray.re * lastTerminal.value.im - ray.im * lastTerminal.value.re} :=
  let initialSlope (direction : Direction parameter) :=
    direction.value.re * cut.value.re + direction.value.im * cut.value.im
  let terminalSlope (direction : Direction parameter) :=
    -cut.value.im * direction.value.im - cut.value.re * direction.value.re
  let fr := positiveRadius (cross firstInitial cut) (initialSlope firstInitial) firstContains.1
    (included_slope firstInitial firstTerminal cut firstProper firstContains.2)
  let ft := positiveRadius (cross cut firstTerminal) (terminalSlope firstTerminal) firstContains.2.le
    (fun zero => False.elim ((firstContains.2.trans_eq zero).false))
  let lr := positiveRadius (cross lastInitial cut) (initialSlope lastInitial) lastContains.1
    (included_slope lastInitial lastTerminal cut lastProper lastContains.2)
  let lt := positiveRadius (cross cut lastTerminal) (terminalSlope lastTerminal) lastContains.2.le
    (fun zero => False.elim ((lastContains.2.trans_eq zero).false))
  let left := min fr.val ft.val
  let right := min lr.val lt.val
  let bound := min left right
  have boundPositive : 0 < bound :=
    Basic.lt_min (Basic.lt_min fr.property.1 ft.property.1) (Basic.lt_min lr.property.1 lt.property.1)
  let time := bound / 2
  have timePositive : 0 < time := Field.div_pos_direct boundPositive (by decide +kernel)
  have small : time < bound := by
    apply (Field.div_lt_iff_pos (by decide +kernel : (0 : Rational) < 2)).mpr
    have doubled : bound * 2 = bound + bound := by ring1
    rw [doubled]
    have greater := Arithmetic.add_lt_add_left_direct boundPositive bound
    rw [add_zero] at greater
    exact greater
  have frSmall := small.trans_le (Basic.le_trans _ _ _ (Basic.min_le_left left right)
    (Basic.min_le_left fr.val ft.val))
  have ftSmall := small.trans_le (Basic.le_trans _ _ _ (Basic.min_le_left left right)
    (Basic.min_le_right fr.val ft.val))
  have lrSmall := small.trans_le (Basic.le_trans _ _ _ (Basic.min_le_right left right)
    (Basic.min_le_left lr.val lt.val))
  have ltSmall := small.trans_le (Basic.le_trans _ _ _ (Basic.min_le_right left right)
    (Basic.min_le_right lr.val lt.val))
  let point : Pair Rational parameter := ⟨cut.value.re + time * (-cut.value.im), cut.value.im + time * cut.value.re⟩
  have readFirst (direction : Direction parameter) :
      direction.value.re * point.im - direction.value.im * point.re =
        cross direction cut + time * initialSlope direction := by
    dsimp only [point, cross, initialSlope]
    ring1
  have readLast (direction : Direction parameter) :
      point.re * direction.value.im - point.im * direction.value.re =
        cross cut direction + time * terminalSlope direction := by
    dsimp only [point, cross, terminalSlope]
    ring1
  ⟨point, (fr.property.2 time timePositive frSmall).trans_eq (readFirst firstInitial).symm,
    (ft.property.2 time timePositive ftSmall).trans_eq (readLast firstTerminal).symm,
    (lr.property.2 time timePositive lrSmall).trans_eq (readFirst lastInitial).symm,
    (lt.property.2 time timePositive ltSmall).trans_eq (readLast lastTerminal).symm⟩

end Purelib.Geometry.Rational.Plane.Turn.Direction
