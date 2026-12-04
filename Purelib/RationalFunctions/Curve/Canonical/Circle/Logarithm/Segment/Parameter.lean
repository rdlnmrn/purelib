module

public import Purelib.RationalFunctions.Curve.Canonical.Circle.Logarithm.Segment
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-!
# Normalized parameters of signed Cayley windows

The original finite window is read inside the whole unit parameter interval.
Its forward quotient has genuine endpoint, secant and quadratic-remainder
laws for both signs of the original segment, including endpoint zero.
-/

public section

namespace Purelib.RationalFunctions.Curve.Canonical.Circle.Logarithm.Segment.Parameter

open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order

/-- The positive square factor at the original retained window anchor. -/
@[expose] def anchorFactor (step : Rational) (index : Nat) : Rational :=
  1 + (index : Rational) ^ 2 * step ^ 2

/-- The nonnegative variation of the actual window denominator. -/
@[expose] def variation (step : Rational) (index : Nat) : Rational := (index : Rational) * step ^ 2

/-- The actual positive original relative-parameter denominator. -/
@[expose] def totalFactor (step : Rational) (index : Nat) : Rational :=
  anchorFactor step index + variation step index

/-- The positive affine denominator of the normalized original restoring map. -/
@[expose] def denominator (step : Rational) (index : Nat) (time : Rational) : Rational :=
  anchorFactor step index + variation step index * (1 - time)

/-- Read the original window's fractional progress before whole-segment normalization. -/
@[expose] def progress (step : Rational) (index : Nat) (time : Rational) : Rational :=
  anchorFactor step index * time / denominator step index time

/-- Read the same original restoring window in the whole segment's unit parameter. -/
@[expose] def map (step : Rational) (parts index : Nat) (time : Rational) : Rational :=
  ((index : Rational) + progress step index time) / (parts : Rational)

/-- The exact positive numerator of the normalized original window derivative. -/
@[expose] def tangentFactor (step : Rational) (parts index : Nat) : Rational :=
  anchorFactor step index * totalFactor step index / (parts : Rational)

/-- Read the genuine derivative of the normalized original quotient. -/
@[expose] def tangent (step : Rational) (parts index : Nat) (time : Rational) : Rational :=
  tangentFactor step parts index / denominator step index time ^ 2

/-- The original anchor factor has lower bound one. -/
theorem anchorFactor_lower (step : Rational) (index : Nat) : 1 ≤ anchorFactor step index :=
  (show (1 : Rational) = 1 + 0 by decide).trans_le
    (Arithmetic.add_le_add_direct (Basic.le_refl 1)
      (Arithmetic.mul_nonneg_direct (Arithmetic.sq_nonneg_direct _) (Arithmetic.sq_nonneg_direct _)))

/-- The original denominator variation is nonnegative for either sign of the step. -/
theorem variation_nonneg (step : Rational) (index : Nat) : 0 ≤ variation step index :=
  Arithmetic.mul_nonneg_direct
    (Fraction.Cast.Order.natCast_le_direct (m := 0) (n := index) (Nat.zero_le index))
    (Arithmetic.sq_nonneg_direct step)

/-- Every actual unit source point retains the same denominator floor one. -/
theorem denominator_lower (step : Rational) (index : Nat) (time : Rational) (upper : time ≤ 1) :
    1 ≤ denominator step index time :=
  (anchorFactor_lower step index).trans
    ((show anchorFactor step index = anchorFactor step index + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct (Basic.le_refl _)
        (Arithmetic.mul_nonneg_direct (variation_nonneg step index) (Arithmetic.sub_nonneg_direct upper))))

/-- The actual unit-window denominator is strictly positive. -/
theorem denominator_pos (step : Rational) (index : Nat) (time : Rational) (upper : time ≤ 1) :
    0 < denominator step index time := (by decide : (0 : Rational) < 1).trans_le
      (denominator_lower step index time upper)

/-- The same original total factor reads its actual relative-parameter denominator. -/
theorem totalFactor_eq (step : Rational) (index : Nat) :
    totalFactor step index = 1 + parameter step index * parameter step (index + 1) := by
  dsimp only [totalFactor, anchorFactor, variation, parameter]
  rewrite [Fraction.Cast.natCast_add_direct, show ((1 : Nat) : Rational) = 1 by decide]
  ring1

/-- Fractional progress stays inside the original unit source interval. -/
theorem progress_inside (step : Rational) (index : Nat) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) : 0 ≤ progress step index time ∧ progress step index time ≤ 1 := by
  have positive := denominator_pos step index time upper
  have anchorNonnegative := (by decide : (0 : Rational) ≤ 1).trans (anchorFactor_lower step index)
  constructor
  · exact Field.div_nonneg_direct (Arithmetic.mul_nonneg_direct anchorNonnegative lower) positive.le
  · apply (Field.div_le_iff_pos positive).mpr
    have nonnegative := Arithmetic.mul_nonneg_direct
      ((by decide : (0 : Rational) ≤ 1).trans (denominator_lower step index 0 (by decide)))
      (Arithmetic.sub_nonneg_direct upper)
    change anchorFactor step index * time ≤ 1 * denominator step index time
    have scalar : denominator step index 0 * (1 - time) =
        denominator step index time - anchorFactor step index * time := by
      dsimp only [denominator]
      ring1
    rewrite [scalar] at nonnegative
    exact (Arithmetic.le_of_sub_nonneg_direct nonnegative).trans_eq (by ring1)

/-- The actual normalized map begins at its original retained grid occurrence. -/
theorem map_zero (step : Rational) (parts index : Nat) :
    map step parts index 0 = (index : Rational) / (parts : Rational) := by
  dsimp only [map, progress]
  rewrite [Fraction.Field.mul_zero_direct, Fraction.Field.zero_div_direct,
    show (index : Rational) + 0 = (index : Rational) by ring1]
  rfl

/-- The actual normalized map ends at the next retained grid occurrence. -/
theorem map_one (step : Rational) (parts index : Nat) :
    map step parts index 1 = ((index + 1 : Nat) : Rational) / (parts : Rational) := by
  have positive := (by decide : (0 : Rational) < 1).trans_le (anchorFactor_lower step index)
  have same : denominator step index 1 = anchorFactor step index := by dsimp only [denominator]; ring1
  have self : anchorFactor step index / anchorFactor step index = 1 :=
    Fraction.Field.mul_inv_cancel _ positive.ne'
  dsimp only [map, progress]
  rewrite [same, Fraction.Field.mul_one_direct, self,
    Fraction.Cast.natCast_add_direct, show ((1 : Nat) : Rational) = 1 by decide]
  rfl

/-- A genuinely bounded original window maps every source point into the same whole unit interval. -/
theorem map_inside (step : Rational) {parts index : Nat} (bounded : index < parts) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    0 ≤ map step parts index time ∧ map step parts index time ≤ 1 := by
  have positive := Fraction.Cast.Order.natCast_pos_direct (Nat.zero_lt_of_lt bounded)
  have contained := progress_inside step index time lower upper
  have indexLower := Fraction.Cast.Order.natCast_le_direct (m := 0) (n := index) (Nat.zero_le index)
  constructor
  · exact Field.div_nonneg_direct (Arithmetic.add_le_add_direct indexLower contained.1) positive.le
  · apply (Field.div_le_iff_pos positive).mpr
    have later := Fraction.Cast.Order.natCast_le_direct (m := index + 1) (n := parts) (Nat.succ_le_of_lt bounded)
    rewrite [Fraction.Cast.natCast_add_direct, show ((1 : Nat) : Rational) = 1 by decide] at later
    exact ((Arithmetic.add_le_add_direct (Basic.le_refl (index : Rational)) contained.2).trans later).trans_eq
      (Fraction.Field.one_mul _).symm

/-- Multiplying the actual quotient by its original denominator retains its exact numerator. -/
private theorem map_cancel (step : Rational) {parts : Nat} (positive : 0 < parts) (index : Nat)
    (time : Rational) (nonzero : denominator step index time ≠ 0) :
    map step parts index time * ((parts : Rational) * denominator step index time) =
      (index : Rational) * denominator step index time + anchorFactor step index * time := by
  have first := Fraction.Field.div_mul_cancel_of_ne
    ((index : Rational) + progress step index time) (parts : Rational)
    (Fraction.Cast.Order.natCast_pos_direct positive).ne'
  have second := Fraction.Field.div_mul_cancel_of_ne (anchorFactor step index * time)
    (denominator step index time) nonzero
  calc
    _ = (map step parts index time * (parts : Rational)) * denominator step index time := by ring1
    _ = ((index : Rational) + progress step index time) * denominator step index time :=
      congrArg (fun value => value * denominator step index time) first
    _ = (index : Rational) * denominator step index time +
        progress step index time * denominator step index time := by ring1
    _ = _ := congrArg (fun value => (index : Rational) * denominator step index time + value) second

/-- The exact derivative numerator retains the original count denominator. -/
private theorem tangentFactor_cancel (step : Rational) {parts : Nat} (positive : 0 < parts) (index : Nat) :
    tangentFactor step parts index * (parts : Rational) = anchorFactor step index * totalFactor step index :=
  Fraction.Field.div_mul_cancel_of_ne _ _ (Fraction.Cast.Order.natCast_pos_direct positive).ne'

/-- The normalized original quotient has its exact secant on any two admitted unit points. -/
theorem difference (step : Rational) {parts : Nat} (positive : 0 < parts) (index : Nat) (first second : Rational)
    (firstNonzero : denominator step index first ≠ 0) (secondNonzero : denominator step index second ≠ 0) :
    map step parts index first - map step parts index second =
      (tangentFactor step parts index / (denominator step index first * denominator step index second)) *
        (first - second) := by
  have product := Fraction.Field.mul_ne_zero_direct firstNonzero secondNonzero
  have countNonzero := (Fraction.Cast.Order.natCast_pos_direct positive).ne'
  apply Fraction.Field.mul_right_cancel_of_ne (Fraction.Field.mul_ne_zero_direct countNonzero product)
  have before := map_cancel step positive index first firstNonzero
  have after := map_cancel step positive index second secondNonzero
  have quotient := Fraction.Field.div_mul_cancel_of_ne (tangentFactor step parts index)
    (denominator step index first * denominator step index second) product
  calc
    _ = (map step parts index first * ((parts : Rational) * denominator step index first)) *
        denominator step index second -
      (map step parts index second * ((parts : Rational) * denominator step index second)) *
        denominator step index first := by ring1
    _ = ((index : Rational) * denominator step index first + anchorFactor step index * first) *
        denominator step index second -
      ((index : Rational) * denominator step index second + anchorFactor step index * second) *
        denominator step index first := by rewrite [before, after]; rfl
    _ = anchorFactor step index * totalFactor step index * (first - second) := by
      dsimp only [denominator, totalFactor]
      ring1
    _ = (tangentFactor step parts index * (parts : Rational)) * (first - second) :=
      congrArg (fun value => value * (first - second)) (tangentFactor_cancel step positive index).symm
    _ = ((tangentFactor step parts index /
        (denominator step index first * denominator step index second)) *
          (denominator step index first * denominator step index second)) *
            (parts : Rational) * (first - second) :=
      congrArg (fun value => value * (parts : Rational) * (first - second)) quotient.symm
    _ = _ := by ring1

/-- The same normalized quotient has its exact second-order remainder. -/
theorem remainder (step : Rational) {parts : Nat} (positive : 0 < parts) (index : Nat) (first second : Rational)
    (firstNonzero : denominator step index first ≠ 0) (secondNonzero : denominator step index second ≠ 0) :
    map step parts index first - map step parts index second - tangent step parts index second * (first - second) =
      (tangentFactor step parts index * variation step index /
        (denominator step index first * denominator step index second ^ 2)) * (first - second) ^ 2 := by
  have square := Fraction.Field.pow_ne_zero_direct _ secondNonzero 2
  have product := Fraction.Field.mul_ne_zero_direct firstNonzero square
  rewrite [difference step positive index first second firstNonzero secondNonzero]
  apply Fraction.Field.mul_right_cancel_of_ne product
  have firstCancel := Fraction.Field.div_mul_cancel_of_ne (tangentFactor step parts index)
    (denominator step index first * denominator step index second)
    (Fraction.Field.mul_ne_zero_direct firstNonzero secondNonzero)
  have secondCancel := Fraction.Field.div_mul_cancel_of_ne (tangentFactor step parts index)
    (denominator step index second ^ 2) square
  have thirdCancel := Fraction.Field.div_mul_cancel_of_ne (tangentFactor step parts index * variation step index)
    (denominator step index first * denominator step index second ^ 2) product
  calc
    _ = ((tangentFactor step parts index /
        (denominator step index first * denominator step index second)) *
          (denominator step index first * denominator step index second)) *
            denominator step index second * (first - second) -
      ((tangentFactor step parts index / denominator step index second ^ 2) *
        denominator step index second ^ 2) * denominator step index first * (first - second) := by
      dsimp only [tangent]
      ring1
    _ = tangentFactor step parts index * denominator step index second * (first - second) -
        tangentFactor step parts index * denominator step index first * (first - second) := by
      rewrite [firstCancel, secondCancel]
      rfl
    _ = (tangentFactor step parts index * variation step index) * (first - second) ^ 2 := by
      dsimp only [denominator]
      ring1
    _ = ((tangentFactor step parts index * variation step index /
        (denominator step index first * denominator step index second ^ 2)) *
          (denominator step index first * denominator step index second ^ 2)) * (first - second) ^ 2 :=
      congrArg (fun value => value * (first - second) ^ 2) thirdCancel.symm
    _ = _ := by ring1

/-- Dividing by an actual denominator with floor one decreases the squared original numerator. -/
private theorem quotient_square_le (numerator divisor : Rational) (floor : 1 ≤ divisor) :
    (numerator / divisor) ^ 2 ≤ numerator ^ 2 := by
  have positive : 0 < divisor := (by decide : (0 : Rational) < 1).trans_le floor
  have square : 1 ≤ divisor ^ 2 :=
    (Arithmetic.mul_le_mul_direct floor floor (by decide) positive.le).trans_eq (by ring1)
  have result := Field.divide_le_self (Arithmetic.sq_nonneg_direct numerator) square
  rewrite [Fraction.Field.div_eq_mul_inv_direct] at result ⊢
  rewrite [show (numerator * divisor⁻¹) ^ 2 = numerator ^ 2 * (divisor ^ 2)⁻¹ by
    rewrite [Fraction.Field.inv_pow_direct]
    ring1]
  exact result

/-- The genuine normalized quotient derivative has a whole-cell squared bound from its retained numerator. -/
theorem tangent_bound (step : Rational) (parts index : Nat) (time : Rational) (upper : time ≤ 1) :
    tangent step parts index time ^ 2 ≤ tangentFactor step parts index ^ 2 := by
  have floor := denominator_lower step index time upper
  have squared : 1 ≤ denominator step index time ^ 2 :=
    (Arithmetic.mul_le_mul_direct floor floor (by decide)
      ((by decide : (0 : Rational) ≤ 1).trans floor)).trans_eq (by ring1)
  exact quotient_square_le _ _ squared

/-- The actual finite secant bound uses the same normalized quotient numerator. -/
theorem displacement_bound (step : Rational) {parts : Nat} (positive : 0 < parts) (index : Nat)
    (first second : Rational) (firstUpper : first ≤ 1) (secondUpper : second ≤ 1) :
    (map step parts index first - map step parts index second) ^ 2 ≤
      tangentFactor step parts index ^ 2 * (first - second) ^ 2 := by
  rewrite [difference step positive index first second (denominator_pos step index first firstUpper).ne'
    (denominator_pos step index second secondUpper).ne']
  have floor : 1 ≤ denominator step index first * denominator step index second :=
    (Arithmetic.mul_le_mul_direct (denominator_lower step index first firstUpper)
      (denominator_lower step index second secondUpper) (by decide)
      (denominator_pos step index first firstUpper).le).trans_eq (by ring1)
  exact (show (_ * (first - second)) ^ 2 = _ ^ 2 * (first - second) ^ 2 by ring1).trans_le
    (Arithmetic.mul_le_mul_of_nonneg_right_direct (quotient_square_le _ _ floor) (Arithmetic.sq_nonneg_direct _))

/-- The true quadratic quotient remainder has its actual finite fourth-order bound. -/
theorem remainder_bound (step : Rational) {parts : Nat} (positive : 0 < parts) (index : Nat)
    (first second : Rational) (firstUpper : first ≤ 1) (secondUpper : second ≤ 1) :
    (map step parts index first - map step parts index second -
      tangent step parts index second * (first - second)) ^ 2 ≤
        (tangentFactor step parts index * variation step index) ^ 2 * (first - second) ^ 4 := by
  rewrite [remainder step positive index first second (denominator_pos step index first firstUpper).ne'
    (denominator_pos step index second secondUpper).ne']
  have lastFloor := denominator_lower step index second secondUpper
  have squared : 1 ≤ denominator step index second ^ 2 :=
    (Arithmetic.mul_le_mul_direct lastFloor lastFloor (by decide)
      (denominator_pos step index second secondUpper).le).trans_eq (by ring1)
  have floor : 1 ≤ denominator step index first * denominator step index second ^ 2 :=
    (Arithmetic.mul_le_mul_direct (denominator_lower step index first firstUpper) squared (by decide)
      (denominator_pos step index first firstUpper).le).trans_eq (by ring1)
  exact (show (_ * (first - second) ^ 2) ^ 2 = _ ^ 2 * (first - second) ^ 4 by ring1).trans_le
    (Arithmetic.mul_le_mul_of_nonneg_right_direct (quotient_square_le _ _ floor)
      ((Arithmetic.sq_nonneg_direct ((first - second) ^ 2)).trans_eq (by ring1)))

/-- The actual restoring denominator is the normalized denominator divided by its original total factor. -/
theorem restoring_denominator (step : Rational) (index : Nat) (time : Rational) :
    1 - parameter step index * (time * increment step index) =
      denominator step index time / totalFactor step index := by
  have nonzero : totalFactor step index ≠ 0 := (totalFactor_eq step index).trans_ne
    (Segment.denominator_pos step index).ne'
  apply Fraction.Field.mul_right_cancel_of_ne nonzero
  have cancel := Fraction.Field.div_mul_cancel_of_ne step (totalFactor step index) nonzero
  dsimp only [increment]
  rewrite [← totalFactor_eq]
  change (1 - parameter step index * (time * (step / totalFactor step index))) * totalFactor step index = _
  rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ nonzero]
  calc
    _ = totalFactor step index - parameter step index * time *
      ((step / totalFactor step index) * totalFactor step index) := by ring1
    _ = totalFactor step index - parameter step index * time * step :=
      congrArg (fun value => totalFactor step index - parameter step index * time * value) cancel
    _ = _ := by dsimp only [totalFactor, denominator, parameter, anchorFactor, variation]; ring1

/-- Whole-segment normalization reads the same original restored physical parameter, including a zero step. -/
theorem physical_map (step : Rational) {parts : Nat} (positive : 0 < parts) (index : Nat)
    (time : Rational) (_lower : 0 ≤ time) (upper : time ≤ 1) :
    ((parts : Rational) * step) * map step parts index time =
      (parameter step index + time * increment step index) /
        (1 - parameter step index * (time * increment step index)) := by
  have totalNonzero : totalFactor step index ≠ 0 := (totalFactor_eq step index).trans_ne
    (Segment.denominator_pos step index).ne'
  have floor := (denominator_pos step index time upper).ne'
  have guard := (Segment.restore_denominator_pos step index time _lower upper).ne'
  have actual := map_cancel step positive index time floor
  have relative := Fraction.Field.div_mul_cancel_of_ne step (totalFactor step index) totalNonzero
  apply Fraction.Field.mul_right_cancel_of_ne floor
  have restored : ((parameter step index + time * increment step index) /
      (1 - parameter step index * (time * increment step index))) * denominator step index time =
        parameter step index * totalFactor step index + time * step := by
    have first := Fraction.Field.div_mul_cancel_of_ne
      (parameter step index + time * increment step index)
      (1 - parameter step index * (time * increment step index)) guard
    have den : denominator step index time =
        (1 - parameter step index * (time * increment step index)) * totalFactor step index :=
      ((congrArg (fun value => value * totalFactor step index) (restoring_denominator step index time)).trans
        (Fraction.Field.div_mul_cancel_of_ne _ _ totalNonzero)).symm
    rewrite [den]
    calc
      _ = (((parameter step index + time * increment step index) /
          (1 - parameter step index * (time * increment step index))) *
            (1 - parameter step index * (time * increment step index))) * totalFactor step index := by ring1
      _ = (parameter step index + time * increment step index) * totalFactor step index :=
        congrArg (fun value => value * totalFactor step index) first
      _ = parameter step index * totalFactor step index + time *
          ((step / totalFactor step index) * totalFactor step index) := by
        dsimp only [increment]
        rewrite [← totalFactor_eq]
        ring1
      _ = _ := congrArg (fun value => parameter step index * totalFactor step index + time * value) relative
  rewrite [restored]
  calc
    _ = step * (map step parts index time * ((parts : Rational) * denominator step index time)) := by ring1
    _ = step * ((index : Rational) * denominator step index time + anchorFactor step index * time) :=
      congrArg (fun value => step * value) actual
    _ = _ := by dsimp only [parameter, denominator, anchorFactor, totalFactor, variation]; ring1

/-- Whole-segment normalization retains the actual restoring derivative and its original signed relative factor. -/
theorem physical_tangent (step : Rational) {parts : Nat} (positive : 0 < parts) (index : Nat)
    (time : Rational) (_lower : 0 ≤ time) (upper : time ≤ 1) :
    ((parts : Rational) * step) * tangent step parts index time =
      increment step index * ((1 + (parameter step index) ^ 2) /
        (1 - parameter step index * (time * increment step index)) ^ 2) := by
  have totalNonzero : totalFactor step index ≠ 0 := (totalFactor_eq step index).trans_ne
    (Segment.denominator_pos step index).ne'
  have floor := (denominator_pos step index time upper).ne'
  have guard := (Segment.restore_denominator_pos step index time _lower upper).ne'
  have denSquare := Fraction.Field.pow_ne_zero_direct _ floor 2
  have restoringSquare := Fraction.Field.pow_ne_zero_direct _ guard 2
  have denominatorIdentity : (1 - parameter step index * (time * increment step index)) ^ 2 *
      totalFactor step index ^ 2 = denominator step index time ^ 2 := by
    have actual := Fraction.Field.div_mul_cancel_of_ne (denominator step index time)
      (totalFactor step index) totalNonzero
    rewrite [← restoring_denominator] at actual
    exact (show _ = ((1 - parameter step index * (time * increment step index)) *
      totalFactor step index) ^ 2 by ring1).trans (congrArg (fun value => value ^ 2) actual)
  have relative := Fraction.Field.div_mul_cancel_of_ne step (totalFactor step index) totalNonzero
  have factor := tangentFactor_cancel step positive index
  have restored := Fraction.Field.div_mul_cancel_of_ne (1 + (parameter step index) ^ 2)
    ((1 - parameter step index * (time * increment step index)) ^ 2) restoringSquare
  have numeric : denominator step index time ^ 2 =
      (1 - parameter step index * (time * increment step index)) ^ 2 * totalFactor step index ^ 2 :=
    denominatorIdentity.symm
  apply Fraction.Field.mul_right_cancel_of_ne denSquare
  have tangentCancel := Fraction.Field.div_mul_cancel_of_ne (tangentFactor step parts index)
    (denominator step index time ^ 2) denSquare
  change ((parts : Rational) * step) *
    (tangentFactor step parts index / denominator step index time ^ 2) * _ = _
  calc
    _ = step * (tangentFactor step parts index * (parts : Rational)) := by
      rewrite [show ((parts : Rational) * step) *
          (tangentFactor step parts index / denominator step index time ^ 2) * denominator step index time ^ 2 =
        ((parts : Rational) * step) *
          ((tangentFactor step parts index / denominator step index time ^ 2) * denominator step index time ^ 2)
        by ring1, tangentCancel]
      ring1
    _ = step * (anchorFactor step index * totalFactor step index) := congrArg (fun value => step * value) factor
    _ = ((step / totalFactor step index) * totalFactor step index) *
        ((1 + (parameter step index) ^ 2) * totalFactor step index) := by
      rewrite [relative]
      dsimp only [anchorFactor, parameter]
      ring1
    _ = (step / totalFactor step index) *
        (((1 + (parameter step index) ^ 2) /
          (1 - parameter step index * (time * increment step index)) ^ 2) *
            (1 - parameter step index * (time * increment step index)) ^ 2) *
              totalFactor step index ^ 2 := by rewrite [restored]; ring1
    _ = _ := by
      rewrite [numeric]
      dsimp only [increment]
      rewrite [← totalFactor_eq]
      ring1

end Purelib.RationalFunctions.Curve.Canonical.Circle.Logarithm.Segment.Parameter
