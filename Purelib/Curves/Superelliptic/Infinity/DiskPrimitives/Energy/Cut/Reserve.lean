module

public import Purelib.Data.Rat.Fraction.Order.Basic
public import Purelib.Data.Rat.Fraction.Field
public import Purelib.Algebra.FiniteSum.Fin
import Purelib.Algebra.FiniteSum.Fin.Rational
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # The original ordinary floor pays four closed-surface energy charges -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation

open Purelib.Algebra.FiniteSum.Fin (sumFin)
open Purelib.Algebra.FiniteSum.Fin.Rational (sum_constant)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Fraction.Cast.Order (natCast_le_direct)
open Purelib.Data.Rat.Fraction.Field (div_mul_cancel_of_ne div_eq_mul_inv_direct)

/-- The allowance for one of the four closed-surface energy charges. -/
@[expose] public def closedEnergyReserve (ordinaryFloor : Rational) : Rational :=
  ordinaryFloor / 8

/-- Each reserve is positive under the original positive ordinary floor. -/
public theorem closedEnergyReserve_positive {ordinaryFloor : Rational} (positive : 0 < ordinaryFloor) :
    0 < closedEnergyReserve ordinaryFloor :=
  Field.div_pos_direct positive (by decide)

/-- The original branch rows share the cap reserve with one spare share. -/
@[expose] public def branchEnergyReserve (ordinaryFloor : Rational) (count : Nat) (_branch : Fin count) : Rational :=
  closedEnergyReserve ordinaryFloor / ((count : Rational) + 1)

/-- The finite branch count with one spare share is positive. -/
private theorem branchCount_positive (count : Nat) : 0 < (count : Rational) + 1 :=
  Arithmetic.add_pos_of_nonneg_of_pos_direct (natCast_le_direct (Nat.zero_le count)) (by decide)

/-- Each original branch receives a positive native loss request. -/
public theorem branchEnergyReserve_positive {ordinaryFloor : Rational} (positive : 0 < ordinaryFloor)
    (count : Nat) (branch : Fin count) : 0 < branchEnergyReserve ordinaryFloor count branch :=
  Field.div_pos_direct (closedEnergyReserve_positive positive) (branchCount_positive count)

/-- The entire original branch family uses strictly less than one closed-surface charge. -/
public theorem branchEnergyReserve_sum_lt {ordinaryFloor : Rational} (positive : 0 < ordinaryFloor) (count : Nat) :
    sumFin (branchEnergyReserve ordinaryFloor count) < closedEnergyReserve ordinaryFloor := by
  let reserve := closedEnergyReserve ordinaryFloor
  let countPlusOne := (count : Rational) + 1
  let share := reserve / countPlusOne
  have countPositive := branchCount_positive count
  have sharePositive := Field.div_pos_direct (closedEnergyReserve_positive positive) countPositive
  have increase : (count : Rational) < countPlusOne := by
    have step := Arithmetic.add_lt_add_left_direct (by decide : (0 : Rational) < 1) (count : Rational)
    exact (_root_.add_zero _).symm.trans_lt step
  calc
    sumFin (branchEnergyReserve ordinaryFloor count) = (count : Rational) * share := by
      unfold branchEnergyReserve
      change (sumFin (fun _ : Fin count => share)) = (count : Rational) * share
      exact sum_constant count share
    _ < countPlusOne * share := Arithmetic.mul_lt_mul_of_pos_right_direct increase sharePositive
    _ = reserve := (Purelib.Data.Rat.Fraction.Field.mul_comm _ _).trans
      (div_mul_cancel_of_ne _ _ countPositive.ne')

/-- The actual cap and disk losses and the two cut allowances retain at least half of the ordinary floor. -/
public theorem closedEnergyReserve_half_le {ordinaryFloor cap disk : Rational}
    (caps : cap ≤ closedEnergyReserve ordinaryFloor) (disks : disk ≤ closedEnergyReserve ordinaryFloor) :
    ordinaryFloor / 2 ≤
      ordinaryFloor - cap - disk - closedEnergyReserve ordinaryFloor - closedEnergyReserve ordinaryFloor := by
  let share := closedEnergyReserve ordinaryFloor
  have reads : share * 8 = ordinaryFloor := div_mul_cancel_of_ne _ _ (by decide)
  have half : ordinaryFloor / 2 = 4 * share := by
    have scale : ordinaryFloor = (4 * share) * 2 := reads.symm.trans (by ring1)
    have commute : ((4 * share) * 2) / 2 = ((4 * share) / 2) * 2 := by
      rw [div_eq_mul_inv_direct, div_eq_mul_inv_direct]
      ring1
    exact (congrArg (fun value : Rational => value / 2) scale).trans
      (commute.trans (div_mul_cancel_of_ne _ _ (by decide)))
  have margin : ordinaryFloor / 2 = ordinaryFloor - share - share - share - share := by
    calc
      ordinaryFloor / 2 = 4 * share := half
      _ = share * 8 - share - share - share - share := by ring1
      _ = ordinaryFloor - share - share - share - share :=
        congrArg (fun value : Rational => value - share - share - share - share) reads
  have capBound : ordinaryFloor - share ≤ ordinaryFloor - cap :=
    Arithmetic.sub_le_sub_left_direct caps ordinaryFloor
  have both : ordinaryFloor - share - share ≤ ordinaryFloor - cap - disk :=
    (Arithmetic.sub_le_sub_right_direct capBound share).trans
      (Arithmetic.sub_le_sub_left_direct disks (ordinaryFloor - cap))
  exact margin.trans_le (Arithmetic.sub_le_sub_right_direct (Arithmetic.sub_le_sub_right_direct both share) share)

end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
