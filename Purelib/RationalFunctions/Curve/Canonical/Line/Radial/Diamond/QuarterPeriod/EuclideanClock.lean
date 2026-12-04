module

public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod.Quadrature
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Direct time modulus for the Euclidean rational quarter -/

namespace Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs
open Purelib.Integration.Partition renaming Interval → Cell

/-- The Euclidean kernel on the original unit time has a direct rational slope of eight.

The two symmetric quadratic norms differ by the original time
displacement times a factor of magnitude at most two. Each original
reciprocal norm is at most two.
-/
private theorem unitKernel_gap {first last : Rational} (firstInside : span.Contains first)
    (lastInside : span.Contains last) :
    Fraction.abs (kernel 1 first - kernel 1 last) ≤ 8 * Fraction.abs (first - last) := by
  let firstNorm := norm 1 first
  let lastNorm := norm 1 last
  let firstKernel := kernel 1 first
  let lastKernel := kernel 1 last
  have firstPos : 0 < firstNorm := norm_pos (by decide +kernel) first
  have lastPos : 0 < lastNorm := norm_pos (by decide +kernel) last
  have firstNonnegative : 0 ≤ firstKernel := (Field.inv_pos_direct firstPos).le
  have lastNonnegative : 0 ≤ lastKernel := (Field.inv_pos_direct lastPos).le
  have reciprocals (time : Rational) : kernel 1 time ≤ 2 :=
    (kernel_le (by decide +kernel : (0 : Rational) < 1) le_rfl le_rfl time).trans_eq (by decide +kernel)
  have product : firstKernel * lastKernel ≤ 4 :=
    (Arithmetic.mul_le_mul_direct (reciprocals first) (reciprocals last) lastNonnegative
      (by decide +kernel)).trans_eq (by decide +kernel)
  have firstCancels : firstNorm * firstKernel = 1 := Fraction.Field.mul_inv_cancel _ firstPos.ne'
  have lastCancels : lastNorm * lastKernel = 1 := Fraction.Field.mul_inv_cancel _ lastPos.ne'
  have reciprocalDiff : firstKernel - lastKernel = (lastNorm - firstNorm) * (firstKernel * lastKernel) := by
    calc
      _ = (lastNorm * lastKernel) * firstKernel - (firstNorm * firstKernel) * lastKernel := by
        rw [lastCancels, firstCancels, Fraction.Field.one_mul, Fraction.Field.one_mul]
      _ = _ := by ring1
  have normDiff : lastNorm - firstNorm = (last - first) * (2 * (first + last - 1)) := by
    unfold firstNorm lastNorm norm
    ring1
  have sumLow : 0 ≤ first + last :=
    (show (0 : Rational) = 0 + 0 by decide +kernel).trans_le
      (Arithmetic.add_le_add_direct firstInside.1 lastInside.1)
  have sumHigh : first + last ≤ 2 :=
    (Arithmetic.add_le_add_direct firstInside.2 lastInside.2).trans_eq (by decide +kernel)
  have centered : Fraction.abs (first + last - 1) ≤ 1 := by
    change max (first + last - 1) (-(first + last - 1)) ≤ 1
    apply Basic.max_le
    · have top := Arithmetic.add_le_add_direct sumHigh (show (-1 : Rational) ≤ -1 from le_rfl)
      rw [show first + last + -1 = first + last - 1 by ring1, show (2 : Rational) + -1 = 1 by decide +kernel] at top
      exact top
    · have top := Arithmetic.add_le_add_direct (Arithmetic.neg_le_neg_direct sumLow)
        (show (1 : Rational) ≤ 1 from le_rfl)
      rw [show -(first + last) + 1 = -(first + last - 1) by ring1,
        show -(0 : Rational) + 1 = 1 by decide +kernel] at top
      exact top
  change Fraction.abs (firstKernel - lastKernel) ≤ _
  rw [reciprocalDiff, normDiff, abs_mul_direct, abs_mul_direct (last - first), abs_mul_direct 2,
    abs_of_nonnegative (by decide +kernel : (0 : Rational) ≤ 2),
    abs_of_nonnegative (Arithmetic.mul_nonneg_direct firstNonnegative lastNonnegative)]
  have axis := Arithmetic.mul_le_mul_of_nonneg_left_direct centered (by decide +kernel : (0 : Rational) ≤ 2)
  rw [Fraction.Field.mul_one_direct] at axis
  have magnitude := Arithmetic.mul_le_mul_of_nonneg_left_direct axis (Arithmetic.abs_nonneg_direct (last - first))
  calc
    _ ≤ (Fraction.abs (last - first) * 2) * 4 :=
      Arithmetic.mul_le_mul_direct magnitude product
        (Arithmetic.mul_nonneg_direct firstNonnegative lastNonnegative)
        (Arithmetic.mul_nonneg_direct (Arithmetic.abs_nonneg_direct _) (by decide +kernel))
    _ = _ := by rw [abs_sub_comm_direct last first]; ring1

/-- Two independent Euclidean quarter grids compare at eight times their original combined widths. -/
public theorem Quadrature.unitRead_clockGap_le (first last : Quadrature) :
    Fraction.abs (first.read 1 - last.read 1) ≤
      8 * ((1 / 2 : Rational) ^ first.depth + (1 / 2 : Rational) ^ last.depth) := by
  let unit : Cell := ⟨0, 1⟩
  have inside (clock : Quadrature) (cell : Cell) (member : cell ∈ clock.cells) :
      unit.start ≤ cell.start ∧ cell.start ≤ cell.finish ∧ cell.finish ≤ unit.finish :=
    ⟨(clock.contained member).1.1, clock.ordered cell member, (clock.contained member).2.2⟩
  have compared := first.chain.taggedReading_sub_le (region := unit) last.chain (by decide +kernel)
    (inside first) (inside last) (kernel 1) (fun left leftMem right rightMem overlap => by
      have bound := unitKernel_gap (first.contained leftMem).1 (last.contained rightMem).1
      have distance := Cell.abs_sub_start_le (first.ordered left leftMem) (last.ordered right rightMem) overlap
      rw [first.signedLength leftMem, last.signedLength rightMem] at distance
      exact bound.trans (Arithmetic.mul_le_mul_of_nonneg_left_direct distance (by decide +kernel)))
  rw [show unit.signedLength = 1 by decide +kernel, Fraction.Field.one_mul] at compared
  exact compared

end Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod
