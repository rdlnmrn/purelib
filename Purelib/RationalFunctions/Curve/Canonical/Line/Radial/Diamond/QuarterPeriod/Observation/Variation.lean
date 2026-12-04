module

public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod.Observation
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # Variation of the unweighted rational quarter reading on its original grid -/

namespace Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod.Quadrature

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Data.Rat.Bounds.Abs (abs_mul_direct abs_of_nonnegative abs_sub_comm_direct)
open Purelib.Integration.Partition renaming Interval → Cell

/-- A positive shared parameter floor bounds the absolute quarter reading. -/
public theorem abs_read_le (grid : Quadrature) {parameter lower : Rational}
    (positive : 0 < lower) (unit : lower ≤ 1) (floor : lower ≤ parameter) :
    Fraction.abs (grid.read parameter) ≤ (lower / 2)⁻¹ := by
  have paid := grid.chain.taggedReading_bounds grid.ordered (kernel parameter) (fun cell _ =>
    ⟨(kernel_pos (positive.trans_le floor) cell.start).le,
      kernel_le positive unit floor cell.start⟩)
  rw [show (1 : Rational) - 0 = 1 by decide +kernel, one_mul, one_mul] at paid
  change 0 ≤ grid.read parameter ∧ grid.read parameter ≤ _ at paid
  rw [abs_of_nonnegative paid.1]
  exact paid.2

/-- The two original reciprocal kernel readings vary by the parameter difference times their two reciprocals. -/
private theorem kernel_parameter_sub {first last time : Rational}
    (firstNonzero : norm first time ≠ 0) (lastNonzero : norm last time ≠ 0) :
    kernel first time - kernel last time =
      ((last - first) * time ^ 2) * (kernel first time * kernel last time) := by
  have firstUnit : norm first time * kernel first time = 1 := Fraction.Field.mul_inv_cancel _ firstNonzero
  have lastUnit : norm last time * kernel last time = 1 := Fraction.Field.mul_inv_cancel _ lastNonzero
  calc
    _ = kernel first time * (norm last time * kernel last time) -
        kernel last time * (norm first time * kernel first time) := by rw [firstUnit, lastUnit, mul_one, mul_one]
    _ = (norm last time - norm first time) * (kernel first time * kernel last time) := by ring1
    _ = _ := by
      rw [show norm last time - norm first time = (last - first) * time ^ 2 by unfold norm; ring1]

/-- Two unweighted quarter readings on the same retained tags have a uniform parameter secant bound. -/
public theorem read_secant (grid : Quadrature) {first last lower : Rational}
    (positive : 0 < lower) (unit : lower ≤ 1) (firstFloor : lower ≤ first) (lastFloor : lower ≤ last) :
    Fraction.abs (grid.read first - grid.read last) ≤
      ((lower / 2)⁻¹) ^ 2 * Fraction.abs (first - last) := by
  let reciprocal := (lower / 2)⁻¹
  have reciprocalPositive : 0 < reciprocal := Field.inv_pos_direct (Field.div_pos_direct positive (by decide +kernel))
  have atTag (cell : Cell) (belongs : cell ∈ grid.cells) :
      Fraction.abs (kernel first cell.start - kernel last cell.start) ≤
        reciprocal ^ 2 * Fraction.abs (first - last) := by
    let time := cell.start
    have inside := (grid.contained belongs).1
    have firstPositive := positive.trans_le firstFloor
    have lastPositive := positive.trans_le lastFloor
    have firstInverse := kernel_pos firstPositive time
    have lastInverse := kernel_pos lastPositive time
    have timeBound := (Arithmetic.pow_le_pow_direct inside.1 inside.2 2).trans_eq
      (show (1 : Rational) ^ 2 = 1 by decide +kernel)
    have factors :=
      Arithmetic.mul_le_mul_direct (kernel_le positive unit firstFloor time)
        (kernel_le positive unit lastFloor time) lastInverse.le reciprocalPositive.le
    rw [kernel_parameter_sub (norm_pos firstPositive time).ne' (norm_pos lastPositive time).ne',
      abs_mul_direct, abs_mul_direct, abs_sub_comm_direct last first,
      abs_of_nonnegative (Arithmetic.sq_nonneg_direct _),
      abs_of_nonnegative (Arithmetic.mul_nonneg_direct firstInverse.le lastInverse.le)]
    calc
      _ ≤ (Fraction.abs (first - last) * 1) * (reciprocal * reciprocal) :=
        Arithmetic.mul_le_mul_direct
          (Arithmetic.mul_le_mul_of_nonneg_left_direct timeBound (Arithmetic.abs_nonneg_direct _)) factors
          (Arithmetic.mul_nonneg_direct firstInverse.le lastInverse.le)
          (Arithmetic.mul_nonneg_direct (Arithmetic.abs_nonneg_direct _) (by decide +kernel))
      _ = _ := by ring1
  have paid := grid.chain.weightedReading_sub_le grid.ordered (fun cell => kernel first cell.start)
    (fun cell => kernel last cell.start) atTag
  rw [show (1 : Rational) - 0 = 1 by decide +kernel, one_mul] at paid
  exact paid

end Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod.Quadrature
