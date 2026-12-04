module

public import Purelib.Geometry.Surfaces.Implicit.Graph.Connection.Chord.Period
-- Read the literal first coefficient and the same exact weighted endpoint fold.
import Purelib.Geometry.Surfaces.Implicit.Graph.Connection.Slope
import Purelib.Geometry.Surfaces.Implicit.Graph.Connection.Chord
import Purelib.Data.Vector.Basic
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.Tactic.Ring

/-! # A short endpoint connector bound from the original first-axis slope tags -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph.FirstAxisConnection

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs (abs_add_le_direct abs_mul_direct abs_of_nonnegative)
open Purelib.Data.Vector.Basic (vectorOfFn_apply)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (environment environment_one)
open Purelib.Integration.Partition renaming Interval → ClockCell
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

/-- The nonzero first coefficient is bounded by the second slope times the universal reciprocal floor. -/
private theorem abs_firstCoefficient_le (time : Rational) (point : Point Rational) :
    Fraction.abs (((slice time).get 0).eval point.environment) ≤ 2 * Fraction.abs point.y := by
  let coefficient := (slice time).get 0
  let denominator := coefficient.denominator.eval point.environment
  have numerator : coefficient.numerator.eval point.environment = point.y := by
    unfold coefficient slice
    rw [vectorOfFn_apply, ite_eq_left (rfl : (0 : Fin 2) = 0)]
    change ((Sparse.atom (arity := 2) 1).mul (Sparse.constant 1)).eval point.environment = _
    rw [Sparse.eval_mul, Sparse.eval_atom, Sparse.eval_constant, environment_one, Fraction.Field.mul_one_direct]
  have halfPositive : (0 : Rational) < 1 / 2 := by decide +kernel
  have floor := slice_denominator_floor time point 0
  have inverseNonnegative := (Field.inv_pos_direct (halfPositive.trans_le floor)).le
  have inverseBound : denominator⁻¹ ≤ 2 :=
    (Field.inv_le_inv_of_pos_direct halfPositive floor).trans_eq (by decide +kernel)
  change Fraction.abs (coefficient.numerator.eval point.environment / denominator) ≤ _
  rw [numerator, Fraction.Field.div_eq_mul_inv_direct, abs_mul_direct, abs_of_nonnegative inverseNonnegative]
  exact (Arithmetic.mul_le_mul_of_nonneg_left_direct inverseBound (Arithmetic.abs_nonneg_direct point.y)).trans_eq
    (Fraction.Field.mul_comm _ _)

/-- At every original auxiliary tag a slope connector is bounded by its exact horizontal displacement. -/
public theorem chordSlice_abs_le (time : Rational) (first last : Point Rational) :
    Fraction.abs (chordSlice time first last) ≤
      Fraction.abs (last.x - first.x) * (Fraction.abs first.y + Fraction.abs last.y) := by
  let a := ((slice time).get 0).eval first.environment
  let b := ((slice time).get 0).eval last.environment
  let width := last.x - first.x
  have halfPositive : (0 : Rational) < 2 := by decide +kernel
  have inverseNonnegative := (Field.inv_pos_direct halfPositive).le
  change Fraction.abs (width * ((a + b) / 2)) ≤ _
  rw [Fraction.Field.div_eq_mul_inv_direct, abs_mul_direct, abs_mul_direct, abs_of_nonnegative inverseNonnegative]
  apply Arithmetic.mul_le_mul_of_nonneg_left_direct _ (Arithmetic.abs_nonneg_direct width)
  have numerator := (abs_add_le_direct a b).trans (Arithmetic.add_le_add_direct
    (abs_firstCoefficient_le time first) (abs_firstCoefficient_le time last))
  exact (Arithmetic.mul_le_mul_of_nonneg_right_direct numerator inverseNonnegative).trans_eq (by
    calc
      _ = (Fraction.abs first.y + Fraction.abs last.y) * ((2 : Rational) * (2 : Rational)⁻¹) := by ring1
      _ = _ := by rw [Fraction.Field.mul_inv_cancel _ halfPositive.ne', Fraction.Field.mul_one_direct])

/-- The uniform allowance for one actual directed lifted endpoint connector. -/
@[expose] public def chordPeriodAllowance (grid : Quadrature) (first last : Point Rational) : Rational :=
  Fraction.abs (last.x - first.x) * (Fraction.abs first.y + Fraction.abs last.y) / grid.fullTurnDenominator

/-- A short original chord connector is paid by its slope step and endpoint slope magnitudes.

The auxiliary clock has mass one and positive retained weights. This
bound applies to either orientation and preserves the divisor used by
the original boundary and interior readings.
-/
public theorem chordPeriod_abs_le (grid : Quadrature) (first last : Point Rational) :
    Fraction.abs (chordPeriod grid first last) ≤ chordPeriodAllowance grid first last := by
  let amount := Fraction.abs (last.x - first.x) * (Fraction.abs first.y + Fraction.abs last.y)
  let read time := chordSlice time first last
  let divisor := grid.fullTurnDenominator
  have envelope (cell : ClockCell) (_ : cell ∈ grid.cells) :
      -amount ≤ read cell.start ∧ read cell.start ≤ amount := by
    have bound := chordSlice_abs_le cell.start first last
    have positive : read cell.start ≤ Fraction.abs (read cell.start) := Basic.le_max_left _ _
    have negative : -read cell.start ≤ Fraction.abs (read cell.start) := Basic.le_max_right _ _
    refine ⟨?_, positive.trans bound⟩
    exact (Arithmetic.neg_le_neg_direct (negative.trans bound)).trans_eq
      (show -(-read cell.start) = read cell.start by ring1)
  have interval := grid.chain.taggedReading_bounds grid.ordered read envelope
  rw [show (1 - 0 : Rational) = 1 by decide +kernel, Fraction.Field.one_mul, Fraction.Field.one_mul] at interval
  have negative := Arithmetic.neg_le_neg_direct interval.1
  rw [show -(-amount) = amount by ring1] at negative
  have folded : Fraction.abs (ClockCell.taggedReading grid.cells read) ≤ amount := Basic.max_le interval.2 negative
  have positive : 0 < divisor := (by decide +kernel : (0 : Rational) < 4).trans_le grid.four_le_fullTurnDenominator
  have inverseNonnegative := (Field.inv_pos_direct positive).le
  change Fraction.abs (ClockCell.taggedReading grid.cells read / divisor) ≤ amount / divisor
  simp only [-eq_self, Fraction.Field.div_eq_mul_inv_direct]
  rw [abs_mul_direct, abs_of_nonnegative inverseNonnegative]
  exact Arithmetic.mul_le_mul_of_nonneg_right_direct folded inverseNonnegative

end Purelib.Geometry.Surfaces.Implicit.Graph.FirstAxisConnection
