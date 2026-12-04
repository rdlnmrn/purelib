module

public import Purelib.Geometry.Surfaces.Implicit.Graph.Connection.Chord.Period
import Purelib.Data.List.Rat.Sum
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Tactic.Ring

/-! # Retagging a directed slope chord at both original endpoints -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph.FirstAxisConnection

open Purelib.Data.List.Rat (sum_sub_le)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs (abs_add_le_direct abs_mul_direct abs_of_nonnegative)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (environment)
open Purelib.Integration.Partition renaming Interval → ClockCell
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

/-- The same first-axis coefficient is evaluated at both pairs of original slope endpoints. -/
private def endpointCoefficient (time : Rational) (point : Point Rational) : Rational :=
  ((slice time).get 0).eval point.environment

/-- The symmetric coefficient mean multiplies the exact directed first-slope width. -/
private def endpointMean (time : Rational) (first last : Point Rational) : Rational :=
  (endpointCoefficient time first + endpointCoefficient time last) / 2

/-- Moving a chord's two endpoint tags incurs both a width fee and a coefficient fee.

The coefficient fee charges the two actual endpoint observations
at the original auxiliary tag. Both contributions vanish when the
two pairs of slope endpoints agree.
-/
public def chordEndpointAllowance (time : Rational) (source target first last : Point Rational) : Rational :=
  let oldWidth := target.x - source.x
  let newWidth := last.x - first.x
  Fraction.abs (oldWidth - newWidth) * Fraction.abs (endpointMean time source target) +
    Fraction.abs newWidth *
      ((Fraction.abs (endpointCoefficient time source - endpointCoefficient time first) +
        Fraction.abs (endpointCoefficient time target - endpointCoefficient time last)) / 2)

/-- The endpoint allowance pays the signed difference at the very same original auxiliary tag. -/
public theorem abs_chordSlice_sub_le_endpoints (time : Rational) (source target first last : Point Rational) :
    Fraction.abs (chordSlice time source target - chordSlice time first last) ≤
      chordEndpointAllowance time source target first last := by
  let oldWidth := target.x - source.x
  let newWidth := last.x - first.x
  let oldMean := endpointMean time source target
  let newMean := endpointMean time first last
  let a := endpointCoefficient time source - endpointCoefficient time first
  let b := endpointCoefficient time target - endpointCoefficient time last
  have split : oldWidth * oldMean - newWidth * newMean =
      (oldWidth - newWidth) * oldMean + newWidth * (oldMean - newMean) := by ring1
  have meanSplit : oldMean - newMean = (a + b) / 2 := by
    unfold oldMean newMean endpointMean a b
    simp only [-eq_self, Fraction.Field.div_eq_mul_inv_direct]
    ring1
  have nonnegative : 0 ≤ (2 : Rational)⁻¹ := (Field.inv_pos_direct (by decide +kernel : (0 : Rational) < 2)).le
  have meanPaid : Fraction.abs (oldMean - newMean) ≤ (Fraction.abs a + Fraction.abs b) / 2 := by
    rw [meanSplit, Fraction.Field.div_eq_mul_inv_direct, abs_mul_direct, abs_of_nonnegative nonnegative]
    exact Arithmetic.mul_le_mul_of_nonneg_right_direct (abs_add_le_direct a b) nonnegative
  rw [chordSlice_read, chordSlice_read]
  change Fraction.abs (oldWidth * oldMean - newWidth * newMean) ≤ _
  rw [split]
  apply (abs_add_le_direct _ _).trans
  rw [abs_mul_direct, abs_mul_direct]
  exact Arithmetic.add_le_add_direct le_rfl
    (Arithmetic.mul_le_mul_of_nonneg_left_direct meanPaid (Arithmetic.abs_nonneg_direct newWidth))

/-- Weight the same endpoint allowances on the original auxiliary quarter-period grid. -/
public def chordEndpointPeriodAllowance (grid : Quadrature) (source target first last : Point Rational) : Rational :=
  ClockCell.taggedReading grid.cells (fun time => chordEndpointAllowance time source target first last) /
    grid.fullTurnDenominator

/-- Comparing two lifted slope chords preserves the original auxiliary grid and full-turn divisor. -/
public theorem abs_chordPeriod_sub_le_endpoints (grid : Quadrature) (source target first last : Point Rational) :
    Fraction.abs (chordPeriod grid source target - chordPeriod grid first last) ≤
      chordEndpointPeriodAllowance grid source target first last := by
  let readOld := fun time => chordSlice time source target
  let readNew := fun time => chordSlice time first last
  let fee := fun time => chordEndpointAllowance time source target first last
  let divisor := grid.fullTurnDenominator
  have comparable : Fraction.abs (ClockCell.taggedReading grid.cells readOld -
      ClockCell.taggedReading grid.cells readNew) ≤ ClockCell.taggedReading grid.cells fee := by
    unfold ClockCell.taggedReading
    apply sum_sub_le
    intro cell kept
    have width : 0 ≤ cell.signedLength := Arithmetic.sub_nonneg_direct (grid.ordered cell kept)
    rw [show cell.signedLength * readOld cell.start - cell.signedLength * readNew cell.start =
      cell.signedLength * (readOld cell.start - readNew cell.start) by ring1,
      abs_mul_direct, abs_of_nonnegative width]
    exact Arithmetic.mul_le_mul_of_nonneg_left_direct
      (abs_chordSlice_sub_le_endpoints cell.start source target first last) width
  have nonnegative : 0 ≤ divisor⁻¹ :=
    (Field.inv_pos_direct ((show (0 : Rational) < 4 by decide +kernel).trans_le grid.four_le_fullTurnDenominator)).le
  rw [chordPeriod_read, chordPeriod_read]
  change Fraction.abs (ClockCell.taggedReading grid.cells readOld / divisor -
    ClockCell.taggedReading grid.cells readNew / divisor) ≤ ClockCell.taggedReading grid.cells fee / divisor
  simp only [-eq_self, Fraction.Field.div_eq_mul_inv_direct, ← sub_mul, abs_mul_direct,
    abs_of_nonnegative nonnegative]
  exact Arithmetic.mul_le_mul_of_nonneg_right_direct comparable nonnegative

end Purelib.Geometry.Surfaces.Implicit.Graph.FirstAxisConnection
