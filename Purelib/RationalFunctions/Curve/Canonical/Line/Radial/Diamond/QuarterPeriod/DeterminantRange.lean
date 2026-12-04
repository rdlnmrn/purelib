module

public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod.Quadrature
import Purelib.Data.List.Rat.Linear
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Field
public import Purelib.Data.Rat.Interval.Arithmetic.Width
import Purelib.Tactic.Ring

/-! # The original rational density on a positive determinant interval -/

namespace Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod.Quadrature

open Purelib.Data.List.Rat.Linear (sum_le)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs (abs_of_nonnegative abs_sub_comm_direct)
open Interval (Bounds)
open Purelib.Integration.Partition renaming Interval → ClockCell

/-- The original positive period density is monotone in the determinant at the same grid. -/
public theorem density_mono (grid : Quadrature) {first last : Rational} (positive : 0 < first)
    (earlier : first ≤ last) : grid.density first ≤ grid.density last := by
  rw [grid.density_eq_tagged, grid.density_eq_tagged]
  unfold ClockCell.taggedReading
  apply sum_le
  intro interval member
  have firstNorm := norm_pos positive interval.start
  have lastNorm := norm_pos (positive.trans_le earlier) interval.start
  have comparison : densityKernel first interval.start ≤ densityKernel last interval.start := by
    let time := interval.start
    change first / norm first time ≤ last / norm last time
    apply Field.div_le_div_of_cross firstNorm lastNorm
    apply Arithmetic.le_of_sub_nonneg_direct
    rw [show last * norm first time - first * norm last time = (last - first) * (1 - time) ^ 2 by
      unfold norm
      ring1]
    exact Arithmetic.mul_nonneg_direct (Arithmetic.sub_nonneg_direct earlier) (Arithmetic.sq_nonneg_direct _)
  exact Arithmetic.mul_le_mul_of_nonneg_left_direct comparison
    (Arithmetic.sub_nonneg_direct (grid.ordered interval member))

/-- The unweighted reading decreases when the same positive determinant increases. -/
public theorem read_antitone (grid : Quadrature) {first last : Rational} (positive : 0 < first)
    (ordered : first ≤ last) : grid.read last ≤ grid.read first := by
  unfold read ClockCell.taggedReading
  apply sum_le
  intro cell member
  have norms : norm first cell.start ≤ norm last cell.start := by
    unfold norm
    exact Arithmetic.add_le_add_direct (Basic.le_refl _)
      (Arithmetic.mul_le_mul_of_nonneg_right_direct ordered (Arithmetic.sq_nonneg_direct _))
  have inverse : kernel last cell.start ≤ kernel first cell.start := by
    unfold kernel
    exact Field.inv_le_inv_of_pos_direct (norm_pos positive cell.start) norms
  exact Arithmetic.mul_le_mul_of_nonneg_left_direct inverse
    (Arithmetic.sub_nonneg_direct (grid.ordered cell member))

/-- At ordered positive determinants the density difference pays only one actual unweighted reading. -/
private theorem density_sub_le_of_le (grid : Quadrature) {first last : Rational} (positive : 0 < first)
    (ordered : first ≤ last) :
    grid.density last - grid.density first ≤ (last - first) * grid.read last := by
  have bound := Arithmetic.mul_le_mul_of_nonneg_left_direct (grid.read_antitone positive ordered) positive.le
  have difference := Arithmetic.sub_le_sub_left_direct bound (last * grid.read last)
  unfold density
  exact difference.trans_eq (by ring1)

/-- The density secant uses the evaluated reading at the larger actual determinant.

The comparison is uniform over all the original tags of this fixed
grid, including the degenerate auxiliary endpoints. No common inverse
power of a smaller determinant is used.
-/
public theorem density_abs_sub_le_read (grid : Quadrature) {first last : Rational}
    (firstPositive : 0 < first) (lastPositive : 0 < last) :
    Fraction.abs (grid.density last - grid.density first) ≤
      Fraction.abs (last - first) * grid.read (max first last) := by
  rcases Basic.le_total first last with ordered | ordered
  · rw [Basic.max_eq_right ordered, abs_of_nonnegative (Arithmetic.sub_nonneg_direct ordered),
      abs_of_nonnegative (Arithmetic.sub_nonneg_direct (grid.density_mono firstPositive ordered))]
    exact grid.density_sub_le_of_le firstPositive ordered
  · rw [Basic.max_eq_left ordered, abs_sub_comm_direct last first,
      abs_sub_comm_direct (grid.density last) (grid.density first),
      abs_of_nonnegative (Arithmetic.sub_nonneg_direct ordered),
      abs_of_nonnegative (Arithmetic.sub_nonneg_direct (grid.density_mono lastPositive ordered))]
    exact grid.density_sub_le_of_le lastPositive ordered

/-- Both density bounds use the same period quadrature at the original determinant endpoints. -/
@[expose] public def determinantDensityRange (grid : Quadrature) (determinant : Bounds)
    (positive : 0 < determinant.lower) : Bounds :=
  ⟨grid.density determinant.lower, grid.density determinant.upper, grid.density_mono positive determinant.valid⟩

/-- The actual density of a contained determinant lies in its own retained endpoint interval. -/
public theorem determinantDensityRange_contains (grid : Quadrature) (determinant : Bounds)
    (positive : 0 < determinant.lower) {value : Rational} (inside : determinant.Contains value) :
    (grid.determinantDensityRange determinant positive).Contains (grid.density value) :=
  ⟨grid.density_mono positive inside.1, grid.density_mono (positive.trans_le inside.1) inside.2⟩

/-- The actual density interval is at most four times as wide as the original determinant interval. -/
public theorem determinantDensityRange_width_le (grid : Quadrature) (determinant : Bounds)
    (unitFloor : 1 ≤ determinant.lower) :
    (grid.determinantDensityRange determinant ((by decide +kernel : (0 : Rational) < 1).trans_le unitFloor)).width ≤
      4 * determinant.width := by
  have positive : (0 : Rational) < 1 := by decide +kernel
  have bound := grid.density_secant positive le_rfl (unitFloor.trans determinant.valid) unitFloor
  have ordered := grid.density_mono (positive.trans_le unitFloor) determinant.valid
  rw [abs_of_nonnegative (Arithmetic.sub_nonneg_direct ordered),
    abs_of_nonnegative (Arithmetic.sub_nonneg_direct determinant.valid)] at bound
  exact (show ((1 / 2 : Rational)⁻¹) ^ 2 = 4 by decide +kernel) ▸ bound

/-- The original positive endpoint density has magnitude at most twice the determinant magnitude. -/
public theorem determinantDensityRange_magnitude_le (grid : Quadrature) (determinant : Bounds)
    (unitFloor : 1 ≤ determinant.lower) :
    (grid.determinantDensityRange determinant ((by decide +kernel : (0 : Rational) < 1).trans_le unitFloor)).magnitude ≤
      2 * determinant.magnitude := by
  have positive : (0 : Rational) < 1 := by decide +kernel
  have lower := (grid.density_bounds positive le_rfl unitFloor (le_rfl : determinant.lower ≤ determinant.lower)).1
  have upper := (grid.density_bounds positive le_rfl (unitFloor.trans determinant.valid)
    (le_rfl : determinant.upper ≤ determinant.upper)).2
  have signed : -(grid.density determinant.lower) ≤ 0 :=
    (Arithmetic.neg_le_neg_direct lower).trans_eq (by decide +kernel)
  have rhs : 0 ≤ 2 * determinant.magnitude :=
    Arithmetic.mul_nonneg_direct (by decide +kernel) determinant.magnitude_nonneg
  change max (-(grid.density determinant.lower)) (grid.density determinant.upper) ≤ _
  apply Basic.max_le (signed.trans rhs)
  exact (upper.trans_eq (by rw [show ((1 / 2 : Rational)⁻¹) = 2 by decide +kernel]; ring1)).trans
    (Arithmetic.mul_le_mul_of_nonneg_left_direct (Basic.le_max_right _ _) (by decide +kernel))

end Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod.Quadrature
