module

public import Purelib.Topology.Chern.Analytic.PrincipalLogarithm
public import Purelib.Approximation.Gaussian.Logarithm.Chart.Slope
import Purelib.Data.Nat.Order
import Purelib.Approximation.Gaussian.Pi.Polygon
import Purelib.Data.Gaussian.Field
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! Finite principal arguments from the polygon axis phase and the two rational Cayley steps. -/

public section
namespace Purelib.Topology.Chern.Analytic.PrincipalLogarithm

open Purelib.Approximation.Gaussian
open Purelib.Data.Gaussian
open Basic (Canonical)
open RationalEmbedding (realPoint)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order

/-- The rational polygon phase at the requested depth, starting from the eight-edge quarter mesh. -/
@[expose] def polygonPi (n : Nat) : Rational := (Pi.Polygon.sample (Nat.max 3 n)).re

/-- Every finite phase sample has the bounds of the eight-edge quarter mesh. -/
theorem polygonPi_bounds (n : Nat) : 3 ≤ polygonPi n ∧ polygonPi n ≤ 53 / 16 := by
  rw [polygonPi, Pi.Polygon.sample_eq_area, RationalEmbedding.realPoint_re]
  exact Pi.Polygon.area_bounds_from_eight (Purelib.Data.Nat.Order.le_max_left 3 n)

/-- Imaginary coordinate of the selected signed polygon phase at a common depth. -/
@[expose] def AxisAngle.phaseSample (n : Nat) : AxisAngle → Rational
  | .zero => 0
  | .quarter => polygonPi n / 2
  | .half => polygonPi n
  | .negQuarter => -(polygonPi n / 2)
  | .negHalf => -polygonPi n

/-- Finite transverse angle of a closed octant. Its diagonal endpoints are exact signed polygon eighth-turns. -/
@[expose] def slopeAngle (t : Rational) (n : Nat) : Rational :=
  if t = 1 then polygonPi n / 4 else if t = -1 then -(polygonPi n / 4)
  else (Logarithm.Chart.Slope.sample t n).im

/-- Reflection of the transverse slope negates every finite octant angle, including the two diagonal endpoints. -/
theorem slopeAngle_neg (t : Rational) (n : Nat) : slopeAngle (-t) n = -slopeAngle t n := by
  by_cases pos : t = 1
  · rw [pos, slopeAngle, ite_eq_right (by decide), ite_eq_left rfl, slopeAngle, ite_eq_left rfl]
  by_cases neg : t = -1
  · rw [neg, neg_neg, slopeAngle, ite_eq_left rfl, slopeAngle, ite_eq_right (by decide), ite_eq_left rfl, neg_neg]
  have np : -t ≠ 1 := fun h => neg ((neg_neg t).symm.trans (congrArg Neg.neg h))
  have nn : -t ≠ -1 := fun h => pos ((neg_neg t).symm.trans ((congrArg Neg.neg h).trans (neg_neg 1)))
  rw [slopeAngle, ite_eq_right np, ite_eq_right nn, slopeAngle, ite_eq_right pos, ite_eq_right neg,
    Logarithm.Chart.Slope.sample_neg]
  rfl

/-- A zero transverse slope has exactly zero argument at every depth. -/
theorem slopeAngle_zero (n : Nat) : slopeAngle 0 n = 0 := by
  have same := slopeAngle_neg 0 n
  rw [show -(0 : Rational) = 0 by decide] at same
  apply Fraction.Field.mul_right_cancel_of_ne (by decide : (2 : Rational) ≠ 0)
  calc
    slopeAngle 0 n * 2 = slopeAngle 0 n - -slopeAngle 0 n := by ring1
    _ = slopeAngle 0 n - slopeAngle 0 n := congrArg (slopeAngle 0 n - ·) same.symm
    _ = _ := by ring1

private theorem diagonal_gap (n : Nat) : Fraction.abs (polygonPi n / 4 - 1) ≤ 11 / 32 := by
  let p := polygonPi n
  have bounds := polygonPi_bounds n
  have scale {a b : Rational} (h : a ≤ b) : a / 4 ≤ b / 4 :=
    Arithmetic.mul_le_mul_of_nonneg_right_direct h (by decide : (0 : Rational) ≤ (4 : Rational)⁻¹)
  have upper : p / 4 - 1 ≤ 0 := (Arithmetic.sub_le_sub_right_direct (scale bounds.2) _).trans (by decide +kernel)
  have lower := Arithmetic.sub_le_sub_right_direct (scale bounds.1) 1
  rw [Bounds.Abs.abs_of_nonpositive upper]
  exact (Arithmetic.neg_le_neg_direct lower).trans (by decide +kernel)

/-- The cubic small-slope estimate also holds for the exact diagonal phase convention. -/
theorem slopeAngle_gap {t : Rational} (bound : Fraction.abs t ≤ 1) (n : Nat) :
    Fraction.abs (slopeAngle t n - t) ≤ (11 / 32) * Fraction.abs t ^ 3 := by
  by_cases pos : t = 1
  · rw [pos, slopeAngle, ite_eq_left rfl]
    exact (diagonal_gap n).trans_eq (by decide +kernel)
  by_cases neg : t = -1
  · rw [neg, slopeAngle_neg, show -slopeAngle 1 n - -1 = -(slopeAngle 1 n - 1) by ring1,
      Bounds.Abs.abs_neg_direct, slopeAngle, ite_eq_left rfl]
    exact (diagonal_gap n).trans_eq (by decide +kernel)
  rw [slopeAngle, ite_eq_right pos, ite_eq_right neg]
  exact Logarithm.Chart.Slope.sample_im_gap bound n

/-- Principal imaginary logarithm using the selected octant and its two finite Cayley readings.

The value at the origin follows the zero convention for finite arguments. -/
@[expose] def argument (z : Canonical) (n : Nat) : Rational :=
  if z = 0 then 0
  else if z.im ^ 2 ≤ z.re ^ 2 then
    let axis : AxisAngle := if 0 < z.re then .zero else if z.im < 0 then .negHalf else .half
    slopeAngle (z.im / z.re) n + axis.phaseSample n
  else
    let axis : AxisAngle := if 0 < z.im then .quarter else .negQuarter
    slopeAngle (-(z.re / z.im)) n + axis.phaseSample n

/-- Read a nonzero argument from the axis and transverse coordinate of its selected chart. -/
theorem argument_at {z : Canonical} (nz : z ≠ 0) (n : Nat) :
    argument z n = slopeAngle (coordinates z nz).slope n +
      (coordinates z nz).axis.phaseSample n := by
  rw [argument, ite_eq_right nz, coordinates_axis, coordinates_slope]
  by_cases hor : z.im ^ 2 ≤ z.re ^ 2
  · rw [ite_eq_left hor, ite_eq_left hor, ite_eq_left hor]
  · rw [ite_eq_right hor, ite_eq_right hor, ite_eq_right hor]

/-- Positive radial scaling preserves every finite argument, including both diagonal tie rays. -/
theorem argument_scale (z : Canonical) {k : Rational} (pos : 0 < k) (n : Nat) :
    argument (realPoint k * z) n = argument z n := by
  by_cases nz : z = 0
  · rw [nz, Basic.mul_zero]
  · have nk : realPoint k ≠ 0 := fun h => pos.ne' (congrArg Basic.re h)
    have prod := Canonical.mul_ne_zero nk nz
    have same := (coordinates z nz).scale_octant k pos
    rw [argument_at prod, argument_at nz, coordinates_scale nz k pos prod, same.1, same.2]

/-- In the closed eastern octant the finite argument is the native signed slope reading. -/
theorem argument_east {z : Canonical} (east : 0 < z.re) (hor : z.im ^ 2 ≤ z.re ^ 2) (n : Nat) :
    argument z n = slopeAngle (z.im / z.re) n := by
  have nz : z ≠ 0 := fun h => east.ne' (congrArg Basic.re h)
  rw [argument_at nz, coordinates_slope, coordinates_axis, ite_eq_left hor, ite_eq_left hor,
    ite_eq_left east]
  change _ + 0 = _
  ring1

/-- The principal argument on a real input is exactly the polygon half-turn on the negative ray and zero elsewhere. -/
theorem argument_real {z : Canonical} (real : z.im = 0) (n : Nat) :
    argument z n = if z.re < 0 then polygonPi n else 0 := by
  by_cases nz : z = 0
  · subst nz
    rw [argument, ite_eq_left rfl]
    change 0 = if (0 : Rational) < 0 then polygonPi n else 0
    rw [ite_eq_right (lt_irrefl _)]
  have hn : z.re ≠ 0 := fun h => nz (Basic.ext h real)
  have hor : (0 : Rational) ^ 2 ≤ z.re ^ 2 :=
    (by decide : (0 : Rational) ^ 2 = 0).trans_le (Arithmetic.sq_nonneg_direct _)
  rw [argument_at nz, coordinates_slope, coordinates_axis, real, ite_eq_left hor, ite_eq_left hor,
    Fraction.Field.zero_div_direct, slopeAngle_zero]
  rcases lt_or_gt_of_ne hn with west | east
  · rw [ite_eq_right (not_lt_of_gt west), ite_eq_right (lt_irrefl _), ite_eq_left west]
    change 0 + polygonPi n = _
    ring1
  · rw [ite_eq_left east, ite_eq_right (not_lt_of_gt east)]
    rfl

/-- On the positive imaginary unit the native argument is exactly the positive polygon quarter-turn. -/
theorem argument_i (n : Nat) : argument Constants.imaginaryUnit n = polygonPi n / 2 := by
  have nz : Constants.imaginaryUnit ≠ 0 := by decide
  have slope : (coordinates Constants.imaginaryUnit nz).slope = 0 := by rw [coordinates_slope]; decide
  have axis : (coordinates Constants.imaginaryUnit nz).axis = .quarter := by rw [coordinates_axis]; decide
  rw [argument_at nz, slope, axis, slopeAngle_zero]
  change 0 + polygonPi n / 2 = _
  ring1

/-- Throughout the closed eastern octant (`z.re > 0`, `z.im^2 ≤ z.re^2`), the signed imaginary part
linearizes the principal argument with explicit `z.re⁻¹` scaling. -/
theorem argument_east_error_of_pos {z : Canonical} (east : 0 < z.re) (hor : z.im ^ 2 ≤ z.re ^ 2) (n : Nat) :
    Fraction.abs (argument z n - z.im) ≤
      (Fraction.abs z.im * z.re⁻¹) * Fraction.abs (1 - z.re) +
        (11 / 32) * (Fraction.abs z.im * z.re⁻¹) ^ 3 := by
  let t := z.im / z.re
  have restored : t * z.re = z.im := Fraction.Field.div_mul_cancel_of_ne _ _ east.ne'
  have value : Fraction.abs t = Fraction.abs z.im * z.re⁻¹ := by
    rw [show t = z.im * z.re⁻¹ from rfl, Bounds.Abs.abs_mul_direct, Bounds.Abs.abs_of_nonnegative
      (Field.inv_pos_direct east).le]
  have unit : Fraction.abs t ≤ 1 := by
    have absIm := Arithmetic.le_of_sq_le_sq_direct east.le ((Bounds.Abs.abs_sq_direct z.im).trans_le hor)
    rw [value]
    exact (Arithmetic.mul_le_mul_of_nonneg_right_direct absIm (Field.inv_pos_direct east).le).trans_eq
      (Fraction.Field.mul_inv_cancel _ east.ne')
  have delta : t - z.im = t * (1 - z.re) := by
    calc
      t - z.im = t - t * z.re := congrArg (t - ·) restored.symm
      _ = _ := by ring1
  have linear : Fraction.abs (t - z.im) = (Fraction.abs z.im * z.re⁻¹) * Fraction.abs (1 - z.re) := by
    rw [delta, Bounds.Abs.abs_mul_direct, value]
  have cubic : Fraction.abs (slopeAngle t n - t) ≤ (11 / 32) * (Fraction.abs z.im * z.re⁻¹) ^ 3 :=
    value ▸ slopeAngle_gap unit n
  rw [argument_east east hor n]
  change Fraction.abs (slopeAngle t n - z.im) ≤ _
  have split : slopeAngle t n - z.im = (t - z.im) + (slopeAngle t n - t) := by ring1
  rw [split]
  exact (Bounds.Abs.abs_add_le_direct _ _).trans
    (Arithmetic.add_le_add_direct linear.le cubic)

/-- At real coordinate at least one half, the signed imaginary part linearizes the eastern argument.

The error is bounded by the radial displacement times the transverse magnitude, with a cubic remainder. -/
theorem argument_east_error {z : Canonical} (floor : 1 / 2 ≤ z.re) (hor : z.im ^ 2 ≤ z.re ^ 2) (n : Nat) :
    Fraction.abs (argument z n - z.im) ≤
      2 * Fraction.abs z.im * Fraction.abs (1 - z.re) + (11 / 4) * Fraction.abs z.im ^ 3 := by
  have east : 0 < z.re := (by decide : (0 : Rational) < 1 / 2).trans_le floor
  have den : z.re⁻¹ ≤ 2 := (Field.inv_le_inv_of_pos_direct (by decide : (0 : Rational) < 1 / 2) floor).trans_eq
    (by decide : ((1 / 2 : Rational)⁻¹) = 2)
  have mag := Arithmetic.abs_nonneg_direct z.im
  have size : Fraction.abs z.im * z.re⁻¹ ≤ 2 * Fraction.abs z.im :=
    (Arithmetic.mul_le_mul_of_nonneg_left_direct den mag).trans_eq (by ring1)
  have lin := Arithmetic.mul_le_mul_of_nonneg_right_direct size (Arithmetic.abs_nonneg_direct (1 - z.re))
  have cub := Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Arithmetic.pow_le_pow_direct (Arithmetic.mul_nonneg_direct mag (Field.inv_pos_direct east).le) size 3)
    (by decide : (0 : Rational) ≤ 11 / 32)
  exact (argument_east_error_of_pos east hor n).trans ((Arithmetic.add_le_add_direct lin cub).trans_eq (by
    rw [show (11 / 4 : Rational) = (11 / 32) * 8 by decide]
    ring1))

end Purelib.Topology.Chern.Analytic.PrincipalLogarithm
