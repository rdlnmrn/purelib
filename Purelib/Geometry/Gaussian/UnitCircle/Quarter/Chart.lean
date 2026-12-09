module

public import Purelib.Geometry.Gaussian.UnitCircle.Polygon
import Purelib.Geometry.Gaussian.UnitCircle.Stereographic.Coordinates
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.RationalFunctions.Curve.Canonical.Circle.Coverage
import Purelib.RationalFunctions.Curve.Canonical.Circle.Tangent
import Purelib.Tactic.Ring

/-! # Checked coordinates on the four original rational unit-circle quarters -/

namespace Purelib.Geometry.Gaussian.UnitCircle.Quarter

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.RationalFunctions.Curve.Canonical
open Polygon (quarterPoint)
open Purelib.Geometry.Gaussian.UnitCircle.Basic (UnitVertex)

/-- Rotate the specified quarter to the original first quarter. -/
public def align (quarter : UnitCircuitQuarter) (point : Canonical) : Canonical :=
  Canonical.conj (unitCircuitMultiplier quarter) * point

/-- Both aligned coordinates are nonnegative on the closed selected quarter. -/
public def Contains (quarter : UnitCircuitQuarter) (point : Canonical) : Prop :=
  0 ≤ (align quarter point).re ∧ 0 ≤ (align quarter point).im

/-- Forward rotation exactly reverses the alignment of the original point. -/
private theorem rotate_align (quarter : UnitCircuitQuarter) (point : Canonical) :
    unitCircuitMultiplier quarter * align quarter point = point := by
  rw [align, ← Canonical.mul_assoc, Canonical.mul_conj]
  have unit : (unitCircuitMultiplier quarter).normSq = 1 :=
    (Norm.Basic.normSq_eq_canonical _).symm.trans (unitCircuitMultiplier_unit quarter)
  rw [unit]
  exact Canonical.one_mul point

/-- The original multiplier's conjugate leaves the first-quarter coordinates recovered. -/
private theorem align_point (quarter : UnitCircuitQuarter) (time : Rational) :
    align quarter (quarterPoint quarter time).value = Stereographic.unitQuarterPoint time := by
  rw [align, quarterPoint]
  change Canonical.conj (unitCircuitMultiplier quarter) *
      (unitCircuitMultiplier quarter * Stereographic.unitQuarterPoint time) = _
  rw [← Canonical.mul_assoc, Canonical.mul_comm (Canonical.conj (unitCircuitMultiplier quarter))
    (unitCircuitMultiplier quarter), Canonical.mul_conj]
  have unit : (unitCircuitMultiplier quarter).normSq = 1 :=
    (Norm.Basic.normSq_eq_canonical _).symm.trans (unitCircuitMultiplier_unit quarter)
  rw [unit]
  exact Canonical.one_mul _

/-- Alignment preserves the original unit-circle quadrance. -/
private theorem aligned_unit (quarter : UnitCircuitQuarter) (point : UnitVertex) :
    Norm.Basic.normSq (align quarter point.value) = 1 := by
  have rotation : (Canonical.conj (unitCircuitMultiplier quarter)).normSq =
      (unitCircuitMultiplier quarter).normSq := by
    dsimp only [Canonical.normSq, Canonical.conj]
    ring1
  rw [Norm.Basic.normSq_eq_canonical, align, Canonical.normSq_mul, rotation,
    ← Norm.Basic.normSq_eq_canonical (unitCircuitMultiplier quarter), unitCircuitMultiplier_unit,
    ← Norm.Basic.normSq_eq_canonical point.value, point.unit]
  decide +kernel

/-- Read the first quarter's aligned pair. -/
private theorem align_first (point : Canonical) : align .first point = point := Canonical.one_mul _

/-- Read the second quarter after one inverse quarter turn. -/
private theorem align_second (point : Canonical) : align .second point = ⟨point.im, -point.re⟩ := by
  apply Canonical.ext
  · change 0 * point.re - (-1) * point.im = point.im
    ring1
  · change 0 * point.im + (-1) * point.re = -point.re
    ring1

/-- Read the third quarter after two inverse quarter turns. -/
private theorem align_third (point : Canonical) : align .third point = ⟨-point.re, -point.im⟩ := by
  apply Canonical.ext
  · change (-1) * point.re - 0 * point.im = -point.re
    ring1
  · change (-1) * point.im + 0 * point.re = -point.im
    ring1

/-- Read the fourth quarter after three inverse quarter turns. -/
private theorem align_fourth (point : Canonical) : align .fourth point = ⟨-point.im, point.re⟩ := by
  apply Canonical.ext
  · change 0 * point.re - 1 * point.im = -point.im
    ring1
  · change 0 * point.im + 1 * point.re = point.re
    ring1

/-- A nonpositive coordinate becomes nonnegative under the original negation. -/
private theorem neg_nonneg {value : Rational} (nonpositive : value ≤ 0) : 0 ≤ -value := by
  have reversed := Arithmetic.neg_le_neg_direct nonpositive
  rw [show -(0 : Rational) = 0 by ring1] at reversed
  exact reversed

/-- Choose one closed original quarter using the two exact coordinate signs.

The choice is deterministic at cardinal endpoints. The result retains the
proof that the point lies in the actually selected rotated quadrant.
-/
public def select (point : Canonical) : {quarter : UnitCircuitQuarter // Contains quarter point} :=
  if realNonnegative : 0 ≤ point.re then
    if imaginaryNonnegative : 0 ≤ point.im then
      ⟨.first, by unfold Contains; rw [align_first]; exact ⟨realNonnegative, imaginaryNonnegative⟩⟩
    else ⟨.fourth, by
      unfold Contains
      rw [align_fourth]
      exact ⟨neg_nonneg (Arithmetic.lt_of_not_ge_direct imaginaryNonnegative).le, realNonnegative⟩⟩
  else if imaginaryNonnegative : 0 ≤ point.im then
    ⟨.second, by
      unfold Contains
      rw [align_second]
      exact ⟨imaginaryNonnegative, neg_nonneg (Arithmetic.lt_of_not_ge_direct realNonnegative).le⟩⟩
  else
    ⟨.third, by
      unfold Contains
      rw [align_third]
      exact ⟨neg_nonneg (Arithmetic.lt_of_not_ge_direct realNonnegative).le,
        neg_nonneg (Arithmetic.lt_of_not_ge_direct imaginaryNonnegative).le⟩⟩

/-- Invert the selected quarter at the original aligned point. -/
public def parameter (quarter : UnitCircuitQuarter) (point : Canonical) : Rational :=
  let aligned := align quarter point
  aligned.im / (1 + aligned.re)

/-- The original chart covers every unit point of its closed quarter at the derived rational parameter. -/
public theorem point_parameter (quarter : UnitCircuitQuarter) (point : UnitVertex)
    (inside : Contains quarter point.value) :
    0 ≤ parameter quarter point.value ∧ parameter quarter point.value ≤ 1 ∧
      quarterPoint quarter (parameter quarter point.value) = point := by
  let aligned := align quarter point.value
  let time := parameter quarter point.value
  have positive : 0 < 1 + aligned.re :=
    Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide +kernel) inside.1
  have nonnegative : 0 ≤ time := Fraction.Order.Field.div_nonneg_direct inside.2 positive.le
  have original := Circle.primaryUnitCircle_covers aligned (aligned_unit quarter point) inside.1
  have firstImage : (Circle.circle 1).point time = aligned := original.2.2
  rw [Circle.point_eq_base_mul, Canonical.one_mul] at firstImage
  refine ⟨nonnegative, original.2.1, ?_⟩
  apply UnitVertex.eq_of_value_eq
  change unitCircuitMultiplier quarter * Stereographic.unitQuarterPoint time = point.value
  rw [firstImage]
  exact rotate_align quarter point.value

/-- Reading the selected quarter parameter after its point map recovers the original time. -/
public theorem parameter_point (quarter : UnitCircuitQuarter) (time : Rational) :
    parameter quarter (quarterPoint quarter time).value = time := by
  rw [parameter, align_point]
  let point := Stereographic.unitQuarterPoint time
  let denominator := time ^ 2 + 1
  have positive : 0 < denominator :=
    Arithmetic.add_pos_of_nonneg_of_pos_direct (Arithmetic.sq_nonneg_direct time) (by decide +kernel)
  have re := Stereographic.unitQuarterPoint_re_mul_scalar time
  have im := Stereographic.unitQuarterPoint_im_mul_scalar time
  change point.re * denominator = 1 - time ^ 2 at re
  change point.im * denominator = 2 * time at im
  have sum : (1 + point.re) * denominator = 2 := by
    calc
      _ = denominator + point.re * denominator := by ring1
      _ = _ := by rw [re]; dsimp only [denominator]; ring1
  have ap : 1 + point.re ≠ 0 := by
    intro zero
    rw [zero, Fraction.Field.zero_mul_direct] at sum
    exact (by decide +kernel : (0 : Rational) ≠ 2) sum
  have relation : point.im = time * (1 + point.re) := by
    apply Fraction.Field.mul_right_cancel_of_ne positive.ne'
    calc
      _ = 2 * time := im
      _ = time * ((1 + point.re) * denominator) := by rw [sum]; ring1
      _ = _ := by ring1
  change point.im / (1 + point.re) = time
  apply Fraction.Field.mul_right_cancel_of_ne ap
  rw [Fraction.Field.div_mul_cancel_of_ne _ _ ap]
  exact relation

/-- The quarter chart takes every point of the original closed time interval into its actual declared quarter. -/
public theorem point_inside (quarter : UnitCircuitQuarter) (time : Rational) (nonnegative : 0 ≤ time)
    (upper : time ≤ 1) : Contains quarter (quarterPoint quarter time).value := by
  rw [Contains, align_point, Stereographic.unitQuarterPoint_re, Stereographic.unitQuarterPoint_im]
  have denominator : 0 ≤ time ^ 2 + 1 :=
    (Arithmetic.add_pos_of_nonneg_of_pos_direct (Arithmetic.sq_nonneg_direct time) (by decide +kernel)).le
  have square : time ^ 2 ≤ (1 : Rational) ^ 2 := Arithmetic.pow_le_pow_direct nonnegative upper 2
  rw [show (1 : Rational) ^ 2 = 1 by ring1] at square
  exact ⟨Fraction.Order.Field.div_nonneg_direct (Arithmetic.sub_nonneg_direct square) denominator,
    Fraction.Order.Field.div_nonneg_direct
      (Arithmetic.mul_nonneg_direct (by decide +kernel) nonnegative) denominator⟩

end Purelib.Geometry.Gaussian.UnitCircle.Quarter
