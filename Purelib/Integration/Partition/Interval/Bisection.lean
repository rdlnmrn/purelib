module

public import Purelib.Integration.Partition.Affine
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-!
# Original rational interval bisections

The midpoint uses the original affine source-parameter operation. Two
original interval objects retain that same cut and their original endpoints;
their chain and bounds follow from the actual rational midpoint identities.
-/

public section

namespace Purelib.Integration.Partition.Interval

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Fraction.Order

/-- Read the original interval's midpoint by its actual affine half-parameter. -/
@[expose] def midpoint (interval : Interval) : Rational :=
  Affine.sourceParameter interval (1 / 2)

/-- The original affine midpoint has the same endpoint-average reading. -/
theorem midpoint_eq (interval : Interval) : midpoint interval = (interval.start + interval.finish) / 2 := by
  dsimp only [midpoint, Affine.sourceParameter]
  have half : 2 * ((2 : Rational)⁻¹) = 1 := by decide
  simp only [Fraction.Field.div_eq_mul_inv_direct]
  calc
    _ = ((interval.start + interval.finish) * (2 : Rational)⁻¹) +
      interval.start * (1 - 2 * (2 : Rational)⁻¹) := by ring1
    _ = _ := by rewrite [half]; ring1

/-- Both actual midpoint displacements are half the same original endpoint displacement. -/
theorem midpoint_widths (interval : Interval) :
    midpoint interval - interval.start = (interval.finish - interval.start) / 2 ∧
      interval.finish - midpoint interval = (interval.finish - interval.start) / 2 := by
  rewrite [midpoint_eq]
  have half : 2 * ((2 : Rational)⁻¹) = 1 := by decide
  constructor <;>
    simp only [Fraction.Field.div_eq_mul_inv_direct]
  · calc
      _ = (interval.finish - interval.start) * (2 : Rational)⁻¹ +
          interval.start * (2 * (2 : Rational)⁻¹ - 1) := by ring1
      _ = _ := by rewrite [half]; ring1
  · calc
      _ = (interval.finish - interval.start) * (2 : Rational)⁻¹ +
          interval.finish * (1 - 2 * (2 : Rational)⁻¹) := by ring1
      _ = _ := by rewrite [half]; ring1

/-- Ordered original endpoints bound their actual midpoint on both sides. -/
theorem midpoint_bounds (interval : Interval) (ordered : interval.start ≤ interval.finish) :
    interval.start ≤ midpoint interval ∧ midpoint interval ≤ interval.finish := by
  have nonnegative := Field.div_nonneg_direct (Arithmetic.sub_nonneg_direct ordered)
    (show (0 : Rational) ≤ 2 by decide)
  constructor
  · exact Arithmetic.le_of_sub_nonneg_direct ((midpoint_widths interval).1.symm ▸ nonnegative)
  · exact Arithmetic.le_of_sub_nonneg_direct ((midpoint_widths interval).2.symm ▸ nonnegative)

/-- Strictly ordered original endpoints put the same actual midpoint strictly between them. -/
theorem midpoint_strict (interval : Interval) (ordered : interval.start < interval.finish) :
    interval.start < midpoint interval ∧ midpoint interval < interval.finish := by
  have positive := Field.div_pos_direct ((Fraction.Order.Basic.lt_iff_zero_lt_sub _ _).mp ordered)
    (show (0 : Rational) < 2 by decide)
  constructor
  · exact (Fraction.Order.Basic.lt_iff_zero_lt_sub _ _).mpr ((midpoint_widths interval).1.symm ▸ positive)
  · exact (Fraction.Order.Basic.lt_iff_zero_lt_sub _ _).mpr ((midpoint_widths interval).2.symm ▸ positive)

/-- Split an original interval at the supplied actual cut, retaining its two original endpoints. -/
@[expose] def splitAt (interval : Interval) (cut : Rational) : Interval × Interval :=
  (⟨interval.start, cut⟩, ⟨cut, interval.finish⟩)

/-- The two original children form their exact parent endpoint chain. -/
theorem splitAt_chain (interval : Interval) (cut : Rational) :
    Chain interval.start interval.finish [(splitAt interval cut).1, (splitAt interval cut).2] :=
  .cons (.cons (.nil interval.finish))

/-- An actual interior cut preserves both original unit-interval validity certificates. -/
theorem splitAt_valid (interval : Interval) (valid : interval.Valid) (cut : Rational)
    (lower : interval.start < cut) (upper : cut < interval.finish) :
    (splitAt interval cut).1.Valid ∧ (splitAt interval cut).2.Valid :=
  ⟨⟨valid.1, lower, upper.le.trans valid.2.2⟩, ⟨valid.1.trans lower.le, upper, valid.2.2⟩⟩

/-- A proper original unit interval's actual midpoint supplies two valid original child intervals. -/
theorem midpoint_split_valid (interval : Interval) (valid : interval.Valid) :
    (splitAt interval (midpoint interval)).1.Valid ∧ (splitAt interval (midpoint interval)).2.Valid :=
  splitAt_valid interval valid _ (midpoint_strict interval valid.2.1).1 (midpoint_strict interval valid.2.1).2

/-- The original oriented interval has both endpoints inside the supplied closed rational bounds. -/
@[expose] def Within (interval : Interval) (lower upper : Rational) : Prop :=
  lower ≤ interval.start ∧ interval.start ≤ interval.finish ∧ interval.finish ≤ upper

/-- The actual original midpoint lies inside every retained enclosing interval bound. -/
theorem Within.midpoint {interval : Interval} {lower upper : Rational} (within : interval.Within lower upper) :
    lower ≤ Interval.midpoint interval ∧ Interval.midpoint interval ≤ upper :=
  ⟨within.1.trans (midpoint_bounds interval within.2.1).1,
    (midpoint_bounds interval within.2.1).2.trans within.2.2⟩

/-- Every actual affine unit parameter lies between the same original ordered interval endpoints. -/
theorem Within.sourceParameter_bounds {interval : Interval} {lower upper : Rational}
    (within : interval.Within lower upper) (parameter : Rational)
    (nonnegative : 0 ≤ parameter) (bounded : parameter ≤ 1) :
    interval.start ≤ Affine.sourceParameter interval parameter ∧
      Affine.sourceParameter interval parameter ≤ interval.finish := by
  have widthNonnegative := Arithmetic.sub_nonneg_direct within.2.1
  have productNonnegative := Arithmetic.mul_nonneg_direct widthNonnegative nonnegative
  have productBound := Arithmetic.mul_le_mul_of_nonneg_left_direct bounded widthNonnegative
  constructor
  · exact (show interval.start = interval.start + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct (Fraction.Order.Basic.le_refl _) productNonnegative)
  · exact (Arithmetic.add_le_add_direct (Fraction.Order.Basic.le_refl interval.start) productBound).trans_eq
      (by ring1 : interval.start + (interval.finish - interval.start) * 1 = interval.finish)

/-- Original midpoint bisection preserves both supplied parent bounds and each child's orientation. -/
theorem Within.splitAt {interval : Interval} {lower upper : Rational} (within : interval.Within lower upper) :
    (Interval.splitAt interval (Interval.midpoint interval)).1.Within lower upper ∧
      (Interval.splitAt interval (Interval.midpoint interval)).2.Within lower upper := by
  have middle := midpoint_bounds interval within.2.1
  exact ⟨⟨within.1, middle.1, middle.2.trans within.2.2⟩,
    ⟨within.1.trans middle.1, middle.2, within.2.2⟩⟩

end Purelib.Integration.Partition.Interval
