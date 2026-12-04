module
meta import Purelib.Elab.ConstructiveInjectivity
public import Purelib.Approximation.Rational.Budget.Weighted
import Purelib.Data.Rat.Fraction.Field
public import Purelib.Data.Rat.Fraction.Cast
public import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field

public import Purelib.Integration.Path.IncrementArea
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Arithmetic
import Mathlib.Order.Basic
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Fraction.Order

public section

/-! Select the common source allowance before endpoint acquisition, paying
the homogeneous detour and incoming-potential costs. -/
namespace Purelib.Integration.Budget.Trace.Restoration

open Purelib.Integration.Path.IncrementArea (Coordinate)

set_option genInjectivity false in
open Purelib.Approximation.Rational in
open Purelib.Integration.Path in
/-- A positive source allowance and exact common target paying the original trace-restoration cost.

The source is capped at one quarter and the target is four times its square; retained certificates bound chart cost,
target size and the full restoration payment. -/
structure BasisCommonRestorationAllowance (allowance : Coordinate) where
  /-- The exact retained positive allowance for source displacements. -/ sourceAllowance : Coordinate
  /-- The source allowance is the minimum of one quarter and the original weighted restoration budget. -/ source_eq :
    sourceAllowance = min (1 / 4) (Budget.Weighted.allowance ((4 * allowance)^2) 1744)
  /-- The retained source allowance is strictly positive. -/ source_positive : 0 < sourceAllowance
  /-- The cached common restoration target. -/ target : Coordinate
  /-- The target is four times the retained source allowance squared. -/ target_eq : target = 4 * sourceAllowance^2
  /-- The retained restoration target is strictly positive. -/ positive : 0 < target
  /-- The retained target is at most one. -/ small : target ≤ 1
  /-- Ten source-allowance squares are bounded by four times the retained target. -/ chart_paid : 10 * sourceAllowance^2
    ≤ 4 * target
  /-- The exact 416-plus-20 target cost is bounded by the square of four times the original allowance. -/ paid : 416 *
    target + 20 * target ≤ (4 * allowance)^2

constructive_injectivity BasisCommonRestorationAllowance

namespace BasisCommonRestorationAllowance

open Purelib.Approximation.Rational in
open Purelib.Data.Rat in
open Purelib.Integration in
open Purelib.Integration.Path in
/-- Allocate and retain a common restoration allowance for the original positive target allowance.

The exact weighted source budget and quarter cap are cached once, with the original numerical factors in every payment
certificate. -/
@[expose] def build (allowance : Coordinate) (positive : 0 < allowance) :
  BasisCommonRestorationAllowance allowance := by
  let source := min (1 / 4) (Budget.Weighted.allowance ((4 * allowance)^2) 1744)
  have weightNonnegative : (0 : Coordinate) ≤ 1744 := by
    change (0 : Coordinate) ≤ ((1744 : Nat) : Coordinate)
    rewrite [Fraction.Cast.natCast_eq_fromInt 1744]
    decide +kernel
  have sourcePositive : 0 < source := Basic.lt_min (by decide) (Budget.Weighted.allowance_positive
    (Arithmetic.pow_pos_direct (Arithmetic.mul_pos_direct (by decide) positive) 2) weightNonnegative)
  have quarter : source ≤ 1 / 4 := Basic.min_le_left _ _
  have one : source ≤ 1 := quarter.trans (by decide)
  have squared : source^2 ≤ source := by
    exact (show source^2 = source * source by ring1).trans_le
      ((Arithmetic.mul_le_mul_of_nonneg_left_direct one sourcePositive.le).trans_eq
        (Fraction.Field.mul_one_direct _))
  have small : 4 * source^2 ≤ 1 :=
    (Arithmetic.mul_le_mul_of_nonneg_left_direct (squared.trans quarter) (by decide)).trans_eq (by
      decide)
  have paid := (Arithmetic.mul_le_mul_of_nonneg_left_direct
    (squared.trans (show source ≤ Budget.Weighted.allowance ((4 * allowance)^2) 1744 from
      Basic.min_le_right _ _))
    weightNonnegative).trans
      (Budget.Weighted.mul_allowance_le (Arithmetic.sq_nonneg_direct _) weightNonnegative)
  refine ⟨source, rfl, sourcePositive, 4 * source^2, rfl,
    Arithmetic.mul_pos_direct (by decide) (Arithmetic.pow_pos_direct sourcePositive 2),
      small, ?_, ?_⟩
  · exact (Arithmetic.mul_le_mul_of_nonneg_right_direct (by decide : (10 : Coordinate) ≤
      16) (Arithmetic.sq_nonneg_direct source)).trans_eq (by ring1)
  · exact (show 416 * (4 * source^2) + 20 * (4 * source^2) = 1744 * source^2 by ring1).trans_le paid

open Purelib.Integration in
open Purelib.Integration.Path in
/-- Read half the exact retained source allowance for the incoming connector. -/
@[expose] def incomingAllowance {allowance : Coordinate} (allocation :
  BasisCommonRestorationAllowance allowance) : Coordinate :=
  allocation.sourceAllowance / 2

open Purelib.Data.Rat
open Purelib.Integration
open Purelib.Integration.Path
/-- The retained incoming connector allowance is strictly positive. -/
theorem incoming_positive {allowance : Coordinate} (allocation :
  BasisCommonRestorationAllowance allowance) :
    0 < allocation.incomingAllowance := Field.div_pos_direct allocation.source_positive (by decide)

/-- The incoming allowance squared is exactly one sixteenth of the retained target. -/
theorem incoming_square {allowance : Coordinate} (allocation :
  BasisCommonRestorationAllowance allowance) :
    allocation.incomingAllowance^2 = allocation.target / 16 := by
  rw [incomingAllowance, allocation.target_eq]
  calc
    (allocation.sourceAllowance / 2)^2 = allocation.sourceAllowance^2 * ((2 : Coordinate)⁻¹)^2 := by
      simp only [Fraction.Field.div_eq_mul_inv_direct]; ring1
    _ = allocation.sourceAllowance^2 * (4 * (16 : Coordinate)⁻¹) := by
      rw [show ((2 : Coordinate)⁻¹)^2 = 4 * (16 : Coordinate)⁻¹ by decide]
    _ = (4 * allocation.sourceAllowance^2) / 16 := by simp only [Fraction.Field.div_eq_mul_inv_direct]; ring1

/-- Any nonnegative source below the retained incoming allowance has squared value at most target divided by sixteen. -/
theorem incoming_paid {allowance source : Coordinate} (allocation :
  BasisCommonRestorationAllowance allowance)
    (nonnegative : 0 ≤ source) (smaller : source ≤ allocation.incomingAllowance) :
    source^2 ≤ allocation.target / 16 :=
  (Arithmetic.pow_le_pow_direct nonnegative smaller 2).trans_eq allocation.incoming_square

end BasisCommonRestorationAllowance
end Purelib.Integration.Budget.Trace.Restoration
