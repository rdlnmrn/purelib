module

public import Purelib.Data.Rat.Rounding.Floor
import Purelib.Algebra.NatCast
import Purelib.Algebra.Semiring.Normalization
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Data.Rat.Geometric.QuarterRadius

/-!
# Explicit finite blocks for rational contractions

Two positive rational denominator bounds construct a natural block length.
A finite Bernoulli product inequality proves half-power decay for that
same block; squared residuals then obey the original quarter-power budget.
No infinite geometric series or limiting object is used.
-/

public section

namespace Purelib.Data.Rat.Geometric.Contraction

open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Rounding
open Purelib.Algebra
open Purelib.Algebra.Semiring.Normalization (product_pow)
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius_antitone quarterRadius_eq_mul_pow)

/-- A finite Bernoulli product bounds every retained natural power of a unit-interval contraction. -/
theorem bernoulli_product_le (epsilon : Rational) (lower : 0 ≤ epsilon) (upper : epsilon ≤ 1) :
    ∀ count : Nat, (1 + (count : Rational) * epsilon) * (1 - epsilon) ^ count ≤ 1
  | 0 => (show (1 + (0 : Rational) * epsilon) * (1 - epsilon) ^ 0 = 1 by ring1).le
  | count + 1 => by
      have coefficient : 0 ≤ ((count + 1 : Nat) : Rational) :=
        Fraction.Cast.Order.natCast_le_direct (m := 0) (n := count + 1) (Nat.zero_le _)
      have nonnegative := Arithmetic.mul_nonneg_direct coefficient (Arithmetic.sq_nonneg_direct epsilon)
      have subtract : (1 + (count : Rational) * epsilon) -
          ((count + 1 : Nat) : Rational) * epsilon ^ 2 ≤ 1 + (count : Rational) * epsilon := by
        have bound := Arithmetic.add_le_add_direct (Basic.le_refl (1 + (count : Rational) * epsilon))
          (Arithmetic.neg_le_neg_direct nonnegative)
        exact bound.trans_eq (by ring1)
      calc
        _ = ((1 + (count : Rational) * epsilon) -
            ((count + 1 : Nat) : Rational) * epsilon ^ 2) * (1 - epsilon) ^ count := by
          rewrite [NatCast.add, pow_succ]
          change (1 + ((count : Rational) + 1) * epsilon) * ((1 - epsilon) ^ count * (1 - epsilon)) = _
          generalize (1 - epsilon) ^ count = retainedPower
          ring1
        _ ≤ (1 + (count : Rational) * epsilon) * (1 - epsilon) ^ count :=
          Arithmetic.mul_le_mul_of_nonneg_right_direct subtract
            (Arithmetic.pow_nonneg_direct (Arithmetic.sub_nonneg_direct upper) count)
        _ ≤ 1 := bernoulli_product_le epsilon lower upper count

/-- Compute a finite contraction block from the same retained positive lower and upper denominator bounds. -/
@[expose] def block (lower upper : Rational) : Nat := Floor.ceilNat (upper / lower)

/-- Positive ordered denominator bounds make the same computed contraction block nonempty. -/
theorem block_pos (lower upper : Rational) (positive : 0 < lower) (ordered : lower ≤ upper) :
    0 < block lower upper := by
  have ratio : (1 : Rational) ≤ upper / lower :=
    (Field.le_div_iff_pos positive).mpr
      ((show (1 : Rational) * lower = lower by ring1).trans_le ordered)
  have ceiling := Floor.le_natCast_ceilNat_of_nonneg
    (Field.div_nonneg_direct (positive.le.trans ordered) positive.le)
  have cast : (1 : Rational) ≤ (block lower upper : Rational) := ratio.trans ceiling
  apply Nat.pos_of_ne_zero
  intro zero
  rewrite [zero, Nat.cast_zero] at cast
  exact (by decide : ¬ (1 : Rational) ≤ 0) cast

/-- The actual computed block contracts the original denominator residual by at least one half. -/
theorem block_power_le (lower upper : Rational) (positive : 0 < lower) (ordered : lower ≤ upper) :
    (1 - lower / upper) ^ block lower upper ≤ 1 / 2 := by
  have upperPositive := positive.trans_le ordered
  have epsilonPositive := Field.div_pos_direct positive upperPositive
  have epsilonUpper : lower / upper ≤ 1 :=
    (Field.div_le_iff_pos upperPositive).mpr (ordered.trans_eq (by ring1))
  have ceiling := Floor.le_natCast_ceilNat_of_nonneg
    (Field.div_nonneg_direct upperPositive.le positive.le)
  have reciprocal : (upper / lower) * (lower / upper) = 1 := by
    rewrite [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
    calc
      _ = (upper * upper⁻¹) * (lower⁻¹ * lower) := by ring1
      _ = 1 := by
        rewrite [Fraction.Field.mul_inv_cancel _ upperPositive.ne', Fraction.Field.inv_mul_cancel _ positive.ne']
        ring1
  have weighted : 1 ≤ (block lower upper : Rational) * (lower / upper) :=
    reciprocal.symm.trans_le (Arithmetic.mul_le_mul_of_nonneg_right_direct ceiling epsilonPositive.le)
  have coefficient : (2 : Rational) ≤ 1 + (block lower upper : Rational) * (lower / upper) :=
    (show (2 : Rational) = 1 + 1 by decide).trans_le
      (Arithmetic.add_le_add_direct (Basic.le_refl 1) weighted)
  have scaled := (Arithmetic.mul_le_mul_of_nonneg_right_direct coefficient
    (Arithmetic.pow_nonneg_direct (Arithmetic.sub_nonneg_direct epsilonUpper) (block lower upper))).trans
      (bernoulli_product_le (lower / upper) epsilonPositive.le epsilonUpper (block lower upper))
  exact (Field.le_div_iff_pos (by decide : (0 : Rational) < 2)).mpr
    ((show (1 - lower / upper) ^ block lower upper * 2 =
      2 * (1 - lower / upper) ^ block lower upper from Fraction.Field.mul_comm _ _).trans_le scaled)

/-- The same retained block gives half-power decay at every explicitly scheduled finite stage. -/
theorem scheduled_power_le (lower upper : Rational) (positive : 0 < lower) (ordered : lower ≤ upper)
    (stage : Nat) :
    (1 - lower / upper) ^ (block lower upper * (stage + 1)) ≤ (1 / 2 : Rational) ^ (stage + 1) := by
  have epsilonUpper : lower / upper ≤ 1 :=
    (Field.div_le_iff_pos (positive.trans_le ordered)).mpr (ordered.trans_eq (by ring1))
  rewrite [pow_mul]
  exact Arithmetic.pow_le_pow_direct
    (Arithmetic.pow_nonneg_direct (Arithmetic.sub_nonneg_direct epsilonUpper) (block lower upper))
    (block_power_le lower upper positive ordered) (stage + 1)

/-- Squared actual scheduled contraction residuals obey the same finite quarter-power allowance. -/
theorem scheduled_square_le (lower upper : Rational) (positive : 0 < lower) (ordered : lower ≤ upper)
    (stage : Nat) :
    ((1 - lower / upper) ^ (block lower upper * (stage + 1))) ^ 2 ≤ (1 / 4 : Rational) ^ (stage + 1) := by
  have epsilonUpper : lower / upper ≤ 1 :=
    (Field.div_le_iff_pos (positive.trans_le ordered)).mpr (ordered.trans_eq (by ring1))
  have bound := Arithmetic.pow_le_pow_direct
    (Arithmetic.pow_nonneg_direct (Arithmetic.sub_nonneg_direct epsilonUpper) _)
    (scheduled_power_le lower upper positive ordered stage) 2
  have halfSquare : ((1 / 2 : Rational) ^ (stage + 1)) ^ 2 = (1 / 4 : Rational) ^ (stage + 1) := by
    rewrite [pow_two, ← product_pow, show (1 / 2 : Rational) * (1 / 2) = 1 / 4 by decide]
    rfl
  exact bound.trans_eq halfSquare

/-- An actual denominator within the same retained bounds has the scheduled whole-cell residual estimate. -/
theorem denominator_residual_square_le (lower upper denominator : Rational) (positive : 0 < lower)
    (lowerBound : lower ≤ denominator) (upperBound : denominator ≤ upper) (stage : Nat) :
    ((1 - denominator / upper) ^ (block lower upper * (stage + 1))) ^ 2 ≤ (1 / 4 : Rational) ^ (stage + 1) := by
  have upperPositive := (positive.trans_le lowerBound).trans_le upperBound
  have divided : denominator / upper ≤ 1 :=
    (Field.div_le_iff_pos upperPositive).mpr (upperBound.trans_eq (by ring1))
  have residualNonnegative := Arithmetic.sub_nonneg_direct divided
  have residualBound := Arithmetic.sub_le_sub_left_direct (Field.divide_mono lowerBound upperPositive) 1
  have powerBound := Arithmetic.pow_le_pow_direct residualNonnegative residualBound (block lower upper * (stage + 1))
  exact (Arithmetic.pow_le_pow_direct (Arithmetic.pow_nonneg_direct residualNonnegative _) powerBound 2).trans
    (scheduled_square_le lower upper positive (lowerBound.trans upperBound) stage)

/-- The same actual denominator bounds pay the true reciprocal error's squared scheduled residual. -/
theorem inverse_residual_square_le (lower upper denominator : Rational) (positive : 0 < lower)
    (lowerBound : lower ≤ denominator) (upperBound : denominator ≤ upper) (stage : Nat) :
    (-denominator⁻¹ * (1 - denominator / upper) ^ (block lower upper * (stage + 1))) ^ 2 ≤
      (lower⁻¹) ^ 2 * (1 / 4 : Rational) ^ (stage + 1) := by
  have actualPositive := positive.trans_le lowerBound
  have inverseBound := Field.inv_le_inv_of_pos_direct positive lowerBound
  have inverseSquare := Arithmetic.pow_le_pow_direct (Field.inv_pos_direct actualPositive).le inverseBound 2
  have residual := denominator_residual_square_le lower upper denominator positive lowerBound upperBound stage
  exact (show (-denominator⁻¹ * (1 - denominator / upper) ^ (block lower upper * (stage + 1))) ^ 2 =
      (denominator⁻¹) ^ 2 * ((1 - denominator / upper) ^ (block lower upper * (stage + 1))) ^ 2 by
        generalize (1 - denominator / upper) ^ (block lower upper * (stage + 1)) = retainedPower
        ring1).trans_le
    (Arithmetic.mul_le_mul_direct inverseSquare residual (Arithmetic.sq_nonneg_direct _)
      (Arithmetic.sq_nonneg_direct _))

/-- The original positive denominator bounds make their retained contraction block at least one. -/
theorem one_le_block (lower upper : Rational) (positive : 0 < lower) (ordered : lower ≤ upper) :
    (1 : Rational) ≤ (block lower upper : Rational) := by
  have ratio : (1 : Rational) ≤ upper / lower :=
    (Field.le_div_iff_pos positive).mpr ((Fraction.Field.one_mul lower).trans_le ordered)
  exact ratio.trans (Floor.le_natCast_ceilNat_of_nonneg ((by decide : (0 : Rational) ≤ 1).trans ratio))

/-- A finite linear stage factor is paid by the same doubled natural power. -/
private theorem linear_stage_le (stage : Nat) :
    2 * (stage : Rational) + 3 ≤ 3 * (2 : Rational) ^ stage := by
  induction stage with
  | zero => decide
  | succ stage retained =>
    have natural : (0 : Rational) ≤ (stage : Rational) :=
      Fraction.Cast.Order.natCast_le_direct (m := 0) (n := stage) (Nat.zero_le stage)
    have extra : (0 : Rational) ≤ 2 * (stage : Rational) + 1 :=
      (Arithmetic.add_le_add_direct (Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 2) natural)
        (by decide : (0 : Rational) ≤ 1)).trans_eq (by ring1)
    have step : (2 : Rational) ≤ 2 * (stage : Rational) + 3 :=
      (Arithmetic.add_le_add_direct (Basic.le_refl (2 : Rational)) extra).trans_eq (by ring1)
    calc
      _ = (2 * (stage : Rational) + 3) + 2 := by rewrite [NatCast.add]; ring1
      _ ≤ (2 * (stage : Rational) + 3) + (2 * (stage : Rational) + 3) :=
        Arithmetic.add_le_add_direct (Basic.le_refl _) step
      _ = 2 * (2 * (stage : Rational) + 3) := by ring1
      _ ≤ 2 * (3 * (2 : Rational) ^ stage) :=
        Arithmetic.mul_le_mul_of_nonneg_left_direct retained (by decide)
      _ = _ := by rewrite [pow_succ]; ring1

/-- The original doubled block schedule pays the genuine differentiated finite remainder factor.

The factor is the actual successor polynomial depth, not an independent
error premise. A finite linear-power bound absorbs it in half-power decay.
-/
theorem weighted_residual_le (lower upper denominator : Rational) (positive : 0 < lower)
    (lowerBound : lower ≤ denominator) (upperBound : denominator ≤ upper) (stage : Nat) :
    (((block lower upper * (2 * stage + 2) + 1 : Nat) : Rational) *
      (1 - denominator / upper) ^ (block lower upper * (2 * stage + 2))) ≤
        3 * (block lower upper : Rational) * (1 / 2 : Rational) ^ stage := by
  have upperPositive := (positive.trans_le lowerBound).trans_le upperBound
  have ordered := lowerBound.trans upperBound
  have blockOne := one_le_block lower upper positive ordered
  have blockNonnegative : (0 : Rational) ≤ (block lower upper : Rational) :=
    (by decide : (0 : Rational) ≤ 1).trans blockOne
  have ratio : denominator / upper ≤ 1 :=
    (Field.div_le_iff_pos upperPositive).mpr (upperBound.trans_eq (by ring1))
  have residualNonnegative := Arithmetic.sub_nonneg_direct ratio
  have residualBound := Arithmetic.sub_le_sub_left_direct (Field.divide_mono lowerBound upperPositive) 1
  have power := (Arithmetic.pow_le_pow_direct residualNonnegative residualBound
    (block lower upper * (2 * stage + 2))).trans
      (scheduled_power_le lower upper positive ordered (2 * stage + 1))
  have shortened : (1 - denominator / upper) ^ (block lower upper * (2 * stage + 2)) ≤
      (1 / 2 : Rational) ^ (2 * stage) := by
    apply power.trans
    change (1 / 2 : Rational) ^ (2 * stage + 2) ≤ (1 / 2 : Rational) ^ (2 * stage)
    rewrite [pow_add]
    exact (Arithmetic.mul_le_mul_of_nonneg_left_direct (by decide : (1 / 2 : Rational) ^ 2 ≤ 1)
      (Arithmetic.pow_nonneg_direct (by decide) (2 * stage))).trans_eq (Fraction.Field.mul_one_direct _)
  have coefficient : ((block lower upper * (2 * stage + 2) + 1 : Nat) : Rational) ≤
      3 * (block lower upper : Rational) * (2 : Rational) ^ stage := by
    calc
      _ = (block lower upper : Rational) * (2 * (stage : Rational) + 2) + 1 := by
        rewrite [NatCast.add, NatCast.mul, NatCast.add, NatCast.mul]
        ring1
      _ ≤ (block lower upper : Rational) * (2 * (stage : Rational) + 2) + (block lower upper : Rational) :=
        Arithmetic.add_le_add_direct (Basic.le_refl _) blockOne
      _ = (block lower upper : Rational) * (2 * (stage : Rational) + 3) := by ring1
      _ ≤ (block lower upper : Rational) * (3 * (2 : Rational) ^ stage) :=
        Arithmetic.mul_le_mul_of_nonneg_left_direct (linear_stage_le stage) blockNonnegative
      _ = _ := by ring1
  have multiplied := Arithmetic.mul_le_mul_direct coefficient shortened
    (Arithmetic.pow_nonneg_direct residualNonnegative _) (Arithmetic.mul_nonneg_direct
      (Arithmetic.mul_nonneg_direct (by decide) blockNonnegative) (Arithmetic.pow_nonneg_direct (by decide) _))
  calc
    _ ≤ (3 * (block lower upper : Rational) * (2 : Rational) ^ stage) *
        (1 / 2 : Rational) ^ (2 * stage) := multiplied
    _ = 3 * (block lower upper : Rational) *
        ((2 : Rational) ^ stage * ((1 / 2 : Rational) ^ 2) ^ stage) := by rewrite [pow_mul]; ring1
    _ = _ := by
      rewrite [← product_pow, show (2 : Rational) * (1 / 2 : Rational) ^ 2 = 1 / 2 by decide]
      rfl

/-- The same actual differentiated remainder has its squared quarter-power payment. -/
theorem weighted_residual_square_le (lower upper denominator : Rational) (positive : 0 < lower)
    (lowerBound : lower ≤ denominator) (upperBound : denominator ≤ upper) (stage : Nat) :
    (((block lower upper * (2 * stage + 2) + 1 : Nat) : Rational) *
      (1 - denominator / upper) ^ (block lower upper * (2 * stage + 2))) ^ 2 ≤
        (9 * (block lower upper : Rational) ^ 2) * (1 / 4 : Rational) ^ stage := by
  have upperPositive := (positive.trans_le lowerBound).trans_le upperBound
  have ratio : denominator / upper ≤ 1 :=
    (Field.div_le_iff_pos upperPositive).mpr (upperBound.trans_eq (by ring1))
  have nonnegative := Arithmetic.mul_nonneg_direct
    (Fraction.Cast.Order.natCast_le_direct (m := 0)
      (n := block lower upper * (2 * stage + 2) + 1) (Nat.zero_le _))
    (Arithmetic.pow_nonneg_direct (Arithmetic.sub_nonneg_direct ratio) (block lower upper * (2 * stage + 2)))
  have square := Arithmetic.pow_le_pow_direct nonnegative
    (weighted_residual_le lower upper denominator positive lowerBound upperBound stage) 2
  have power : ((1 / 2 : Rational) ^ stage) ^ 2 = (1 / 4 : Rational) ^ stage := by
    rewrite [pow_two, ← product_pow, show (1 / 2 : Rational) * (1 / 2) = 1 / 4 by decide]
    rfl
  exact square.trans_eq (by rewrite [pow_two, ← power]; ring1)

/-- The successor power at the same derivative schedule has its genuine quarter-power payment. -/
theorem successor_residual_square_le (lower upper denominator : Rational) (positive : 0 < lower)
    (lowerBound : lower ≤ denominator) (upperBound : denominator ≤ upper) (stage : Nat) :
    ((1 - denominator / upper) ^ (block lower upper * (2 * stage + 2) + 1)) ^ 2 ≤
      (1 / 4 : Rational) ^ stage := by
  have upperPositive := (positive.trans_le lowerBound).trans_le upperBound
  have ratio : denominator / upper ≤ 1 :=
    (Field.div_le_iff_pos upperPositive).mpr (upperBound.trans_eq (by ring1))
  have nonnegative := Arithmetic.sub_nonneg_direct ratio
  have bounded : 1 - denominator / upper ≤ 1 := by
    have divided := Field.div_nonneg_direct (positive.trans_le lowerBound).le upperPositive.le
    exact (Arithmetic.sub_le_sub_left_direct divided 1).trans_eq (by ring1)
  have successor : (1 - denominator / upper) ^ (block lower upper * (2 * stage + 2) + 1) ≤
      (1 - denominator / upper) ^ (block lower upper * (2 * stage + 2)) := by
    rewrite [pow_succ]
    exact (Arithmetic.mul_le_mul_of_nonneg_left_direct bounded
      (Arithmetic.pow_nonneg_direct nonnegative _)).trans_eq (Fraction.Field.mul_one_direct _)
  have square := Arithmetic.pow_le_pow_direct (Arithmetic.pow_nonneg_direct nonnegative _) successor 2
  have retained := denominator_residual_square_le lower upper denominator positive lowerBound upperBound (2 * stage + 1)
  have order : stage ≤ 2 * stage + 2 := by omega0
  have decay := quarterRadius_antitone
    (show (0 : Rational) ≤ 1 by decide) order
  rewrite [quarterRadius_eq_mul_pow,
    quarterRadius_eq_mul_pow,
    Fraction.Field.one_mul, Fraction.Field.one_mul] at decay
  exact square.trans (retained.trans decay)

end Purelib.Data.Rat.Geometric.Contraction
