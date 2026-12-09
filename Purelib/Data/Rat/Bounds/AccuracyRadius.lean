module
import Purelib.Data.Rat.Fraction
public import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Arithmetic
public import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Tactic.Ring

/-!
# Explicit rational accuracy radii

The minimum of one and one quarter of a rational target defines an explicit
radius. Positivity of the target gives positivity of the radius and a strict
upper bound on its square.
-/

namespace Purelib.Data.Rat.Bounds.AccuracyRadius

open Purelib.Data.Rat
open Fraction.Order

/-- Choose the smaller of one and one quarter of a rational target as an explicit radius.

For a positive target, both inputs to the minimum are positive. Its upper
bounds by one and by one quarter of the target make its square strictly
smaller than the target. -/
@[expose] public def accuracyRadius (target : Fraction.Rational) : Fraction.Rational :=
  min 1 (target / 4)

/-- The explicit accuracy radius is positive when its target is positive.

Both one and the positive target divided by four are strictly positive.
The retained minimum chooses one of these original rational inputs. -/
public theorem accuracyRadius_pos {target : Fraction.Rational} (positive : 0 < target) :
    0 < accuracyRadius target := by
  exact Basic.lt_min (by decide)
    (Field.div_pos_direct positive (by decide))

/-- The square of the explicit accuracy radius is strictly below its positive target.

The retained radius is bounded by one and by one quarter of the target.
Its square is therefore at most the radius, whose strict comparison with
four times itself gives the stated bound using target positivity. -/
public theorem accuracyRadius_sq_lt {target : Fraction.Rational} (positive : 0 < target) :
    accuracyRadius target ^ 2 < target := by
  let radius := accuracyRadius target
  have radiusPositive : 0 < radius := accuracyRadius_pos positive
  have radiusLeOne : radius ≤ 1 := Basic.min_le_left _ _
  have radiusLeQuarter : radius ≤ target / 4 := Basic.min_le_right _ _
  have radiusSquareLe : radius ^ 2 ≤ radius := by
    rw [pow_two]
    exact (Arithmetic.mul_le_mul_of_nonneg_right_direct
      radiusLeOne radiusPositive.le).trans_eq
        (Fraction.Field.one_mul radius)
  have radiusLtFourRadius : radius < 4 * radius := by
    calc
      radius = 1 * radius :=
        (Fraction.Field.one_mul radius).symm
      _ < 4 * radius :=
        Arithmetic.mul_lt_mul_of_pos_right_direct
          (by decide) radiusPositive
  have fourRadiusLe : 4 * radius ≤ target := by
    have divided :=
      (Field.le_div_iff_pos
        (by decide : (0 : Fraction.Rational) < 4)).mp radiusLeQuarter
    calc
      4 * radius = radius * 4 :=
        Fraction.Field.mul_comm _ _
      _ ≤ target := divided
  exact radiusSquareLe.trans_lt (radiusLtFourRadius.trans_le fourRadiusLe)

/-- Choose a positive scale below a ceiling and a squared-distance budget.

The retained half-ceiling and the existing accuracy radius for half the
target give an explicit rational scale without selecting a square root.
-/
@[expose] public def boundedAccuracyRadius (ceiling target : Fraction.Rational) : Fraction.Rational :=
  min (ceiling / 2) (accuracyRadius (target / 2))

/-- A positive ceiling and target give a positive bounded accuracy radius. -/
public theorem boundedAccuracyRadius_pos {ceiling target : Fraction.Rational}
    (ceilingPositive : 0 < ceiling) (targetPositive : 0 < target) :
    0 < boundedAccuracyRadius ceiling target :=
  Basic.lt_min (Field.div_pos_direct ceilingPositive (by decide))
    (accuracyRadius_pos (Field.div_pos_direct targetPositive (by decide)))

/-- The bounded accuracy radius is strictly below its positive ceiling. -/
public theorem boundedAccuracyRadius_lt {ceiling target : Fraction.Rational}
    (ceilingPositive : 0 < ceiling) : boundedAccuracyRadius ceiling target < ceiling := by
  have halfSmall : ceiling / 2 < ceiling := by
    apply (Field.div_lt_iff_pos (show (0 : Fraction.Rational) < 2 by decide)).mpr
    calc
      ceiling = ceiling * 1 := (Fraction.Field.mul_one_direct ceiling).symm
      _ < ceiling * 2 := Arithmetic.mul_lt_mul_of_pos_left_direct ceilingPositive (by decide)
  exact (Basic.min_le_left _ _).trans_lt halfSmall

/-- Twice the square of the bounded radius is below the positive target. -/
public theorem two_mul_boundedAccuracyRadius_sq_lt {ceiling target : Fraction.Rational}
    (ceilingPositive : 0 < ceiling) (targetPositive : 0 < target) :
    2 * boundedAccuracyRadius ceiling target ^ 2 < target := by
  let radius := boundedAccuracyRadius ceiling target
  have radiusPositive : 0 < radius := boundedAccuracyRadius_pos ceilingPositive targetPositive
  have radiusLe : radius ≤ accuracyRadius (target / 2) := Basic.min_le_right _ _
  have halfPositive : 0 < target / 2 := Field.div_pos_direct targetPositive (by decide)
  have squareSmall : radius ^ 2 < target / 2 :=
    (Arithmetic.pow_le_pow_direct radiusPositive.le radiusLe 2).trans_lt (accuracyRadius_sq_lt halfPositive)
  calc
    2 * radius ^ 2 < 2 * (target / 2) :=
      Arithmetic.mul_lt_mul_of_pos_left_direct (by decide) squareSmall
    _ = target := by
      rw [Fraction.Field.mul_comm (2 : Fraction.Rational) (target / 2),
        Fraction.Field.div_mul_cancel_of_ne target 2 (by decide)]

/-- Input radius for an absolute output tolerance and a squared Lipschitz factor, capped at one. -/
@[expose] public def sensitivityRadius (factor tolerance : Fraction.Rational) : Fraction.Rational :=
  min 1 (tolerance / (factor + 1))

/-- A nonnegative squared sensitivity gives a positive input radius for every positive output tolerance. -/
public theorem sensitivityRadius_pos {factor tolerance : Fraction.Rational} (nonnegative : 0 ≤ factor)
    (positive : 0 < tolerance) : 0 < sensitivityRadius factor tolerance :=
  Basic.lt_min (by decide) (Field.div_pos_direct positive
    (Arithmetic.add_pos_of_nonneg_of_pos_direct nonnegative (by decide)))

/-- The same radius pays the squared output tolerance without extracting a square root of the sensitivity. -/
public theorem sensitivityRadius_paid {factor tolerance : Fraction.Rational} (nonnegative : 0 ≤ factor)
    (positive : 0 < tolerance) : factor * sensitivityRadius factor tolerance ^ 2 ≤ tolerance ^ 2 := by
  have pos : 0 < factor + 1 := Arithmetic.add_pos_of_nonneg_of_pos_direct nonnegative (by decide)
  have bounded : factor ≤ (factor + 1) ^ 2 := by
    apply Arithmetic.le_of_sub_nonneg_direct
    exact (add_nonneg (add_nonneg (Arithmetic.sq_nonneg_direct factor) nonnegative)
      (by decide : (0 : Fraction.Rational) ≤ 1)).trans_eq (by ring1)
  have step := Arithmetic.pow_le_pow_direct (sensitivityRadius_pos nonnegative positive).le
    (Basic.min_le_right 1 (tolerance / (factor + 1))) 2
  calc
    _ ≤ factor * (tolerance / (factor + 1)) ^ 2 := Arithmetic.mul_le_mul_of_nonneg_left_direct step nonnegative
    _ ≤ (factor + 1) ^ 2 * (tolerance / (factor + 1)) ^ 2 :=
      Arithmetic.mul_le_mul_of_nonneg_right_direct bounded (Arithmetic.sq_nonneg_direct _)
    _ = ((tolerance / (factor + 1)) * (factor + 1)) ^ 2 := by ring1
    _ = tolerance ^ 2 := congrArg (fun q => q ^ 2) (Fraction.Field.div_mul_cancel_of_ne _ _ pos.ne')

end Purelib.Data.Rat.Bounds.AccuracyRadius
