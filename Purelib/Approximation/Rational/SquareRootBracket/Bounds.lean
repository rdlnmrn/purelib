module

public import Purelib.Approximation.Rational.SquareRootBracket
import Purelib.Data.Rat.Bounds.Square
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Tactic.Ring

/-!
# Comparisons of retained positive square-root brackets

The original integer-floor brackets remain the numerical data. Their square
certificates give ordered range transport and quantitative sensitivity to a
genuine change of the original positive targets, without selecting roots.
-/

public section

namespace Purelib.Approximation.Rational.SquareRootBracket.KernelApproximation.SqrtBracket

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.NumberTheory.SquareClass.Rational.Basic.TheoremSixtyTwo (PositiveSquareClassRepresentative)

variable {firstTarget lastTarget : PositiveSquareClassRepresentative} {firstScale lastScale : Nat}

/-- Ordered original targets order the lower endpoint of the first bracket below the upper endpoint of the last. -/
theorem lower_le_upper (first : SqrtBracket firstTarget firstScale) (last : SqrtBracket lastTarget lastScale)
    (ordered : firstTarget.representative.value ≤ lastTarget.representative.value) : first.lower ≤ last.upper :=
  Arithmetic.le_of_sq_le_sq_direct last.upper_positive.le
    (first.lower_square_le.trans (ordered.trans last.value_lt_upper_square.le))

/-- Every original bracket has width at most the reciprocal of its requested denominator refinement. -/
theorem width_le (bracket : SqrtBracket firstTarget firstScale) :
    bracket.upper - bracket.lower ≤ 1 / ((firstScale + 1 : Nat) : Rational) := by
  have denominatorBound : firstScale + 1 ≤ bracket.denominator := by
    rewrite [bracket.denominator_eq]
    have product := Nat.mul_le_mul_right (firstScale + 1) firstTarget.denominator_positive
    exact (Nat.one_mul (firstScale + 1)).symm.trans_le product
  rewrite [bracket.width_eq]
  exact Fraction.Order.Field.div_le_div_of_nonneg_left_direct (by decide)
    (Fraction.Cast.Order.natCast_pos_direct (Nat.succ_pos firstScale))
    (Fraction.Cast.Order.natCast_le_direct denominatorBound)

/-- The original upper root reading has the displayed nonnegative squared-density residual. -/
theorem square_residual (bracket : SqrtBracket firstTarget firstScale) :
    0 ≤ bracket.upper ^ 2 - firstTarget.representative.value ∧
      bracket.upper ^ 2 - firstTarget.representative.value ≤
        (2 * firstTarget.representative.value + 3) / ((firstScale + 1 : Nat) : Rational) :=
  ⟨Arithmetic.sub_nonneg_direct bracket.value_lt_upper_square.le,
    sqrtBracket_square_error_le firstTarget firstScale bracket⟩

/-- A positive rational upper density and an independent original bracket have a paid reading distance.

The two square residuals concern the same actual positive target. Its genuine
root floor bounds both readings below, so the separate density and bracket
payments control their signed difference without selecting a square root.
-/
theorem density_difference_sq_le (bracket : SqrtBracket firstTarget firstScale)
    (density floor residual : Rational) (densityPositive : 0 < density) (floorPositive : 0 < floor)
    (floorBound : floor ^ 2 ≤ firstTarget.representative.value)
    (densityUpper : firstTarget.representative.value ≤ density ^ 2)
    (densityResidual : density ^ 2 - firstTarget.representative.value ≤ residual) :
    (density - bracket.upper) ^ 2 ≤
      ((residual + (2 * firstTarget.representative.value + 3) /
        ((firstScale + 1 : Nat) : Rational)) / floor) ^ 2 := by
  let bracketResidual := (2 * firstTarget.representative.value + 3) /
    ((firstScale + 1 : Nat) : Rational)
  have densityBudget := (Arithmetic.sub_nonneg_direct densityUpper).trans densityResidual
  have bracketBudget := bracket.square_residual.1.trans bracket.square_residual.2
  have combined : 0 ≤ residual + bracketResidual := by
    exact (show (0 : Rational) = 0 + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct densityBudget bracketBudget)
  have bracketFloor := Arithmetic.le_of_sq_le_sq_direct bracket.upper_positive.le
    (floorBound.trans bracket.value_lt_upper_square.le)
  have densityFloor := Arithmetic.le_of_sq_le_sq_direct densityPositive.le (floorBound.trans densityUpper)
  have firstError := (Arithmetic.sub_le_sub_direct (Fraction.Order.Basic.le_refl (density ^ 2))
    bracket.value_lt_upper_square.le).trans densityResidual
  have lastError := (Arithmetic.sub_le_sub_direct (Fraction.Order.Basic.le_refl (bracket.upper ^ 2))
    densityUpper).trans bracket.square_residual.2
  have firstPaid : density ^ 2 - bracket.upper ^ 2 ≤ residual + bracketResidual :=
    firstError.trans ((show residual = residual + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct (Fraction.Order.Basic.le_refl residual) bracketBudget))
  have lastPaid : bracket.upper ^ 2 - density ^ 2 ≤ residual + bracketResidual :=
    lastError.trans ((show bracketResidual = 0 + bracketResidual by ring1).trans_le
      (Arithmetic.add_le_add_direct densityBudget (Fraction.Order.Basic.le_refl bracketResidual)))
  have upper := Bounds.Square.difference_le_of_square_error density bracket.upper floor _
    densityPositive.le floorPositive bracketFloor combined firstPaid
  have reverse := Bounds.Square.difference_le_of_square_error bracket.upper density floor _
    bracket.upper_positive.le floorPositive densityFloor combined lastPaid
  have lower := Arithmetic.neg_le_neg_direct reverse
  exact Bounds.Square.sq_le_sq_of_bounds (lower.trans_eq (by ring1)) upper

/-- Genuine target variation and separate residual payments bound a positive density against an independent bracket.

The density's squared target and the retained bracket's original target may
vary. Their two signed variation bounds and positive floors pay the actual
reading distance without assigning a square root or differentiating a bracket.
-/
theorem density_difference_sq_le_of_variation (bracket : SqrtBracket firstTarget firstScale)
    (densityTarget density floor variation residual radius : Rational)
    (densityPositive : 0 < density) (floorPositive : 0 < floor)
    (variationNonnegative : 0 ≤ variation)
    (firstFloor : floor ^ 2 ≤ densityTarget)
    (lastFloor : floor ^ 2 ≤ firstTarget.representative.value)
    (upper : densityTarget ≤ density ^ 2)
    (residualPaid : density ^ 2 - densityTarget ≤ residual)
    (forward : densityTarget - firstTarget.representative.value ≤ variation)
    (backward : firstTarget.representative.value - densityTarget ≤ variation)
    (densityPaid : (residual + variation) / floor ≤ radius)
    (bracketPaid : ((2 * firstTarget.representative.value + 3) /
      ((firstScale + 1 : Nat) : Rational) + variation) / floor ≤ radius) :
    (density - bracket.upper) ^ 2 ≤ radius ^ 2 := by
  have densityFloor := Arithmetic.le_of_sq_le_sq_direct densityPositive.le (firstFloor.trans upper)
  have bracketFloor := Arithmetic.le_of_sq_le_sq_direct bracket.upper_positive.le
    (lastFloor.trans bracket.value_lt_upper_square.le)
  have densityError : density ^ 2 - bracket.upper ^ 2 ≤ residual + variation := by
    calc
      _ ≤ density ^ 2 - firstTarget.representative.value :=
        Arithmetic.sub_le_sub_direct (Fraction.Order.Basic.le_refl _)
          bracket.value_lt_upper_square.le
      _ = (density ^ 2 - densityTarget) +
          (densityTarget - firstTarget.representative.value) := by ring1
      _ ≤ _ := Arithmetic.add_le_add_direct residualPaid forward
  have bracketError : bracket.upper ^ 2 - density ^ 2 ≤
      (2 * firstTarget.representative.value + 3) / ((firstScale + 1 : Nat) : Rational) + variation := by
    calc
      _ ≤ bracket.upper ^ 2 - densityTarget :=
        Arithmetic.sub_le_sub_direct (Fraction.Order.Basic.le_refl _) upper
      _ = (bracket.upper ^ 2 - firstTarget.representative.value) +
          (firstTarget.representative.value - densityTarget) := by ring1
      _ ≤ _ := Arithmetic.add_le_add_direct bracket.square_residual.2 backward
  have residualNonnegative := (Arithmetic.sub_nonneg_direct upper).trans residualPaid
  have densityUpper := (Bounds.Square.difference_le_of_square_error _ _ _ _ densityPositive.le
    floorPositive bracketFloor
    ((show (0 : Rational) = 0 + 0 by rfl).trans_le
      (Arithmetic.add_le_add_direct residualNonnegative variationNonnegative)) densityError).trans densityPaid
  have bracketUpper := (Bounds.Square.difference_le_of_square_error _ _ _ _ bracket.upper_positive.le
    floorPositive densityFloor
    ((show (0 : Rational) = 0 + 0 by rfl).trans_le
      (Arithmetic.add_le_add_direct (bracket.square_residual.1.trans bracket.square_residual.2)
        variationNonnegative)) bracketError).trans bracketPaid
  have lower : -radius ≤ density - bracket.upper :=
    (Arithmetic.neg_le_neg_direct bracketUpper).trans_eq (by ring1)
  exact Bounds.Square.sq_le_sq_of_bounds lower densityUpper

/-- The upper root readings respond quantitatively to a true signed target variation and positive root floor.

Only the first bracket's actual squared-density residual enters this
one-sided estimate. The last target's genuine floor bounds the sum of the
positive root readings below; no square-root value or derivative is assumed.
-/
theorem upper_sub_le (first : SqrtBracket firstTarget firstScale) (last : SqrtBracket lastTarget lastScale)
    (floor variation : Rational) (floorPositive : 0 < floor) (variationNonnegative : 0 ≤ variation)
    (floorBound : floor ^ 2 ≤ lastTarget.representative.value)
    (targetVariation : firstTarget.representative.value - lastTarget.representative.value ≤ variation) :
    first.upper - last.upper ≤
      (variation + (2 * firstTarget.representative.value + 3) /
        ((firstScale + 1 : Nat) : Rational)) / floor := by
  let residual := (2 * firstTarget.representative.value + 3) / ((firstScale + 1 : Nat) : Rational)
  have residualNonnegative : 0 ≤ residual :=
    first.square_residual.1.trans first.square_residual.2
  have budgetNonnegative := Arithmetic.add_le_add_direct variationNonnegative residualNonnegative
  rewrite [Purelib.Data.Rat.Fraction.Field.zero_add] at budgetNonnegative
  by_cases ordered : first.upper ≤ last.upper
  · have nonpositive := Arithmetic.sub_le_sub_direct ordered
      (Fraction.Order.Basic.le_refl last.upper)
    have zero : last.upper - last.upper = 0 := by ring1
    rewrite [zero] at nonpositive
    exact nonpositive.trans (Fraction.Order.Field.div_nonneg_direct budgetNonnegative floorPositive.le)
  · have differencePositive := Arithmetic.sub_pos_direct (Arithmetic.lt_of_not_ge_direct ordered)
    have lastFloor : floor ≤ last.upper := Arithmetic.le_of_sq_le_sq_direct last.upper_positive.le
      (floorBound.trans last.value_lt_upper_square.le)
    have sumFloor : floor ≤ first.upper + last.upper := by
      have bound := Arithmetic.add_le_add_direct first.upper_positive.le lastFloor
      rewrite [Purelib.Data.Rat.Fraction.Field.zero_add] at bound
      exact bound
    apply (Fraction.Order.Field.le_div_iff_pos floorPositive).mpr
    calc
      (first.upper - last.upper) * floor ≤ (first.upper - last.upper) * (first.upper + last.upper) :=
        Arithmetic.mul_le_mul_of_nonneg_left_direct sumFloor differencePositive.le
      _ = first.upper ^ 2 - last.upper ^ 2 := by ring1
      _ ≤ (firstTarget.representative.value + residual) - lastTarget.representative.value := by
        have firstSquare : first.upper ^ 2 ≤ firstTarget.representative.value + residual := by
          have bound := Arithmetic.add_le_add_direct first.square_residual.2
            (Fraction.Order.Basic.le_refl firstTarget.representative.value)
          have normalize : first.upper ^ 2 - firstTarget.representative.value +
              firstTarget.representative.value = first.upper ^ 2 := by ring1
          rewrite [normalize] at bound
          exact bound.trans_eq (by ring1)
        exact Arithmetic.sub_le_sub_direct firstSquare last.value_lt_upper_square.le
      _ = firstTarget.representative.value - lastTarget.representative.value + residual := by ring1
      _ ≤ variation + residual := Arithmetic.add_le_add_direct targetVariation (Fraction.Order.Basic.le_refl _)

/-- Two upper readings of the same target differ by at most the first bracket's exact width. -/
theorem upper_sub_le_width (first : SqrtBracket firstTarget firstScale)
    (last : SqrtBracket firstTarget lastScale) : first.upper - last.upper ≤ first.upper - first.lower :=
  Arithmetic.sub_le_sub_direct (Fraction.Order.Basic.le_refl _)
    (first.lower_le_upper last (Fraction.Order.Basic.le_refl _))

/-- Actual positive scaling of the two targets bounds both signed upper-reading discrepancies.

The two original brackets remain independent objects at their retained
stages. The target equation is a genuine squared-density scaling, and each
direction uses only its own original bracket residual payment. No scaled
root object, assigned square root or desired reading equality is assumed.
-/
theorem scaled_upper_sub_le (first : SqrtBracket firstTarget firstScale)
    (last : SqrtBracket lastTarget lastScale) (factor floor : Rational)
    (factorPositive : 0 < factor) (floorPositive : 0 < floor)
    (lastFloor : floor ^ 2 ≤ lastTarget.representative.value)
    (targets : firstTarget.representative.value = factor ^ 2 * lastTarget.representative.value) :
    first.upper - factor * last.upper ≤
        ((2 * firstTarget.representative.value + 3) / ((firstScale + 1 : Nat) : Rational)) / (factor * floor) ∧
      factor * last.upper - first.upper ≤
        (factor ^ 2 * ((2 * lastTarget.representative.value + 3) /
          ((lastScale + 1 : Nat) : Rational))) / (factor * floor) := by
  have firstError := first.square_residual
  have lastError := last.square_residual
  have firstBudget := firstError.1.trans firstError.2
  have lastBudget := lastError.1.trans lastError.2
  have factorSquare := Arithmetic.sq_nonneg_direct factor
  have floorScaled := Arithmetic.mul_pos_direct factorPositive floorPositive
  have lastRootFloor := Arithmetic.le_of_sq_le_sq_direct last.upper_positive.le
    (lastFloor.trans last.value_lt_upper_square.le)
  have lastScaledFloor := Arithmetic.mul_le_mul_of_nonneg_left_direct lastRootFloor factorPositive.le
  have firstFloor : (factor * floor) ^ 2 ≤ firstTarget.representative.value := by
    calc
      _ = factor ^ 2 * floor ^ 2 := by ring1
      _ ≤ factor ^ 2 * lastTarget.representative.value :=
        Arithmetic.mul_le_mul_of_nonneg_left_direct lastFloor factorSquare
      _ = _ := targets.symm
  have firstRootFloor := Arithmetic.le_of_sq_le_sq_direct first.upper_positive.le
    (firstFloor.trans first.value_lt_upper_square.le)
  have scaledSquare : firstTarget.representative.value ≤ (factor * last.upper) ^ 2 := by
    calc
      _ = factor ^ 2 * lastTarget.representative.value := targets
      _ ≤ factor ^ 2 * last.upper ^ 2 :=
        Arithmetic.mul_le_mul_of_nonneg_left_direct last.value_lt_upper_square.le factorSquare
      _ = _ := by ring1
  have forwardError : first.upper ^ 2 - (factor * last.upper) ^ 2 ≤
      (2 * firstTarget.representative.value + 3) / ((firstScale + 1 : Nat) : Rational) :=
    (Arithmetic.sub_le_sub_direct (Fraction.Order.Basic.le_refl _) scaledSquare).trans firstError.2
  have backwardError : (factor * last.upper) ^ 2 - first.upper ^ 2 ≤
      factor ^ 2 * ((2 * lastTarget.representative.value + 3) / ((lastScale + 1 : Nat) : Rational)) := by
    calc
      _ ≤ (factor * last.upper) ^ 2 - firstTarget.representative.value :=
        Arithmetic.sub_le_sub_direct (Fraction.Order.Basic.le_refl _) first.value_lt_upper_square.le
      _ = factor ^ 2 * (last.upper ^ 2 - lastTarget.representative.value) := by
        rewrite [targets]
        ring1
      _ ≤ _ := Arithmetic.mul_le_mul_of_nonneg_left_direct lastError.2 factorSquare
  exact ⟨Bounds.Square.difference_le_of_square_error _ _ _ _ first.upper_positive.le floorScaled lastScaledFloor
      firstBudget
      forwardError,
    Bounds.Square.difference_le_of_square_error _ _ _ _
      (Arithmetic.mul_nonneg_direct factorPositive.le last.upper_positive.le)
      floorScaled firstRootFloor (Arithmetic.mul_nonneg_direct factorSquare lastBudget) backwardError⟩

end Purelib.Approximation.Rational.SquareRootBracket.KernelApproximation.SqrtBracket
