module

public import Purelib.Data.Gaussian.Cast
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Norm.Weighted
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Fraction.Order

/-!
# Rational clearances for Gaussian quadrance

A positive rational margin gives an explicit positive squared-displacement
budget. Every displacement inside that budget changes the original
quadrance by less than the margin in either direction. The calculation uses
weighted two-term bounds and retains the original Gaussian value.
-/

public section

namespace Purelib.Data.Gaussian.Norm.Stability

open Purelib.Data.Gaussian
open Purelib.Data.Rat

/-- Compute a squared-displacement budget for a prescribed quadrance margin.

The rational weight allocates half the margin to the original quadrance
and half to the displacement. Positivity requires only a positive margin.
-/
@[expose] def perturbationDistanceSq (center : Basic.Canonical)
    (margin : Fraction.Rational) : Fraction.Rational :=
  let weight := (margin / 2) / (1 + Basic.normSq center)
  (margin / 2) * weight / (1 + weight)

/-- A positive quadrance margin produces a positive displacement budget. -/
theorem perturbationDistanceSq_pos (center : Basic.Canonical)
    {margin : Fraction.Rational} (positive : 0 < margin) :
    0 < perturbationDistanceSq center margin := by
  have halfPositive := Field.div_pos_direct positive
    (by decide : (0 : Fraction.Rational) < 2)
  have denominatorPositive : 0 < 1 + Basic.normSq center :=
    (by decide : (0 : Fraction.Rational) < 1).trans_le
      (le_add_of_nonneg_right (Basic.normSq_nonneg center))
  have weightPositive := Field.div_pos_direct
    halfPositive denominatorPositive
  unfold perturbationDistanceSq
  exact Field.div_pos_direct
    (Arithmetic.mul_pos_direct halfPositive weightPositive)
    ((by decide : (0 : Fraction.Rational) < 1).trans_le
      (le_add_of_nonneg_right weightPositive.le))

/-- The weighted quadrance loss is strictly below its prescribed margin. -/
private theorem weighted_loss_lt {center displacement : Basic.Canonical}
    {margin : Fraction.Rational} (positive : 0 < margin)
    (small : Basic.normSq displacement < perturbationDistanceSq center margin) :
    let weight := (margin / 2) / (1 + Basic.normSq center)
    weight * Basic.normSq center +
      ((weight + 1) / weight) * Basic.normSq displacement < margin := by
  let weight := (margin / 2) / (1 + Basic.normSq center)
  have halfPositive := Field.div_pos_direct positive
    (by decide : (0 : Fraction.Rational) < 2)
  have denominatorPositive : 0 < 1 + Basic.normSq center :=
    (by decide : (0 : Fraction.Rational) < 1).trans_le
      (le_add_of_nonneg_right (Basic.normSq_nonneg center))
  have weightPositive : 0 < weight :=
    Field.div_pos_direct halfPositive denominatorPositive
  have onePlusPositive : 0 < 1 + weight :=
    (by decide : (0 : Fraction.Rational) < 1).trans_le
      (le_add_of_nonneg_right weightPositive.le)
  have baseline : weight * Basic.normSq center ≤ margin / 2 := by
    calc
      weight * Basic.normSq center ≤
          weight * (1 + Basic.normSq center) :=
        Arithmetic.mul_le_mul_of_nonneg_left_direct
          (le_add_of_nonneg_left (by decide)) weightPositive.le
      _ = margin / 2 :=
        Fraction.Field.div_mul_cancel_of_ne _ _ denominatorPositive.ne'
  have scaled : Basic.normSq displacement * (1 + weight) <
      (margin / 2) * weight :=
    (Field.lt_div_iff_pos onePlusPositive).mp small
  have loss : ((weight + 1) / weight) * Basic.normSq displacement <
      margin / 2 := by
    apply Arithmetic.lt_of_mul_lt_mul_right_direct
      (c := weight) _ weightPositive
    calc
      ((weight + 1) / weight) * Basic.normSq displacement * weight =
          ((weight + 1) / weight * weight) * Basic.normSq displacement := by ring1
      _ = (weight + 1) * Basic.normSq displacement := by
        rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ weightPositive.ne']
        rfl
      _ = Basic.normSq displacement * (1 + weight) := by ring1
      _ < (margin / 2) * weight := scaled
  calc
    weight * Basic.normSq center +
        ((weight + 1) / weight) * Basic.normSq displacement ≤
      margin / 2 + ((weight + 1) / weight) * Basic.normSq displacement :=
      Arithmetic.add_le_add_direct baseline (Basic.le_refl _)
    _ < margin / 2 + margin / 2 :=
      Arithmetic.add_lt_add_left_direct loss _
    _ = (margin / 2) * 2 := by ring1
    _ = margin := Fraction.Field.div_mul_cancel_of_ne _ _ (by decide)

/-- A displacement inside the computed budget increases quadrance by less than the margin. -/
theorem normSq_add_lt_of_distance {center displacement : Basic.Canonical}
    {margin : Fraction.Rational} (positive : 0 < margin)
    (small : Basic.normSq displacement < perturbationDistanceSq center margin) :
    Basic.normSq (center + displacement) < Basic.normSq center + margin := by
  let weight := (margin / 2) / (1 + Basic.normSq center)
  have weightPositive : 0 < weight :=
    Field.div_pos_direct
      (Field.div_pos_direct positive (by decide))
      ((by decide : (0 : Fraction.Rational) < 1).trans_le
        (le_add_of_nonneg_right (Basic.normSq_nonneg center)))
  calc
    Basic.normSq (center + displacement) ≤
        (weight + 1) * Basic.normSq center +
          ((weight + 1) / weight) * Basic.normSq displacement :=
      Weighted.normSq_add_le_parameter weight weightPositive center displacement
    _ = Basic.normSq center +
        (weight * Basic.normSq center +
          ((weight + 1) / weight) * Basic.normSq displacement) := by ring1
    _ < Basic.normSq center + margin :=
      Arithmetic.add_lt_add_left_direct (weighted_loss_lt positive small) _

/-- A displacement inside the computed budget decreases quadrance by less than the margin. -/
theorem normSq_lt_add_of_distance {center displacement : Basic.Canonical}
    {margin : Fraction.Rational} (positive : 0 < margin)
    (small : Basic.normSq displacement < perturbationDistanceSq center margin) :
    Basic.normSq center < Basic.normSq (center + displacement) + margin := by
  have oppositeSmall : Basic.normSq (-displacement) <
      perturbationDistanceSq center margin := by
    rewrite [Basic.normSq_neg]
    exact small
  have opposite := normSq_add_lt_of_distance positive oppositeSmall
  have differenceBound : Basic.normSq center - Basic.normSq (center + displacement) <
      margin := by
    calc
      Basic.normSq center - Basic.normSq (center + displacement) ≤
          Basic.normSq center - Basic.normSq (center + displacement) +
            2 * Basic.normSq displacement :=
        le_add_of_nonneg_right
          (Arithmetic.mul_nonneg_direct (by decide)
            (Basic.normSq_nonneg displacement))
      _ = Basic.normSq (center + -displacement) - Basic.normSq center := by
        simp only [Basic.normSq, Basic.add_re, Basic.add_im, Basic.neg_re, Basic.neg_im]
        ring1
      _ < margin := by
        have translated := Arithmetic.sub_lt_sub_right_direct opposite
          (Basic.normSq center)
        calc
          Basic.normSq (center + -displacement) - Basic.normSq center <
              (Basic.normSq center + margin) - Basic.normSq center := translated
          _ = margin := by ring1
  have translated := Arithmetic.add_lt_add_right_direct differenceBound
    (Basic.normSq (center + displacement))
  calc
    Basic.normSq center =
        (Basic.normSq center - Basic.normSq (center + displacement)) +
          Basic.normSq (center + displacement) := by ring1
    _ < margin + Basic.normSq (center + displacement) := translated
    _ = Basic.normSq (center + displacement) + margin := by ring1

/-- Compute a parameter budget preserving a strict comparison of two affine Gaussian values.

Each original value pays half the quadrance gap. Its own retained direction
converts parameter quadrance into displacement quadrance, and the finite
minimum pays both budgets.
-/
@[expose] def affineComparisonDistanceSq (reference contender
    referenceDirection contenderDirection : Basic.Canonical) : Fraction.Rational :=
  let margin := (Basic.normSq contender - Basic.normSq reference) / 2
  min
    (perturbationDistanceSq reference margin / (1 + Basic.normSq referenceDirection))
    (perturbationDistanceSq contender margin / (1 + Basic.normSq contenderDirection))

/-- A strict original quadrance comparison gives a positive affine parameter budget. -/
theorem affineComparisonDistanceSq_pos {reference contender : Basic.Canonical}
    (referenceDirection contenderDirection : Basic.Canonical)
    (strict : Basic.normSq reference < Basic.normSq contender) :
    0 < affineComparisonDistanceSq reference contender referenceDirection contenderDirection := by
  let margin := (Basic.normSq contender - Basic.normSq reference) / 2
  have marginPositive : 0 < margin :=
    Field.div_pos_direct
      (Arithmetic.sub_pos_direct strict) (by decide)
  have leftPositive : 0 < perturbationDistanceSq reference margin /
      (1 + Basic.normSq referenceDirection) :=
    Field.div_pos_direct (perturbationDistanceSq_pos reference marginPositive)
      ((by decide : (0 : Fraction.Rational) < 1).trans_le
        (le_add_of_nonneg_right (Basic.normSq_nonneg referenceDirection)))
  have rightPositive : 0 < perturbationDistanceSq contender margin /
      (1 + Basic.normSq contenderDirection) :=
    Field.div_pos_direct (perturbationDistanceSq_pos contender marginPositive)
      ((by decide : (0 : Fraction.Rational) < 1).trans_le
        (le_add_of_nonneg_right (Basic.normSq_nonneg contenderDirection)))
  unfold affineComparisonDistanceSq
  by_cases ordered : perturbationDistanceSq reference margin /
      (1 + Basic.normSq referenceDirection) ≤
      perturbationDistanceSq contender margin / (1 + Basic.normSq contenderDirection)
  · rewrite [Basic.min_eq_left ordered]
    exact leftPositive
  · rewrite [Basic.min_eq_right
      (Arithmetic.lt_of_not_ge_direct ordered).le]
    exact rightPositive

/-- Dividing a displacement budget by its retained directional factor pays the actual product displacement. -/
private theorem normSq_mul_lt_budget {parameter direction : Basic.Canonical}
    {budget : Fraction.Rational}
    (small : Basic.normSq parameter < budget / (1 + Basic.normSq direction)) :
    Basic.normSq (parameter * direction) < budget := by
  have denominatorPositive : 0 < 1 + Basic.normSq direction :=
    (by decide : (0 : Fraction.Rational) < 1).trans_le
      (le_add_of_nonneg_right (Basic.normSq_nonneg direction))
  calc
    Basic.normSq (parameter * direction) =
        Basic.normSq parameter * Basic.normSq direction :=
      Basic.normSq_mul _ _
    _ ≤ Basic.normSq parameter * (1 + Basic.normSq direction) :=
      Arithmetic.mul_le_mul_of_nonneg_left_direct
        (le_add_of_nonneg_left (by decide)) (Basic.normSq_nonneg parameter)
    _ < budget := (Field.lt_div_iff_pos denominatorPositive).mp small

/-- Every parameter inside the computed budget preserves the original affine quadrance comparison. -/
theorem normSq_affine_lt_of_distance {reference contender referenceDirection
    contenderDirection parameter : Basic.Canonical}
    (strict : Basic.normSq reference < Basic.normSq contender)
    (small : Basic.normSq parameter <
      affineComparisonDistanceSq reference contender referenceDirection contenderDirection) :
    Basic.normSq (reference + parameter * referenceDirection) <
      Basic.normSq (contender + parameter * contenderDirection) := by
  let margin := (Basic.normSq contender - Basic.normSq reference) / 2
  have marginPositive : 0 < margin :=
    Field.div_pos_direct
      (Arithmetic.sub_pos_direct strict) (by decide)
  have referenceSmall : Basic.normSq (parameter * referenceDirection) <
      perturbationDistanceSq reference margin :=
    normSq_mul_lt_budget
      (small.trans_le (Basic.min_le_left _ _))
  have contenderSmall : Basic.normSq (parameter * contenderDirection) <
      perturbationDistanceSq contender margin :=
    normSq_mul_lt_budget
      (small.trans_le (Basic.min_le_right _ _))
  have twiceMargin : 2 * margin = Basic.normSq contender - Basic.normSq reference := by
    calc
      2 * margin = margin * 2 := by ring1
      _ = Basic.normSq contender - Basic.normSq reference :=
        Fraction.Field.div_mul_cancel_of_ne _ _ (by decide)
  have contenderBound := Arithmetic.sub_lt_sub_right_direct
    (normSq_lt_add_of_distance marginPositive contenderSmall) margin
  calc
    Basic.normSq (reference + parameter * referenceDirection) <
        Basic.normSq reference + margin :=
      normSq_add_lt_of_distance marginPositive referenceSmall
    _ = Basic.normSq reference + 2 * margin - margin := by ring1
    _ = Basic.normSq reference +
        (Basic.normSq contender - Basic.normSq reference) - margin := by
      rewrite [twiceMargin]
      rfl
    _ = Basic.normSq contender - margin := by ring1
    _ < (Basic.normSq (contender + parameter * contenderDirection) + margin) - margin :=
      contenderBound
    _ = Basic.normSq (contender + parameter * contenderDirection) := by ring1

/-- Two Gaussian values sufficiently close to one common value have positive mutual dot product.

Both squared errors are bounded by the same rational allowance. Twice
that allowance is strictly below the common value's quadrance. A scalar
polarization identity gives strict positivity without choosing an angle
or a square root.
-/
theorem dot_pos_of_common_approximation (first second center : Basic.Canonical)
    {error : Fraction.Rational}
    (firstClose : Basic.normSq (first - center) ≤ error)
    (secondClose : Basic.normSq (second - center) ≤ error)
    (small : 2 * error < Basic.normSq center) :
    0 < first.re * second.re + first.im * second.im := by
  have errors := Arithmetic.add_le_add_direct firstClose secondClose
  have projection : Basic.normSq center - 2 * error ≤ 2 * (first.re * second.re + first.im * second.im) := by
    calc
      _ = Basic.normSq center - (error + error) := by ring1
      _ ≤ Basic.normSq center - (Basic.normSq (first - center) + Basic.normSq (second - center)) :=
        Arithmetic.sub_le_sub_left_direct errors (Basic.normSq center)
      _ = 0 + (Basic.normSq center - (Basic.normSq (first - center) + Basic.normSq (second - center))) :=
        (Fraction.Field.zero_add _).symm
      _ ≤ Basic.normSq (first + second - center) +
          (Basic.normSq center - (Basic.normSq (first - center) + Basic.normSq (second - center))) :=
        Arithmetic.add_le_add_right_direct (Basic.normSq_nonneg (first + second - center)) _
      _ = _ := by
        simp only [-eq_self, -iff_self, Basic.normSq, Basic.sub_re, Basic.sub_im, Basic.add_re, Basic.add_im]
        ring1
  exact Arithmetic.pos_of_mul_pos_right_direct ((Arithmetic.sub_pos_direct small).trans_le projection)
    (show (0 : Fraction.Rational) ≤ 2 by decide)

/-- Nonnegative weights cancelling accurate approximations to nonopposing directions both vanish.

The reference directions have nonnegative dot product. Each squared error
is strictly below half its reference quadrance. The squared triangle bound
then rules out cancellation of any nonzero nonnegative combination.
-/
theorem weights_eq_zero_of_close (first second firstReference secondReference : Basic.Canonical)
    {firstError secondError firstWeight secondWeight : Fraction.Rational}
    (firstClose : Basic.normSq (first - firstReference) ≤ firstError)
    (secondClose : Basic.normSq (second - secondReference) ≤ secondError)
    (firstSmall : 2 * firstError < Basic.normSq firstReference)
    (secondSmall : 2 * secondError < Basic.normSq secondReference)
    (nonopposing : 0 ≤ firstReference.re * secondReference.re + firstReference.im * secondReference.im)
    (firstNonnegative : 0 ≤ firstWeight) (secondNonnegative : 0 ≤ secondWeight)
    (cancel : Cast.Path.ofCoordinate firstWeight * first +
      Cast.Path.ofCoordinate secondWeight * second = 0) :
    firstWeight = 0 ∧ secondWeight = 0 := by
  let firstScalar := Cast.Path.ofCoordinate firstWeight
  let secondScalar := Cast.Path.ofCoordinate secondWeight
  let reference := firstScalar * firstReference + secondScalar * secondReference
  have scalarNorm (value : Fraction.Rational) : Basic.normSq (Cast.Path.ofCoordinate value) = value ^ 2 := by
    simp only [-eq_self, -iff_self, Basic.normSq, Cast.ofCoordinate_re, Cast.ofCoordinate_im]
    ring1
  have errors : Basic.normSq reference ≤ 2 * (firstWeight ^ 2 * firstError + secondWeight ^ 2 * secondError) := by
    have difference : firstScalar * (first - firstReference) + secondScalar * (second - secondReference) =
        (firstScalar * first + secondScalar * second) - reference := by ring1
    have triangle := Norm.Bounds.normSq_add_le_two
      (firstScalar * (first - firstReference)) (secondScalar * (second - secondReference))
    rewrite [difference, cancel, Gaussian.Basic.zero_sub, Basic.normSq_neg,
      Basic.normSq_mul, Basic.normSq_mul, scalarNorm, scalarNorm] at triangle
    exact triangle.trans (Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Arithmetic.add_le_add_direct
        (Arithmetic.mul_le_mul_of_nonneg_left_direct firstClose (Arithmetic.sq_nonneg_direct firstWeight))
        (Arithmetic.mul_le_mul_of_nonneg_left_direct secondClose (Arithmetic.sq_nonneg_direct secondWeight)))
      (show (0 : Fraction.Rational) ≤ 2 by decide))
  have referenceLower : firstWeight ^ 2 * Basic.normSq firstReference +
      secondWeight ^ 2 * Basic.normSq secondReference ≤ Basic.normSq reference := by
    have cross := Arithmetic.mul_nonneg_direct
      (Arithmetic.mul_nonneg_direct
        (Arithmetic.mul_nonneg_direct (show (0 : Fraction.Rational) ≤ 2 by decide) firstNonnegative)
          secondNonnegative) nonopposing
    have lower := le_add_of_nonneg_right
      (a := firstWeight ^ 2 * Basic.normSq firstReference + secondWeight ^ 2 * Basic.normSq secondReference) cross
    exact lower.trans_eq (by
      simp only [-eq_self, -iff_self, reference, firstScalar, secondScalar, Basic.normSq,
        Gaussian.Basic.add_re, Gaussian.Basic.add_im, Gaussian.Basic.mul_re, Gaussian.Basic.mul_im,
        Cast.ofCoordinate_re, Cast.ofCoordinate_im]
      ring1)
  have total := Arithmetic.sub_le_sub_right_direct (referenceLower.trans errors)
    (2 * (firstWeight ^ 2 * firstError + secondWeight ^ 2 * secondError))
  have sumNonpositive : firstWeight ^ 2 * (Basic.normSq firstReference - 2 * firstError) +
      secondWeight ^ 2 * (Basic.normSq secondReference - 2 * secondError) ≤ 0 :=
    (show _ = (firstWeight ^ 2 * Basic.normSq firstReference +
      secondWeight ^ 2 * Basic.normSq secondReference) -
        2 * (firstWeight ^ 2 * firstError + secondWeight ^ 2 * secondError) by ring1).trans_le
      (total.trans_eq (by ring1))
  have firstPositive := Arithmetic.sub_pos_direct firstSmall
  have secondPositive := Arithmetic.sub_pos_direct secondSmall
  have firstTerm := Arithmetic.mul_nonneg_direct (Arithmetic.sq_nonneg_direct firstWeight) firstPositive.le
  have secondTerm := Arithmetic.mul_nonneg_direct (Arithmetic.sq_nonneg_direct secondWeight) secondPositive.le
  have firstBound : firstWeight ^ 2 * (Basic.normSq firstReference - 2 * firstError) ≤ 0 :=
    (show _ = firstWeight ^ 2 * (Basic.normSq firstReference - 2 * firstError) + 0 by ring1).trans_le
      ((Arithmetic.add_le_add_direct (Basic.le_refl _) secondTerm).trans sumNonpositive)
  have secondBound : secondWeight ^ 2 * (Basic.normSq secondReference - 2 * secondError) ≤ 0 :=
    (Fraction.Field.zero_add _).symm.trans_le
      ((Arithmetic.add_le_add_direct firstTerm (Basic.le_refl _)).trans sumNonpositive)
  have firstSquare := Arithmetic.le_of_mul_le_mul_right_direct
    (firstBound.trans_eq (Fraction.Field.zero_mul_direct _).symm) firstPositive
  have secondSquare := Arithmetic.le_of_mul_le_mul_right_direct
    (secondBound.trans_eq (Fraction.Field.zero_mul_direct _).symm) secondPositive
  exact ⟨(Arithmetic.sq_eq_zero_direct firstWeight).mp
    (Basic.le_antisymm _ _ firstSquare (Arithmetic.sq_nonneg_direct firstWeight)),
    (Arithmetic.sq_eq_zero_direct secondWeight).mp
      (Basic.le_antisymm _ _ secondSquare (Arithmetic.sq_nonneg_direct secondWeight))⟩

/-- Compute a squared-distance floor from a strict quadrance gap and a common total quadrance bound.

The original lower and upper quadrances determine the squared numerator.
The extra one in the doubled total denominator keeps the calculation
positive and bounds it by the actual squared distance.
-/
def normGapDistanceSq (lower upper total : Fraction.Rational) : Fraction.Rational :=
  (lower - upper) ^ 2 / (2 * total + 1)

/-- A strict quadrance gap and a nonnegative total bound give a positive distance floor. -/
theorem normGapDistanceSq_positive {lower upper total : Fraction.Rational}
    (gap : upper < lower) (nonnegative : 0 ≤ total) : 0 < normGapDistanceSq lower upper total :=
  Field.div_pos_direct (Arithmetic.pow_pos_direct (Arithmetic.sub_pos_direct gap) 2)
    (Arithmetic.add_pos_of_nonneg_of_pos_direct
      (Arithmetic.mul_nonneg_direct (by decide) nonnegative) (by decide))

/-- Points with the retained quadrance gap pay the same computed squared-distance floor.

The squared difference of their quadrances is bounded by twice their
squared distance times their total quadrance. The displayed total bound
and its positive denominator retain a direct rational comparison.
-/
theorem normGapDistanceSq_le (first last : Basic.Canonical) {lower upper total : Fraction.Rational}
    (gap : upper < lower) (firstLower : lower ≤ Basic.normSq first) (lastUpper : Basic.normSq last ≤ upper)
    (totalBound : Basic.normSq first + Basic.normSq last ≤ total) :
    normGapDistanceSq lower upper total ≤ Basic.normSq (first - last) := by
  have totalNonnegative : 0 ≤ total :=
    (show (0 : Fraction.Rational) = 0 + 0 by ring1).trans_le
      ((Arithmetic.add_le_add_direct (Basic.normSq_nonneg first) (Basic.normSq_nonneg last)).trans totalBound)
  have denominatorPositive : 0 < 2 * total + 1 := Arithmetic.add_pos_of_nonneg_of_pos_direct
    (Arithmetic.mul_nonneg_direct (by decide) totalNonnegative) (by decide)
  apply (Field.div_le_iff_pos denominatorPositive).mpr
  calc
    (lower - upper) ^ 2 ≤ (Basic.normSq first - Basic.normSq last) ^ 2 :=
      Arithmetic.pow_le_pow_direct (Arithmetic.sub_pos_direct gap).le
        (Arithmetic.sub_le_sub_direct firstLower lastUpper) 2
    _ ≤ 2 * Basic.normSq (first - last) * (Basic.normSq first + Basic.normSq last) :=
      Gaussian.normSq_difference_sq_le_two_mul first last
    _ ≤ 2 * Basic.normSq (first - last) * total :=
      Arithmetic.mul_le_mul_of_nonneg_left_direct totalBound
        (Arithmetic.mul_nonneg_direct (by decide) (Basic.normSq_nonneg _))
    _ ≤ Basic.normSq (first - last) * (2 * total + 1) :=
      (show 2 * Basic.normSq (first - last) * total = Basic.normSq (first - last) * (2 * total) by
        ring1).trans_le (Arithmetic.mul_le_mul_of_nonneg_left_direct
          ((show 2 * total = 2 * total + 0 by ring1).trans_le
            (Arithmetic.add_le_add_direct (Fraction.Order.Basic.le_refl (2 * total))
              (by decide : (0 : Fraction.Rational) ≤ 1)))
          (Basic.normSq_nonneg _))

/-- A strict quadrance gap gives a distance floor without an upper bound on the first point.

Distances at least one already pay the capped floor. Below one, the
two-term norm bound controls the first point using only the second point's
retained upper quadrance, so the same gap calculation applies uniformly.
-/
theorem normGapDistanceSq_capped_le (first last : Basic.Canonical)
    {lower upper : Fraction.Rational} (gap : upper < lower)
    (firstLower : lower ≤ Basic.normSq first) (lastUpper : Basic.normSq last ≤ upper) :
    min 1 (normGapDistanceSq lower upper (2 + 3 * upper)) ≤
      Basic.normSq (first - last) := by
  rcases Basic.le_total (Basic.normSq (first - last)) 1 with small | large
  · have firstBound : Basic.normSq first ≤ 2 * (1 + upper) := by
      calc
        Basic.normSq first = Basic.normSq ((first - last) + last) :=
          congrArg Basic.normSq (by ring1)
        _ ≤ 2 * (Basic.normSq (first - last) + Basic.normSq last) :=
          Bounds.normSq_add_le_two _ _
        _ ≤ 2 * (1 + upper) :=
          Arithmetic.mul_le_mul_of_nonneg_left_direct
            (Arithmetic.add_le_add_direct small lastUpper) (by decide)
    have totalBound : Basic.normSq first + Basic.normSq last ≤ 2 + 3 * upper :=
      (Arithmetic.add_le_add_direct firstBound lastUpper).trans_eq (by ring1)
    exact (Basic.min_le_right _ _).trans
      (normGapDistanceSq_le first last gap firstLower lastUpper totalBound)
  · exact (Basic.min_le_left _ _).trans large

/-- A common upper quadrance supplies one positive perturbation budget for every bounded value. -/
@[expose] def boundedDistanceSq (upper margin : Fraction.Rational) : Fraction.Rational :=
  let weight := (margin / 2) / (1 + upper)
  (margin / 2) * weight / (1 + weight)

/-- Positive margin and nonnegative common quadrance give a positive uniform budget. -/
theorem boundedDistanceSq_pos {upper margin : Fraction.Rational}
    (upperNonnegative : 0 ≤ upper) (marginPositive : 0 < margin) :
    0 < boundedDistanceSq upper margin := by
  have halfPositive := Field.div_pos_direct marginPositive (by decide : (0 : Fraction.Rational) < 2)
  have denominatorPositive : 0 < 1 + upper := Arithmetic.add_pos_of_pos_of_nonneg_direct
    (by decide) upperNonnegative
  have weightPositive : 0 < (margin / 2) / (1 + upper) := Field.div_pos_direct halfPositive denominatorPositive
  exact Field.div_pos_direct (Arithmetic.mul_pos_direct halfPositive weightPositive)
    (Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide) weightPositive.le)

/-- A common upper quadrance's budget fits the original actual-value perturbation budget. -/
theorem boundedDistanceSq_le (upper : Fraction.Rational) {margin : Fraction.Rational}
    (marginPositive : 0 < margin) (center : Basic.Canonical)
    (bounded : Basic.normSq center ≤ upper) :
    boundedDistanceSq upper margin ≤ perturbationDistanceSq center margin := by
  let first := (margin / 2) / (1 + upper)
  let last := (margin / 2) / (1 + Basic.normSq center)
  have halfPositive := Field.div_pos_direct marginPositive (by decide : (0 : Fraction.Rational) < 2)
  have firstPositive : 0 < first := Field.div_pos_direct halfPositive
    (Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide) ((Basic.normSq_nonneg center).trans bounded))
  have lastPositive : 0 < last := Field.div_pos_direct halfPositive
    (Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide) (Basic.normSq_nonneg center))
  have order : first ≤ last := Field.div_le_div_of_nonneg_left_direct halfPositive.le
    (Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide) (Basic.normSq_nonneg center))
    (Arithmetic.add_le_add_direct (Basic.le_refl 1) bounded)
  have inner : first * (1 + last) ≤ last * (1 + first) :=
    (show first * (1 + last) = first + first * last by ring1).trans_le
      ((Arithmetic.add_le_add_right_direct order (first * last)).trans_eq (by ring1))
  change ((margin / 2) * first) / (1 + first) ≤ ((margin / 2) * last) / (1 + last)
  apply Field.div_le_div_of_cross
    (Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide) firstPositive.le)
    (Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide) lastPositive.le)
  exact (show ((margin / 2) * first) * (1 + last) = (margin / 2) * (first * (1 + last)) by ring1).trans_le
    ((Arithmetic.mul_le_mul_of_nonneg_left_direct inner halfPositive.le).trans_eq (by ring1))

/-- The uniform budget preserves the original upper quadrance perturbation law at every bounded value. -/
theorem normSq_add_lt_of_bounded_distance {upper margin : Fraction.Rational}
    {center displacement : Basic.Canonical} (marginPositive : 0 < margin)
    (bounded : Basic.normSq center ≤ upper) (small : Basic.normSq displacement < boundedDistanceSq upper margin) :
    Basic.normSq (center + displacement) < Basic.normSq center + margin :=
  normSq_add_lt_of_distance marginPositive
    (small.trans_le (boundedDistanceSq_le upper marginPositive center bounded))

/-- The uniform budget preserves the original lower quadrance perturbation law at every bounded value. -/
theorem normSq_lt_add_of_bounded_distance {upper margin : Fraction.Rational}
    {center displacement : Basic.Canonical} (marginPositive : 0 < margin)
    (bounded : Basic.normSq center ≤ upper) (small : Basic.normSq displacement < boundedDistanceSq upper margin) :
    Basic.normSq center < Basic.normSq (center + displacement) + margin :=
  normSq_lt_add_of_distance marginPositive
    (small.trans_le (boundedDistanceSq_le upper marginPositive center bounded))

end Purelib.Data.Gaussian.Norm.Stability
