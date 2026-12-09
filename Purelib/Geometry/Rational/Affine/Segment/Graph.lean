module

import Purelib.Geometry.Rational.Affine.Segment
public import Purelib.Geometry.Rational.Affine.Triangle
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Cast
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # Exact real parameters on rational affine graphs -/

public section

namespace Purelib.Geometry.Rational.Affine.Segment

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order

/-- A direction with real component one reads its exact affine parameter from the real displacement. -/
private theorem line_real_parameter (source direction : Canonical) (realOne : direction.re = 1)
    (parameter : Fraction.Rational) :
    (line source direction parameter).re - source.re = parameter := by
  simp only [line, Basic.add_re, Basic.mul_re, Cast.ofCoordinate_re, Cast.ofCoordinate_im, realOne]
  ring1

/-- A meeting with an affine graph fixes its original parameter to the point's real displacement. -/
private theorem parameter_eq_of_real_one (source direction point : Canonical) (realOne : direction.re = 1)
    (parameter : Fraction.Rational) (meeting : line source direction parameter = point) :
    parameter = point.re - source.re :=
  (line_real_parameter source direction realOne parameter).symm.trans
    (congrArg (fun value : Canonical => value.re - source.re) meeting)

/-- A point with zero graph-line determinant has its exact real-displacement parameter on that same graph.

The original nonstationary-line theorem constructs a parameter from its
retained projection and inverse quadrance. The unit real direction then
identifies that same parameter with the point's real displacement; no new
intersection procedure or coordinate owner is introduced.
-/
theorem line_of_determinant_zero_of_real_one (source direction point : Canonical)
    (realOne : direction.re = 1) (zero : Triangle.determinant source (source + direction) point = 0) :
    line source direction (point.re - source.re) = point := by
  have nonzero : direction ≠ 0 := by
    intro zeroDirection
    have impossible : (0 : Fraction.Rational) = 1 :=
      (congrArg (fun value : Canonical => value.re) zeroDirection).symm.trans realOne
    exact (by decide : (0 : Fraction.Rational) ≠ 1) impossible
  have determinant : direction.re * (point - source).im - direction.im * (point - source).re =
      Triangle.determinant source (source + direction) point := by
    simp only [Triangle.determinant, Basic.add_re, Basic.add_im, Basic.sub_re, Basic.sub_im]
    ring1
  obtain ⟨parameter, meeting⟩ := parameter_of_determinant_zero source direction (point - source)
    nonzero (determinant.trans zero)
  have sourceRead : source + (point - source) = point := by ring1
  have actual := meeting.trans sourceRead
  have same := parameter_eq_of_real_one source direction point realOne parameter actual
  exact (congrArg (line source direction) same).symm.trans actual

/-- Opposite strict scalar readings have a strictly interior affine zero with its exact rational parameter. -/
private theorem crossing_parameter (first last : Fraction.Rational)
    (opposite : (0 < first ∧ last < 0) ∨ (first < 0 ∧ 0 < last)) :
    0 < first / (first - last) ∧ first / (first - last) < 1 ∧
      first + (first / (first - last)) * (last - first) = 0 := by
  have positive_negative (a b : Fraction.Rational) (positive : 0 < a) (negative : b < 0) :
      0 < a / (a - b) ∧ a / (a - b) < 1 ∧ a + (a / (a - b)) * (b - a) = 0 := by
    have ordered : b < a :=
      ⟨Basic.le_trans _ _ _ negative.1 positive.1,
        fun reverse => positive.2 (Basic.le_trans _ _ _ reverse negative.1)⟩
    have denominator := Arithmetic.sub_pos_direct ordered
    have upper : a < 1 * (a - b) := by
      calc
        a = a - 0 := by ring1
        _ < a - b := Arithmetic.sub_lt_sub_left_direct negative a
        _ = 1 * (a - b) := by ring1
    refine ⟨Field.div_pos_direct positive denominator, (Field.div_lt_iff_pos denominator).mpr upper, ?_⟩
    have product := Fraction.Field.div_mul_cancel_of_ne a (a - b) denominator.ne'
    calc
      _ = a - (a / (a - b)) * (a - b) := by ring1
      _ = 0 := by
        rewrite [product]
        ring1
  rcases opposite with positive | negative
  · exact positive_negative first last positive.1 positive.2
  · have zeroNeg : -(0 : Fraction.Rational) = 0 := by decide
    have firstPositive := Arithmetic.neg_lt_neg_direct negative.1
    have lastNegative := Arithmetic.neg_lt_neg_direct negative.2
    rewrite [zeroNeg] at firstPositive lastNegative
    have reversed := positive_negative (-first) (-last) firstPositive lastNegative
    have ordered : first < last :=
      ⟨Basic.le_trans _ _ _ negative.1.1 negative.2.1,
        fun reverse => negative.2.2 (Basic.le_trans _ _ _ reverse negative.1.1)⟩
    have difference : first - last ≠ 0 := (Arithmetic.sub_neg_direct ordered).ne
    have oppositeDifference : -first - -last ≠ 0 := by
      intro zero
      apply difference
      calc
        first - last = -(-first - -last) := by ring1
        _ = 0 := by
          rewrite [zero]
          ring1
    have ratio : -first / (-first - -last) = first / (first - last) :=
      Fraction.Field.div_eq_div_of_cross_mul oppositeDifference difference (by ring1)
    rewrite [ratio] at reversed
    refine ⟨reversed.1, reversed.2.1, ?_⟩
    calc
      _ = -(-first + (first / (first - last)) * (-last - -first)) := by ring1
      _ = 0 := by
        rewrite [reversed.2.2]
        ring1

/-- Opposite endpoint readings give the exact interior intersection with an affine graph.

The two original determinant readings determine one rational segment
parameter. The resulting point lies on the same unit-real graph, whose
ray parameter is its retained real displacement from the original source.
-/
theorem crossing_of_opposite_sides (source direction first last : Canonical) (realOne : direction.re = 1)
    (opposite :
      (0 < Triangle.determinant source (source + direction) first ∧
        Triangle.determinant source (source + direction) last < 0) ∨
      (Triangle.determinant source (source + direction) first < 0 ∧
        0 < Triangle.determinant source (source + direction) last)) :
    let parameter := Triangle.determinant source (source + direction) first /
      (Triangle.determinant source (source + direction) first -
        Triangle.determinant source (source + direction) last)
    0 < parameter ∧ parameter < 1 ∧
      line first (last - first) parameter =
        line source direction ((line first (last - first) parameter).re - source.re) := by
  have scalar := crossing_parameter
    (Triangle.determinant source (source + direction) first)
    (Triangle.determinant source (source + direction) last) opposite
  refine ⟨scalar.1, scalar.2.1, ?_⟩
  exact (line_of_determinant_zero_of_real_one source direction _ realOne
    ((Triangle.determinant_line source (source + direction) first last _).trans scalar.2.2)).symm

/-- A closed segment meeting a line away from both endpoints has opposite strict endpoint side readings.

Two readings with the same strict sign would put the entire closed
segment on that same side of the supporting line. Their nonzero values
therefore force one of the two explicit opposite-side alternatives.
-/
theorem opposite_sides_of_meeting (source direction first last : Canonical)
    (firstNonzero : Triangle.determinant source (source + direction) first ≠ 0)
    (lastNonzero : Triangle.determinant source (source + direction) last ≠ 0)
    (sourceTime rayTime : Fraction.Rational) (sourceUnit : 0 ≤ sourceTime ∧ sourceTime ≤ 1)
    (meeting : line first (last - first) sourceTime = line source direction rayTime) :
    (0 < Triangle.determinant source (source + direction) first ∧
      Triangle.determinant source (source + direction) last < 0) ∨
    (Triangle.determinant source (source + direction) first < 0 ∧
      0 < Triangle.determinant source (source + direction) last) := by
  have excluded (side : Triangle.SameSide source (source + direction) first last) : False := by
    have apart := side.disjoint rayTime sourceTime sourceUnit
    have displacement : source + direction - source = direction := by ring1
    rewrite [displacement] at apart
    exact apart meeting.symm
  have negative (value : Fraction.Rational) (nonzero : value ≠ 0) (notPositive : ¬0 < value) : value < 0 :=
    ⟨Arithmetic.le_of_not_gt_direct notPositive,
      fun reverse => nonzero (Basic.le_antisymm _ _ (Arithmetic.le_of_not_gt_direct notPositive) reverse)⟩
  by_cases firstPositive : 0 < Triangle.determinant source (source + direction) first
  · by_cases lastPositive : 0 < Triangle.determinant source (source + direction) last
    · exact (excluded (.inl ⟨firstPositive, lastPositive⟩)).elim
    · exact .inl ⟨firstPositive, negative _ lastNonzero lastPositive⟩
  · have firstNegative := negative _ firstNonzero firstPositive
    by_cases lastPositive : 0 < Triangle.determinant source (source + direction) last
    · exact .inr ⟨firstNegative, lastPositive⟩
    · exact (excluded (.inr ⟨firstNegative, negative _ lastNonzero lastPositive⟩)).elim

/-- Opposite strict scalar readings have a nonzero original difference. -/
private theorem opposite_difference_nonzero (first last : Fraction.Rational)
    (opposite : (0 < first ∧ last < 0) ∨ (first < 0 ∧ 0 < last)) : first - last ≠ 0 := by
  intro zero
  have same : first = last := by
    calc
      first = (first - last) + last := by ring1
      _ = last := by
        rewrite [zero]
        ring1
  rcases opposite with positive | negative
  · apply positive.1.2
    rewrite [same]
    exact positive.2.1
  · apply negative.2.2
    rewrite [← same]
    exact negative.1.1

/-- Every meeting with an opposite-side segment has the same computed source and ray parameters.

The original determinant interpolation fixes the segment parameter by
one nonzero scalar difference. The unit real graph then fixes its ray
parameter to that same intersection point's original real displacement.
Both identities retain the displayed endpoint readings and expressions.
-/
theorem parameters_of_meeting (source direction first last : Canonical) (realOne : direction.re = 1)
    (opposite :
      (0 < Triangle.determinant source (source + direction) first ∧
        Triangle.determinant source (source + direction) last < 0) ∨
      (Triangle.determinant source (source + direction) first < 0 ∧
        0 < Triangle.determinant source (source + direction) last))
    (sourceTime rayTime : Fraction.Rational)
    (meeting : line first (last - first) sourceTime = line source direction rayTime) :
    let parameter := Triangle.determinant source (source + direction) first /
      (Triangle.determinant source (source + direction) first -
        Triangle.determinant source (source + direction) last)
    sourceTime = parameter ∧ rayTime = (line first (last - first) parameter).re - source.re := by
  let before := Triangle.determinant source (source + direction) first
  let after := Triangle.determinant source (source + direction) last
  let denominator := before - after
  have nonzero : denominator ≠ 0 := opposite_difference_nonzero before after opposite
  have graphZero : Triangle.determinant source (source + direction) (line source direction rayTime) = 0 := by
    simp only [Triangle.determinant, line, Basic.add_re, Basic.add_im,
      Basic.mul_re, Basic.mul_im, Cast.ofCoordinate_re, Cast.ofCoordinate_im]
    ring1
  have reading : before + sourceTime * (after - before) = 0 :=
    (Triangle.determinant_line source (source + direction) first last sourceTime).symm.trans
      ((congrArg (Triangle.determinant source (source + direction)) meeting).trans graphZero)
  have sourceProduct : sourceTime * denominator = before := by
    calc
      _ = before - (before + sourceTime * (after - before)) := by ring1
      _ = before := by
        rewrite [reading]
        ring1
  have computedProduct := Fraction.Field.div_mul_cancel_of_ne before denominator nonzero
  have sourceSame : sourceTime = before / denominator :=
    Fraction.Field.mul_right_cancel_of_ne nonzero (sourceProduct.trans computedProduct.symm)
  have raySame := parameter_eq_of_real_one source direction (line first (last - first) sourceTime)
    realOne rayTime meeting.symm
  exact ⟨sourceSame, raySame.trans
    (congrArg (fun time : Fraction.Rational => (line first (last - first) time).re - source.re) sourceSame)⟩

end Purelib.Geometry.Rational.Affine.Segment
