module

public import Purelib.Geometry.Rational.Affine.Triangle
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Cast
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-!
# Weighted triangles and radial segment fans

Nonnegative affine weights retain two original unit triangle clocks.
Their cyclic permutations preserve filled triangles, and a segment's
radial dilation is covered by two oriented fans on its actual endpoints.
No determinant or nondegeneracy premise is required.
-/

public section

namespace Purelib.Geometry.Rational.Affine.Triangle

open Purelib.Data.Gaussian
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction

/-- Two nonnegative side weights of total at most one give the original two unit triangle clocks. -/
private theorem contains_weighted (first second third : Basic.Canonical)
    (left right : Rational) (leftNonnegative : 0 ≤ left) (rightNonnegative : 0 ≤ right)
    (total : left + right ≤ 1) :
    Contains first second third
      (Cast.Path.ofCoordinate (1 - left - right) * first +
        Cast.Path.ofCoordinate left * second + Cast.Path.ofCoordinate right * third) := by
  let outer := left + right
  have outerNonnegative : 0 ≤ outer :=
    (Order.Arithmetic.add_le_add_direct leftNonnegative rightNonnegative).trans_eq (by ring1)
  have reading (outside inside : Rational) :
      point first second third outside inside =
        Cast.Path.ofCoordinate (1 - outside) * first +
          Cast.Path.ofCoordinate (outside * (1 - inside)) * second +
            Cast.Path.ofCoordinate (outside * inside) * third := by
    apply Basic.ext <;>
      simp only [-eq_self, -iff_self, point, line, Basic.add_re, Basic.add_im,
        Basic.sub_re, Basic.sub_im, Basic.mul_re, Basic.mul_im,
        Cast.ofCoordinate_re, Cast.ofCoordinate_im] <;> ring1
  by_cases zero : outer = 0
  · have leftUpper : left ≤ 0 :=
      ((show left = left + 0 by ring1).trans_le
        (Order.Arithmetic.add_le_add_direct (Order.Basic.le_refl left) rightNonnegative)).trans_eq zero
    have rightUpper : right ≤ 0 :=
      ((show right = 0 + right by ring1).trans_le
        (Order.Arithmetic.add_le_add_direct leftNonnegative (Order.Basic.le_refl right))).trans_eq zero
    have leftZero := Order.Basic.le_antisymm left 0 leftUpper leftNonnegative
    have rightZero := Order.Basic.le_antisymm right 0 rightUpper rightNonnegative
    refine ⟨0, 0, by decide, by decide, ?_⟩
    have actual := reading 0 0
    rewrite [leftZero, rightZero]
    exact actual.trans (by
      apply Basic.ext <;>
        simp only [-eq_self, -iff_self, Basic.add_re, Basic.add_im, Basic.mul_re, Basic.mul_im,
          Cast.ofCoordinate_re, Cast.ofCoordinate_im] <;> ring1)
  · have positive : 0 < outer := Order.Arithmetic.lt_of_not_ge_direct
      (fun reverse => zero (Order.Basic.le_antisymm outer 0 reverse outerNonnegative))
    let inner := right / outer
    have rightUpper : right ≤ outer :=
      (show right = 0 + right by ring1).trans_le
        (Order.Arithmetic.add_le_add_direct leftNonnegative (Order.Basic.le_refl right))
    have innerUnit : 0 ≤ inner ∧ inner ≤ 1 :=
      ⟨Order.Field.div_nonneg_direct rightNonnegative positive.le,
        (Order.Field.div_le_iff_pos positive).mpr
          (rightUpper.trans_eq (show outer = 1 * outer by ring1))⟩
    have rightRead : outer * inner = right :=
      (show outer * inner = inner * outer by ring1).trans
        (Field.div_mul_cancel_of_ne right outer positive.ne')
    have leftRead : outer * (1 - inner) = left :=
      (show outer * (1 - inner) = outer - outer * inner by ring1).trans
        ((congrArg (fun value : Rational => outer - value) rightRead).trans
          (by dsimp only [outer]; ring1))
    have firstRead : 1 - outer = 1 - left - right := by dsimp only [outer]; ring1
    refine ⟨outer, inner, ⟨outerNonnegative, total⟩, innerUnit, ?_⟩
    have actual := reading outer inner
    rewrite [firstRead, leftRead, rightRead] at actual
    exact actual

/-- Cyclically rotating the same three vertices preserves membership, including degenerate triangles.

The original two clocks give three nonnegative weights. The same weights
in cyclic order construct two unit clocks for the rotated triangle.
-/
theorem contains_rotate_iff (first second third candidate : Basic.Canonical) :
    Contains second third first candidate ↔ Contains first second third candidate := by
  have rotate (a b c : Basic.Canonical) (inside : Contains a b c candidate) :
      Contains b c a candidate := by
    obtain ⟨outer, inner, outerUnit, innerUnit, same⟩ := inside
    have productNonnegative := Order.Arithmetic.mul_nonneg_direct outerUnit.1 innerUnit.1
    have productUpper : outer * inner ≤ outer :=
      (Order.Arithmetic.mul_le_mul_of_nonneg_left_direct innerUnit.2 outerUnit.1).trans_eq
        (by ring1)
    have total : outer * inner + (1 - outer) ≤ 1 :=
      (Order.Arithmetic.add_le_add_right_direct productUpper (1 - outer)).trans_eq (by ring1)
    obtain ⟨outside, within, outsideUnit, withinUnit, reading⟩ :=
      contains_weighted b c a (outer * inner) (1 - outer) productNonnegative
        (Order.Arithmetic.sub_nonneg_direct outerUnit.2) total
    refine ⟨outside, within, outsideUnit, withinUnit, reading.trans (?_ : _ = candidate)⟩
    refine Eq.trans ?_ same
    apply Basic.ext <;>
      simp only [-eq_self, -iff_self, point, line, Basic.add_re, Basic.add_im,
        Basic.sub_re, Basic.sub_im, Basic.mul_re, Basic.mul_im,
        Cast.ofCoordinate_re, Cast.ofCoordinate_im] <;> ring1
  exact ⟨fun inside => rotate third first second (rotate second third first inside), rotate first second third⟩

/-- A radial dilation of an actual segment lies in one of its two oriented trapezoid fans.

The scale is at least one, the radial multiplier lies between one and
that scale, and the original segment clock is unit. The two fans retain
the diagonal from the scaled first endpoint to the unscaled second.
No determinant, nondegeneracy or orientation of the supplied Gaussian
endpoints is required; scale one is included.
-/
theorem scaled_segment_fans (first last : Basic.Canonical) {scale radial time : Rational}
    (scaleOne : 1 ≤ scale) (radialRange : 1 ≤ radial ∧ radial ≤ scale)
    (timeUnit : 0 ≤ time ∧ time ≤ 1) :
    Contains (Cast.Path.ofCoordinate scale * first) last (Cast.Path.ofCoordinate scale * last)
        (Cast.Path.ofCoordinate radial * line first (last - first) time) ∨
      Contains last (Cast.Path.ofCoordinate scale * first) first
        (Cast.Path.ofCoordinate radial * line first (last - first) time) := by
  have scalePositive : 0 < scale := (by decide : (0 : Rational) < 1).trans_le scaleOne
  have radialPositive : 0 < radial := (by decide : (0 : Rational) < 1).trans_le radialRange.1
  have clockExists : ∃ clock : Rational, (0 ≤ clock ∧ clock ≤ 1) ∧
      radial = 1 + (scale - 1) * clock := by
    by_cases collapsed : scale = 1
    · have radialOne : radial = 1 :=
        Order.Basic.le_antisymm radial 1 (radialRange.2.trans_eq collapsed) radialRange.1
      exact ⟨0, by decide, radialOne.trans (by ring1)⟩
    · have ordered : 1 < scale := Order.Arithmetic.lt_of_not_ge_direct
        (fun reverse => collapsed (Order.Basic.le_antisymm scale 1 reverse scaleOne))
      let clock := (radial - 1) / (scale - 1)
      have clockUnit : 0 ≤ clock ∧ clock ≤ 1 := Order.Field.fraction_inside ordered radialRange
      have paid : (scale - 1) * clock = radial - 1 :=
        (show (scale - 1) * clock = clock * (scale - 1) by ring1).trans
          (Field.div_mul_cancel_of_ne (radial - 1) (scale - 1)
            (Order.Arithmetic.sub_pos_direct ordered).ne')
      exact ⟨clock, clockUnit,
        ((congrArg (fun value : Rational => 1 + value) paid).trans (by ring1)).symm⟩
  obtain ⟨clock, clockUnit, radialRead⟩ := clockExists
  have timeProduct : 0 ≤ radial * time := Order.Arithmetic.mul_nonneg_direct radialPositive.le timeUnit.1
  by_cases below : radial * time + clock ≤ 1
  · have thirdNonnegative : 0 ≤ 1 - radial * time - clock :=
      (Order.Arithmetic.sub_nonneg_direct below).trans_eq (by ring1)
    have total : clock + (1 - radial * time - clock) ≤ 1 :=
      (show clock + (1 - radial * time - clock) = 1 - radial * time by ring1).trans_le
        ((Order.Arithmetic.sub_le_sub_left_direct timeProduct 1).trans_eq (by ring1))
    obtain ⟨outer, inner, outerUnit, innerUnit, reading⟩ :=
      contains_weighted last (Cast.Path.ofCoordinate scale * first) first
        clock (1 - radial * time - clock) clockUnit.1 thirdNonnegative total
    refine Or.inr ⟨outer, inner, outerUnit, innerUnit, reading.trans ?_⟩
    apply Basic.ext <;>
      simp only [-eq_self, -iff_self, line, Basic.add_re, Basic.add_im, Basic.sub_re, Basic.sub_im,
        Basic.mul_re, Basic.mul_im, Cast.ofCoordinate_re, Cast.ofCoordinate_im] <;>
      simp only [-eq_self, -iff_self, radialRead] <;> ring1
  · have above : 1 ≤ radial * time + clock := (Order.Arithmetic.lt_of_not_ge_direct below).le
    let firstWeight := radial * (1 - time) / scale
    have firstNonnegative : 0 ≤ firstWeight := Order.Field.div_nonneg_direct
      (Order.Arithmetic.mul_nonneg_direct radialPositive.le (Order.Arithmetic.sub_nonneg_direct timeUnit.2))
      scalePositive.le
    have firstUpper : firstWeight ≤ clock := (Order.Field.div_le_iff_pos scalePositive).mpr
      (Order.Arithmetic.le_of_sub_nonneg_direct
        ((Order.Arithmetic.sub_nonneg_direct above).trans_eq
          (show radial * time + clock - 1 = clock * scale - radial * (1 - time) by
            simp only [-eq_self, -iff_self, radialRead]; ring1)))
    have total : (1 - clock) + (clock - firstWeight) ≤ 1 :=
      (show (1 - clock) + (clock - firstWeight) = 1 - firstWeight by ring1).trans_le
        ((Order.Arithmetic.sub_le_sub_left_direct firstNonnegative 1).trans_eq (by ring1))
    have firstPaid : firstWeight * scale = radial * (1 - time) :=
      Field.div_mul_cancel_of_ne (radial * (1 - time)) scale scalePositive.ne'
    have firstRead : (1 - (1 - clock) - (clock - firstWeight)) * scale = radial * (1 - time) :=
      (show (1 - (1 - clock) - (clock - firstWeight)) * scale = firstWeight * scale by ring1).trans
        firstPaid
    have lastRead : (1 - clock) + (clock - firstWeight) * scale = radial * time :=
      (show (1 - clock) + (clock - firstWeight) * scale =
        (1 + (scale - 1) * clock) - firstWeight * scale by ring1).trans
          ((congrArg₂ (fun left right : Rational => left - right) radialRead.symm firstPaid).trans (by ring1))
    obtain ⟨outer, inner, outerUnit, innerUnit, reading⟩ :=
      contains_weighted (Cast.Path.ofCoordinate scale * first) last (Cast.Path.ofCoordinate scale * last)
        (1 - clock) (clock - firstWeight) (Order.Arithmetic.sub_nonneg_direct clockUnit.2)
          (Order.Arithmetic.sub_nonneg_direct firstUpper) total
    have collected :
        Cast.Path.ofCoordinate (1 - (1 - clock) - (clock - firstWeight)) *
            (Cast.Path.ofCoordinate scale * first) +
          Cast.Path.ofCoordinate (1 - clock) * last +
            Cast.Path.ofCoordinate (clock - firstWeight) * (Cast.Path.ofCoordinate scale * last) =
          Cast.Path.ofCoordinate ((1 - (1 - clock) - (clock - firstWeight)) * scale) * first +
            Cast.Path.ofCoordinate ((1 - clock) + (clock - firstWeight) * scale) * last := by
      apply Basic.ext <;>
        simp only [-eq_self, -iff_self, Basic.add_re, Basic.add_im, Basic.mul_re, Basic.mul_im,
          Cast.ofCoordinate_re, Cast.ofCoordinate_im] <;> ring1
    have coefficients := congrArg₂
      (fun left right : Rational => Cast.Path.ofCoordinate left * first + Cast.Path.ofCoordinate right * last)
      firstRead lastRead
    refine Or.inl ⟨outer, inner, outerUnit, innerUnit, reading.trans (collected.trans (coefficients.trans ?_))⟩
    apply Basic.ext <;>
      simp only [-eq_self, -iff_self, line, Basic.add_re, Basic.add_im, Basic.sub_re, Basic.sub_im,
        Basic.mul_re, Basic.mul_im, Cast.ofCoordinate_re, Cast.ofCoordinate_im] <;> ring1

end Purelib.Geometry.Rational.Affine.Triangle
