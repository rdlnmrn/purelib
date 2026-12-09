module
import Purelib.Geometry.Rational.Affine.Segment
import Purelib.Polynomial.Winding.Polygon.Subdivision
import Purelib.Polynomial.Dense.Gaussian.Path.Pair
import Purelib.Polynomial.Dense.Rational.CauchyIndex.Basic
import Purelib.Polynomial.Dense.Gaussian.Linear.Translated
import Purelib.Geometry.Rational.Affine
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Polynomial.Winding.Polygon.Reverse

public import Purelib.Polynomial.Winding.Polygon.Coordinate
public import Purelib.Geometry.Rational.Affine.Triangle
import Purelib.Data.Sign.CauchyIndex.Linear
import Purelib.Data.Rat.Sign.Order
import Purelib.Data.Rat.Sign.Typed.Compatibility
import Purelib.Data.Rat.Sign.Jump
import Purelib.Data.Gaussian.Basic
import Purelib.Polynomial.Dense.Gaussian.Monomial.Coordinate
import Purelib.Polynomial.Dense.Gaussian.Path.Segment
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Field
import Purelib.Algebra.NatCast
import Purelib.Tactic.Ring

/-!
# Coordinate winding inside a retained oriented triangle

Strictly positive original side readings place the origin in the filled
triangle's interior. Positive weighted balance forces opposite imaginary
signs, so the same three oriented segment indices sum to four.
-/

public section

namespace Purelib.Polynomial.Winding.Polygon.Coordinate

open _root_.Purelib.Data renaming Sign → FiniteSign
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical zero_re zero_im sub_self)
open Purelib.Geometry.Rational.Affine
open Purelib.Geometry.Rational.Affine.Segment (parameter_of_determinant_zero)
open Purelib.Polynomial.Dense.Rational
open Purelib.Polynomial.Dense.Gaussian
open Purelib.Polynomial.Dense.Gaussian.Linear
open Purelib.Polynomial.Dense.Gaussian.Monomial
open Purelib.Algebra

/-- Three positive cyclic cross readings force total imaginary-coordinate sign jump four.

Their same cross readings give strictly positive weights in the exact
zero balance of the three imaginary coordinates. A nonzero imaginary
entry therefore has an opposite partner, including a zero first entry.
-/
private theorem imaginary_jumps_four (first second third : Canonical)
    (firstPositive : 0 < first.re * second.im - first.im * second.re)
    (secondPositive : 0 < second.re * third.im - second.im * third.re)
    (thirdPositive : 0 < third.re * first.im - third.im * first.re) :
    Sign.Jump.signJump first.im second.im + Sign.Jump.signJump second.im third.im +
      Sign.Jump.signJump third.im first.im = 4 := by
  let firstWeight := second.re * third.im - second.im * third.re
  let secondWeight := third.re * first.im - third.im * first.re
  let thirdWeight := first.re * second.im - first.im * second.re
  have balance : firstWeight * first.im + secondWeight * second.im + thirdWeight * third.im = 0 := by
    dsimp only [firstWeight, secondWeight, thirdWeight]
    ring1
  have opposite : first.im * second.im < 0 ∨ second.im * third.im < 0 ∨ third.im * first.im < 0 := by
    by_cases firstZero : first.im = 0
    · have secondNonzero : second.im ≠ 0 := by
        intro secondZero
        have vanished : first.re * second.im - first.im * second.re = 0 := by
          rewrite [firstZero, secondZero]
          ring1
        exact firstPositive.ne' vanished
      have rotated : secondWeight * second.im + thirdWeight * third.im + firstWeight * first.im = 0 :=
        (show secondWeight * second.im + thirdWeight * third.im + firstWeight * first.im =
          firstWeight * first.im + secondWeight * second.im + thirdWeight * third.im by ring1).trans balance
      rcases Sign.opposite_of_positive_balance thirdPositive firstPositive secondPositive secondNonzero rotated with
        next | previous
      · exact .inr (.inl next)
      · exact .inl ((Fraction.Field.mul_comm first.im second.im).trans_lt previous)
    · rcases Sign.opposite_of_positive_balance secondPositive thirdPositive firstPositive firstZero balance with
        next | previous
      · exact .inl next
      · exact .inr (.inr ((Fraction.Field.mul_comm third.im first.im).trans_lt previous))
  have signedOpposite :
      FiniteSign.mul (FiniteSign.ofCoordinate first.im) (FiniteSign.ofCoordinate second.im) = .negative ∨
      FiniteSign.mul (FiniteSign.ofCoordinate second.im) (FiniteSign.ofCoordinate third.im) = .negative ∨
      FiniteSign.mul (FiniteSign.ofCoordinate third.im) (FiniteSign.ofCoordinate first.im) = .negative := by
    rcases opposite with firstSecond | secondThird | thirdFirst
    · exact .inl ((FiniteSign.ofCoordinate_mul _ _).symm.trans (FiniteSign.ofCoordinate_of_neg firstSecond))
    · exact .inr (.inl ((FiniteSign.ofCoordinate_mul _ _).symm.trans (FiniteSign.ofCoordinate_of_neg secondThird)))
    · exact .inr (.inr ((FiniteSign.ofCoordinate_mul _ _).symm.trans (FiniteSign.ofCoordinate_of_neg thirdFirst)))
  have table := FiniteSign.triangle_jumps (FiniteSign.ofCoordinate first.im) (FiniteSign.ofCoordinate second.im)
    (FiniteSign.ofCoordinate third.im) signedOpposite
  simp only [-eq_self, -iff_self, FiniteSign.jump_ofCoordinate] at table
  exact table

/-- Strictly positive directed side readings at the origin give triangle coordinate winding four.

The same original three vertices and scalar determinants supply every edge
orientation. Their signed coordinate indices are the three imaginary sign
jumps. Positive balance makes those jumps total four even when a vertex
lies on a coordinate axis; the origin itself is strictly inside.
-/
theorem triangle_winding_four (first second third : Canonical)
    (firstSide : 0 < Triangle.determinant first second 0)
    (secondSide : 0 < Triangle.determinant second third 0)
    (thirdSide : 0 < Triangle.determinant third first 0) :
    (Path.Segment.segment Coordinate.coordinatePolynomial first second).doubledWinding +
      (Path.Segment.segment Coordinate.coordinatePolynomial second third).doubledWinding +
      (Path.Segment.segment Coordinate.coordinatePolynomial third first).doubledWinding = 4 := by
  have side_reading (start finish : Canonical) :
      Triangle.determinant start finish 0 = start.re * finish.im - start.im * finish.re := by
    simp only [-eq_self, -iff_self, Triangle.determinant, zero_re, zero_im]
    ring1
  have firstPositive := firstSide.trans_eq (side_reading first second)
  have secondPositive := secondSide.trans_eq (side_reading second third)
  have thirdPositive := thirdSide.trans_eq (side_reading third first)
  have firstIndex := segment_winding_of_nonzero_cross first second firstPositive.ne'
  have secondIndex := segment_winding_of_nonzero_cross second third secondPositive.ne'
  have thirdIndex := segment_winding_of_nonzero_cross third first thirdPositive.ne'
  rewrite [Sign.Basic.sign_of_pos firstPositive] at firstIndex
  rewrite [Sign.Basic.sign_of_pos secondPositive] at secondIndex
  rewrite [Sign.Basic.sign_of_pos thirdPositive] at thirdIndex
  have total := congrArg (fun value : Nat => (value : Int))
    (imaginary_jumps_four first second third firstPositive secondPositive thirdPositive)
  rewrite [NatCast.add, NatCast.add] at total
  calc
    _ = (Sign.Jump.signJump first.im second.im : Int) + (Sign.Jump.signJump second.im third.im : Int) +
        (Sign.Jump.signJump third.im first.im : Int) := by
      rewrite [firstIndex, secondIndex, thirdIndex]
      ring1
    _ = 4 := total

open Purelib.Data.Rat.Fraction.Order
open Purelib.Polynomial.Winding.Polygon.Basic (segmentRaw_reverse)

/-- One negative side and two positive sides make the original triangle's coordinate indices cancel.

The same cyclic side readings balance the imaginary coordinates with two
positive summand weights and a positive total weight. Their original
finite signs satisfy sum compatibility, giving the signed jump identity.
-/
private theorem triangle_zero_one_negative (first second third : Canonical)
    (firstNegative : Triangle.determinant first second 0 < 0)
    (secondPositive : 0 < Triangle.determinant second third 0)
    (thirdPositive : 0 < Triangle.determinant third first 0) :
    (Path.Segment.segment Coordinate.coordinatePolynomial first second).doubledWinding +
      (Path.Segment.segment Coordinate.coordinatePolynomial second third).doubledWinding +
      (Path.Segment.segment Coordinate.coordinatePolynomial third first).doubledWinding = 0 := by
  have side_reading (start finish : Canonical) :
      Triangle.determinant start finish 0 = start.re * finish.im - start.im * finish.re := by
    simp only [-eq_self, -iff_self, Triangle.determinant, zero_re, zero_im]
    ring1
  have firstCross := (side_reading first second).symm.trans_lt firstNegative
  have secondCross := secondPositive.trans_eq (side_reading second third)
  have thirdCross := thirdPositive.trans_eq (side_reading third first)
  let firstWeight := second.re * third.im - second.im * third.re
  let secondWeight := third.re * first.im - third.im * first.re
  let thirdWeight := -(first.re * second.im - first.im * second.re)
  have thirdWeightPositive : 0 < thirdWeight :=
    (Arithmetic.sub_pos_direct firstCross).trans_eq (by dsimp only [thirdWeight]; ring1)
  have balance : firstWeight * first.im + secondWeight * second.im = thirdWeight * third.im := by
    dsimp only [firstWeight, secondWeight, thirdWeight]
    ring1
  have compatible := FiniteSign.sumCompatible_of_positive_weights secondCross thirdCross thirdWeightPositive balance
  have table := FiniteSign.mixed_triangle_jumps (FiniteSign.ofCoordinate first.im)
    (FiniteSign.ofCoordinate second.im) (FiniteSign.ofCoordinate third.im) compatible
  simp only [-eq_self, -iff_self, FiniteSign.jump_ofCoordinate] at table
  have firstIndex := segment_winding_of_nonzero_cross first second firstCross.ne
  have secondIndex := segment_winding_of_nonzero_cross second third secondCross.ne'
  have thirdIndex := segment_winding_of_nonzero_cross third first thirdCross.ne'
  rewrite [Sign.Basic.sign_of_neg firstCross] at firstIndex
  rewrite [Sign.Basic.sign_of_pos secondCross] at secondIndex
  rewrite [Sign.Basic.sign_of_pos thirdCross] at thirdIndex
  calc
    _ = -(Sign.Jump.signJump first.im second.im : Int) + (Sign.Jump.signJump second.im third.im : Int) +
        (Sign.Jump.signJump third.im first.im : Int) := by
      rewrite [firstIndex, secondIndex, thirdIndex]
      ring1
    _ = 0 := table

/-- Reversing the same three directed triangle edges negates their original complete index sum. -/
private theorem triangle_reverse_sum (first second third : Canonical) :
    (Path.Segment.segment Coordinate.coordinatePolynomial first third).doubledWinding +
      (Path.Segment.segment Coordinate.coordinatePolynomial third second).doubledWinding +
      (Path.Segment.segment Coordinate.coordinatePolynomial second first).doubledWinding =
      -((Path.Segment.segment Coordinate.coordinatePolynomial first second).doubledWinding +
        (Path.Segment.segment Coordinate.coordinatePolynomial second third).doubledWinding +
        (Path.Segment.segment Coordinate.coordinatePolynomial third first).doubledWinding) := by
  rewrite [segmentRaw_reverse Coordinate.coordinatePolynomial third first,
    segmentRaw_reverse Coordinate.coordinatePolynomial second third,
    segmentRaw_reverse Coordinate.coordinatePolynomial first second]
  ring1

/-- Nonzero original side readings classify triangle coordinate winding as four, minus four or zero.

Three positive side readings give the positive circuit, and three negative
ones give its reverse. Every mixed sign pattern cancels by positive
weighted balance, cyclic rotation and reversal. Supporting-line zero
readings are excluded; no triangle orientation assumption is needed.
-/
theorem triangle_winding_of_nonzero_sides (first second third : Canonical)
    (firstNonzero : Triangle.determinant first second 0 ≠ 0)
    (secondNonzero : Triangle.determinant second third 0 ≠ 0)
    (thirdNonzero : Triangle.determinant third first 0 ≠ 0) :
    (Path.Segment.segment Coordinate.coordinatePolynomial first second).doubledWinding +
      (Path.Segment.segment Coordinate.coordinatePolynomial second third).doubledWinding +
      (Path.Segment.segment Coordinate.coordinatePolynomial third first).doubledWinding =
      if 0 < Triangle.determinant first second 0 ∧ 0 < Triangle.determinant second third 0 ∧
          0 < Triangle.determinant third first 0 then 4
      else if Triangle.determinant first second 0 < 0 ∧ Triangle.determinant second third 0 < 0 ∧
          Triangle.determinant third first 0 < 0 then -4 else 0 := by
  let firstSide := Triangle.determinant first second 0
  let secondSide := Triangle.determinant second third 0
  let thirdSide := Triangle.determinant third first 0
  let result := (Path.Segment.segment Coordinate.coordinatePolynomial first second).doubledWinding +
    (Path.Segment.segment Coordinate.coordinatePolynomial second third).doubledWinding +
    (Path.Segment.segment Coordinate.coordinatePolynomial third first).doubledWinding
  change result = if 0 < firstSide ∧ 0 < secondSide ∧ 0 < thirdSide then 4
    else if firstSide < 0 ∧ secondSide < 0 ∧ thirdSide < 0 then -4 else 0
  have reverse_positive {start finish : Canonical} (negative : Triangle.determinant start finish 0 < 0) :
      0 < Triangle.determinant finish start 0 :=
    (Arithmetic.sub_pos_direct negative).trans_eq (by unfold Triangle.determinant; ring1)
  have reverse_negative {start finish : Canonical} (positive : 0 < Triangle.determinant start finish 0) :
      Triangle.determinant finish start 0 < 0 :=
    (show Triangle.determinant finish start 0 = 0 - Triangle.determinant start finish 0 by
      unfold Triangle.determinant; ring1).trans_lt (Arithmetic.sub_neg_direct positive)
  have rotate_zero (start middle finish : Canonical)
      (zero : (Path.Segment.segment Coordinate.coordinatePolynomial middle finish).doubledWinding +
        (Path.Segment.segment Coordinate.coordinatePolynomial finish start).doubledWinding +
        (Path.Segment.segment Coordinate.coordinatePolynomial start middle).doubledWinding = 0) :
      (Path.Segment.segment Coordinate.coordinatePolynomial start middle).doubledWinding +
        (Path.Segment.segment Coordinate.coordinatePolynomial middle finish).doubledWinding +
        (Path.Segment.segment Coordinate.coordinatePolynomial finish start).doubledWinding = 0 := by
    calc
      _ = (Path.Segment.segment Coordinate.coordinatePolynomial middle finish).doubledWinding +
          (Path.Segment.segment Coordinate.coordinatePolynomial finish start).doubledWinding +
          (Path.Segment.segment Coordinate.coordinatePolynomial start middle).doubledWinding := by ring1
      _ = 0 := zero
  have reverse_zero (start middle finish : Canonical)
      (zero : (Path.Segment.segment Coordinate.coordinatePolynomial start finish).doubledWinding +
        (Path.Segment.segment Coordinate.coordinatePolynomial finish middle).doubledWinding +
        (Path.Segment.segment Coordinate.coordinatePolynomial middle start).doubledWinding = 0) :
      (Path.Segment.segment Coordinate.coordinatePolynomial start middle).doubledWinding +
        (Path.Segment.segment Coordinate.coordinatePolynomial middle finish).doubledWinding +
        (Path.Segment.segment Coordinate.coordinatePolynomial finish start).doubledWinding = 0 :=
    (triangle_reverse_sum start finish middle).trans ((congrArg Neg.neg zero).trans (by decide))
  have mixed_case (negative : firstSide < 0 ∨ secondSide < 0 ∨ thirdSide < 0)
      (positive : 0 < firstSide ∨ 0 < secondSide ∨ 0 < thirdSide) (zero : result = 0) :
      result = if 0 < firstSide ∧ 0 < secondSide ∧ 0 < thirdSide then 4
        else if firstSide < 0 ∧ secondSide < 0 ∧ thirdSide < 0 then -4 else 0 := by
    have notPositive : ¬(0 < firstSide ∧ 0 < secondSide ∧ 0 < thirdSide) := by
      intro all
      rcases negative with one | two | three
      · exact all.1.2 one.1
      · exact all.2.1.2 two.1
      · exact all.2.2.2 three.1
    have notNegative : ¬(firstSide < 0 ∧ secondSide < 0 ∧ thirdSide < 0) := by
      intro all
      rcases positive with one | two | three
      · exact one.2 all.1.1
      · exact two.2 all.2.1.1
      · exact three.2 all.2.2.1
    rewrite [ite_eq_right notPositive, ite_eq_right notNegative]
    exact zero
  rcases lt_or_gt_of_ne firstNonzero with firstNegative | firstPositive <;>
    rcases lt_or_gt_of_ne secondNonzero with secondNegative | secondPositive <;>
    rcases lt_or_gt_of_ne thirdNonzero with thirdNegative | thirdPositive
  · have notPositive : ¬(0 < firstSide ∧ 0 < secondSide ∧ 0 < thirdSide) := fun all => all.1.2 firstNegative.1
    rewrite [ite_eq_right notPositive, ite_eq_left ⟨firstNegative, secondNegative, thirdNegative⟩]
    have backward := triangle_winding_four first third second
      (reverse_positive thirdNegative) (reverse_positive secondNegative) (reverse_positive firstNegative)
    exact (triangle_reverse_sum first third second).trans (congrArg Neg.neg backward)
  · apply mixed_case (.inl firstNegative) (.inr (.inr thirdPositive))
    exact reverse_zero first second third (triangle_zero_one_negative first third second
      (reverse_negative thirdPositive) (reverse_positive secondNegative) (reverse_positive firstNegative))
  · apply mixed_case (.inl firstNegative) (.inr (.inl secondPositive))
    exact reverse_zero first second third (rotate_zero first third second (triangle_zero_one_negative third second first
      (reverse_negative secondPositive) (reverse_positive firstNegative) (reverse_positive thirdNegative)))
  · exact mixed_case (.inl firstNegative) (.inr (.inl secondPositive))
      (triangle_zero_one_negative first second third firstNegative secondPositive thirdPositive)
  · apply mixed_case (.inr (.inl secondNegative)) (.inl firstPositive)
    exact reverse_zero first second third (rotate_zero first third second (rotate_zero third second first
      (triangle_zero_one_negative second first third (reverse_negative firstPositive)
        (reverse_positive thirdNegative) (reverse_positive secondNegative))))
  · exact mixed_case (.inr (.inl secondNegative)) (.inl firstPositive)
      (rotate_zero first second third (triangle_zero_one_negative second third first
        secondNegative thirdPositive firstPositive))
  · exact mixed_case (.inr (.inr thirdNegative)) (.inl firstPositive)
      (rotate_zero first second third (rotate_zero second third first (triangle_zero_one_negative third first second
        thirdNegative firstPositive secondPositive)))
  · rewrite [ite_eq_left ⟨firstPositive, secondPositive, thirdPositive⟩]
    exact triangle_winding_four first second third firstPositive secondPositive thirdPositive

/-- A positive triangle outside the origin has cancelling winding along a zero first side reading.

The two remaining side readings have opposite signs. Their exact scalar
balance forces equal imaginary endpoint signs on the radial first edge.
That edge has zero index and the other two original indices cancel.
-/
private theorem triangle_zero_first_side (first second third : Canonical)
    (positive : 0 < Triangle.determinant first second third)
    (firstZero : Triangle.determinant first second 0 = 0)
    (outside : ¬Triangle.Contains first second third 0) :
    (Path.Segment.segment Coordinate.coordinatePolynomial first second).doubledWinding +
      (Path.Segment.segment Coordinate.coordinatePolynomial second third).doubledWinding +
      (Path.Segment.segment Coordinate.coordinatePolynomial third first).doubledWinding = 0 := by
  have side_reading (start finish : Canonical) :
      Triangle.determinant start finish 0 = start.re * finish.im - start.im * finish.re := by
    simp only [-eq_self, -iff_self, Triangle.determinant, zero_re, zero_im]
    ring1
  have firstCrossZero := (side_reading first second).symm.trans firstZero
  let secondCross := second.re * third.im - second.im * third.re
  let thirdCross := third.re * first.im - third.im * first.re
  have sumPositive : 0 < secondCross + thirdCross := by
    have balance := Triangle.determinant_balance first second third 0
    rewrite [firstZero, side_reading second third, side_reading third first] at balance
    exact positive.trans_eq (balance.symm.trans (by ring1))
  have notBoth : ¬(0 ≤ secondCross ∧ 0 ≤ thirdCross) := by
    intro both
    apply outside
    apply Triangle.contains_of_determinants_nonnegative first second third 0 positive
    · exact firstZero.symm.le
    · exact both.1.trans_eq (side_reading second third).symm
    · exact both.2.trans_eq (side_reading third first).symm
  have positive_of_negative {a b : Fraction.Rational} (sum : 0 < a + b) (negative : b < 0) : 0 < a := by
    apply Arithmetic.lt_of_not_ge_direct
    intro nonpositive
    have bound := Arithmetic.add_le_add_direct nonpositive negative.1
    exact sum.2 (bound.trans_eq (by decide))
  have opposite : (0 < secondCross ∧ thirdCross < 0) ∨ (secondCross < 0 ∧ 0 < thirdCross) := by
    by_cases secondNonnegative : 0 ≤ secondCross
    · have thirdNegative := Arithmetic.lt_of_not_ge_direct (fun thirdNonnegative =>
        notBoth ⟨secondNonnegative, thirdNonnegative⟩)
      exact .inl ⟨positive_of_negative sumPositive thirdNegative, thirdNegative⟩
    · have secondNegative := Arithmetic.lt_of_not_ge_direct secondNonnegative
      exact .inr ⟨secondNegative, positive_of_negative
        (sumPositive.trans_eq (Fraction.Field.add_comm _ _)) secondNegative⟩
  have weightedZero : secondCross * first.im + thirdCross * second.im = 0 := by
    calc
      _ = -(first.re * second.im - first.im * second.re) * third.im := by
        dsimp only [secondCross, thirdCross]
        ring1
      _ = 0 := by
        rewrite [firstCrossZero]
        ring1
  have sameSigns : FiniteSign.ofCoordinate first.im = FiniteSign.ofCoordinate second.im := by
    rcases opposite with forward | backward
    · have scalePositive : 0 < -thirdCross :=
        (Arithmetic.sub_pos_direct forward.2).trans_eq (by ring1)
      have weighted : secondCross * first.im = (-thirdCross) * second.im := by
        calc
          _ = (secondCross * first.im + thirdCross * second.im) - thirdCross * second.im := by ring1
          _ = _ := by
            rewrite [weightedZero]
            ring1
      have signs := congrArg FiniteSign.ofCoordinate weighted
      rewrite [Sign.Typed.Compatibility.ofCoordinate_mul_pos_left _ _ forward.1,
        Sign.Typed.Compatibility.ofCoordinate_mul_pos_left _ _ scalePositive] at signs
      exact signs
    · have scalePositive : 0 < -secondCross :=
        (Arithmetic.sub_pos_direct backward.1).trans_eq (by ring1)
      have weighted : (-secondCross) * first.im = thirdCross * second.im := by
        calc
          _ = thirdCross * second.im - (secondCross * first.im + thirdCross * second.im) := by ring1
          _ = _ := by
            rewrite [weightedZero]
            ring1
      have signs := congrArg FiniteSign.ofCoordinate weighted
      rewrite [Sign.Typed.Compatibility.ofCoordinate_mul_pos_left _ _ scalePositive,
        Sign.Typed.Compatibility.ofCoordinate_mul_pos_left _ _ backward.2] at signs
      exact signs
  have sameReadings := congrArg FiniteSign.value sameSigns
  simp only [-eq_self, -iff_self, FiniteSign.value_ofCoordinate] at sameReadings
  have sameJumps : Sign.Jump.signJump second.im third.im = Sign.Jump.signJump third.im first.im :=
    (Sign.Jump.signJump_comm second.im third.im).trans (Sign.Jump.signJump_congr rfl sameReadings.symm)
  have firstNonzero : first ≠ 0 := by
    intro firstIsZero
    apply outside
    rewrite [←firstIsZero]
    exact Triangle.contains_first first second third
  have secondNonzero : second ≠ 0 := by
    intro secondIsZero
    apply outside
    rewrite [←secondIsZero]
    exact Triangle.contains_second first second third
  have firstIndex := segment_winding_of_zero_cross first second firstNonzero secondNonzero firstCrossZero
  rcases opposite with forward | backward
  · have secondIndex := segment_winding_of_nonzero_cross second third forward.1.ne'
    have thirdIndex := segment_winding_of_nonzero_cross third first forward.2.ne
    rewrite [Sign.Basic.sign_of_pos forward.1] at secondIndex
    rewrite [Sign.Basic.sign_of_neg forward.2] at thirdIndex
    rewrite [firstIndex, secondIndex, thirdIndex, sameJumps]
    ring1
  · have secondIndex := segment_winding_of_nonzero_cross second third backward.1.ne
    have thirdIndex := segment_winding_of_nonzero_cross third first backward.2.ne'
    rewrite [Sign.Basic.sign_of_neg backward.1] at secondIndex
    rewrite [Sign.Basic.sign_of_pos backward.2] at thirdIndex
    rewrite [firstIndex, secondIndex, thirdIndex, sameJumps]
    ring1

/-- A positive triangle has zero coordinate winding when the origin lies outside it.

A zero side reading is treated by the original radial index and the two
remaining, oppositely signed side readings. Otherwise the exact nonzero
classification applies. No supporting-line restrictions or additional
caller certificates are required.
-/
private theorem triangle_positive_outside (first second third : Canonical)
    (positive : 0 < Triangle.determinant first second third)
    (outside : ¬Triangle.Contains first second third 0) :
    (Path.Segment.segment Coordinate.coordinatePolynomial first second).doubledWinding +
      (Path.Segment.segment Coordinate.coordinatePolynomial second third).doubledWinding +
      (Path.Segment.segment Coordinate.coordinatePolynomial third first).doubledWinding = 0 := by
  have rotate_outside (start middle finish : Canonical)
      (orientation : 0 < Triangle.determinant start middle finish)
      (excluded : ¬Triangle.Contains start middle finish 0) : ¬Triangle.Contains finish start middle 0 := by
    intro member
    have rotatedPositive := orientation.trans_eq (Triangle.determinant_rotate start middle finish).symm
    have readings := (Triangle.contains_iff_determinants_nonnegative finish start middle 0 rotatedPositive).mp member
    exact excluded (Triangle.contains_of_determinants_nonnegative start middle finish 0 orientation
      readings.2.1 readings.2.2 readings.1)
  by_cases firstZero : Triangle.determinant first second 0 = 0
  · exact triangle_zero_first_side first second third positive firstZero outside
  by_cases secondZero : Triangle.determinant second third 0 = 0
  · have rotatedPositive := positive.trans_eq (Triangle.determinant_rotate first second third).symm
    have twicePositive := rotatedPositive.trans_eq (Triangle.determinant_rotate third first second).symm
    have rotatedOutside := rotate_outside first second third positive outside
    have twiceOutside := rotate_outside third first second rotatedPositive rotatedOutside
    have zero := triangle_zero_first_side second third first twicePositive secondZero twiceOutside
    calc
      _ = (Path.Segment.segment Coordinate.coordinatePolynomial second third).doubledWinding +
          (Path.Segment.segment Coordinate.coordinatePolynomial third first).doubledWinding +
          (Path.Segment.segment Coordinate.coordinatePolynomial first second).doubledWinding := by ring1
      _ = 0 := zero
  by_cases thirdZero : Triangle.determinant third first 0 = 0
  · have rotatedPositive := positive.trans_eq (Triangle.determinant_rotate first second third).symm
    have rotatedOutside := rotate_outside first second third positive outside
    have zero := triangle_zero_first_side third first second rotatedPositive thirdZero rotatedOutside
    calc
      _ = (Path.Segment.segment Coordinate.coordinatePolynomial third first).doubledWinding +
          (Path.Segment.segment Coordinate.coordinatePolynomial first second).doubledWinding +
          (Path.Segment.segment Coordinate.coordinatePolynomial second third).doubledWinding := by ring1
      _ = 0 := zero
  have notPositive : ¬(0 < Triangle.determinant first second 0 ∧
      0 < Triangle.determinant second third 0 ∧ 0 < Triangle.determinant third first 0) := by
    intro all
    exact outside (Triangle.contains_of_determinants_nonnegative first second third 0 positive
      all.1.1 all.2.1.1 all.2.2.1)
  have notNegative : ¬(Triangle.determinant first second 0 < 0 ∧
      Triangle.determinant second third 0 < 0 ∧ Triangle.determinant third first 0 < 0) := by
    intro all
    have negative := Arithmetic.add_lt_add_direct (Arithmetic.add_lt_add_direct all.1 all.2.1) all.2.2
    have negativeSum : Triangle.determinant first second 0 + Triangle.determinant second third 0 +
        Triangle.determinant third first 0 < 0 := negative.trans_eq (by ring1)
    have negativeArea := (Triangle.determinant_balance first second third 0).symm.trans_lt negativeSum
    exact positive.2 negativeArea.1
  have accounting := triangle_winding_of_nonzero_sides first second third firstZero secondZero thirdZero
  rewrite [ite_eq_right notPositive, ite_eq_right notNegative] at accounting
  exact accounting

/-- Three nonzero collinear vertices have zero total original coordinate winding.

A nonstationary first direction retains an exact scalar parameter for the
third point. The original line indices then telescope over parameters
zero, one and that retained parameter, including reversed intervals and
common interior zeros. A repeated first edge cancels with its reverse.
-/
theorem triangle_winding_zero_of_collinear (first second third : Canonical)
    (areaZero : Triangle.determinant first second third = 0)
    (firstNonzero : first ≠ 0) (secondNonzero : second ≠ 0) (thirdNonzero : third ≠ 0) :
    (Path.Segment.segment Coordinate.coordinatePolynomial first second).doubledWinding +
      (Path.Segment.segment Coordinate.coordinatePolynomial second third).doubledWinding +
      (Path.Segment.segment Coordinate.coordinatePolynomial third first).doubledWinding = 0 := by
  by_cases same : second = first
  · subst second
    rewrite [coordinate_segment_self_doubledWinding,
      segmentRaw_reverse Coordinate.coordinatePolynomial first third]
    ring1
  · have directionNonzero : second - first ≠ 0 := by
      intro zero
      apply same
      calc
        _ = (second - first) + first := by ring1
        _ = first := by
          rewrite [zero]
          ring1
    have collinear : (second - first).re * (third - first).im -
        (second - first).im * (third - first).re = 0 := by
      change Triangle.determinant first second third = 0
      exact areaZero
    obtain ⟨parameter, thirdEq⟩ := parameter_of_determinant_zero
      first (second - first) (third - first) directionNonzero collinear
    have thirdReading : line first (second - first) parameter = third := thirdEq.trans (by ring1)
    have initial := Subdivision.segmentRaw_eq_ofLine Coordinate.coordinatePolynomial first (second - first) 0 1 (by
      rewrite [line_zero, Coordinate.coordinatePolynomial_eval]
      exact firstNonzero)
    have middle := Subdivision.segmentRaw_eq_ofLine Coordinate.coordinatePolynomial first (second - first)
      1 parameter (by
        rewrite [line_one, Coordinate.coordinatePolynomial_eval]
        exact secondNonzero)
    have final := Subdivision.segmentRaw_eq_ofLine Coordinate.coordinatePolynomial first (second - first)
      parameter 0 (by
        rewrite [thirdReading, Coordinate.coordinatePolynomial_eval]
        exact thirdNonzero)
    rewrite [line_zero, line_one] at initial
    rewrite [line_one, thirdReading] at middle
    rewrite [thirdReading, line_zero] at final
    rewrite [initial, middle, final]
    unfold Pair.Path.Basic.PolynomialEdge.doubledWinding Pair.Path.Basic.PolynomialEdge.ofLine
      CauchyIndex.Basic.Sturm.cauchyIndex2
    ring1

/-- Every original triangle has zero coordinate winding when the origin lies outside its filled region.

Positive orientation uses its exact side classification. Reversing the
same triangle handles negative orientation; nonzero collinear vertices
retain the original line-index telescope at zero area. The outside
hypothesis itself excludes a zero original vertex.
-/
theorem triangle_winding_zero_of_outside (first second third : Canonical)
    (outside : ¬Triangle.Contains first second third 0) :
    (Path.Segment.segment Coordinate.coordinatePolynomial first second).doubledWinding +
      (Path.Segment.segment Coordinate.coordinatePolynomial second third).doubledWinding +
      (Path.Segment.segment Coordinate.coordinatePolynomial third first).doubledWinding = 0 := by
  rcases lt_trichotomy (Triangle.determinant first second third) 0 with negative | zero | positive
  · have reversePositive : 0 < Triangle.determinant first third second :=
      (Arithmetic.sub_pos_direct negative).trans_eq (by unfold Triangle.determinant; ring1)
    have excluded : ¬Triangle.Contains first third second 0 :=
      fun member => outside ((Triangle.contains_reverse_iff first second third 0).mp member)
    have reverse := triangle_positive_outside first third second reversePositive excluded
    exact (triangle_reverse_sum first third second).trans ((congrArg Neg.neg reverse).trans (by decide))
  · have firstNonzero : first ≠ 0 := by
      intro firstZero
      apply outside
      rewrite [←firstZero]
      exact Triangle.contains_first first second third
    have secondNonzero : second ≠ 0 := by
      intro secondZero
      apply outside
      rewrite [←secondZero]
      exact Triangle.contains_second first second third
    have thirdNonzero : third ≠ 0 := by
      intro thirdZero
      apply outside
      rewrite [←thirdZero]
      exact Triangle.contains_third first second third
    exact triangle_winding_zero_of_collinear first second third zero firstNonzero secondNonzero thirdNonzero
  · exact triangle_positive_outside first second third positive outside

/-- A positive triangle away from its supporting lines has winding four with membership or zero with its exclusion.

The original three scalar side decisions construct the appropriate
membership or nonmembership proof internally. Every result reads the
same original coordinate segments; no geometric membership certificate
is supplied as an additional hypothesis.
-/
private theorem triangle_winding_classification_origin (first second third : Canonical)
    (positive : 0 < Triangle.determinant first second third)
    (firstNonzero : Triangle.determinant first second 0 ≠ 0)
    (secondNonzero : Triangle.determinant second third 0 ≠ 0)
    (thirdNonzero : Triangle.determinant third first 0 ≠ 0) :
    (Triangle.Contains first second third 0 ∧
      (Path.Segment.segment Coordinate.coordinatePolynomial first second).doubledWinding +
        (Path.Segment.segment Coordinate.coordinatePolynomial second third).doubledWinding +
        (Path.Segment.segment Coordinate.coordinatePolynomial third first).doubledWinding = 4) ∨
    (¬Triangle.Contains first second third 0 ∧
      (Path.Segment.segment Coordinate.coordinatePolynomial first second).doubledWinding +
        (Path.Segment.segment Coordinate.coordinatePolynomial second third).doubledWinding +
        (Path.Segment.segment Coordinate.coordinatePolynomial third first).doubledWinding = 0) := by
  by_cases above : 0 < Triangle.determinant first second 0 ∧
      0 < Triangle.determinant second third 0 ∧ 0 < Triangle.determinant third first 0
  · exact .inl ⟨Triangle.contains_of_determinants_nonnegative first second third 0 positive
      above.1.1 above.2.1.1 above.2.2.1,
      triangle_winding_four first second third above.1 above.2.1 above.2.2⟩
  · have strict {value : Fraction.Rational} (nonnegative : 0 ≤ value) (nonzero : value ≠ 0) : 0 < value :=
      ⟨nonnegative, fun nonpositive => nonzero (Fraction.Order.Basic.le_antisymm _ _ nonpositive nonnegative)⟩
    have outside : ¬Triangle.Contains first second third 0 := by
      intro member
      have readings := (Triangle.contains_iff_determinants_nonnegative first second third 0 positive).mp member
      exact above ⟨strict readings.1 firstNonzero, strict readings.2.1 secondNonzero, strict readings.2.2 thirdNonzero⟩
    exact .inr ⟨outside,
      triangle_winding_zero_of_outside first second third outside⟩

/-- A zero first side and two positive remaining side readings give triangle winding two.

The first edge is radial with nonzero endpoints. The same positive side
weights make its imaginary endpoint signs zero-compatible. At least one
triangle imaginary coordinate is nonzero, so the other two original
segment indices have total two, including an axis-aligned first edge.
-/
theorem triangle_winding_two (first second third : Canonical)
    (firstZero : Triangle.determinant first second 0 = 0)
    (secondPositive : 0 < Triangle.determinant second third 0)
    (thirdPositive : 0 < Triangle.determinant third first 0) :
    (Path.Segment.segment Coordinate.coordinatePolynomial first second).doubledWinding +
      (Path.Segment.segment Coordinate.coordinatePolynomial second third).doubledWinding +
      (Path.Segment.segment Coordinate.coordinatePolynomial third first).doubledWinding = 2 := by
  have side_reading (start finish : Canonical) :
      Triangle.determinant start finish 0 = start.re * finish.im - start.im * finish.re := by
    simp only [-eq_self, -iff_self, Triangle.determinant, zero_re, zero_im]
    ring1
  have firstCross := (side_reading first second).symm.trans firstZero
  have secondCross := secondPositive.trans_eq (side_reading second third)
  have thirdCross := thirdPositive.trans_eq (side_reading third first)
  let firstWeight := second.re * third.im - second.im * third.re
  let secondWeight := third.re * first.im - third.im * first.re
  have balance : firstWeight * first.im + secondWeight * second.im = (1 : Fraction.Rational) * 0 := by
    calc
      _ = -(first.re * second.im - first.im * second.re) * third.im := by
        dsimp only [firstWeight, secondWeight]
        ring1
      _ = 1 * 0 := by
        rewrite [firstCross]
        ring1
  have compatible := FiniteSign.sumCompatible_of_positive_weights secondCross thirdCross (by decide) balance
  rewrite [FiniteSign.ofCoordinate_zero] at compatible
  have someImag : first.im ≠ 0 ∨ second.im ≠ 0 ∨ third.im ≠ 0 := by
    by_cases firstZeroImag : first.im = 0
    · by_cases secondZeroImag : second.im = 0
      · right; right
        intro thirdZeroImag
        have vanished : second.re * third.im - second.im * third.re = 0 := by
          rewrite [secondZeroImag, thirdZeroImag]
          ring1
        exact secondCross.ne' vanished
      · exact .inr (.inl secondZeroImag)
    · exact .inl firstZeroImag
  have signedNonzero : FiniteSign.ofCoordinate first.im ≠ .zero ∨
      FiniteSign.ofCoordinate second.im ≠ .zero ∨ FiniteSign.ofCoordinate third.im ≠ .zero := by
    rcases someImag with one | two | three
    · exact .inl (fun zero => one (FiniteSign.ofCoordinate_eq_zero_iff.mp zero))
    · exact .inr (.inl (fun zero => two (FiniteSign.ofCoordinate_eq_zero_iff.mp zero)))
    · exact .inr (.inr (fun zero => three (FiniteSign.ofCoordinate_eq_zero_iff.mp zero)))
  have table := FiniteSign.boundary_triangle_jumps (FiniteSign.ofCoordinate first.im)
    (FiniteSign.ofCoordinate second.im) (FiniteSign.ofCoordinate third.im) compatible signedNonzero
  simp only [-eq_self, -iff_self, FiniteSign.jump_ofCoordinate] at table
  have total := congrArg (fun value : Nat => (value : Int)) table
  rewrite [NatCast.add] at total
  have firstNonzero : first ≠ 0 := by
    intro zero
    have vanished : third.re * first.im - third.im * first.re = 0 := by
      rewrite [zero, zero_re, zero_im]
      ring1
    exact thirdCross.ne' vanished
  have secondNonzero : second ≠ 0 := by
    intro zero
    have vanished : second.re * third.im - second.im * third.re = 0 := by
      rewrite [zero, zero_re, zero_im]
      ring1
    exact secondCross.ne' vanished
  have firstIndex := segment_winding_of_zero_cross first second firstNonzero secondNonzero firstCross
  have secondIndex := segment_winding_of_nonzero_cross second third secondCross.ne'
  have thirdIndex := segment_winding_of_nonzero_cross third first thirdCross.ne'
  rewrite [Sign.Basic.sign_of_pos secondCross] at secondIndex
  rewrite [Sign.Basic.sign_of_pos thirdCross] at thirdIndex
  calc
    _ = (Sign.Jump.signJump second.im third.im : Int) + (Sign.Jump.signJump third.im first.im : Int) := by
      rewrite [firstIndex, secondIndex, thirdIndex]
      ring1
    _ = 2 := total

/-- A positively oriented triangle based at the origin has original winding zero or two.

The two radial edges retain their principal endpoint contributions,
including a zero real coordinate. The intervening positive edge has its
imaginary-coordinate jump. The finite original sign table gives both
possible total readings without removing a common endpoint zero.
-/
private theorem triangle_vertex_winding (second third : Canonical)
    (positive : 0 < Triangle.determinant 0 second third) :
    (Path.Segment.segment Coordinate.coordinatePolynomial 0 second).doubledWinding +
      (Path.Segment.segment Coordinate.coordinatePolynomial second third).doubledWinding +
      (Path.Segment.segment Coordinate.coordinatePolynomial third 0).doubledWinding = 0 ∨
    (Path.Segment.segment Coordinate.coordinatePolynomial 0 second).doubledWinding +
      (Path.Segment.segment Coordinate.coordinatePolynomial second third).doubledWinding +
      (Path.Segment.segment Coordinate.coordinatePolynomial third 0).doubledWinding = 2 := by
  have crossPositive : 0 < second.re * third.im - second.im * third.re := positive.trans_eq (by
    simp only [-eq_self, -iff_self, Triangle.determinant, zero_re, zero_im]
    ring1)
  have crossSigns :
      FiniteSign.mul (FiniteSign.ofCoordinate second.re) (FiniteSign.ofCoordinate third.im) = .positive ∨
      FiniteSign.mul (FiniteSign.ofCoordinate second.im) (FiniteSign.ofCoordinate third.re) = .negative := by
    by_cases firstPositive : 0 < second.re * third.im
    · exact .inl ((FiniteSign.ofCoordinate_mul _ _).symm.trans (FiniteSign.ofCoordinate_of_pos firstPositive))
    · have negative := (Arithmetic.lt_of_sub_pos_direct crossPositive).trans_le
        (Arithmetic.le_of_not_gt_direct firstPositive)
      exact .inr ((FiniteSign.ofCoordinate_mul _ _).symm.trans (FiniteSign.ofCoordinate_of_neg negative))
  have table := FiniteSign.vertex_triangle_jumps (FiniteSign.ofCoordinate second.re)
    (FiniteSign.ofCoordinate second.im) (FiniteSign.ofCoordinate third.re) (FiniteSign.ofCoordinate third.im) crossSigns
  dsimp only at table
  simp only [-eq_self, -iff_self, FiniteSign.jump_ofCoordinate] at table
  have zero_test (value : Fraction.Rational) (yes no : Int) :
      (if FiniteSign.ofCoordinate value = .zero then yes else no) = if value = 0 then yes else no := by
    by_cases zero : value = 0
    · rewrite [ite_eq_left (FiniteSign.ofCoordinate_eq_zero_iff.mpr zero), ite_eq_left zero]
      rfl
    · have finiteNonzero : FiniteSign.ofCoordinate value ≠ .zero :=
        fun finiteZero => zero (FiniteSign.ofCoordinate_eq_zero_iff.mp finiteZero)
      rewrite [ite_eq_right finiteNonzero, ite_eq_right zero]
      rfl
  rewrite [zero_test second.re 0 (-(Sign.Jump.signJump second.im second.re : Int)),
    zero_test third.re 0 (Sign.Jump.signJump third.im third.re : Int)] at table
  have middle := segment_winding_of_nonzero_cross second third crossPositive.ne'
  rewrite [Sign.Basic.sign_of_pos crossPositive] at middle
  have reading :
      (Path.Segment.segment Coordinate.coordinatePolynomial 0 second).doubledWinding +
        (Path.Segment.segment Coordinate.coordinatePolynomial second third).doubledWinding +
        (Path.Segment.segment Coordinate.coordinatePolynomial third 0).doubledWinding =
      (if second.re = 0 then 0 else -(Sign.Jump.signJump second.im second.re : Int)) +
        (Sign.Jump.signJump second.im third.im : Int) +
        (if third.re = 0 then 0 else (Sign.Jump.signJump third.im third.re : Int)) := by
    rewrite [segment_winding_from_zero, middle, segment_winding_to_zero]
    ring1
  exact table.elim (fun zero => .inl (reading.trans zero)) (fun two => .inr (reading.trans two))

/-- Every positively oriented triangle has original coordinate winding zero, two or four.

Strictly interior points give four and points outside the filled triangle
give zero. A point on an edge away from its vertices gives two. At an
original vertex the retained principal endpoint contributions give zero
or two. No nonvanishing, side-sign or membership certificate is supplied.
-/
private theorem triangle_winding_cases_origin (first second third : Canonical)
    (positive : 0 < Triangle.determinant first second third) :
    ((Path.Segment.segment Coordinate.coordinatePolynomial first second).doubledWinding +
      (Path.Segment.segment Coordinate.coordinatePolynomial second third).doubledWinding +
      (Path.Segment.segment Coordinate.coordinatePolynomial third first).doubledWinding = 0) ∨
    ((Path.Segment.segment Coordinate.coordinatePolynomial first second).doubledWinding +
      (Path.Segment.segment Coordinate.coordinatePolynomial second third).doubledWinding +
      (Path.Segment.segment Coordinate.coordinatePolynomial third first).doubledWinding = 2) ∨
    ((Path.Segment.segment Coordinate.coordinatePolynomial first second).doubledWinding +
      (Path.Segment.segment Coordinate.coordinatePolynomial second third).doubledWinding +
      (Path.Segment.segment Coordinate.coordinatePolynomial third first).doubledWinding = 4) := by
  let reading (start middle finish : Canonical) : Int :=
    (Path.Segment.segment Coordinate.coordinatePolynomial start middle).doubledWinding +
      (Path.Segment.segment Coordinate.coordinatePolynomial middle finish).doubledWinding +
      (Path.Segment.segment Coordinate.coordinatePolynomial finish start).doubledWinding
  change reading first second third = 0 ∨ reading first second third = 2 ∨ reading first second third = 4
  have rotate (start middle finish : Canonical) : reading start middle finish = reading middle finish start := by
    dsimp only [reading]
    ring1
  have rotate_cases (start middle finish : Canonical)
      (cases : reading middle finish start = 0 ∨ reading middle finish start = 2 ∨ reading middle finish start = 4) :
      reading start middle finish = 0 ∨ reading start middle finish = 2 ∨ reading start middle finish = 4 := by
    rcases cases with zero | two | four
    · exact .inl ((rotate start middle finish).trans zero)
    · exact .inr (.inl ((rotate start middle finish).trans two))
    · exact .inr (.inr ((rotate start middle finish).trans four))
  have lift {value : Int} (cases : value = 0 ∨ value = 2) : value = 0 ∨ value = 2 ∨ value = 4 :=
    cases.elim Or.inl (fun two => .inr (.inl two))
  have vertex (start middle finish : Canonical) (orientation : 0 < Triangle.determinant start middle finish)
      (zero : start = 0) : reading start middle finish = 0 ∨ reading start middle finish = 2 := by
    subst start
    exact triangle_vertex_winding middle finish orientation
  have nextPositive := positive.trans_eq (Triangle.determinant_rotate second third first)
  have lastPositive := positive.trans_eq (Triangle.determinant_rotate first second third).symm
  by_cases firstZero : first = 0
  · exact lift (vertex first second third positive firstZero)
  by_cases secondZero : second = 0
  · exact rotate_cases first second third (lift (vertex second third first nextPositive secondZero))
  by_cases thirdZero : third = 0
  · exact rotate_cases first second third (rotate_cases second third first
      (lift (vertex third first second lastPositive thirdZero)))
  have strict {value : Fraction.Rational} (nonnegative : 0 ≤ value) (nonzero : value ≠ 0) : 0 < value :=
    ⟨nonnegative, fun nonpositive => nonzero (Fraction.Order.Basic.le_antisymm _ _ nonpositive nonnegative)⟩
  have zero_pair (start middle finish : Canonical) (orientation : 0 < Triangle.determinant start middle finish)
      (nonzero : start ≠ 0) (firstSideZero : Triangle.determinant start middle 0 = 0)
      (lastSideZero : Triangle.determinant finish start 0 = 0) : False := by
    have same := Triangle.point_parameters start middle finish 0 orientation firstSideZero.symm.le lastSideZero.symm.le
    rewrite [firstSideZero, lastSideZero] at same
    simp only [-eq_self, -iff_self, Triangle.parameters, Fraction.Field.zero_add,
      Fraction.Field.zero_div_direct, Triangle.point, line_zero] at same
    exact nonzero same
  have boundary (start middle finish : Canonical) (orientation : 0 < Triangle.determinant start middle finish)
      (startNonzero : start ≠ 0) (middleNonzero : middle ≠ 0)
      (firstSideZero : Triangle.determinant start middle 0 = 0)
      (middleNonnegative : 0 ≤ Triangle.determinant middle finish 0)
      (lastNonnegative : 0 ≤ Triangle.determinant finish start 0) : reading start middle finish = 2 := by
    have nextOrientation := orientation.trans_eq (Triangle.determinant_rotate middle finish start)
    have middleNonzeroSide : Triangle.determinant middle finish 0 ≠ 0 := fun middleSideZero =>
      zero_pair middle finish start nextOrientation middleNonzero middleSideZero firstSideZero
    have lastNonzeroSide : Triangle.determinant finish start 0 ≠ 0 := fun lastSideZero =>
      zero_pair start middle finish orientation startNonzero firstSideZero lastSideZero
    exact triangle_winding_two start middle finish firstSideZero
      (strict middleNonnegative middleNonzeroSide) (strict lastNonnegative lastNonzeroSide)
  by_cases nonnegative : 0 ≤ Triangle.determinant first second 0 ∧
      0 ≤ Triangle.determinant second third 0 ∧ 0 ≤ Triangle.determinant third first 0
  · by_cases firstSideZero : Triangle.determinant first second 0 = 0
    · exact .inr (.inl (boundary first second third positive firstZero secondZero
        firstSideZero nonnegative.2.1 nonnegative.2.2))
    by_cases middleSideZero : Triangle.determinant second third 0 = 0
    · exact .inr (.inl ((rotate first second third).trans (boundary second third first nextPositive secondZero thirdZero
        middleSideZero nonnegative.2.2 nonnegative.1)))
    by_cases lastSideZero : Triangle.determinant third first 0 = 0
    · exact .inr (.inl (((rotate first second third).trans (rotate second third first)).trans
        (boundary third first second lastPositive thirdZero firstZero lastSideZero nonnegative.1 nonnegative.2.1)))
    exact .inr (.inr (triangle_winding_four first second third (strict nonnegative.1 firstSideZero)
      (strict nonnegative.2.1 middleSideZero) (strict nonnegative.2.2 lastSideZero)))
  · have outside : ¬Triangle.Contains first second third 0 := fun member =>
      nonnegative ((Triangle.contains_iff_determinants_nonnegative first second third 0 positive).mp member)
    exact .inl (triangle_winding_zero_of_outside first second third outside)

/-- The translated-coordinate triangle reads the same three indices on its translated endpoints.

All original directed edges and their order are retained on the left.
Their exact segment readbacks translate only the coordinates in the proof,
including stationary edges, endpoint zeros and boundary contacts.
-/
theorem triangle_winding_translated (center first second third : Canonical) :
    (Path.Segment.segment (Translated.translatedCoordinate center) first second).doubledWinding +
      (Path.Segment.segment (Translated.translatedCoordinate center) second third).doubledWinding +
      (Path.Segment.segment (Translated.translatedCoordinate center) third first).doubledWinding =
    (Path.Segment.segment Coordinate.coordinatePolynomial (first - center) (second - center)).doubledWinding +
      (Path.Segment.segment Coordinate.coordinatePolynomial (second - center) (third - center)).doubledWinding +
      (Path.Segment.segment Coordinate.coordinatePolynomial (third - center) (first - center)).doubledWinding := by
  rewrite [segment_winding_translated center first second, segment_winding_translated center second third,
    segment_winding_translated center third first]
  rfl

/-- A positive original triangle has winding zero, two or four around every queried Gaussian point.

The same original vertices are evaluated by the retained polynomial
Z minus the query. Translation preserves the original determinant and
all principal endpoint contributions. No membership, nonvanishing or
side-sign certificate is supplied, even at a boundary or vertex query.
-/
theorem triangle_winding_cases (center first second third : Canonical)
    (positive : 0 < Triangle.determinant first second third) :
    ((Path.Segment.segment (Translated.translatedCoordinate center) first second).doubledWinding +
      (Path.Segment.segment (Translated.translatedCoordinate center) second third).doubledWinding +
      (Path.Segment.segment (Translated.translatedCoordinate center) third first).doubledWinding = 0) ∨
    ((Path.Segment.segment (Translated.translatedCoordinate center) first second).doubledWinding +
      (Path.Segment.segment (Translated.translatedCoordinate center) second third).doubledWinding +
      (Path.Segment.segment (Translated.translatedCoordinate center) third first).doubledWinding = 2) ∨
    ((Path.Segment.segment (Translated.translatedCoordinate center) first second).doubledWinding +
      (Path.Segment.segment (Translated.translatedCoordinate center) second third).doubledWinding +
      (Path.Segment.segment (Translated.translatedCoordinate center) third first).doubledWinding = 4) := by
  rewrite [triangle_winding_translated center first second third]
  exact triangle_winding_cases_origin (first - center) (second - center) (third - center)
    (positive.trans_eq (Triangle.determinant_sub_right first second third center).symm)

/-- Away from the query's supporting lines, a positive triangle constructs membership with winding four or exclusion
with winding zero.

The original scalar side decisions are made at the queried point. Exact
translation preserves their signs and original triangle membership with
the same two affine parameters. Every index still uses the original
vertices and the original Z-minus-query polynomial.
-/
theorem triangle_winding_classification (center first second third : Canonical)
    (positive : 0 < Triangle.determinant first second third)
    (firstNonzero : Triangle.determinant first second center ≠ 0)
    (secondNonzero : Triangle.determinant second third center ≠ 0)
    (thirdNonzero : Triangle.determinant third first center ≠ 0) :
    (Triangle.Contains first second third center ∧
      (Path.Segment.segment (Translated.translatedCoordinate center) first second).doubledWinding +
        (Path.Segment.segment (Translated.translatedCoordinate center) second third).doubledWinding +
        (Path.Segment.segment (Translated.translatedCoordinate center) third first).doubledWinding = 4) ∨
    (¬Triangle.Contains first second third center ∧
      (Path.Segment.segment (Translated.translatedCoordinate center) first second).doubledWinding +
        (Path.Segment.segment (Translated.translatedCoordinate center) second third).doubledWinding +
        (Path.Segment.segment (Translated.translatedCoordinate center) third first).doubledWinding = 0) := by
  have side_reading (start finish : Canonical) :
      Triangle.determinant (start - center) (finish - center) 0 = Triangle.determinant start finish center := by
    have same := Triangle.determinant_sub_right start finish center center
    rewrite [sub_self] at same
    exact same
  have side_nonzero (start finish : Canonical) (nonzero : Triangle.determinant start finish center ≠ 0) :
      Triangle.determinant (start - center) (finish - center) 0 ≠ 0 :=
    fun zero => nonzero ((side_reading start finish).symm.trans zero)
  have membership : Triangle.Contains (first - center) (second - center) (third - center) 0 ↔
      Triangle.Contains first second third center := by
    have same := Triangle.contains_sub_right_iff first second third center center
    rewrite [sub_self] at same
    exact same
  have shifted := triangle_winding_classification_origin (first - center) (second - center) (third - center)
    (positive.trans_eq (Triangle.determinant_sub_right first second third center).symm)
    (side_nonzero first second firstNonzero) (side_nonzero second third secondNonzero)
    (side_nonzero third first thirdNonzero)
  have reading := triangle_winding_translated center first second third
  rcases shifted with inside | outside
  · exact .inl ⟨membership.mp inside.1, reading.trans inside.2⟩
  · exact .inr ⟨fun member => outside.1 (membership.mpr member), reading.trans outside.2⟩

/-- The winding of a positive original triangle lies between zero and four around every queried point.

The same original segments use the retained Z-minus-query polynomial.
Their exact values include zero, two and four even at a queried boundary
point or vertex, with the original principal index semantics.
-/
theorem triangle_winding_bounds (center first second third : Canonical)
    (positive : 0 < Triangle.determinant first second third) :
    0 ≤ (Path.Segment.segment (Translated.translatedCoordinate center) first second).doubledWinding +
        (Path.Segment.segment (Translated.translatedCoordinate center) second third).doubledWinding +
        (Path.Segment.segment (Translated.translatedCoordinate center) third first).doubledWinding ∧
    (Path.Segment.segment (Translated.translatedCoordinate center) first second).doubledWinding +
        (Path.Segment.segment (Translated.translatedCoordinate center) second third).doubledWinding +
        (Path.Segment.segment (Translated.translatedCoordinate center) third first).doubledWinding ≤ 4 := by
  rcases triangle_winding_cases center first second third positive with zero | two | four
  · rewrite [zero]
    exact ⟨by decide, by decide⟩
  · rewrite [two]
    exact ⟨by decide, by decide⟩
  · rewrite [four]
    exact ⟨by decide, by decide⟩

end Purelib.Polynomial.Winding.Polygon.Coordinate
