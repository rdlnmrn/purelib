module

import Purelib.Data.Gaussian.Basic
public import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
public import Purelib.Geometry.Rational.Box.Basic
public import Purelib.Geometry.Rational.Box.Square.Centered
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Fraction
open Purelib.Geometry.Rational.Box.Square

open Purelib.Data.Rat.Fraction.Order

open Purelib

open Purelib.Data.Rat

open Purelib.Geometry

open Purelib.Geometry.Rational.Box.Square.Centered

public section

/-! Refinement bounds for recentering rational squares. -/

namespace Purelib.Geometry.Rational.Box.CenteredSquare
open Purelib.Data.Gaussian

/-- Reading a centred square's cached coordinate midpoint recovers its same original centre. -/
theorem centeredSquare_center (center : Data.Gaussian.Basic.Canonical) (radius : Fraction.Rational)
    (nonnegative : 0 ≤ radius) :
    (Centered.Affine.centeredSquare center radius nonnegative).center = center := by
  have midpoint (coordinate : Fraction.Rational) :
      (coordinate - radius + (coordinate + radius)) / 2 = coordinate := by
    rewrite [show coordinate - radius + (coordinate + radius) = coordinate * 2 by ring1]
    have rearranged : (coordinate * 2) / 2 = (coordinate / 2) * 2 := by
      simp only [-eq_self, -iff_self, Fraction.Field.div_eq_mul_inv_direct]
      ring1
    exact rearranged.trans (Fraction.Field.div_mul_cancel_of_ne coordinate 2 (by decide))
  apply Basic.ext
  · exact midpoint center.re
  · exact midpoint center.im

/-- Compose two retained coordinate-square displacement bounds by adding their radii. -/
theorem centeredSquare_contains_trans {first middle last : Data.Gaussian.Basic.Canonical}
    {left right : Fraction.Rational} (leftNonnegative : 0 ≤ left) (rightNonnegative : 0 ≤ right)
    (sumNonnegative : 0 ≤ left + right)
    (firstInside : (Centered.Affine.centeredSquare first left leftNonnegative).Contains middle)
    (lastInside : (Centered.Affine.centeredSquare middle right rightNonnegative).Contains last) :
    (Centered.Affine.centeredSquare first (left + right) sumNonnegative).Contains last := by
  have coordinateBounds {a b c : Fraction.Rational} (firstLower : a - left ≤ b) (firstUpper : b ≤ a + left)
      (lastLower : b - right ≤ c) (lastUpper : c ≤ b + right) :
      a - (left + right) ≤ c ∧ c ≤ a + (left + right) := by
    have lower := Order.Arithmetic.sub_le_sub_right_direct firstLower right
    have upper := Order.Arithmetic.add_le_add_right_direct firstUpper right
    exact ⟨(show a - (left + right) = (a - left) - right by ring1).trans_le (lower.trans lastLower),
      (lastUpper.trans upper).trans_eq (show a + left + right = a + (left + right) by ring1)⟩
  have realBounds := coordinateBounds firstInside.1 firstInside.2.1 lastInside.1 lastInside.2.1
  have imaginaryBounds := coordinateBounds firstInside.2.2.1 firstInside.2.2.2 lastInside.2.2.1 lastInside.2.2.2
  exact ⟨realBounds.1, realBounds.2, imaginaryBounds.1, imaginaryBounds.2⟩

/-- A centre displacement and the original inner radius together bound refinement into a larger coordinate square. -/
theorem centeredSquare_refines_of_center_contains {first last : Data.Gaussian.Basic.Canonical}
    {inner shift outer : Fraction.Rational} (innerNonnegative : 0 ≤ inner) (shiftNonnegative : 0 ≤ shift)
    (outerNonnegative : 0 ≤ outer)
    (inside : (Centered.Affine.centeredSquare first shift shiftNonnegative).Contains last)
    (paid : shift + inner ≤ outer) :
    (Centered.Affine.centeredSquare last inner innerNonnegative).Refines
      (Centered.Affine.centeredSquare first outer outerNonnegative) := by
  have coordinateBounds {a b : Fraction.Rational} (lower : a - shift ≤ b) (upper : b ≤ a + shift) :
      a - outer ≤ b - inner ∧ b + inner ≤ a + outer := by
    have smallLower := Order.Arithmetic.sub_le_sub_right_direct lower inner
    have outerLower := Order.Arithmetic.sub_le_sub_left_direct paid a
    have smallUpper := Order.Arithmetic.add_le_add_right_direct upper inner
    have outerUpper := Order.Arithmetic.add_le_add_direct (Fraction.Order.Basic.le_refl a) paid
    exact ⟨outerLower.trans
      ((show a - (shift + inner) = (a - shift) - inner by ring1).trans_le smallLower),
      (smallUpper.trans_eq (show a + shift + inner = a + (shift + inner) by ring1)).trans outerUpper⟩
  have realBounds := coordinateBounds inside.1 inside.2.1
  have imaginaryBounds := coordinateBounds inside.2.2.1 inside.2.2.2
  exact ⟨realBounds.1, realBounds.2, imaginaryBounds.1, imaginaryBounds.2⟩

/-- A small source box and a nearby proposed centre fit in the corresponding centred square. The proof checks the two
displayed corners after a finite quadrance estimate. -/
theorem box_refines_centeredSquare_of_anchor_near
    {source : Box} {center : Basic.Canonical} {q r : Fraction.Rational}
    (qNonnegative : 0 ≤ q) (rNonnegative : 0 ≤ r)
    (sourceSmall : source.diagonalSq ≤ q ^ 2)
    (centerNear : Norm.Basic.normSq (center - source.anchor) ≤ q ^ 2)
    (twiceQLe : 2 * q ≤ r) :
    source.Refines (Affine.centeredSquare center r rNonnegative) := by
  have fourQSquareLe : 4 * q ^ 2 ≤ r ^ 2 := by
    have powered := Arithmetic.pow_le_pow_direct
      (Arithmetic.mul_nonneg_direct (by decide) qNonnegative)
      twiceQLe 2
    calc
      4 * q ^ 2 = (2 * q) ^ 2 := by ring1
      _ ≤ r ^ 2 := powered
  have included : ∀ z : Basic.Canonical, source.Contains z →
      (Affine.centeredSquare center r rNonnegative).Contains z := by
    intro z inside
    have pointNearAnchor := (source.normSq_sub_anchor_le inside).trans sourceSmall
    have reverseCenter : Norm.Basic.normSq (source.anchor - center) ≤ q ^ 2 := by
      calc
        Norm.Basic.normSq (source.anchor - center) = Norm.Basic.normSq
          (center - source.anchor) := by
          simp only [Norm.Basic.normSq, Basic.sub_re, Basic.sub_im]
          ring1
        _ ≤ q ^ 2 := centerNear
    have pointIdentity : z - center =
        (z - source.anchor) + (source.anchor - center) := by
      apply Basic.ext <;>
        simp only [Basic.sub_re, Basic.sub_im, Basic.add_re,
          Basic.add_im] <;> ring1
    have pointNearCenter : Norm.Basic.normSq (z - center) ≤ r ^ 2 := by
      rw [pointIdentity]
      calc
        Norm.Basic.normSq ((z - source.anchor) + (source.anchor - center)) ≤
            2 * (Norm.Basic.normSq (z - source.anchor) +
              Norm.Basic.normSq (source.anchor - center)) :=
                Norm.Bounds.normSq_add_le_two _ _
        _ ≤ 2 * (q ^ 2 + q ^ 2) :=
          Arithmetic.mul_le_mul_of_nonneg_left_direct
            (add_le_add pointNearAnchor reverseCenter) (by decide)
        _ = 4 * q ^ 2 := by ring1
        _ ≤ r ^ 2 := fourQSquareLe
    have bounds := Norm.Bounds.coordinate_bounds_of_normSq_le
      rNonnegative pointNearCenter
    change center.re - r ≤ z.re ∧ z.re ≤ center.re + r ∧
      center.im - r ≤ z.im ∧ z.im ≤ center.im + r
    exact
      ⟨by
        calc
          center.re - r = -r + center.re := by ring1
          _ ≤ (z - center).re + center.re :=
            add_le_add bounds.1 (le_refl center.re)
          _ = z.re := by simp only [Basic.sub_re]; ring1,
       by
        calc
          z.re = (z - center).re + center.re := by
            simp only [Basic.sub_re]; ring1
          _ ≤ r + center.re := add_le_add bounds.2.1 (le_refl center.re)
          _ = center.re + r := by ring1,
       by
        calc
          center.im - r = -r + center.im := by ring1
          _ ≤ (z - center).im + center.im :=
            add_le_add bounds.2.2.1 (le_refl center.im)
          _ = z.im := by simp only [Basic.sub_im]; ring1,
       by
        calc
          z.im = (z - center).im + center.im := by
            simp only [Basic.sub_im]; ring1
          _ ≤ r + center.im := add_le_add bounds.2.2.2 (le_refl center.im)
          _ = center.im + r := by ring1⟩
  let upperRight : Basic.Canonical := ⟨source.xUpper, source.yUpper⟩
  have anchorInside := included source.anchor source.contains_anchor
  have upperRightInside := included upperRight
    (show source.Contains upperRight from
      ⟨source.x_valid, le_rfl, source.y_valid, le_rfl⟩)
  exact ⟨anchorInside.1, upperRightInside.2.1,
    anchorInside.2.2.1, upperRightInside.2.2.2⟩
/-- A radius-bounded centre update preserves a square inside any box paying two radii of padding.

The original anchor lies in the supplied inner box. A squared displacement
bound controls both centre coordinates, and the four retained padding
inequalities pay that displacement together with the square's own radius.
-/
theorem centeredSquare_refines_of_anchor_near
    {inner outer : Rational.Box} {anchor center : Data.Gaussian.Basic.Canonical}
    {radius : Fraction.Rational} (nonnegative : 0 ≤ radius)
    (inside : inner.Contains anchor)
    (near : Data.Gaussian.Norm.Basic.normSq (center - anchor) ≤ radius ^ 2)
    (left : outer.xLower + 2 * radius ≤ inner.xLower)
    (right : inner.xUpper + 2 * radius ≤ outer.xUpper)
    (bottom : outer.yLower + 2 * radius ≤ inner.yLower)
    (top : inner.yUpper + 2 * radius ≤ outer.yUpper) :
    (Affine.centeredSquare center radius nonnegative).Refines outer := by
  have bounds := Data.Gaussian.Norm.Bounds.coordinate_bounds_of_normSq_le nonnegative near
  have lower {a b lo target : Fraction.Rational} (member : lo ≤ a)
      (shift : -radius ≤ b - a) (paid : target + 2 * radius ≤ lo) : target ≤ b - radius := by
    have transported := Order.Arithmetic.add_le_add_direct member shift
    have shifted := Order.Arithmetic.sub_le_sub_right_direct transported radius
    have padding := Order.Arithmetic.sub_le_sub_right_direct paid (2 * radius)
    calc
      target = target + 2 * radius - 2 * radius := by ring1
      _ ≤ lo - 2 * radius := padding
      _ = lo + -radius - radius := by ring1
      _ ≤ a + (b - a) - radius := shifted
      _ = b - radius := by ring1
  have upper {a b hi target : Fraction.Rational} (member : a ≤ hi)
      (shift : b - a ≤ radius) (paid : hi + 2 * radius ≤ target) : b + radius ≤ target := by
    have transported := Order.Arithmetic.add_le_add_direct member shift
    have shifted := Order.Arithmetic.add_le_add_right_direct transported radius
    calc
      b + radius = a + (b - a) + radius := by ring1
      _ ≤ hi + radius + radius := shifted
      _ = hi + 2 * radius := by ring1
      _ ≤ target := paid
  exact ⟨lower inside.1 bounds.1 left, upper inside.2.1 bounds.2.1 right,
    lower inside.2.2.1 bounds.2.2.1 bottom, upper inside.2.2.2 bounds.2.2.2 top⟩

/-- A radius-`r` square containing a displayed point lies in the radius-`2r` square centred at that point. -/
theorem centeredSquare_refines_double_at_member
    {center point : Basic.Canonical} {r : Fraction.Rational} (rNonnegative : 0 ≤ r)
    (inside :
      (Affine.centeredSquare center r rNonnegative).Contains point) :
    (Affine.centeredSquare center r rNonnegative).Refines
      (Affine.centeredSquare point (2 * r)
        (Arithmetic.mul_nonneg_direct (by decide)
          rNonnegative)) := by
  change point.re - 2 * r ≤ center.re - r ∧
    center.re + r ≤ point.re + 2 * r ∧
    point.im - 2 * r ≤ center.im - r ∧
    center.im + r ≤ point.im + 2 * r
  exact
    ⟨by
      calc
        point.re - 2 * r ≤ center.re + r - 2 * r :=
          Arithmetic.sub_le_sub_right_direct inside.2.1 (2 * r)
        _ = center.re - r := by ring1,
     by
      calc
        center.re + r = center.re - r + 2 * r := by ring1
        _ ≤ point.re + 2 * r := add_le_add inside.1 (le_refl (2 * r)),
     by
      calc
        point.im - 2 * r ≤ center.im + r - 2 * r :=
          Arithmetic.sub_le_sub_right_direct inside.2.2.2 (2 * r)
        _ = center.im - r := by ring1,
     by
      calc
        center.im + r = center.im - r + 2 * r := by ring1
        _ ≤ point.im + 2 * r :=
          add_le_add inside.2.2.1 (le_refl (2 * r))⟩

end Purelib.Geometry.Rational.Box.CenteredSquare
