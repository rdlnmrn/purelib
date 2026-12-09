module

public import Purelib.Geometry.Rational.Affine.Triangle.Interior
public import Purelib.Geometry.Rational.Box.Square.Centered
import Purelib.Geometry.Rational.Affine.Triangle.Bounds
public import Purelib.Geometry.Rational.Box.Content
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-!
# Positive rational squares inside a strict triangle

The actual point's three positive side readings and the original edge
quadrances determine a paid positive radius. A requested positive radius
cap permits further refinement. The resulting original rational square
has positive area and every point retains three strict side readings.
-/

public section

namespace Purelib.Geometry.Rational.Affine.Triangle.Interior

open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_nonneg)
open Purelib.Data.Rat
open Fraction.Order
open Purelib.Geometry.Rational.Box.Square

/-- The minimum of the three actual directed triangle-side readings at the same point. -/
@[expose] def boxMargin (first second third center : Canonical) : Fraction.Rational :=
  min (determinant first second center)
    (min (determinant second third center) (determinant third first center))

/-- A positive common upper bound for all three original edge quadrances. -/
@[expose] def boxEdgeScale (first second third : Canonical) : Fraction.Rational :=
  1 + (normSq (second - first) + (normSq (third - second) + normSq (first - third)))

/-- The positive-radius cap, unit cap and actual determinant payment determine one square half-width. -/
@[expose] def boxRadius (first second third center : Canonical) (cap : Fraction.Rational) : Fraction.Rational :=
  min 1 (min cap (boxMargin first second third center ^ 2 / (4 * boxEdgeScale first second third)))

/-- The original edge quadrance scale is strictly positive. -/
private theorem boxEdgeScale_positive (first second third : Canonical) : 0 < boxEdgeScale first second third := by
  have last : 0 ≤ normSq (third - second) + normSq (first - third) :=
    (show (0 : Fraction.Rational) = 0 + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct (normSq_nonneg _) (normSq_nonneg _))
  have all : 0 ≤ normSq (second - first) + (normSq (third - second) + normSq (first - third)) :=
    (show (0 : Fraction.Rational) = 0 + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct (normSq_nonneg _) last)
  exact Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide) all

/-- All three original edge quadrances lie below their common positive scale. -/
private theorem boxEdgeScale_bounds (first second third : Canonical) :
    normSq (second - first) ≤ boxEdgeScale first second third ∧
    normSq (third - second) ≤ boxEdgeScale first second third ∧
    normSq (first - third) ≤ boxEdgeScale first second third := by
  let a := normSq (second - first)
  let b := normSq (third - second)
  let c := normSq (first - third)
  have an : 0 ≤ a := normSq_nonneg _
  have bn : 0 ≤ b := normSq_nonneg _
  have cn : 0 ≤ c := normSq_nonneg _
  have bcn : 0 ≤ b + c := (show (0 : Fraction.Rational) = 0 + 0 by ring1).trans_le
    (Arithmetic.add_le_add_direct bn cn)
  have total : a + (b + c) ≤ 1 + (a + (b + c)) := by
    exact (show a + (b + c) = 0 + (a + (b + c)) by ring1).trans_le
      (Arithmetic.add_le_add_right_direct (by decide) _)
  constructor
  · exact (show a = a + 0 by ring1).trans_le
      ((Arithmetic.add_le_add_direct (Basic.le_refl _) bcn).trans total)
  constructor
  · have below : b ≤ a + (b + c) := by
      calc
        b = 0 + (b + 0) := by ring1
        _ ≤ a + (b + c) := Arithmetic.add_le_add_direct an (Arithmetic.add_le_add_direct (Basic.le_refl _) cn)
    exact below.trans total
  · have below : c ≤ a + (b + c) := by
      calc
        c = 0 + (0 + c) := by ring1
        _ ≤ a + (b + c) := Arithmetic.add_le_add_direct an (Arithmetic.add_le_add_direct bn (Basic.le_refl _))
    exact below.trans total

/-- A retained radius and its actual proper square, center and strict triangle containment laws. -/
@[expose] def BoxPreparation (first second third center : Canonical) (cap : Fraction.Rational) : Type :=
  (radius : {value : Fraction.Rational //
    value = boxRadius first second third center cap ∧ 0 < value ∧ value ≤ cap}) ×
  {box : Box //
    box = Centered.Affine.centeredSquare center radius.val radius.property.2.1.le ∧
    box.Proper ∧ box.Contains center ∧
    ∀ point, box.Contains point →
      (0 < determinant first second point ∧ 0 < determinant second third point ∧
        0 < determinant third first point) ∧ Contains first second third point}

/-- Construct a positive-area square from the actual strict triangle point and a positive radius request.

The same original directed edges pay determinant stability. The original
center and computed half-width construct one original rational Box; no
point or face is searched, replaced or reconstructed from a certificate.
-/
def prepareBox (first second third center : Canonical) (cap : Fraction.Rational) (capPositive : 0 < cap)
    (orientation : 0 < determinant first second third)
    (strict : 0 < determinant first second center ∧ 0 < determinant second third center ∧
      0 < determinant third first center) : BoxPreparation first second third center cap := by
  let margin := boxMargin first second third center
  have marginPositive : 0 < margin := Basic.lt_min strict.1 (Basic.lt_min strict.2.1 strict.2.2)
  let scale := boxEdgeScale first second third
  have scalePositive : 0 < scale := boxEdgeScale_positive first second third
  let safe := margin ^ 2 / (4 * scale)
  have squarePositive : 0 < margin ^ 2 := Arithmetic.pow_pos_direct marginPositive 2
  have denominatorPositive : 0 < 4 * scale := Arithmetic.mul_pos_direct (by decide) scalePositive
  have safePositive : 0 < safe := Field.div_pos_direct squarePositive denominatorPositive
  let radius := min 1 (min cap safe)
  have radiusPositive : 0 < radius := Basic.lt_min (by decide) (Basic.lt_min capPositive safePositive)
  have radiusOne : radius ≤ 1 := Basic.min_le_left _ _
  have radiusCap : radius ≤ cap := (Basic.min_le_right _ _).trans (Basic.min_le_left _ _)
  have radiusSafe : radius ≤ safe := (Basic.min_le_right _ _).trans (Basic.min_le_right _ _)
  have radiusSquare : radius ^ 2 ≤ radius := by
    calc
      radius ^ 2 = radius * radius := by ring1
      _ ≤ radius * 1 := Arithmetic.mul_le_mul_of_nonneg_left_direct radiusOne radiusPositive.le
      _ = radius := Fraction.Field.mul_one_direct _
  have allowance : scale * (2 * radius ^ 2) < margin ^ 2 := by
    have weak : scale * (2 * radius ^ 2) ≤ margin ^ 2 / 2 := by
      calc
        scale * (2 * radius ^ 2) = (2 * scale) * radius ^ 2 := by ring1
        _ ≤ (2 * scale) * radius := Arithmetic.mul_le_mul_of_nonneg_left_direct radiusSquare
          (Arithmetic.mul_nonneg_direct (by decide) scalePositive.le)
        _ ≤ (2 * scale) * safe := Arithmetic.mul_le_mul_of_nonneg_left_direct radiusSafe
          (Arithmetic.mul_nonneg_direct (by decide) scalePositive.le)
        _ = margin ^ 2 / 2 := by
          apply Fraction.Field.mul_right_cancel_of_ne (c := (2 : Fraction.Rational)) (by decide)
          calc
            ((2 * scale) * safe) * 2 = safe * (4 * scale) := by ring1
            _ = margin ^ 2 := Fraction.Field.div_mul_cancel_of_ne _ _ denominatorPositive.ne'
            _ = (margin ^ 2 / 2) * 2 := (Fraction.Field.div_mul_cancel_of_ne _ _ (by decide)).symm
    exact weak.trans_lt (Field.half_lt_self squarePositive)
  let box := Centered.Affine.centeredSquare center radius radiusPositive.le
  have boxProper : box.Proper := Centered.centeredSquare_proper center radiusPositive
  have centerInside : box.Contains center := by
    have lower (coordinate : Fraction.Rational) : coordinate - radius ≤ coordinate :=
      (Arithmetic.sub_le_sub_left_direct radiusPositive.le coordinate).trans_eq (by ring1)
    have upper (coordinate : Fraction.Rational) : coordinate ≤ coordinate + radius :=
      (show coordinate = coordinate + 0 by ring1).trans_le
        (Arithmetic.add_le_add_direct (Basic.le_refl _) radiusPositive.le)
    exact ⟨lower center.re, upper center.re, lower center.im, upper center.im⟩
  have allStrict : ∀ point, box.Contains point →
      0 < determinant first second point ∧ 0 < determinant second third point ∧
        0 < determinant third first point := by
    intro point inside
    have distance := Centered.centeredSquare_normSq_sub_center_le center radiusPositive.le inside
    have paid (start finish : Canonical) (edge : normSq (finish - start) ≤ scale) :
        normSq (finish - start) * normSq (point - center) < margin ^ 2 :=
      (Arithmetic.mul_le_mul_direct edge distance (normSq_nonneg _) scalePositive.le).trans_lt allowance
    have edges := boxEdgeScale_bounds first second third
    have firstReading := (determinant_between_of_normSq_sub_lt first second point center marginPositive.le
      (paid first second edges.1)).1
    have middleReading := (determinant_between_of_normSq_sub_lt second third point center marginPositive.le
      (paid second third edges.2.1)).1
    have lastReading := (determinant_between_of_normSq_sub_lt third first point center marginPositive.le
      (paid third first edges.2.2)).1
    have firstMargin : margin ≤ determinant first second center := Basic.min_le_left _ _
    have middleMargin : margin ≤ determinant second third center :=
      (Basic.min_le_right _ _).trans (Basic.min_le_left _ _)
    have lastMargin : margin ≤ determinant third first center :=
      (Basic.min_le_right _ _).trans (Basic.min_le_right _ _)
    exact ⟨(Arithmetic.sub_nonneg_direct firstMargin).trans_lt firstReading,
      (Arithmetic.sub_nonneg_direct middleMargin).trans_lt middleReading,
      (Arithmetic.sub_nonneg_direct lastMargin).trans_lt lastReading⟩
  exact ⟨⟨radius, rfl, radiusPositive, radiusCap⟩, ⟨box, rfl, boxProper, centerInside, by
    intro point inside
    have sides := allStrict point inside
    exact ⟨sides, contains_of_determinants_nonnegative first second third point orientation
      sides.1.le sides.2.1.le sides.2.2.le⟩⟩⟩

namespace BoxPreparation

variable {first second third center : Canonical} {cap : Fraction.Rational}

/-- Read the same paid positive square radius. -/
@[expose] def radius (prepared : BoxPreparation first second third center cap) : Fraction.Rational := prepared.1.val

/-- The retained radius is strictly positive and below the supplied positive request. -/
theorem radius_bounds (prepared : BoxPreparation first second third center cap) :
    0 < prepared.radius ∧ prepared.radius ≤ cap := prepared.1.property.2

/-- Read the identical original rational square, without reconstructing its endpoints. -/
@[expose] def box (prepared : BoxPreparation first second third center cap) : Box := prepared.2.val

/-- The retained original rational square has strictly positive side lengths. -/
theorem proper (prepared : BoxPreparation first second third center cap) : prepared.box.Proper :=
  prepared.2.property.2.1

/-- The same original strict triangle point is contained in the retained square. -/
theorem center_inside (prepared : BoxPreparation first second third center cap) : prepared.box.Contains center :=
  prepared.2.property.2.2.1

/-- Every retained-square point belongs to the same original triangle. -/
theorem contains (prepared : BoxPreparation first second third center cap) {point : Canonical}
    (inside : prepared.box.Contains point) : Contains first second third point :=
  (prepared.2.property.2.2.2 point inside).2

/-- Every retained-square point keeps strict readings on all three original directed triangle sides. -/
theorem strict (prepared : BoxPreparation first second third center cap) {point : Canonical}
    (inside : prepared.box.Contains point) : 0 < determinant first second point ∧
      0 < determinant second third point ∧ 0 < determinant third first point :=
  (prepared.2.property.2.2.2 point inside).1

/-- Every point of the same retained square meets its original center-distance quadrance bound. -/
theorem normSq_sub_center_le (prepared : BoxPreparation first second third center cap) {point : Canonical}
    (inside : prepared.box.Contains point) : normSq (point - center) ≤ 2 * prepared.radius ^ 2 :=
  Centered.centeredSquare_normSq_sub_center_le center prepared.radius_bounds.1.le
    (prepared.2.property.1 ▸ inside)

/-- The actual original square has strictly positive exact rational area. -/
theorem area_positive (prepared : BoxPreparation first second third center cap) :
    0 < Box.Content.boxContent prepared.box := Box.Content.boxContent_pos_of_proper prepared.proper

end BoxPreparation

end Purelib.Geometry.Rational.Affine.Triangle.Interior
