module
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Geometry.Plane.Point.Determinant
import Purelib.Data.Rat.Fraction.Order.Arithmetic

public import Purelib.Geometry.Plane.Point.Affine
public import Purelib.Geometry.Plane.Point.Vector.Matrix
public import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-!
# Closed rational triangles from their original barycentric coordinates

Membership retains explicit nonnegative weights of the same original three
vertices. Affine images preserve those weights and their original sum;
no triangle enumeration or inverse-radius choice is used.
-/

public section

namespace Purelib.Geometry.Triangles

open Purelib
open Purelib.Data.Rat
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point
open Purelib.LinearAlgebra.Coordinates2 (Matrix)

/-- A point lies on the closed triangle when it has displayed nonnegative barycentric weights. -/
@[expose] def LiesOnTriangle
    (point first second third : Geometry.Plane.Point Fraction.Rational) : Prop :=
  ∃ firstWeight secondWeight thirdWeight : Fraction.Rational,
    0 ≤ firstWeight ∧ 0 ≤ secondWeight ∧ 0 ≤ thirdWeight ∧
      firstWeight + secondWeight + thirdWeight = 1 ∧
      Affine.affineCombinationThree firstWeight first secondWeight second
        thirdWeight third = point

namespace LiesOnTriangle

/-- Adopt the displayed original nonnegative barycentric coordinates at their original vertices. -/
theorem ofWeights (point first second third : Geometry.Plane.Point Fraction.Rational)
    (firstWeight secondWeight thirdWeight : Fraction.Rational)
    (firstNonnegative : 0 ≤ firstWeight) (secondNonnegative : 0 ≤ secondWeight)
    (thirdNonnegative : 0 ≤ thirdWeight) (sum : firstWeight + secondWeight + thirdWeight = 1)
    (readback : Affine.affineCombinationThree firstWeight first secondWeight second thirdWeight third = point) :
    LiesOnTriangle point first second third :=
  ⟨firstWeight, secondWeight, thirdWeight, firstNonnegative, secondNonnegative, thirdNonnegative, sum, readback⟩

/-- The original affine matrix action and translation preserve each displayed nonnegative barycentric weight. -/
theorem affine {point first second third : Geometry.Plane.Point Fraction.Rational}
    (member : LiesOnTriangle point first second third) (matrix : Matrix Fraction.Rational)
    (offset : Geometry.Plane.Point Fraction.Rational) :
    LiesOnTriangle
      (Affine.translationPoint offset.x offset.y (Vector.transform matrix point))
      (Affine.translationPoint offset.x offset.y (Vector.transform matrix first))
      (Affine.translationPoint offset.x offset.y (Vector.transform matrix second))
      (Affine.translationPoint offset.x offset.y (Vector.transform matrix third)) := by
  obtain ⟨a, b, c, aNonnegative, bNonnegative, cNonnegative, sum, readback⟩ := member
  refine ⟨a, b, c, aNonnegative, bNonnegative, cNonnegative, sum, ?_⟩
  rewrite [← readback]
  apply Point.ext
  · dsimp only [Affine.affineCombinationThree, Affine.translationPoint, Vector.transform]
    calc
      _ = matrix.a * (a * first.x + b * second.x + c * third.x) +
          matrix.b * (a * first.y + b * second.y + c * third.y) + (a + b + c) * offset.x := by ring1
      _ = _ := by rewrite [sum]; ring1
  · dsimp only [Affine.affineCombinationThree, Affine.translationPoint, Vector.transform]
    calc
      _ = matrix.c * (a * first.x + b * second.x + c * third.x) +
          matrix.d * (a * first.y + b * second.y + c * third.y) + (a + b + c) * offset.y := by ring1
      _ = _ := by rewrite [sum]; ring1

end LiesOnTriangle

end Purelib.Geometry.Triangles

namespace Purelib.Geometry.Triangles.LiesOnTriangle

open Purelib.Geometry
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point
open Purelib.Geometry.Plane.Point.Vector (displacement)
open Purelib.Geometry.Plane.Point.Determinant (positionDeterminant)
open Purelib.Data.Rat
open Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order

/-- Compose barycentric membership through a child triangle.

The resulting weights are the sums of products of the displayed child and
original weights. No nondegeneracy of either triangle is required.
-/
theorem trans {point p q r first second third : Point Rational}
    (inside : LiesOnTriangle point p q r)
    (pInside : LiesOnTriangle p first second third)
    (qInside : LiesOnTriangle q first second third)
    (rInside : LiesOnTriangle r first second third) :
    LiesOnTriangle point first second third := by
  obtain ⟨u, v, w, hu, hv, hw, hs, hp⟩ := inside
  obtain ⟨a, b, c, ha, hb, hc, hsum, hpa⟩ := pInside
  obtain ⟨d, e, f, hd, he, hf, hsumq, hqa⟩ := qInside
  obtain ⟨g, h, i, hg, hh, hi, hsumr, hra⟩ := rInside
  refine ofWeights point first second third (u * a + v * d + w * g)
    (u * b + v * e + w * h) (u * c + v * f + w * i) ?_ ?_ ?_ ?_ ?_
  · exact Arithmetic.add_le_add_direct
      (Arithmetic.add_le_add_direct (Arithmetic.mul_nonneg_direct hu ha)
        (Arithmetic.mul_nonneg_direct hv hd)) (Arithmetic.mul_nonneg_direct hw hg)
  · exact Arithmetic.add_le_add_direct
      (Arithmetic.add_le_add_direct (Arithmetic.mul_nonneg_direct hu hb)
        (Arithmetic.mul_nonneg_direct hv he)) (Arithmetic.mul_nonneg_direct hw hh)
  · exact Arithmetic.add_le_add_direct
      (Arithmetic.add_le_add_direct (Arithmetic.mul_nonneg_direct hu hc)
        (Arithmetic.mul_nonneg_direct hv hf)) (Arithmetic.mul_nonneg_direct hw hi)
  · calc
      _ = u * (a + b + c) + v * (d + e + f) + w * (g + h + i) := by ring1
      _ = u + v + w := by rewrite [hsum, hsumq, hsumr]; ring1
      _ = 1 := hs
  · rewrite [← hp, ← hpa, ← hqa, ← hra]
    apply Point.ext <;> dsimp only [Affine.affineCombinationThree] <;> ring1

/-- A closed affine segment between two points of a triangle stays in that triangle.

The parameter may be either endpoint, and the original triangle and segment
may be degenerate. The point is the actual rational affine combination.
-/
theorem segment {p q first second third : Point Rational} (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1)
    (pInside : LiesOnTriangle p first second third)
    (qInside : LiesOnTriangle q first second third) :
    LiesOnTriangle (Affine.affineCombination (1 - time) p time q) first second third := by
  apply trans (p := p) (q := q) (r := q) _ pInside qInside qInside
  refine ofWeights _ p q q (1 - time) time 0 (Arithmetic.sub_nonneg_direct upper)
    lower (by decide) (by ring1) ?_
  apply Point.ext <;> dsimp only [Affine.affineCombinationThree, Affine.affineCombination] <;> ring1

/-- Cyclically rotate the same original closed triangle's retained barycentric witness.

The point, coefficients and their nonnegative certificates are adopted
in the original cyclic order. Only the normalization and affine reading
are transported; no coordinates or point cache are computed again.
-/
theorem rotate {point first second third : Point Rational}
    (inside : LiesOnTriangle point first second third) : LiesOnTriangle point second third first := by
  obtain ⟨a, b, c, firstLower, secondLower, thirdLower, normalized, original⟩ := inside
  refine ofWeights point second third first b c a secondLower thirdLower firstLower ?_ ?_
  · exact (show b + c + a = a + b + c by ring1).trans normalized
  · apply Eq.trans _ original
    apply Point.ext <;> dsimp only [Affine.affineCombinationThree] <;> ring1

/-- Original nonnegative barycentric membership gives both actual oriented gates at the third vertex.

The same displayed child weights and original area supply the two signs;
no strict interior or nonzero coordinate slope is assumed.
-/
theorem corner_gates {point first last base : Point Rational}
    (member : Triangles.LiesOnTriangle point first last base)
    (orientation : 0 ≤ positionDeterminant (displacement base first) (displacement base last)) :
    0 ≤ positionDeterminant (displacement base first) (displacement base point) ∧
      0 ≤ positionDeterminant (displacement base point) (displacement base last) := by
  obtain ⟨a, b, c, aNonnegative, bNonnegative, _, normalized, original⟩ := member
  have cOriginal : c = 1 - a - b := by
    calc
      c = (a + b + c) - a - b := by ring1
      _ = 1 - a - b := by rewrite [normalized]; rfl
  have firstReading : positionDeterminant (displacement base first) (displacement base point) =
      b * positionDeterminant (displacement base first) (displacement base last) := by
    rewrite [← original, cOriginal]
    dsimp only [Affine.affineCombinationThree, displacement, positionDeterminant]
    ring1
  have lastReading : positionDeterminant (displacement base point) (displacement base last) =
      a * positionDeterminant (displacement base first) (displacement base last) := by
    rewrite [← original, cOriginal]
    dsimp only [Affine.affineCombinationThree, displacement, positionDeterminant]
    ring1
  exact ⟨(Arithmetic.mul_nonneg_direct bNonnegative orientation).trans_eq firstReading.symm,
    (Arithmetic.mul_nonneg_direct aNonnegative orientation).trans_eq lastReading.symm⟩

/-- A positive sample of the same original affine ray in a child triangle gives its true direction gates.

The actual sample equation removes only the positive parameter factor.
Both original boundary rays, the retained point and all zero gate cases
remain unchanged; this is a finite scalar identity, not differentiation
of a pointwise relation.
-/
theorem ray_gates {point first last base direction : Point Rational} (time : Rational)
    (positive : 0 < time)
    (original : point = ⟨base.x + time * direction.x, base.y + time * direction.y⟩)
    (member : Triangles.LiesOnTriangle point first last base)
    (orientation : 0 ≤ positionDeterminant (displacement base first) (displacement base last)) :
    0 ≤ positionDeterminant (displacement base first) direction ∧
      0 ≤ positionDeterminant direction (displacement base last) := by
  have gates := member.corner_gates orientation
  have firstReading : positionDeterminant (displacement base first) (displacement base point) =
      time * positionDeterminant (displacement base first) direction := by
    rewrite [original]
    dsimp only [displacement, positionDeterminant]
    ring1
  have lastReading : positionDeterminant (displacement base point) (displacement base last) =
      time * positionDeterminant direction (displacement base last) := by
    rewrite [original]
    dsimp only [displacement, positionDeterminant]
    ring1
  rewrite [firstReading, lastReading] at gates
  constructor
  · apply Arithmetic.le_of_mul_le_mul_right_direct (c := time) _ positive
    exact (show (0 : Rational) * time = 0 by ring1).trans_le
      (gates.1.trans_eq (by ring1))
  · apply Arithmetic.le_of_mul_le_mul_right_direct (c := time) _ positive
    exact (show (0 : Rational) * time = 0 by ring1).trans_le
      (gates.2.trans_eq (by ring1))

/-- Read the two Cramer coefficients from the original cached corner rays and area. -/
def cornerCoordinates (left right direction : Point Rational) (area : Rational) : Point Rational :=
  ⟨positionDeterminant direction right / area, positionDeterminant left direction / area⟩

/-- The complete coefficient factory retains both original cross products and the same supplied area. -/
theorem cornerCoordinates_factory (left right direction : Point Rational) (area : Rational) :
    cornerCoordinates left right direction area =
      ⟨positionDeterminant direction right / area, positionDeterminant left direction / area⟩ := by rfl

/-- Genuine weak corner gates give nonnegative values of the same retained two coefficients. -/
theorem cornerCoordinates_nonnegative (left right direction : Point Rational) (area : Rational)
    (areaPositive : 0 < area) (coordinates : Point Rational)
    (original : coordinates = cornerCoordinates left right direction area)
    (gates : 0 ≤ positionDeterminant left direction ∧ 0 ≤ positionDeterminant direction right) :
    0 ≤ coordinates.x ∧ 0 ≤ coordinates.y := by
  rewrite [original]
  exact ⟨Field.div_nonneg_direct gates.2 areaPositive.le, Field.div_nonneg_direct gates.1 areaPositive.le⟩

/-- A positive finite step budget uses the same retained two barycentric rates. -/
def rayBudget (coordinates : Point Rational) : Rational := 1 / (1 + coordinates.x + coordinates.y)

/-- The exact budget factory keeps both original coefficient values. -/
theorem rayBudget_factory (coordinates : Point Rational) :
    rayBudget coordinates = 1 / (1 + coordinates.x + coordinates.y) := by rfl

/-- Nonnegative barycentric rates make the original step budget strictly positive, including the zero direction. -/
theorem rayBudget_positive (coordinates : Point Rational)
    (nonnegative : 0 ≤ coordinates.x ∧ 0 ≤ coordinates.y) : 0 < rayBudget coordinates := by
  have first := Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide : (0 : Rational) < 1) nonnegative.1
  exact Field.div_pos_direct (by decide : (0 : Rational) < 1)
    (Arithmetic.add_pos_of_pos_of_nonneg_direct first nonnegative.2)

/-- The original retained Cramer coefficients reconstruct the same direction in its proper corner basis. -/
private theorem cornerCoordinates_vector (left right direction : Point Rational) (area : Rational)
    (areaPositive : 0 < area) (areaOriginal : area = positionDeterminant left right)
    (coordinates : Point Rational) (original : coordinates = cornerCoordinates left right direction area) :
    Affine.affineCombination coordinates.x left coordinates.y right = direction := by
  have scalar (coefficients : Point Rational) :
      coordinates.x * (coefficients.x * left.x + coefficients.y * left.y) +
        coordinates.y * (coefficients.x * right.x + coefficients.y * right.y) =
          coefficients.x * direction.x + coefficients.y * direction.y := by
    have basis := Point.Determinant.linear_basis left right coefficients direction
    rewrite [← areaOriginal] at basis
    rewrite [original]
    change (positionDeterminant direction right / area) *
        (coefficients.x * left.x + coefficients.y * left.y) +
      (positionDeterminant left direction / area) *
        (coefficients.x * right.x + coefficients.y * right.y) = _
    rewrite [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
    calc
      _ = area⁻¹ * ((coefficients.x * left.x + coefficients.y * left.y) *
          positionDeterminant direction right +
            (coefficients.x * right.x + coefficients.y * right.y) * positionDeterminant left direction) := by ring1
      _ = area⁻¹ * (area * (coefficients.x * direction.x + coefficients.y * direction.y)) :=
        congrArg (fun value : Rational => area⁻¹ * value) basis.symm
      _ = (area⁻¹ * area) * (coefficients.x * direction.x + coefficients.y * direction.y) := by ring1
      _ = _ := by rewrite [Fraction.Field.inv_mul_cancel area areaPositive.ne']; ring1
  apply Point.ext
  · change coordinates.x * left.x + coordinates.y * right.x = direction.x
    calc
      _ = coordinates.x * (1 * left.x + 0 * left.y) +
          coordinates.y * (1 * right.x + 0 * right.y) := by ring1
      _ = 1 * direction.x + 0 * direction.y := scalar ⟨1, 0⟩
      _ = _ := by ring1
  · change coordinates.x * left.y + coordinates.y * right.y = direction.y
    calc
      _ = coordinates.x * (0 * left.x + 1 * left.y) +
          coordinates.y * (0 * right.x + 1 * right.y) := by ring1
      _ = 0 * direction.x + 1 * direction.y := scalar ⟨0, 1⟩
      _ = _ := by ring1

/-- A point on the same original ray has the displayed original three barycentric weights. -/
theorem corner_ray_readback (base first last direction : Point Rational) (area : Rational)
    (areaPositive : 0 < area)
    (areaOriginal : area = positionDeterminant (displacement base first) (displacement base last))
    (coordinates : Point Rational)
    (original : coordinates = cornerCoordinates (displacement base first) (displacement base last) direction area)
    (time : Rational) (point : Point Rational)
    (pointOriginal : point = ⟨base.x + time * direction.x, base.y + time * direction.y⟩) :
    Affine.affineCombinationThree (time * coordinates.x) first (time * coordinates.y) last
      (1 - time * coordinates.x - time * coordinates.y) base = point := by
  have basis := cornerCoordinates_vector (displacement base first) (displacement base last)
    direction area areaPositive areaOriginal coordinates original
  apply Eq.trans _ pointOriginal.symm
  rewrite [← basis]
  apply Point.ext <;> dsimp only [Affine.affineCombinationThree, Affine.affineCombination, displacement] <;> ring1

/-- The remaining original vertex weight stays strictly positive throughout the admitted finite step interval. -/
private theorem ray_remaining_positive (coordinates : Point Rational)
    (nonnegative : 0 ≤ coordinates.x ∧ 0 ≤ coordinates.y) (time : Rational)
    (bounded : time ≤ rayBudget coordinates) : 0 < 1 - time * coordinates.x - time * coordinates.y := by
  have total : 0 ≤ coordinates.x + coordinates.y := Arithmetic.add_le_add_direct nonnegative.1 nonnegative.2
  have first := Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide : (0 : Rational) < 1) nonnegative.1
  have divisor := Arithmetic.add_pos_of_pos_of_nonneg_direct first nonnegative.2
  have balance : rayBudget coordinates * (coordinates.x + coordinates.y) + rayBudget coordinates = 1 := by
    change (1 / (1 + coordinates.x + coordinates.y)) * (coordinates.x + coordinates.y) +
      1 / (1 + coordinates.x + coordinates.y) = 1
    rewrite [Fraction.Field.div_eq_mul_inv_direct]
    calc
      _ = (1 + coordinates.x + coordinates.y)⁻¹ * (1 + coordinates.x + coordinates.y) := by ring1
      _ = 1 := Fraction.Field.inv_mul_cancel _ divisor.ne'
  have product := Arithmetic.mul_le_mul_of_nonneg_right_direct bounded total
  have less := Arithmetic.add_le_add_direct (Basic.le_refl (1 : Rational))
    (Arithmetic.neg_le_neg_direct product)
  have left : 1 + -(rayBudget coordinates * (coordinates.x + coordinates.y)) = rayBudget coordinates := by
    calc
      _ = (rayBudget coordinates * (coordinates.x + coordinates.y) + rayBudget coordinates) +
          -(rayBudget coordinates * (coordinates.x + coordinates.y)) :=
        congrArg (fun value : Rational => value + -(rayBudget coordinates * (coordinates.x + coordinates.y)))
          balance.symm
      _ = _ := by ring1
  have right : 1 + -(time * (coordinates.x + coordinates.y)) =
      1 - time * coordinates.x - time * coordinates.y := by ring1
  exact (rayBudget_positive coordinates nonnegative).trans_le
    ((left.symm.trans_le less).trans_eq right)

/-- Weak original corner gates admit the same ray sample to its original triangle within the explicit budget.

The exact nonnegative weights are computed from the supplied corner
coefficients; the original base weight remains positive. Zero directions,
zero coordinate slopes and the original boundary rays are included.
-/
theorem corner_ray_contains (base first last direction : Point Rational) (area : Rational)
    (areaPositive : 0 < area)
    (areaOriginal : area = positionDeterminant (displacement base first) (displacement base last))
    (coordinates : Point Rational)
    (original : coordinates = cornerCoordinates (displacement base first) (displacement base last) direction area)
    (time : Rational) (nonnegative : 0 ≤ time) (bounded : time ≤ rayBudget coordinates)
    (gates : 0 ≤ positionDeterminant (displacement base first) direction ∧
      0 ≤ positionDeterminant direction (displacement base last))
    (point : Point Rational) (pointOriginal : point = ⟨base.x + time * direction.x, base.y + time * direction.y⟩) :
    LiesOnTriangle point first last base := by
  have coefficients := cornerCoordinates_nonnegative _ _ direction area areaPositive coordinates original gates
  exact ofWeights point first last base (time * coordinates.x) (time * coordinates.y)
    (1 - time * coordinates.x - time * coordinates.y)
    (Arithmetic.mul_nonneg_direct nonnegative coefficients.1)
    (Arithmetic.mul_nonneg_direct nonnegative coefficients.2)
    (ray_remaining_positive coordinates coefficients time bounded).le (by ring1)
    (corner_ray_readback base first last direction area areaPositive areaOriginal coordinates original
      time point pointOriginal)

/-- Strict original gates and positive time give the same sample's positive normalized barycentric witness. -/
theorem corner_ray_strict (base first last direction : Point Rational) (area : Rational)
    (areaPositive : 0 < area)
    (areaOriginal : area = positionDeterminant (displacement base first) (displacement base last))
    (coordinates : Point Rational)
    (original : coordinates = cornerCoordinates (displacement base first) (displacement base last) direction area)
    (time : Rational) (positive : 0 < time) (bounded : time ≤ rayBudget coordinates)
    (gates : 0 < positionDeterminant (displacement base first) direction ∧
      0 < positionDeterminant direction (displacement base last))
    (point : Point Rational) (pointOriginal : point = ⟨base.x + time * direction.x, base.y + time * direction.y⟩) :
    0 < time * coordinates.x ∧ 0 < time * coordinates.y ∧
      0 < 1 - time * coordinates.x - time * coordinates.y ∧
        time * coordinates.x + time * coordinates.y + (1 - time * coordinates.x - time * coordinates.y) = 1 ∧
          Affine.affineCombinationThree (time * coordinates.x) first (time * coordinates.y) last
            (1 - time * coordinates.x - time * coordinates.y) base = point := by
  have firstPositive : 0 < coordinates.x := by
    rewrite [original]
    exact Field.div_pos_direct gates.2 areaPositive
  have lastPositive : 0 < coordinates.y := by
    rewrite [original]
    exact Field.div_pos_direct gates.1 areaPositive
  exact ⟨Arithmetic.mul_pos_direct positive firstPositive, Arithmetic.mul_pos_direct positive lastPositive,
    ray_remaining_positive coordinates ⟨firstPositive.le, lastPositive.le⟩ time bounded, by ring1,
    corner_ray_readback base first last direction area areaPositive areaOriginal coordinates original
      time point pointOriginal⟩

end Purelib.Geometry.Triangles.LiesOnTriangle
