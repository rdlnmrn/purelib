module

public import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Cap.Map.Area
public import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Cap.Map.RayChord
public import Purelib.Geometry.Triangles.Containment
import Purelib.Tactic.Ring

/-!
# Original cap rectangle chord polygon

The two closed triangles use the original ordered corner occurrences and their
common diagonal. Membership carries rational barycentric witnesses.
-/

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic.Sector.Cap.Map.RadialPolygon

open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Plane.Point
open Purelib.Geometry.Triangles (LiesOnTriangle)
open Purelib.RationalFunctions.Curve.RationalCurve

variable {boundaries : Boundaries} {index : Quadrant}

/-- Membership in either triangle of the original ordered four-corner polygon.

The two triangles share the diagonal from the first to the third occurrence
of `rectangleVertices`; all vertices use the supplied prepared map.
-/
@[expose] def Contains (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (a b c d : Rational) (point : Point Rational) : Prop :=
  LiesOnTriangle point ((ofPrepared prepared).eval ⟨a, c⟩)
      ((ofPrepared prepared).eval ⟨b, c⟩) ((ofPrepared prepared).eval ⟨b, d⟩) ∨
    LiesOnTriangle point ((ofPrepared prepared).eval ⟨a, c⟩)
      ((ofPrepared prepared).eval ⟨b, d⟩) ((ofPrepared prepared).eval ⟨a, d⟩)

/-- The original upper-scale chord lies in the first diagonal triangle. -/
theorem upper_chord (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (a b c d weight : Rational) (lower : 0 ≤ weight) (upper : weight ≤ 1) :
    Contains prepared a b c d (ArcChord.originalCapChord prepared b c d weight) := by
  left
  refine LiesOnTriangle.ofWeights _ _ _ _ 0 (1 - weight) weight (by decide)
    (Order.Arithmetic.sub_nonneg_direct upper) lower (by ring1) ?_
  apply Point.ext <;> dsimp only [Affine.affineCombinationThree, ArcChord.originalCapChord] <;> ring1

/-- The original lower-scale chord lies in the second diagonal triangle. -/
theorem lower_chord (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (a b c d weight : Rational) (lower : 0 ≤ weight) (upper : weight ≤ 1) :
    Contains prepared a b c d (ArcChord.originalCapChord prepared a c d weight) := by
  right
  refine LiesOnTriangle.ofWeights _ _ _ _ (1 - weight) 0 weight
    (Order.Arithmetic.sub_nonneg_direct upper) (by decide) lower (by ring1) ?_
  apply Point.ext <;> dsimp only [Affine.affineCombinationThree, ArcChord.originalCapChord] <;> ring1

/-- Both original fixed-scale ray intersections have genuine polygon membership. -/
theorem radial_boundary (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (a b c t d : Rational) (cPositive : 0 < c) (cd : c < d)
    (ct : c ≤ t) (td : t ≤ d) :
    Contains prepared a b c d ((ofPrepared prepared).eval ⟨a * RayChord.factor c t d, t⟩) ∧
    Contains prepared a b c d ((ofPrepared prepared).eval ⟨b * RayChord.factor c t d, t⟩) := by
  have ac := RayChord.original_cap_chord prepared a c t d cPositive cd ct td
  have bc := RayChord.original_cap_chord prepared b c t d cPositive cd ct td
  constructor
  · rewrite [ac.1]
    exact lower_chord prepared a b c d _ ac.2.1 ac.2.2.1
  · rewrite [bc.1]
    exact upper_chord prepared a b c d _ bc.2.1 bc.2.2.1

/-- Normalized scale and chord weights reproduce the same scalar chord coordinate. -/
private theorem zero_inner_coordinate (axis first last q b s weight : Rational)
    (qProduct : q * b = s) :
    (1 - q) * ((1 - 0) * axis + 0 * first) +
      (q * (1 - weight)) * ((1 - b) * axis + b * first) +
      (q * weight) * ((1 - b) * axis + b * last) =
    ((1 - s) * axis + s * first) +
      weight * (((1 - s) * axis + s * last) - ((1 - s) * axis + s * first)) := by
  calc
    _ = (1 - q * b) * axis + (q * b) * ((1 - weight) * first + weight * last) := by ring1
    _ = _ := by rewrite [qProduct]; ring1

/-- The zero-inner-scale triangle contains every intermediate fixed-scale chord.

The witnesses use the supplied original map corners, the chord weight and the
normalized scale `s / b`. The positive outer scale certifies this division.
-/
theorem zero_inner_chord (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (b c d s weight : Rational) (bPositive : 0 < b) (sLower : 0 ≤ s) (sUpper : s ≤ b)
    (weightLower : 0 ≤ weight) (weightUpper : weight ≤ 1) :
    Contains prepared 0 b c d (ArcChord.originalCapChord prepared s c d weight) := by
  let q := s / b
  have qLower : 0 ≤ q := Order.Field.div_nonneg_direct sLower bPositive.le
  have qUpper : q ≤ 1 := by
    apply (Order.Field.div_le_iff_pos bPositive).mpr
    exact sUpper.trans_eq (by ring1)
  have qProduct : q * b = s := Field.div_mul_cancel_of_ne s b bPositive.ne'
  left
  refine LiesOnTriangle.ofWeights _ _ _ _ (1 - q) (q * (1 - weight)) (q * weight)
    (Order.Arithmetic.sub_nonneg_direct qUpper)
    (Order.Arithmetic.mul_nonneg_direct qLower (Order.Arithmetic.sub_nonneg_direct weightUpper))
    (Order.Arithmetic.mul_nonneg_direct qLower weightLower) (by ring1) ?_
  dsimp only [ArcChord.originalCapChord]
  repeat rewrite [Map.eval]
  apply Point.ext <;>
    dsimp only [Affine.affineCombinationThree, Cap.parameterize, Affine.affineCombination]
  all_goals exact zero_inner_coordinate _ _ _ q b s weight qProduct

/-- Every original ray between zero and a positive outer scale meets the original polygon.

The point and the chord retain the supplied preparation, quadrant and arc
endpoints. The scale is any rational between zero and the original outer scale.
-/
theorem radial_zero_inner (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (b c t d s : Rational) (bPositive : 0 < b) (sLower : 0 ≤ s) (sUpper : s ≤ b)
    (cPositive : 0 < c) (cd : c < d) (ct : c ≤ t) (td : t ≤ d) :
    Contains prepared 0 b c d ((ofPrepared prepared).eval ⟨s * RayChord.factor c t d, t⟩) := by
  have chord := RayChord.original_cap_chord prepared s c t d cPositive cd ct td
  rewrite [chord.1]
  exact zero_inner_chord prepared b c d s _ bPositive sLower sUpper chord.2.1 chord.2.2.1

/-- A physical radial scale up to the original outer chord is in the zero-inner polygon.

Positive original time endpoints make the retained ray factor positive. Its
quotient recovers the original scale used by `radial_zero_inner`.
-/
theorem physical_radial_zero_inner (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (b c t d radius : Rational) (bPositive : 0 < b) (radiusLower : 0 ≤ radius)
    (radiusUpper : radius ≤ b * RayChord.factor c t d)
    (cPositive : 0 < c) (cd : c < d) (ct : c ≤ t) (td : t ≤ d) :
    Contains prepared 0 b c d ((ofPrepared prepared).eval ⟨radius, t⟩) := by
  have factorPositive : 0 < RayChord.factor c t d :=
    Order.Field.div_pos_direct (RayChord.numerator_pos c t d cPositive (cPositive.trans cd))
      (RayChord.denominator_bounds c t d cPositive ct td).1
  have lower : 0 ≤ radius / RayChord.factor c t d :=
    Order.Field.div_nonneg_direct radiusLower factorPositive.le
  have upper : radius / RayChord.factor c t d ≤ b :=
    (Order.Field.div_le_iff_pos factorPositive).mpr radiusUpper
  have member := radial_zero_inner prepared b c t d (radius / RayChord.factor c t d)
    bPositive lower upper cPositive cd ct td
  rewrite [Field.div_mul_cancel_of_ne _ _ factorPositive.ne'] at member
  exact member

/-- First diagonal triangle coordinates reproduce a chord coordinate. -/
private theorem first_coordinate (axis first last a b s weight x y z : Rational)
    (sum : x + y + z = 1) (scale : x * a + y * b + z * b = s)
    (lastScale : z * b = s * weight) :
    x * ((1 - a) * axis + a * first) + y * ((1 - b) * axis + b * first) +
        z * ((1 - b) * axis + b * last) =
      ((1 - s) * axis + s * first) +
        weight * (((1 - s) * axis + s * last) - ((1 - s) * axis + s * first)) := by
  calc
    _ = ((x + y + z) - (x * a + y * b + z * b)) * axis +
        ((x * a + y * b + z * b) - z * b) * first + (z * b) * last := by ring1
    _ = _ := by rewrite [sum, scale, lastScale]; ring1

/-- Second diagonal triangle coordinates reproduce a chord coordinate. -/
private theorem second_coordinate (axis first last a b s weight x y z : Rational)
    (sum : x + y + z = 1) (scale : x * a + y * b + z * a = s)
    (lastScale : y * b + z * a = s * weight) :
    x * ((1 - a) * axis + a * first) + y * ((1 - b) * axis + b * last) +
        z * ((1 - a) * axis + a * last) =
      ((1 - s) * axis + s * first) +
        weight * (((1 - s) * axis + s * last) - ((1 - s) * axis + s * first)) := by
  calc
    _ = ((x + y + z) - (x * a + y * b + z * a)) * axis +
        ((x * a + y * b + z * a) - (y * b + z * a)) * first +
        (y * b + z * a) * last := by ring1
    _ = _ := by rewrite [sum, scale, lastScale]; ring1

/-- Positive distinct scales give genuine triangle membership for every intermediate chord.

The two cases compare the normalized radial and last-endpoint weights. The
result uses the same four prepared-map corner occurrences as `Contains`.
-/
theorem positive_inner_chord (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (a b c d s weight : Rational) (aPositive : 0 < a) (ab : a < b)
    (as : a ≤ s) (sb : s ≤ b) (weightLower : 0 ≤ weight) (weightUpper : weight ≤ 1) :
    Contains prepared a b c d (ArcChord.originalCapChord prepared s c d weight) := by
  let q := (s - a) / (b - a)
  let u := (s * weight) / b
  have widthPositive := Order.Arithmetic.sub_pos_direct ab
  have bPositive := aPositive.trans ab
  have sNonnegative := (aPositive.trans_le as).le
  have qBounds : 0 ≤ q ∧ q ≤ 1 := Order.Field.fraction_inside ab ⟨as, sb⟩
  have qProduct : q * (b - a) = s - a :=
    Field.div_mul_cancel_of_ne _ _ widthPositive.ne'
  have uNonnegative : 0 ≤ u := Order.Field.div_nonneg_direct
    (Order.Arithmetic.mul_nonneg_direct sNonnegative weightLower) bPositive.le
  have uProduct : u * b = s * weight := Field.div_mul_cancel_of_ne _ _ bPositive.ne'
  have scaleIdentity : (1 - q) * a + q * b = s := by
    calc
      _ = a + q * (b - a) := by ring1
      _ = _ := by rewrite [qProduct]; ring1
  rcases Order.Basic.le_total u q with uq | qu
  · have middleNonnegative : 0 ≤ q - u := Order.Arithmetic.sub_nonneg_direct uq
    have total : (1 - q) + (q - u) + u = 1 := by ring1
    have scale : (1 - q) * a + (q - u) * b + u * b = s := by
      calc
        _ = (1 - q) * a + q * b := by ring1
        _ = s := scaleIdentity
    left
    refine LiesOnTriangle.ofWeights _ _ _ _ (1 - q) (q - u) u
      (Order.Arithmetic.sub_nonneg_direct qBounds.2) middleNonnegative uNonnegative total ?_
    dsimp only [ArcChord.originalCapChord]
    repeat rewrite [Map.eval]
    apply Point.ext <;>
      dsimp only [Affine.affineCombinationThree, Cap.parameterize, Affine.affineCombination]
    all_goals exact first_coordinate _ _ _ a b s weight (1 - q) (q - u) u total scale uProduct
  · let v := (s * weight - b * q) / a
    have scaled := Order.Arithmetic.mul_le_mul_of_nonneg_right_direct qu bPositive.le
    have vNumerator : 0 ≤ s * weight - b * q := by
      apply Order.Arithmetic.sub_nonneg_direct
      calc
        b * q = q * b := by ring1
        _ ≤ u * b := scaled
        _ = s * weight := uProduct
    have vNonnegative : 0 ≤ v := Order.Field.div_nonneg_direct vNumerator aPositive.le
    have swBound : s * weight ≤ s := by
      have bound := Order.Arithmetic.mul_le_mul_of_nonneg_left_direct weightUpper sNonnegative
      exact bound.trans_eq (by ring1)
    have diffIdentity : s - b * q = a * (1 - q) := by
      calc
        _ = ((1 - q) * a + q * b) - b * q := by rewrite [scaleIdentity]; rfl
        _ = _ := by ring1
    have vUpper : v ≤ 1 - q := by
      apply (Order.Field.div_le_iff_pos aPositive).mpr
      have bound := Order.Arithmetic.sub_le_sub_right_direct swBound (b * q)
      exact bound.trans_eq (by rewrite [diffIdentity]; ring1)
    have vProduct : v * a = s * weight - b * q :=
      Field.div_mul_cancel_of_ne _ _ aPositive.ne'
    have total : (1 - q - v) + q + v = 1 := by ring1
    have scale : (1 - q - v) * a + q * b + v * a = s := by
      calc
        _ = (1 - q) * a + q * b := by ring1
        _ = s := scaleIdentity
    have lastScale : q * b + v * a = s * weight := by
      calc
        _ = q * b + (s * weight - b * q) := by rewrite [vProduct]; rfl
        _ = _ := by ring1
    right
    refine LiesOnTriangle.ofWeights _ _ _ _ (1 - q - v) q v
      (Order.Arithmetic.sub_nonneg_direct vUpper) qBounds.1 vNonnegative total ?_
    dsimp only [ArcChord.originalCapChord]
    repeat rewrite [Map.eval]
    apply Point.ext <;>
      dsimp only [Affine.affineCombinationThree, Cap.parameterize, Affine.affineCombination]
    all_goals exact second_coordinate _ _ _ a b s weight (1 - q - v) q v total scale lastScale

/-- Every chord at a scale between the original nonnegative scales lies in the polygon.

Equal scales, zero inner scale and strictly positive distinct scales are
handled separately, without changing the original mapped corner occurrences.
-/
theorem chord (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (a b c d s weight : Rational) (aLower : 0 ≤ a) (ab : a ≤ b)
    (as : a ≤ s) (sb : s ≤ b) (weightLower : 0 ≤ weight) (weightUpper : weight ≤ 1) :
    Contains prepared a b c d (ArcChord.originalCapChord prepared s c d weight) := by
  by_cases equal : a = b
  · have same : s = a := Order.Basic.le_antisymm s a (sb.trans_eq equal.symm) as
    rewrite [same]
    exact lower_chord prepared a b c d weight weightLower weightUpper
  · have strict : a < b := ⟨ab, fun reverse => equal (Order.Basic.le_antisymm a b ab reverse)⟩
    by_cases zero : a = 0
    · subst a
      exact zero_inner_chord prepared b c d s weight strict as sb weightLower weightUpper
    · have positive : 0 < a := ⟨aLower, fun reverse =>
        zero (Order.Basic.le_antisymm a 0 reverse aLower)⟩
      exact positive_inner_chord prepared a b c d s weight positive strict as sb weightLower weightUpper

/-- Every physical radius between the original two chord intersections belongs to the polygon.

The original prepared map, quadrant, time, endpoint parameters and four
corner occurrences are retained. Positivity of the same ray factor supplies
the rational scale needed by `chord`.
-/
theorem physical_radial (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (a b c t d radius : Rational) (aLower : 0 ≤ a) (ab : a ≤ b)
    (radiusLower : a * RayChord.factor c t d ≤ radius)
    (radiusUpper : radius ≤ b * RayChord.factor c t d)
    (cPositive : 0 < c) (cd : c < d) (ct : c ≤ t) (td : t ≤ d) :
    Contains prepared a b c d ((ofPrepared prepared).eval ⟨radius, t⟩) := by
  have factorPositive : 0 < RayChord.factor c t d :=
    Order.Field.div_pos_direct (RayChord.numerator_pos c t d cPositive (cPositive.trans cd))
      (RayChord.denominator_bounds c t d cPositive ct td).1
  let s := radius / RayChord.factor c t d
  have as : a ≤ s := (Order.Field.le_div_iff_pos factorPositive).mpr radiusLower
  have sb : s ≤ b := (Order.Field.div_le_iff_pos factorPositive).mpr radiusUpper
  have intersection := RayChord.original_cap_chord prepared s c t d cPositive cd ct td
  have membership := chord prepared a b c d s _ aLower ab as sb intersection.2.1 intersection.2.2.1
  have product : s * RayChord.factor c t d = radius :=
    Field.div_mul_cancel_of_ne _ _ factorPositive.ne'
  rewrite [← intersection.1, product] at membership
  exact membership

/-- A positive coincident time interval retains its original collapsed polygon chord.

The common ray factor is one, and the chord construction keeps both original
time occurrences even though their parameter values coincide.
-/
theorem physical_radial_coincident (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (a b c radius : Rational) (aLower : 0 ≤ a) (ab : a ≤ b)
    (radiusLower : a * RayChord.factor c c c ≤ radius)
    (radiusUpper : radius ≤ b * RayChord.factor c c c) (cPositive : 0 < c) :
    Contains prepared a b c c ((ofPrepared prepared).eval ⟨radius, c⟩) := by
  have factor := RayChord.factor_first c c cPositive (Order.Basic.le_refl c)
  rewrite [factor] at radiusLower radiusUpper
  have ar : a ≤ radius := (show a = a * 1 by ring1).trans_le radiusLower
  have rb : radius ≤ b := radiusUpper.trans_eq (by ring1)
  have member := chord prepared a b c c radius 0 aLower ab ar rb (by decide) (by decide)
  have identity : ArcChord.originalCapChord prepared radius c c 0 =
      (ofPrepared prepared).eval ⟨radius, c⟩ := by
    apply Point.ext <;> dsimp only [ArcChord.originalCapChord] <;> ring1
  rewrite [identity] at member
  exact member

/-- The displayed rational corner weights reproduce the middle chord coordinate. -/
private theorem interior_coordinate (axis first last : Rational) :
    (1 / 2) * ((1 - 1 / 4) * axis + (1 / 4) * first) +
      (7 / 18) * ((1 - 3 / 4) * axis + (3 / 4) * first) +
      (1 / 9) * ((1 - 3 / 4) * axis + (3 / 4) * last) =
    ((1 - 1 / 2) * axis + (1 / 2) * first) +
      (1 / 6) * (((1 - 1 / 2) * axis + (1 / 2) * last) -
        ((1 - 1 / 2) * axis + (1 / 2) * first)) := by
  have h₁ : (1 / 2 : Rational) * (1 - 1 / 4) + (7 / 18) * (1 - 3 / 4) +
      (1 / 9) * (1 - 3 / 4) = 1 - 1 / 2 := by decide +kernel
  have h₂ : (1 / 2 : Rational) * (1 / 4) + (7 / 18) * (3 / 4) =
      (1 - 1 / 6) * (1 / 2) := by decide +kernel
  have h₃ : (1 / 9 : Rational) * (3 / 4) = (1 / 6) * (1 / 2) := by decide +kernel
  calc
    _ = ((1 / 2 : Rational) * (1 - 1 / 4) + (7 / 18) * (1 - 3 / 4) +
        (1 / 9) * (1 - 3 / 4)) * axis +
        ((1 / 2 : Rational) * (1 / 4) + (7 / 18) * (3 / 4)) * first +
        ((1 / 9 : Rational) * (3 / 4)) * last := by ring1
    _ = _ := by rewrite [h₁, h₂, h₃]; ring1

/-- An interior same-ray point has explicit weights at the original three corners.

The rectangle uses scales `1/4, 3/4` and times `1/3, 1`. The point is
the original ray at time `1/2` and scale `(1/2) * factor (1/3) (1/2) 1`.
-/
theorem interior_example (prepared : Turning.Prepared (boundaries.curve index 1) 0 1) :
    Contains prepared (1 / 4) (3 / 4) (1 / 3) 1
      ((ofPrepared prepared).eval ⟨(1 / 2) * RayChord.factor (1 / 3) (1 / 2) 1, 1 / 2⟩) := by
  have chord := (RayChord.original_cap_chord prepared (1 / 2) (1 / 3) (1 / 2) 1
    (by decide) (by decide) (by decide) (by decide)).1
  have weight : RayChord.chordWeight (1 / 3) (1 / 2) 1 = (1 / 6 : Rational) := by decide
  rewrite [weight] at chord
  rewrite [chord]
  left
  refine LiesOnTriangle.ofWeights _ _ _ _ (1 / 2) (7 / 18) (1 / 9)
    (by decide) (by decide) (by decide) (by decide) ?_
  dsimp only [ArcChord.originalCapChord]
  repeat rewrite [Map.eval]
  apply Point.ext <;>
    dsimp only [Affine.affineCombinationThree, Cap.parameterize, Affine.affineCombination]
  all_goals exact interior_coordinate _ _ _

end Purelib.Geometry.Space.Sphere.Stereographic.Sector.Cap.Map.RadialPolygon
