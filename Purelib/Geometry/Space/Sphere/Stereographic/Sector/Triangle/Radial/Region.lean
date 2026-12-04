module

public import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle.Radial.Area
public import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle.Radial.Map
public import Purelib.Geometry.Triangles.Containment
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-!
# Original triangle radial rectangle region

The two closed triangles retain the ordered occurrences of the original
mapped rectangle corners and their common diagonal.
-/

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle.Radial.Region

open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Plane.Point
open Purelib.Geometry.Triangles (LiesOnTriangle)

/-- Membership in the two triangles on the original ordered corner diagonal. -/
@[expose] def Contains (index : Quadrant) (a b c d : Rational) (point : Point Rational) : Prop :=
  LiesOnTriangle point (parameterize index a c) (parameterize index b c) (parameterize index b d) ∨
    LiesOnTriangle point (parameterize index a c) (parameterize index b d) (parameterize index a d)

/-- Weighted original radial points agree when their scale and scaled-time moments agree. -/
private theorem weighted (index : Quadrant) (s₁ t₁ s₂ t₂ s₃ t₃ s t x y z : Rational)
    (scale : x * s₁ + y * s₂ + z * s₃ = s)
    (moment : x * (s₁ * t₁) + y * (s₂ * t₂) + z * (s₃ * t₃) = s * t) :
    Affine.affineCombinationThree x (parameterize index s₁ t₁) y (parameterize index s₂ t₂)
      z (parameterize index s₃ t₃) = parameterize index s t := by
  have firstIdentity : x * (s₁ * (1 - t₁)) + y * (s₂ * (1 - t₂)) +
      z * (s₃ * (1 - t₃)) = s * (1 - t) := by
    calc
      _ = (x * s₁ + y * s₂ + z * s₃) -
          (x * (s₁ * t₁) + y * (s₂ * t₂) + z * (s₃ * t₃)) := by ring1
      _ = s - s * t := by rewrite [scale, moment]; rfl
      _ = _ := by ring1
  repeat rewrite [parameterize_readback, Triangle.parameterize_readback]
  have indices : ∀ index : Quadrant, index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 := by decide
  rcases indices index with rfl | rfl | rfl | rfl <;>
    dsimp only [Quadrant.rotate_zero, Quadrant.rotate_one, Quadrant.rotate_two,
      Quadrant.rotate_three, Affine.affineCombinationThree] <;>
    apply Point.ext <;> dsimp
  all_goals try rewrite [← firstIdentity]
  all_goals try rewrite [← moment]
  all_goals ring1

/-- An original fixed-scale chord is in the polygon, including repeated corners. -/
private theorem fixed_scale (index : Quadrant) (a b c d w : Rational)
    (hw : 0 ≤ w) (hw' : w ≤ 1) :
    Contains index a b c d (parameterize index a (c + w * (d - c))) := by
  right
  refine LiesOnTriangle.ofWeights _ _ _ _ (1 - w) 0 w
    (Arithmetic.sub_nonneg_direct hw') (by decide) hw (by ring1) ?_
  apply weighted <;> ring1

/-- Every normalized chord point between the original nonnegative scales lies in the polygon. -/
private theorem chord (index : Quadrant) (a b c d s w : Rational)
    (ha : 0 ≤ a) (hab : a ≤ b) (has : a ≤ s) (hsb : s ≤ b)
    (hw : 0 ≤ w) (hw' : w ≤ 1) :
    Contains index a b c d (parameterize index s (c + w * (d - c))) := by
  by_cases equal : a = b
  · have same : s = a := Basic.le_antisymm s a (hsb.trans_eq equal.symm) has
    rewrite [same]
    exact fixed_scale index a b c d w hw hw'
  · have ab : a < b := ⟨hab, fun reverse => equal (Basic.le_antisymm a b hab reverse)⟩
    let q := (s - a) / (b - a)
    have qb : 0 ≤ q ∧ q ≤ 1 := Field.fraction_inside ab ⟨has, hsb⟩
    have qp : q * (b - a) = s - a :=
      Fraction.Field.div_mul_cancel_of_ne _ _ (Arithmetic.sub_pos_direct ab).ne'
    have si : (1 - q) * a + q * b = s := by
      calc
        _ = a + q * (b - a) := by ring1
        _ = _ := by rewrite [qp]; ring1
    have bp : 0 < b := ha.trans_lt ab
    have sn : 0 ≤ s := ha.trans has
    let u := (s * w) / b
    have un : 0 ≤ u := Field.div_nonneg_direct (Arithmetic.mul_nonneg_direct sn hw) bp.le
    have up : u * b = s * w := Fraction.Field.div_mul_cancel_of_ne _ _ bp.ne'
    rcases Basic.le_total u q with uq | qu
    · have scale : (1 - q) * a + (q - u) * b + u * b = s := by
        calc
          _ = (1 - q) * a + q * b := by ring1
          _ = s := si
      left
      refine LiesOnTriangle.ofWeights _ _ _ _ (1 - q) (q - u) u
        (Arithmetic.sub_nonneg_direct qb.2) (Arithmetic.sub_nonneg_direct uq) un (by ring1) ?_
      apply weighted index a c b c b d s (c + w * (d - c)) (1 - q) (q - u) u scale
      calc
        _ = ((1 - q) * a + (q - u) * b + u * b) * c + (u * b) * (d - c) := by ring1
        _ = _ := by rewrite [scale, up]; ring1
    · by_cases az : a = 0
      · have sq : q * b = s := by
          have h := si
          rewrite [az] at h
          exact (show q * b = (1 - q) * 0 + q * b by ring1).trans h
        have sw : s * w ≤ s :=
          (Arithmetic.mul_le_mul_of_nonneg_left_direct hw' sn).trans_eq (by ring1)
        have uq : u ≤ q := by
          apply (Field.div_le_iff_pos bp).mpr
          exact sw.trans_eq sq.symm
        have scale : (1 - q) * a + (q - u) * b + u * b = s := by
          calc
            _ = (1 - q) * a + q * b := by ring1
            _ = s := si
        left
        refine LiesOnTriangle.ofWeights _ _ _ _ (1 - q) (q - u) u
          (Arithmetic.sub_nonneg_direct qb.2) (Arithmetic.sub_nonneg_direct uq) un (by ring1) ?_
        apply weighted index a c b c b d s (c + w * (d - c)) (1 - q) (q - u) u scale
        calc
          _ = ((1 - q) * a + (q - u) * b + u * b) * c + (u * b) * (d - c) := by ring1
          _ = _ := by rewrite [scale, up]; ring1
      · have ap : 0 < a := ⟨ha, fun reverse => az (Basic.le_antisymm a 0 reverse ha)⟩
        let v := (s * w - b * q) / a
        have scaled := Arithmetic.mul_le_mul_of_nonneg_right_direct qu bp.le
        have vn : 0 ≤ v := Field.div_nonneg_direct (Arithmetic.sub_nonneg_direct (by
          calc
            b * q = q * b := by ring1
            _ ≤ u * b := scaled
            _ = s * w := up)) ap.le
        have sw : s * w ≤ s := (Arithmetic.mul_le_mul_of_nonneg_left_direct hw' sn).trans_eq (by ring1)
        have diff : s - b * q = a * (1 - q) := by
          calc
            _ = ((1 - q) * a + q * b) - b * q := by rewrite [si]; rfl
            _ = _ := by ring1
        have vb : v ≤ 1 - q := by
          apply (Field.div_le_iff_pos ap).mpr
          exact (Arithmetic.sub_le_sub_right_direct sw (b * q)).trans_eq (by rewrite [diff]; ring1)
        have vp : v * a = s * w - b * q := Fraction.Field.div_mul_cancel_of_ne _ _ ap.ne'
        have scale : (1 - q - v) * a + q * b + v * a = s := by
          calc
            _ = (1 - q) * a + q * b := by ring1
            _ = s := si
        have last : q * b + v * a = s * w := by
          calc
            _ = q * b + (s * w - b * q) := by rewrite [vp]; rfl
            _ = _ := by ring1
        right
        refine LiesOnTriangle.ofWeights _ _ _ _ (1 - q - v) q v
          (Arithmetic.sub_nonneg_direct vb) qb.1 vn (by ring1) ?_
        apply weighted index a c b d a d s (c + w * (d - c)) (1 - q - v) q v scale
        calc
          _ = ((1 - q - v) * a + q * b + v * a) * c + (q * b + v * a) * (d - c) := by ring1
          _ = _ := by rewrite [scale, last]; ring1

/-- Every point of the original parameter rectangle lies in its ordered polygon.

Both parameter intervals may collapse, and the scale may be zero. The point
and all corners are evaluated using the same original quadrant map.
-/
theorem image_contains (index : Quadrant) (a b c d s t : Rational)
    (ha : 0 ≤ a) (hab : a ≤ b) (hcd : c ≤ d)
    (has : a ≤ s) (hsb : s ≤ b) (hct : c ≤ t) (htd : t ≤ d) :
    Contains index a b c d ((Map.ofQuadrant index).eval ⟨s, t⟩) := by
  rewrite [Map.eval]
  by_cases equal : c = d
  · have same : t = c := Basic.le_antisymm t c (htd.trans_eq equal.symm) hct
    rewrite [same]
    have h := chord index a b c d s 0 ha hab has hsb (by decide) (by decide)
    have identity : c + (0 : Rational) * (d - c) = c := by ring1
    rewrite [identity] at h
    exact h
  · have cd : c < d := ⟨hcd, fun reverse => equal (Basic.le_antisymm c d hcd reverse)⟩
    let w := (t - c) / (d - c)
    have bounds := Field.fraction_inside cd ⟨hct, htd⟩
    have product : w * (d - c) = t - c :=
      Fraction.Field.div_mul_cancel_of_ne _ _ (Arithmetic.sub_pos_direct cd).ne'
    have identity : c + w * (d - c) = t := by rewrite [product]; ring1
    have h := chord index a b c d s w ha hab has hsb bounds.1 bounds.2
    rewrite [identity] at h
    exact h

/-- Three nonnegative weights preserve an interval under their normalized sum. -/
private theorem weighted_bounds (x y z l u p q r : Rational)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (sum : x + y + z = 1)
    (lp : l ≤ p) (lq : l ≤ q) (lr : l ≤ r)
    (pu : p ≤ u) (qu : q ≤ u) (ru : r ≤ u) :
    l ≤ x * p + y * q + z * r ∧ x * p + y * q + z * r ≤ u := by
  have lower := Arithmetic.add_le_add_direct
    (Arithmetic.add_le_add_direct (Arithmetic.mul_le_mul_of_nonneg_left_direct lp hx)
      (Arithmetic.mul_le_mul_of_nonneg_left_direct lq hy))
    (Arithmetic.mul_le_mul_of_nonneg_left_direct lr hz)
  have upper := Arithmetic.add_le_add_direct
    (Arithmetic.add_le_add_direct (Arithmetic.mul_le_mul_of_nonneg_left_direct pu hx)
      (Arithmetic.mul_le_mul_of_nonneg_left_direct qu hy))
    (Arithmetic.mul_le_mul_of_nonneg_left_direct ru hz)
  have left : x * l + y * l + z * l = l := by
    calc
      _ = (x + y + z) * l := by ring1
      _ = l := by rewrite [sum]; ring1
  have right : x * u + y * u + z * u = u := by
    calc
      _ = (x + y + z) * u := by ring1
      _ = u := by rewrite [sum]; ring1
  exact ⟨left.symm.trans_le lower, upper.trans_eq right⟩

/-- Original barycentric weights recover a point of the original parameter box. -/
private theorem triangle_image (index : Quadrant) (a b c d s₁ t₁ s₂ t₂ s₃ t₃ : Rational)
    (point : Point Rational) (ha : 0 ≤ a)
    (h₁ : a ≤ s₁ ∧ s₁ ≤ b) (h₂ : a ≤ s₂ ∧ s₂ ≤ b) (h₃ : a ≤ s₃ ∧ s₃ ≤ b)
    (k₁ : c ≤ t₁ ∧ t₁ ≤ d) (k₂ : c ≤ t₂ ∧ t₂ ≤ d) (k₃ : c ≤ t₃ ∧ t₃ ≤ d)
    (inside : LiesOnTriangle point (parameterize index s₁ t₁)
      (parameterize index s₂ t₂) (parameterize index s₃ t₃)) :
    ∃ s t : Rational, a ≤ s ∧ s ≤ b ∧ c ≤ t ∧ t ≤ d ∧
      (Map.ofQuadrant index).eval ⟨s, t⟩ = point := by
  obtain ⟨x, y, z, hx, hy, hz, sum, original⟩ := inside
  let s := x * s₁ + y * s₂ + z * s₃
  let m := x * (s₁ * t₁) + y * (s₂ * t₂) + z * (s₃ * t₃)
  have bounds : a ≤ s ∧ s ≤ b := weighted_bounds x y z a b s₁ s₂ s₃ hx hy hz sum
    h₁.1 h₂.1 h₃.1 h₁.2 h₂.2 h₃.2
  have s₁n : 0 ≤ s₁ := ha.trans h₁.1
  have s₂n : 0 ≤ s₂ := ha.trans h₂.1
  have s₃n : 0 ≤ s₃ := ha.trans h₃.1
  have lower : s * c ≤ m := by
    have h := Arithmetic.add_le_add_direct
      (Arithmetic.add_le_add_direct
        (Arithmetic.mul_le_mul_of_nonneg_left_direct
          (Arithmetic.mul_le_mul_of_nonneg_left_direct k₁.1 s₁n) hx)
        (Arithmetic.mul_le_mul_of_nonneg_left_direct
          (Arithmetic.mul_le_mul_of_nonneg_left_direct k₂.1 s₂n) hy))
      (Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Arithmetic.mul_le_mul_of_nonneg_left_direct k₃.1 s₃n) hz)
    exact (show s * c = x * (s₁ * c) + y * (s₂ * c) + z * (s₃ * c) by dsimp [s]; ring1).trans_le h
  have upper : m ≤ s * d := by
    have h := Arithmetic.add_le_add_direct
      (Arithmetic.add_le_add_direct
        (Arithmetic.mul_le_mul_of_nonneg_left_direct
          (Arithmetic.mul_le_mul_of_nonneg_left_direct k₁.2 s₁n) hx)
        (Arithmetic.mul_le_mul_of_nonneg_left_direct
          (Arithmetic.mul_le_mul_of_nonneg_left_direct k₂.2 s₂n) hy))
      (Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Arithmetic.mul_le_mul_of_nonneg_left_direct k₃.2 s₃n) hz)
    exact h.trans_eq (show x * (s₁ * d) + y * (s₂ * d) + z * (s₃ * d) = s * d by dsimp [s]; ring1)
  have sn : 0 ≤ s := ha.trans bounds.1
  by_cases zero : s = 0
  · have mz : m = 0 := by
      apply Basic.le_antisymm m 0
      · exact upper.trans_eq (by rewrite [zero]; ring1)
      · exact (show (0 : Rational) = s * c by rewrite [zero]; ring1).trans_le lower
    refine ⟨s, c, bounds.1, bounds.2, Basic.le_refl c, ?_, ?_⟩
    · exact k₁.1.trans k₁.2
    · rewrite [Map.eval, ← original]
      apply (weighted index s₁ t₁ s₂ t₂ s₃ t₃ s c x y z rfl ?_).symm
      change m = s * c
      rewrite [mz, zero]
      ring1
  · have sp : 0 < s := ⟨sn, fun reverse => zero (Basic.le_antisymm s 0 reverse sn)⟩
    refine ⟨s, m / s, bounds.1, bounds.2, ?_, ?_, ?_⟩
    · apply (Field.le_div_iff_pos sp).mpr
      exact (show c * s = s * c by ring1).trans_le lower
    · apply (Field.div_le_iff_pos sp).mpr
      exact upper.trans_eq (by ring1)
    · rewrite [Map.eval, ← original]
      apply (weighted index s₁ t₁ s₂ t₂ s₃ t₃ s (m / s) x y z rfl ?_).symm
      change m = s * (m / s)
      exact (show s * (m / s) = (m / s) * s by ring1).trans
        (Fraction.Field.div_mul_cancel_of_ne m s zero) |>.symm

/-- Every point in the ordered two-triangle polygon comes from the original parameter box.

The scale and scaled-time moment are recovered from the displayed barycentric
weights. Zero scale uses the original center with time `c`.
-/
theorem contains_image (index : Quadrant) (a b c d : Rational) (point : Point Rational)
    (ha : 0 ≤ a) (hab : a ≤ b) (hcd : c ≤ d) (inside : Contains index a b c d point) :
    ∃ s t : Rational, a ≤ s ∧ s ≤ b ∧ c ≤ t ∧ t ≤ d ∧
      (Map.ofQuadrant index).eval ⟨s, t⟩ = point := by
  rcases inside with first | second
  · exact triangle_image index a b c d a c b c b d point ha
      ⟨Basic.le_refl a, hab⟩ ⟨hab, Basic.le_refl b⟩ ⟨hab, Basic.le_refl b⟩
      ⟨Basic.le_refl c, hcd⟩ ⟨Basic.le_refl c, hcd⟩ ⟨hcd, Basic.le_refl d⟩ first
  · exact triangle_image index a b c d a c b d a d point ha
      ⟨Basic.le_refl a, hab⟩ ⟨hab, Basic.le_refl b⟩ ⟨Basic.le_refl a, hab⟩
      ⟨Basic.le_refl c, hcd⟩ ⟨hcd, Basic.le_refl d⟩ ⟨hcd, Basic.le_refl d⟩ second

/-- The original ordered polygon is exactly the image of its original parameter box. -/
theorem contains_iff_image (index : Quadrant) (a b c d : Rational) (point : Point Rational)
    (ha : 0 ≤ a) (hab : a ≤ b) (hcd : c ≤ d) :
    Contains index a b c d point ↔
      ∃ s t : Rational, a ≤ s ∧ s ≤ b ∧ c ≤ t ∧ t ≤ d ∧
        (Map.ofQuadrant index).eval ⟨s, t⟩ = point := by
  constructor
  · exact contains_image index a b c d point ha hab hcd
  · rintro ⟨s, t, has, hsb, hct, htd, eq⟩
    exact (eq ▸ image_contains index a b c d s t ha hab hcd has hsb hct htd)

end Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle.Radial.Region
