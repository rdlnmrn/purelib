module

public import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Cap.Map.RadialPolygon
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Convex
import Purelib.Tactic.Ring

/-!
# Inverse of the original cap polygon

The original barycentric witnesses put polygon points in the cap, where the
existing rational coordinate construction recovers the same point.
-/

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic.Sector.Cap.Map.RadialPolygon

open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Plane.Point
open Purelib.Geometry.Triangles (LiesOnTriangle)
open Purelib.RationalFunctions.Curve.RationalCurve

variable {boundaries : Boundaries} {index : Quadrant}

/-- A triangle of original cap points remains in the same closed cap. -/
private theorem cap_triangle {point first second third : Point Rational}
    (hf : Cap.Contains index first) (hs : Cap.Contains index second)
    (ht : Cap.Contains index third) (member : LiesOnTriangle point first second third) :
    Cap.Contains index point := by
  obtain ⟨u, v, w, hu, hv, hw, mass, reading⟩ := member
  constructor
  · exact Sector.contains_triangle index hf.1 hs.1 ht.1
      ⟨u, v, w, hu, hv, hw, mass, reading⟩
  · rewrite [← reading]
    have rotation : Quadrant.unrotate index (Affine.affineCombinationThree u first v second w third) =
        Affine.affineCombinationThree u (Quadrant.unrotate index first)
          v (Quadrant.unrotate index second) w (Quadrant.unrotate index third) := by
      let uv : Point Rational := ⟨(Vector.scale u first).x + (Vector.scale v second).x,
        (Vector.scale u first).y + (Vector.scale v second).y⟩
      change Quadrant.unrotate index ⟨uv.x + (Vector.scale w third).x,
        uv.y + (Vector.scale w third).y⟩ = _
      rewrite [Quadrant.unrotate_add]
      change (⟨(Quadrant.unrotate index ⟨(Vector.scale u first).x + (Vector.scale v second).x,
          (Vector.scale u first).y + (Vector.scale v second).y⟩).x +
            (Quadrant.unrotate index (Vector.scale w third)).x,
        (Quadrant.unrotate index ⟨(Vector.scale u first).x + (Vector.scale v second).x,
          (Vector.scale u first).y + (Vector.scale v second).y⟩).y +
            (Quadrant.unrotate index (Vector.scale w third)).y⟩ : Point Rational) = _
      rewrite [Quadrant.unrotate_add, Quadrant.unrotate_scale, Quadrant.unrotate_scale,
        Quadrant.unrotate_scale]
      rfl
    rewrite [rotation]
    have weighted := Arithmetic.add_le_add_direct
      (Arithmetic.add_le_add_direct (Arithmetic.mul_le_mul_of_nonneg_left_direct hf.2 hu)
        (Arithmetic.mul_le_mul_of_nonneg_left_direct hs.2 hv))
      (Arithmetic.mul_le_mul_of_nonneg_left_direct ht.2 hw)
    calc
      1 = u + v + w := mass.symm
      _ = u * 1 + v * 1 + w * 1 := by ring1
      _ ≤ u * ((Quadrant.unrotate index first).x + (Quadrant.unrotate index first).y) +
          v * ((Quadrant.unrotate index second).x + (Quadrant.unrotate index second).y) +
          w * ((Quadrant.unrotate index third).x + (Quadrant.unrotate index third).y) := weighted
      _ = _ := by dsimp only [Affine.affineCombinationThree]; ring1

/-- Every original polygon member is in the same original cap.

The proof consumes the selected original diagonal triangle and its rational
weights. It includes zero scales and coincident corners.
-/
theorem cap_contains (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (a b c d : Rational) (aLower : 0 ≤ a) (ab : a ≤ b) (bUpper : b ≤ 1)
    (cLower : 0 ≤ c) (cd : c ≤ d) (dUpper : d ≤ 1)
    {point : Point Rational} (member : Contains prepared a b c d point) : Cap.Contains index point := by
  have bLower := aLower.trans ab
  have aUpper := ab.trans bUpper
  have cUpper := cd.trans dUpper
  have ac := Map.contains prepared ⟨a, c⟩ aLower aUpper cLower cUpper
  have bc := Map.contains prepared ⟨b, c⟩ bLower bUpper cLower cUpper
  have bd := Map.contains prepared ⟨b, d⟩ bLower bUpper (cLower.trans cd) dUpper
  have ad := Map.contains prepared ⟨a, d⟩ aLower aUpper (cLower.trans cd) dUpper
  rcases member with first | second
  · exact cap_triangle ac bc bd first
  · exact cap_triangle ac bd ad second

/-- The computed original cap coordinates recover each original polygon point.

Both coordinates remain in the unit interval, including collapsed cases. The
same prepared map and the original polygon point are retained.
-/
theorem coordinates_readback (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (a b c d : Rational) (aLower : 0 ≤ a) (ab : a ≤ b) (bUpper : b ≤ 1)
    (cLower : 0 ≤ c) (cd : c ≤ d) (dUpper : d ≤ 1)
    {point : Point Rational} (member : Contains prepared a b c d point) :
    0 ≤ (Cap.coordinates index point).x ∧ (Cap.coordinates index point).x ≤ 1 ∧
    0 ≤ (Cap.coordinates index point).y ∧ (Cap.coordinates index point).y ≤ 1 ∧
    (Map.ofPrepared prepared).eval (Cap.coordinates index point) = point := by
  have inside := cap_contains prepared a b c d aLower ab bUpper cLower cd dUpper member
  have readback := Cap.covers boundaries index point inside
  exact ⟨readback.1, readback.2.1, readback.2.2.1, readback.2.2.2.1,
    Map.covers prepared point inside⟩

/-- The computed polygon coordinates distinguish the original axis exactly.

Either computed parameter vanishes precisely when the original polygon point
is the original axis; the recovery uses the same prepared map and point.
-/
theorem axis_iff_coordinates (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (a b c d : Rational) (aLower : 0 ≤ a) (ab : a ≤ b) (bUpper : b ≤ 1)
    (cLower : 0 ≤ c) (cd : c ≤ d) (dUpper : d ≤ 1)
    {point : Point Rational} (member : Contains prepared a b c d point) :
    point = Quadrant.axis index ↔
      (Cap.coordinates index point).x = 0 ∨ (Cap.coordinates index point).y = 0 := by
  have recovered := (coordinates_readback prepared a b c d aLower ab bUpper cLower cd dUpper member).2.2.2.2
  rewrite [Map.eval] at recovered
  have axis := Cap.parameterize_axis boundaries index (Cap.coordinates index point).x
    (Cap.coordinates index point).y
  rewrite [recovered] at axis
  exact axis

/-- Every non-axis original polygon point has two strictly positive computed parameters. -/
theorem coordinates_positive (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (a b c d : Rational) (aLower : 0 ≤ a) (ab : a ≤ b) (bUpper : b ≤ 1)
    (cLower : 0 ≤ c) (cd : c ≤ d) (dUpper : d ≤ 1)
    {point : Point Rational} (member : Contains prepared a b c d point)
    (nonaxis : point ≠ Quadrant.axis index) :
    0 < (Cap.coordinates index point).x ∧ 0 < (Cap.coordinates index point).y := by
  have coordinates := coordinates_readback prepared a b c d aLower ab bUpper cLower cd dUpper member
  have axis := axis_iff_coordinates prepared a b c d aLower ab bUpper cLower cd dUpper member
  have scaleNe : (Cap.coordinates index point).x ≠ 0 := fun h => nonaxis (axis.mpr (Or.inl h))
  have timeNe : (Cap.coordinates index point).y ≠ 0 := fun h => nonaxis (axis.mpr (Or.inr h))
  exact ⟨lt_of_le_of_ne coordinates.1 (Ne.symm scaleNe),
    lt_of_le_of_ne coordinates.2.2.1 (Ne.symm timeNe)⟩

/-- A normalized nonnegative four-corner weighting preserves its two scale bounds. -/
private theorem weighted_scale_bounds (a b u v w z : Rational) (ab : a ≤ b)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (hz : 0 ≤ z)
    (mass : u + v + w + z = 1) :
    a ≤ (u + z) * a + (v + w) * b ∧ (u + z) * a + (v + w) * b ≤ b := by
  have lower : 0 ≤ (v + w) * (b - a) :=
    Arithmetic.mul_nonneg_direct ((show (0 : Rational) = 0 + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct hv hw))
      (Arithmetic.sub_nonneg_direct ab)
  have upper : 0 ≤ (u + z) * (b - a) :=
    Arithmetic.mul_nonneg_direct ((show (0 : Rational) = 0 + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct hu hz))
      (Arithmetic.sub_nonneg_direct ab)
  constructor
  · apply Arithmetic.le_of_sub_nonneg_direct
    have identity : (u + z) * a + (v + w) * b - a = (v + w) * (b - a) := by
      calc
        _ = (v + w) * (b - a) + (u + v + w + z - 1) * a := by ring1
        _ = _ := by rewrite [mass]; ring1
    exact identity.symm ▸ lower
  · apply Arithmetic.le_of_sub_nonneg_direct
    have identity : b - ((u + z) * a + (v + w) * b) = (u + z) * (b - a) := by
      calc
        _ = (u + z) * (b - a) + (1 - (u + v + w + z)) * b := by ring1
        _ = _ := by rewrite [mass]; ring1
    exact identity.symm ▸ upper

/-- Original polygon membership retains four original-corner weights and their scale bounds.

The unused corner has zero weight according to the selected original diagonal
triangle. The original point is exactly the displayed weighted sum, and the
weighted original corner scale is between the two supplied scales.
-/
theorem corner_weights (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (a b c d : Rational) (ab : a ≤ b) {point : Point Rational}
    (member : Contains prepared a b c d point) :
    ∃ u v w z : Rational, 0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w ∧ 0 ≤ z ∧
      u + v + w + z = 1 ∧ (v = 0 ∨ z = 0) ∧
      a ≤ (u + z) * a + (v + w) * b ∧ (u + z) * a + (v + w) * b ≤ b ∧
      (⟨u * ((ofPrepared prepared).eval ⟨a, c⟩).x + v * ((ofPrepared prepared).eval ⟨b, c⟩).x +
          w * ((ofPrepared prepared).eval ⟨b, d⟩).x + z * ((ofPrepared prepared).eval ⟨a, d⟩).x,
        u * ((ofPrepared prepared).eval ⟨a, c⟩).y + v * ((ofPrepared prepared).eval ⟨b, c⟩).y +
          w * ((ofPrepared prepared).eval ⟨b, d⟩).y + z * ((ofPrepared prepared).eval ⟨a, d⟩).y⟩ :
        Point Rational) = point := by
  rcases member with first | second
  · obtain ⟨u, v, w, hu, hv, hw, mass, reading⟩ := first
    have mass' : u + v + w + 0 = 1 := (show u + v + w + 0 = u + v + w by ring1).trans mass
    have bounds := weighted_scale_bounds a b u v w 0 ab hu hv hw (by decide) mass'
    refine ⟨u, v, w, 0, hu, hv, hw, by decide, mass', Or.inr rfl, bounds.1, bounds.2, ?_⟩
    apply Eq.trans _ reading
    apply Point.ext <;> dsimp only [Affine.affineCombinationThree] <;> ring1
  · obtain ⟨u, w, z, hu, hw, hz, mass, reading⟩ := second
    have mass' : u + 0 + w + z = 1 := (show u + 0 + w + z = u + w + z by ring1).trans mass
    have bounds := weighted_scale_bounds a b u 0 w z ab hu (by decide) hw hz mass'
    refine ⟨u, 0, w, z, hu, by decide, hw, hz, mass', Or.inl rfl, bounds.1, bounds.2, ?_⟩
    apply Eq.trans _ reading
    apply Point.ext <;> dsimp only [Affine.affineCombinationThree] <;> ring1

/-- An original polygon point is an exact nonnegative combination of its two original arc rays.

The coefficients are formed from the retained original corner weights and
scales. Their sum lies between the two supplied scales; no division or
nondegeneracy assumption is needed.
-/
theorem arc_coefficients (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (a b c d : Rational) (aLower : 0 ≤ a) (ab : a ≤ b) {point : Point Rational}
    (member : Contains prepared a b c d point) :
    ∃ first last : Rational, 0 ≤ first ∧ 0 ≤ last ∧ a ≤ first + last ∧ first + last ≤ b ∧
      Affine.affineCombinationThree (1 - first - last) (Quadrant.axis index)
        first (boundaries.point index 1 c) last (boundaries.point index 1 d) = point := by
  obtain ⟨u, v, w, z, hu, hv, hw, hz, mass, _, lower, upper, reading⟩ :=
    corner_weights prepared a b c d ab member
  have bLower := aLower.trans ab
  let first := u * a + v * b
  let last := w * b + z * a
  have firstLower : 0 ≤ first :=
    (show (0 : Rational) = 0 + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct (Arithmetic.mul_nonneg_direct hu aLower)
        (Arithmetic.mul_nonneg_direct hv bLower))
  have lastLower : 0 ≤ last :=
    (show (0 : Rational) = 0 + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct (Arithmetic.mul_nonneg_direct hw bLower)
        (Arithmetic.mul_nonneg_direct hz aLower))
  have total : first + last = (u + z) * a + (v + w) * b := by dsimp only [first, last]; ring1
  refine ⟨first, last, firstLower, lastLower, total.symm ▸ lower, total.symm ▸ upper, ?_⟩
  have axisWeight : 1 - first - last = u * (1 - a) + v * (1 - b) +
      w * (1 - b) + z * (1 - a) := by
    dsimp only [first, last]
    calc
      _ = u * (1 - a) + v * (1 - b) + w * (1 - b) + z * (1 - a) +
          (1 - (u + v + w + z)) := by ring1
      _ = _ := by rewrite [mass]; ring1
  apply Eq.trans _ reading
  rewrite [axisWeight]
  repeat rewrite [Map.eval]
  apply Point.ext <;> dsimp only [first, last, Cap.parameterize, Affine.affineCombination,
    Affine.affineCombinationThree] <;> ring1

/-- Inverse rotation preserves a weighted combination of three original points. -/
private theorem unrotate_three (index : Quadrant) (u v w : Rational) (first second third : Point Rational) :
    Quadrant.unrotate index (Affine.affineCombinationThree u first v second w third) =
      Affine.affineCombinationThree u (Quadrant.unrotate index first)
        v (Quadrant.unrotate index second) w (Quadrant.unrotate index third) := by
  let uv : Point Rational := ⟨(Vector.scale u first).x + (Vector.scale v second).x,
    (Vector.scale u first).y + (Vector.scale v second).y⟩
  change Quadrant.unrotate index ⟨uv.x + (Vector.scale w third).x,
    uv.y + (Vector.scale w third).y⟩ = _
  rewrite [Quadrant.unrotate_add]
  change (⟨(Quadrant.unrotate index ⟨(Vector.scale u first).x + (Vector.scale v second).x,
      (Vector.scale u first).y + (Vector.scale v second).y⟩).x +
        (Quadrant.unrotate index (Vector.scale w third)).x,
    (Quadrant.unrotate index ⟨(Vector.scale u first).x + (Vector.scale v second).x,
      (Vector.scale u first).y + (Vector.scale v second).y⟩).y +
        (Quadrant.unrotate index (Vector.scale w third)).y⟩ : Point Rational) = _
  rewrite [Quadrant.unrotate_add, Quadrant.unrotate_scale, Quadrant.unrotate_scale,
    Quadrant.unrotate_scale]
  rfl

/-- The original circle ordinate is nonnegative at a nonnegative time. -/
private theorem arc_y_nonnegative (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (time : Rational) (nonnegative : 0 ≤ time) : 0 ≤ (ArcChord.arc prepared time).y := by
  rewrite [ArcChord.arc_readback]
  apply Order.Field.div_nonneg_direct
  · exact Arithmetic.mul_nonneg_direct (by decide) nonnegative
  · have h := Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide : (0 : Rational) < 1)
      (Arithmetic.sq_nonneg_direct time)
    exact (h.trans_eq (by ring1)).le

/-- The original circle ordinate is positive at a positive time. -/
private theorem arc_y_positive (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (time : Rational) (positive : 0 < time) : 0 < (ArcChord.arc prepared time).y := by
  rewrite [ArcChord.arc_readback]
  apply Order.Field.div_pos_direct
  · exact Arithmetic.mul_pos_direct (by decide) positive
  · have h := Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide : (0 : Rational) < 1)
      (Arithmetic.sq_nonneg_direct time)
    exact h.trans_eq (by ring1)

/-- The original circle's axis gap is its time times its ordinate. -/
private theorem arc_gap (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (time : Rational) : 1 - (ArcChord.arc prepared time).x = time * (ArcChord.arc prepared time).y := by
  apply Fraction.Field.mul_right_cancel_of_ne
    (Purelib.RationalFunctions.Curve.Canonical.Circle.denominator_real_nonzero time)
  have x := ArcChord.arc_x_product prepared time
  have y := ArcChord.arc_y_product prepared time
  calc
    _ = (time ^ 2 + 1) - (ArcChord.arc prepared time).x * (time ^ 2 + 1) := by ring1
    _ = (time ^ 2 + 1) - (1 - time ^ 2) := by rewrite [x]; rfl
    _ = time * (2 * time) := by ring1
    _ = time * ((ArcChord.arc prepared time).y * (time ^ 2 + 1)) := by rewrite [y]; rfl
    _ = _ := by ring1

/-- The original non-axis polygon point has its computed time between the original endpoint times.

The proof uses its original nonnegative arc coefficients and the exact
circle axis-gap identity, including zero endpoint coefficients.
-/
theorem time_bounds (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (a b c d : Rational) (aLower : 0 ≤ a) (ab : a ≤ b) (bUpper : b ≤ 1)
    (cLower : 0 ≤ c) (cd : c ≤ d) (dUpper : d ≤ 1)
    {point : Point Rational} (member : Contains prepared a b c d point)
    (nonaxis : point ≠ Quadrant.axis index) :
    c ≤ (Cap.coordinates index point).y ∧ (Cap.coordinates index point).y ≤ d := by
  let r := (Cap.coordinates index point).x
  let t := (Cap.coordinates index point).y
  have positive := coordinates_positive prepared a b c d aLower ab bUpper cLower cd dUpper member nonaxis
  have recovered := (coordinates_readback prepared a b c d aLower ab bUpper cLower cd dUpper member).2.2.2.2
  obtain ⟨first, last, hf, hl, _, _, original⟩ := arc_coefficients prepared a b c d aLower ab member
  have arc_eq (s : Rational) : Quadrant.unrotate index (boundaries.point index 1 s) = ArcChord.arc prepared s := by
    rewrite [ArcChord.arc_readback, boundaries.arc_coordinates, Quadrant.unrotate_rotate]
    rfl
  have axis : Quadrant.unrotate index (Quadrant.axis index) = (⟨1, 0⟩ : Point Rational) := by
    change Quadrant.unrotate index (Quadrant.rotate index (⟨1, 0⟩ : Point Rational)) = _
    exact Quadrant.unrotate_rotate index _
  have pointReading := congrArg (Quadrant.unrotate index) original
  rewrite [unrotate_three, axis, arc_eq c, arc_eq d] at pointReading
  have inverseReading := congrArg (Quadrant.unrotate index) recovered
  change ArcChord.cap prepared r t = Quadrant.unrotate index point at inverseReading
  have reading := inverseReading.trans pointReading.symm
  rewrite [ArcChord.cap_readback] at reading
  have x := congrArg Point.x reading
  have y := congrArg Point.y reading
  change 1 - r + r * (ArcChord.arc prepared t).x =
    (1 - first - last) * 1 + first * (ArcChord.arc prepared c).x + last * (ArcChord.arc prepared d).x at x
  change r * (ArcChord.arc prepared t).y =
    (1 - first - last) * 0 + first * (ArcChord.arc prepared c).y + last * (ArcChord.arc prepared d).y at y
  have cy := arc_y_nonnegative prepared c cLower
  have dy := arc_y_nonnegative prepared d (cLower.trans cd)
  have py : 0 < r * (ArcChord.arc prepared t).y :=
    Arithmetic.mul_pos_direct positive.1 (arc_y_positive prepared t positive.2)
  have gap : t * (r * (ArcChord.arc prepared t).y) =
      first * c * (ArcChord.arc prepared c).y + last * d * (ArcChord.arc prepared d).y := by
    calc
      _ = r * (1 - (ArcChord.arc prepared t).x) := by rewrite [arc_gap]; ring1
      _ = 1 - (1 - r + r * (ArcChord.arc prepared t).x) := by ring1
      _ = 1 - ((1 - first - last) * 1 + first * (ArcChord.arc prepared c).x +
          last * (ArcChord.arc prepared d).x) := by rewrite [x]; rfl
      _ = first * (1 - (ArcChord.arc prepared c).x) + last * (1 - (ArcChord.arc prepared d).x) := by ring1
      _ = _ := by rewrite [arc_gap, arc_gap]; ring1
  have hLower : c * (r * (ArcChord.arc prepared t).y) ≤ t * (r * (ArcChord.arc prepared t).y) := by
    apply Arithmetic.le_of_sub_nonneg_direct
    have nonnegative := Arithmetic.mul_nonneg_direct (Arithmetic.mul_nonneg_direct hl dy)
      (Arithmetic.sub_nonneg_direct cd)
    have identity : t * (r * (ArcChord.arc prepared t).y) - c * (r * (ArcChord.arc prepared t).y) =
        (last * (ArcChord.arc prepared d).y) * (d - c) := by rewrite [gap, y]; ring1
    exact identity.symm ▸ nonnegative
  have hUpper : t * (r * (ArcChord.arc prepared t).y) ≤ d * (r * (ArcChord.arc prepared t).y) := by
    apply Arithmetic.le_of_sub_nonneg_direct
    have nonnegative := Arithmetic.mul_nonneg_direct (Arithmetic.mul_nonneg_direct hf cy)
      (Arithmetic.sub_nonneg_direct cd)
    have identity : d * (r * (ArcChord.arc prepared t).y) - t * (r * (ArcChord.arc prepared t).y) =
        (first * (ArcChord.arc prepared c).y) * (d - c) := by rewrite [gap, y]; ring1
    exact identity.symm ▸ nonnegative
  exact ⟨Arithmetic.le_of_mul_le_mul_right_direct hLower py,
    Arithmetic.le_of_mul_le_mul_right_direct hUpper py⟩

/-- A denominator-cleared linear reading of the original circle arc. -/
private theorem arc_functional (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (c d s : Rational) :
    ((c * d - 1) * (1 - (ArcChord.arc prepared s).x) +
      (c + d) * (ArcChord.arc prepared s).y) * (s ^ 2 + 1) =
    2 * s * (c + d - (1 - c * d) * s) := by
  calc
    _ = (c * d - 1) * ((s ^ 2 + 1) - (ArcChord.arc prepared s).x * (s ^ 2 + 1)) +
        (c + d) * ((ArcChord.arc prepared s).y * (s ^ 2 + 1)) := by ring1
    _ = _ := by rewrite [ArcChord.arc_x_product, ArcChord.arc_y_product]; ring1

/-- Both original endpoint rays have the same linear reading. -/
private theorem arc_functional_endpoint (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (c d s : Rational) (endpoint : s = c ∨ s = d) :
    (c * d - 1) * (1 - (ArcChord.arc prepared s).x) +
      (c + d) * (ArcChord.arc prepared s).y = 2 * c * d := by
  apply Fraction.Field.mul_right_cancel_of_ne
    (Purelib.RationalFunctions.Curve.Canonical.Circle.denominator_real_nonzero s)
  calc
    _ = 2 * s * (c + d - (1 - c * d) * s) := arc_functional prepared c d s
    _ = (2 * c * d) * (s ^ 2 + 1) := by rcases endpoint with rfl | rfl <;> ring1

/-- The original non-axis polygon radius is its retained arc-coefficient sum times the same-ray factor.

The point and coefficients are those obtained from its original polygon
membership. Positive endpoint time makes the exact factor denominator nonzero.
-/
theorem radius_factor (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (a b c d : Rational) (aLower : 0 ≤ a) (ab : a ≤ b) (bUpper : b ≤ 1)
    (cPositive : 0 < c) (cd : c ≤ d) (dUpper : d ≤ 1)
    {point : Point Rational} (member : Contains prepared a b c d point)
    (nonaxis : point ≠ Quadrant.axis index) :
    ∃ first last : Rational, 0 ≤ first ∧ 0 ≤ last ∧ a ≤ first + last ∧ first + last ≤ b ∧
      Affine.affineCombinationThree (1 - first - last) (Quadrant.axis index)
        first (boundaries.point index 1 c) last (boundaries.point index 1 d) = point ∧
      (Cap.coordinates index point).x = (first + last) * RayChord.factor c (Cap.coordinates index point).y d := by
  let r := (Cap.coordinates index point).x
  let t := (Cap.coordinates index point).y
  have times := time_bounds prepared a b c d aLower ab bUpper cPositive.le cd dUpper member nonaxis
  have denominatorPositive := (RayChord.denominator_bounds c t d cPositive times.1 times.2).1
  have recovered := (coordinates_readback prepared a b c d aLower ab bUpper cPositive.le cd dUpper member).2.2.2.2
  obtain ⟨first, last, hf, hl, lower, upper, original⟩ := arc_coefficients prepared a b c d aLower ab member
  refine ⟨first, last, hf, hl, lower, upper, original, ?_⟩
  have arc_eq (s : Rational) : Quadrant.unrotate index (boundaries.point index 1 s) = ArcChord.arc prepared s := by
    rewrite [ArcChord.arc_readback, boundaries.arc_coordinates, Quadrant.unrotate_rotate]
    rfl
  have axis : Quadrant.unrotate index (Quadrant.axis index) = (⟨1, 0⟩ : Point Rational) := by
    change Quadrant.unrotate index (Quadrant.rotate index (⟨1, 0⟩ : Point Rational)) = _
    exact Quadrant.unrotate_rotate index _
  have pointReading := congrArg (Quadrant.unrotate index) original
  rewrite [unrotate_three, axis, arc_eq c, arc_eq d] at pointReading
  have inverseReading := congrArg (Quadrant.unrotate index) recovered
  change ArcChord.cap prepared r t = Quadrant.unrotate index point at inverseReading
  have reading := inverseReading.trans pointReading.symm
  rewrite [ArcChord.cap_readback] at reading
  have x := congrArg Point.x reading
  have y := congrArg Point.y reading
  change 1 - r + r * (ArcChord.arc prepared t).x =
    (1 - first - last) * 1 + first * (ArcChord.arc prepared c).x + last * (ArcChord.arc prepared d).x at x
  change r * (ArcChord.arc prepared t).y =
    (1 - first - last) * 0 + first * (ArcChord.arc prepared c).y + last * (ArcChord.arc prepared d).y at y
  let f := fun s : Rational => (c * d - 1) * (1 - (ArcChord.arc prepared s).x) +
    (c + d) * (ArcChord.arc prepared s).y
  have ft : f t * (t ^ 2 + 1) = 2 * RayChord.denominator c t d := by
    dsimp only [f, RayChord.denominator]
    have h := arc_functional prepared c d t
    exact h.trans (by ring1)
  have fc : f c = 2 * c * d := arc_functional_endpoint prepared c d c (Or.inl rfl)
  have fd : f d = 2 * c * d := arc_functional_endpoint prepared c d d (Or.inr rfl)
  have readingFunctional : r * f t = (first + last) * (2 * c * d) := by
    calc
      _ = (c * d - 1) * (1 - (1 - r + r * (ArcChord.arc prepared t).x)) +
          (c + d) * (r * (ArcChord.arc prepared t).y) := by dsimp only [f]; ring1
      _ = (c * d - 1) * (1 - ((1 - first - last) * 1 + first * (ArcChord.arc prepared c).x +
          last * (ArcChord.arc prepared d).x)) +
          (c + d) * ((1 - first - last) * 0 + first * (ArcChord.arc prepared c).y +
            last * (ArcChord.arc prepared d).y) := by rewrite [x, y]; rfl
      _ = first * f c + last * f d := by dsimp only [f]; ring1
      _ = _ := by rewrite [fc, fd]; ring1
  have product : r * RayChord.denominator c t d = (first + last) * RayChord.numerator c t d := by
    apply Fraction.Field.mul_right_cancel_of_ne (by decide : (2 : Rational) ≠ 0)
    calc
      _ = r * (f t * (t ^ 2 + 1)) := by rewrite [ft]; ring1
      _ = (r * f t) * (t ^ 2 + 1) := by ring1
      _ = ((first + last) * (2 * c * d)) * (t ^ 2 + 1) := by rewrite [readingFunctional]; rfl
      _ = _ := by dsimp only [RayChord.numerator]; ring1
  apply Fraction.Field.mul_right_cancel_of_ne denominatorPositive.ne'
  calc
    _ = (first + last) * RayChord.numerator c t d := product
    _ = (first + last) * (RayChord.factor c t d * RayChord.denominator c t d) := by
      change _ = (first + last) * ((RayChord.numerator c t d / RayChord.denominator c t d) * _)
      rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ denominatorPositive.ne']
      rfl
    _ = _ := by ring1

/-- Classify an original non-axis polygon point by its original same-ray parameters.

The computed cap coordinates recover the same point. Its time lies between
the original endpoint times, and its radius is bounded by the two original
scales times the exact ray-chord factor. The nonnegative arc coefficients
and their original point readback are retained as witnesses.
-/
theorem classify (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (a b c d : Rational) (aLower : 0 ≤ a) (ab : a ≤ b) (bUpper : b ≤ 1)
    (cPositive : 0 < c) (cd : c ≤ d) (dUpper : d ≤ 1)
    {point : Point Rational} (member : Contains prepared a b c d point)
    (nonaxis : point ≠ Quadrant.axis index) :
    ∃ first last : Rational, 0 ≤ first ∧ 0 ≤ last ∧ a ≤ first + last ∧ first + last ≤ b ∧
      Affine.affineCombinationThree (1 - first - last) (Quadrant.axis index)
        first (boundaries.point index 1 c) last (boundaries.point index 1 d) = point ∧
      c ≤ (Cap.coordinates index point).y ∧ (Cap.coordinates index point).y ≤ d ∧
      (Cap.coordinates index point).x = (first + last) * RayChord.factor c (Cap.coordinates index point).y d ∧
      a * RayChord.factor c (Cap.coordinates index point).y d ≤ (Cap.coordinates index point).x ∧
      (Cap.coordinates index point).x ≤ b * RayChord.factor c (Cap.coordinates index point).y d ∧
      (Map.ofPrepared prepared).eval (Cap.coordinates index point) = point := by
  have times := time_bounds prepared a b c d aLower ab bUpper cPositive.le cd dUpper member nonaxis
  obtain ⟨first, last, hf, hl, lower, upper, original, radius⟩ :=
    radius_factor prepared a b c d aLower ab bUpper cPositive cd dUpper member nonaxis
  have factor := (RayChord.factor_bounds c (Cap.coordinates index point).y d cPositive times.1 times.2).1
  have lowerRadius := Arithmetic.mul_le_mul_of_nonneg_right_direct lower factor
  have upperRadius := Arithmetic.mul_le_mul_of_nonneg_right_direct upper factor
  exact ⟨first, last, hf, hl, lower, upper, original, times.1, times.2, radius,
    lowerRadius.trans_eq radius.symm, radius.trans_le upperRadius,
    (coordinates_readback prepared a b c d aLower ab bUpper cPositive.le cd dUpper member).2.2.2.2⟩

/-- A polygon whose two endpoint times are zero consists of the original axis. -/
theorem zero_times_axis (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (a b : Rational) (aLower : 0 ≤ a) (ab : a ≤ b) {point : Point Rational}
    (member : Contains prepared a b 0 0 point) : point = Quadrant.axis index := by
  obtain ⟨first, last, _, _, _, _, original⟩ := arc_coefficients prepared a b 0 0 aLower ab member
  have zeroArc : boundaries.point index 1 0 = Quadrant.axis index := by
    rewrite [boundaries.arc_coordinates]
    have reading : (⟨(1 - (0 : Rational) ^ 2) / ((0 : Rational) ^ 2 + 1),
        2 * (0 : Rational) / ((0 : Rational) ^ 2 + 1)⟩ : Point Rational) = ⟨1, 0⟩ := by decide
    rewrite [reading]
    rfl
  apply original.symm.trans
  rewrite [zeroArc]
  apply Point.ext <;> dsimp only [Affine.affineCombinationThree] <;> ring1

/-- A polygon whose two endpoint scales are zero consists of the original axis. -/
theorem zero_scales_axis (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (c d : Rational) {point : Point Rational} (member : Contains prepared 0 0 c d point) :
    point = Quadrant.axis index := by
  obtain ⟨u, v, w, z, _, _, _, _, mass, _, _, _, reading⟩ :=
    corner_weights prepared 0 0 c d (by decide) member
  have zeroEval (time : Rational) : (ofPrepared prepared).eval ⟨0, time⟩ = Quadrant.axis index := by
    rewrite [Map.eval]
    exact Cap.parameterize_zero boundaries index time
  rewrite [zeroEval c, zeroEval d] at reading
  apply reading.symm.trans
  apply Point.ext
  · change u * (Quadrant.axis index).x + v * (Quadrant.axis index).x +
      w * (Quadrant.axis index).x + z * (Quadrant.axis index).x = (Quadrant.axis index).x
    calc
      _ = (u + v + w + z) * (Quadrant.axis index).x := by ring1
      _ = _ := by rewrite [mass]; ring1
  · change u * (Quadrant.axis index).y + v * (Quadrant.axis index).y +
      w * (Quadrant.axis index).y + z * (Quadrant.axis index).y = (Quadrant.axis index).y
    calc
      _ = (u + v + w + z) * (Quadrant.axis index).y := by ring1
      _ = _ := by rewrite [mass]; ring1

end Purelib.Geometry.Space.Sphere.Stereographic.Sector.Cap.Map.RadialPolygon
