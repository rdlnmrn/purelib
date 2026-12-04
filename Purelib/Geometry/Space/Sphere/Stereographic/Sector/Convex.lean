module

public import Purelib.Geometry.Space.Sphere.Stereographic.Sector
public import Purelib.Geometry.Triangles.Containment
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Convexity of the original closed disk sectors

The original three points and their rational barycentric weights give the
same sector membership, including zero weights and degenerate triangles.
-/

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic.Sector

open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Plane.Point
open Purelib.Geometry.Triangles (LiesOnTriangle)

/-- Nonnegative barycentric weights retain the original sector of three points.

The squared radius is bounded by the weighted original radii using the
finite variance identity. Inverse rotation preserves the weighted coordinates.
No nondegeneracy or strict positivity is required.
-/
theorem contains_affineCombinationThree (index : Quadrant) (first second third : Point Rational)
    (firstInside : Contains index first) (secondInside : Contains index second)
    (thirdInside : Contains index third) (a b c : Rational)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (mass : a + b + c = 1) :
    Contains index (Affine.affineCombinationThree a first b second c third) := by
  have radius (point : Point Rational) (inside : Contains index point) :
      point.x * point.x + point.y * point.y ≤ 1 := by
    have h := inside.1
    change radiusSquared.eval (Point.environment point) ≤ 1 at h
    rewrite [radiusSquared_eval] at h
    exact h
  have boundA := Arithmetic.mul_le_mul_of_nonneg_left_direct (radius first firstInside) ha
  have boundB := Arithmetic.mul_le_mul_of_nonneg_left_direct (radius second secondInside) hb
  have boundC := Arithmetic.mul_le_mul_of_nonneg_left_direct (radius third thirdInside) hc
  have energy := Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct boundA boundB) boundC
  have energyBound : a * (first.x * first.x + first.y * first.y) +
      b * (second.x * second.x + second.y * second.y) +
      c * (third.x * third.x + third.y * third.y) ≤ 1 := by
    apply energy.trans_eq
    calc
      a * 1 + b * 1 + c * 1 = a + b + c := by ring1
      _ = 1 := mass
  have nonnegative (p q : Point Rational) :
      0 ≤ (p.x - q.x) * (p.x - q.x) + (p.y - q.y) * (p.y - q.y) := by
    have x := Arithmetic.sq_nonneg_direct (p.x - q.x)
    have y := Arithmetic.sq_nonneg_direct (p.y - q.y)
    rewrite [pow_two] at x y
    have h := Arithmetic.add_le_add_direct x y
    exact (show (0 : Rational) = 0 + 0 by ring1).trans_le h
  have variance := Arithmetic.add_le_add_direct
    (Arithmetic.add_le_add_direct
      (Arithmetic.mul_nonneg_direct (Arithmetic.mul_nonneg_direct ha hb) (nonnegative first second))
      (Arithmetic.mul_nonneg_direct (Arithmetic.mul_nonneg_direct ha hc) (nonnegative first third)))
    (Arithmetic.mul_nonneg_direct (Arithmetic.mul_nonneg_direct hb hc) (nonnegative second third))
  have varianceNonnegative : 0 ≤
      a * b * ((first.x - second.x) * (first.x - second.x) + (first.y - second.y) * (first.y - second.y)) +
      a * c * ((first.x - third.x) * (first.x - third.x) + (first.y - third.y) * (first.y - third.y)) +
      b * c * ((second.x - third.x) * (second.x - third.x) + (second.y - third.y) * (second.y - third.y)) :=
    (show (0 : Rational) = (0 + 0) + 0 by ring1).trans_le variance
  constructor
  · change radiusSquared.eval (Point.environment (Affine.affineCombinationThree a first b second c third)) ≤ 1
    rewrite [radiusSquared_eval]
    apply (Arithmetic.le_of_sub_nonneg_direct ?_).trans energyBound
    have identity :
        (a * (first.x * first.x + first.y * first.y) + b * (second.x * second.x + second.y * second.y) +
          c * (third.x * third.x + third.y * third.y)) -
        ((Affine.affineCombinationThree a first b second c third).x *
          (Affine.affineCombinationThree a first b second c third).x +
          (Affine.affineCombinationThree a first b second c third).y *
          (Affine.affineCombinationThree a first b second c third).y) =
        a * b * ((first.x - second.x) * (first.x - second.x) + (first.y - second.y) * (first.y - second.y)) +
        a * c * ((first.x - third.x) * (first.x - third.x) + (first.y - third.y) * (first.y - third.y)) +
        b * c * ((second.x - third.x) * (second.x - third.x) + (second.y - third.y) * (second.y - third.y)) := by
      dsimp only [Affine.affineCombinationThree]
      calc
        _ = (a + b + c) * (a * (first.x * first.x + first.y * first.y) +
            b * (second.x * second.x + second.y * second.y) + c * (third.x * third.x + third.y * third.y)) -
            ((a * first.x + b * second.x + c * third.x) * (a * first.x + b * second.x + c * third.x) +
              (a * first.y + b * second.y + c * third.y) * (a * first.y + b * second.y + c * third.y)) := by
                rewrite [mass]; ring1
        _ = _ := by ring1
    exact identity.symm ▸ varianceNonnegative
  · change 0 ≤ (Quadrant.unrotate index (Affine.affineCombinationThree a first b second c third)).x ∧
      0 ≤ (Quadrant.unrotate index (Affine.affineCombinationThree a first b second c third)).y
    have rotation : Quadrant.unrotate index (Affine.affineCombinationThree a first b second c third) =
        Affine.affineCombinationThree a (Quadrant.unrotate index first) b (Quadrant.unrotate index second)
          c (Quadrant.unrotate index third) := by
      let ab : Point Rational := ⟨(Vector.scale a first).x + (Vector.scale b second).x,
        (Vector.scale a first).y + (Vector.scale b second).y⟩
      change Quadrant.unrotate index
        ⟨ab.x + (Vector.scale c third).x, ab.y + (Vector.scale c third).y⟩ = _
      rewrite [Quadrant.unrotate_add]
      change (⟨(Quadrant.unrotate index ⟨(Vector.scale a first).x + (Vector.scale b second).x,
          (Vector.scale a first).y + (Vector.scale b second).y⟩).x +
            (Quadrant.unrotate index (Vector.scale c third)).x,
        (Quadrant.unrotate index ⟨(Vector.scale a first).x + (Vector.scale b second).x,
          (Vector.scale a first).y + (Vector.scale b second).y⟩).y +
            (Quadrant.unrotate index (Vector.scale c third)).y⟩ : Point Rational) = _
      rewrite [Quadrant.unrotate_add, Quadrant.unrotate_scale, Quadrant.unrotate_scale,
        Quadrant.unrotate_scale]
      rfl
    rewrite [rotation]
    constructor <;> dsimp only [Affine.affineCombinationThree]
    · have h := Arithmetic.add_le_add_direct
        (Arithmetic.add_le_add_direct (Arithmetic.mul_nonneg_direct ha firstInside.2.1)
          (Arithmetic.mul_nonneg_direct hb secondInside.2.1)) (Arithmetic.mul_nonneg_direct hc thirdInside.2.1)
      exact (show (0 : Rational) = (0 + 0) + 0 by ring1).trans_le h
    · have h := Arithmetic.add_le_add_direct
        (Arithmetic.add_le_add_direct (Arithmetic.mul_nonneg_direct ha firstInside.2.2)
          (Arithmetic.mul_nonneg_direct hb secondInside.2.2)) (Arithmetic.mul_nonneg_direct hc thirdInside.2.2)
      exact (show (0 : Rational) = (0 + 0) + 0 by ring1).trans_le h

/-- Every point of the original closed triangle remains in the same sector as its three vertices. -/
theorem contains_triangle (index : Quadrant) {point first second third : Point Rational}
    (firstInside : Contains index first) (secondInside : Contains index second)
    (thirdInside : Contains index third) (member : LiesOnTriangle point first second third) : Contains index point := by
  obtain ⟨a, b, c, ha, hb, hc, mass, readback⟩ := member
  exact readback ▸ contains_affineCombinationThree index first second third firstInside secondInside thirdInside
    a b c ha hb hc mass

end Purelib.Geometry.Space.Sphere.Stereographic.Sector
