module

import Purelib.Geometry.Triangles.BoxSeparation
import Purelib.Tactic.Ring

/-! An ordinary-import client of strict rational box segment containment. -/

namespace TestPurelib.Geometry.TriangleBoxSeparation

open Purelib.Data.Rat
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point
open Purelib.Geometry.Plane.Point.Vector (displacement)
open Purelib.Geometry.Plane.Point.Determinant (positionDeterminant)
open Purelib.Geometry.Triangles (LiesOnTriangle)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Triangles.BoxSeparation

/-- An arbitrary original segment between strict box points stays strictly inside. -/
theorem arbitrary_segment (box : Box) (p q : Point Fraction.Rational)
    (hp : box.StrictContains (boxPoint p)) (hq : box.StrictContains (boxPoint q))
    (t : Fraction.Rational) (lower : 0 ≤ t) (upper : t ≤ 1) :
    box.StrictContains (boxPoint (Affine.affineCombination (1 - t) p t q)) :=
  strict_segment box p q hp hq t lower upper

/-- An ordinary-import client retains the original vertices and zero-weight edge witness. -/
theorem arbitrary_zero_weight (p a b c : Point Fraction.Rational) (u v w : Fraction.Rational)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (sum : u + v + w = 1)
    (reading : Affine.affineCombinationThree u a v b w c = p)
    (zero : u = 0 ∨ v = 0 ∨ w = 0) :
    ∃ t : Fraction.Rational, 0 ≤ t ∧ t ≤ 1 ∧
      (Affine.affineCombination (1 - t) a t b = p ∨
       Affine.affineCombination (1 - t) b t c = p ∨
       Affine.affineCombination (1 - t) c t a = p) :=
  edge_of_zero_weight p a b c u v w hu hv hw sum reading zero

/-- The diagonal edge of the tangent unit-box triangle avoids the open box. -/
theorem tangent_diagonal (t : Fraction.Rational) :
    ¬ Box.unit.StrictContains (boxPoint (Affine.affineCombination (1 - t)
      (⟨2, 0⟩ : Point Fraction.Rational) t ⟨0, 2⟩)) := by
  intro inside
  have sum := Purelib.Data.Rat.Fraction.Order.Arithmetic.add_lt_add_direct inside.2.1 inside.2.2.2
  have boundary :
      (boxPoint (Affine.affineCombination (1 - t) (⟨2, 0⟩ : Point Fraction.Rational) t ⟨0, 2⟩)).re +
      (boxPoint (Affine.affineCombination (1 - t) (⟨2, 0⟩ : Point Fraction.Rational) t ⟨0, 2⟩)).im =
        (1 : Fraction.Rational) + 1 := by
    dsimp only [boxPoint, Affine.affineCombination]
    ring1
  change _ < (1 : Fraction.Rational) + 1 at sum
  rw [boundary] at sum
  exact sum.2 (Purelib.Data.Rat.Fraction.Order.Basic.le_refl _)

/-- Every strict unit-box point is outside the concrete diagonal-tangent triangle. -/
theorem tangent_triangle_outside (p : Point Fraction.Rational)
    (inside : Box.unit.StrictContains (boxPoint p)) :
    ¬ Purelib.Geometry.Triangles.LiesOnTriangle p ⟨2, 0⟩ ⟨0, 2⟩ ⟨2, 2⟩ := by
  intro member
  obtain ⟨u, v, w, _, _, hw, normalized, reading⟩ := member
  have sum : p.x + p.y = (1 : Fraction.Rational) + 1 + 2 * w := by
    rw [← reading]
    have uEq : u = 1 - v - w := by
      calc
        u = (u + v + w) - v - w := by ring1
        _ = 1 - v - w := by rw [normalized]
    rw [uEq]
    dsimp only [Affine.affineCombinationThree]
    ring1
  have nonnegative : (0 : Fraction.Rational) ≤ 2 * w :=
    Purelib.Data.Rat.Fraction.Order.Arithmetic.mul_nonneg_direct (by decide) hw
  have lower : (1 : Fraction.Rational) + 1 ≤ p.x + p.y := by
    have shifted := Purelib.Data.Rat.Fraction.Order.Arithmetic.add_le_add_right_direct
      nonnegative ((1 : Fraction.Rational) + 1)
    have left : (0 : Fraction.Rational) + (1 + 1) = 1 + 1 := by ring1
    have right : 2 * w + (1 + 1) = 1 + 1 + 2 * w := by ring1
    rw [left, right, ← sum] at shifted
    exact shifted
  have upper := Purelib.Data.Rat.Fraction.Order.Arithmetic.add_lt_add_direct inside.2.1 inside.2.2.2
  change p.x + p.y < (1 : Fraction.Rational) + 1 at upper
  exact upper.2 lower

/-- An ordinary-import client retains both original vertices and the actual outside query. -/
theorem arbitrary_nonzero (box : Box) (p q a b c : Point Fraction.Rational)
    (nonzero : positionDeterminant (displacement c a) (displacement c b) ≠ 0)
    (pInside : box.StrictContains (boxPoint p)) (qInside : box.StrictContains (boxPoint q))
    (qOutside : ¬ LiesOnTriangle q a b c)
    (avoidAB : ∀ t : Fraction.Rational, 0 ≤ t → t ≤ 1 →
      ¬ box.StrictContains (boxPoint (Affine.affineCombination (1 - t) a t b)))
    (avoidBC : ∀ t : Fraction.Rational, 0 ≤ t → t ≤ 1 →
      ¬ box.StrictContains (boxPoint (Affine.affineCombination (1 - t) b t c)))
    (avoidCA : ∀ t : Fraction.Rational, 0 ≤ t → t ≤ 1 →
      ¬ box.StrictContains (boxPoint (Affine.affineCombination (1 - t) c t a))) :
    ¬ LiesOnTriangle p a b c :=
  outside_of_nonzero_area box p q a b c nonzero pInside qInside qOutside avoidAB avoidBC avoidCA

/-- The complete classification accepts arbitrary original vertices and query. -/
theorem arbitrary (box : Box) (p q a b c : Point Fraction.Rational)
    (pInside : box.StrictContains (boxPoint p)) (qInside : box.StrictContains (boxPoint q))
    (qOutside : ¬ LiesOnTriangle q a b c)
    (avoidAB : ∀ t : Fraction.Rational, 0 ≤ t → t ≤ 1 →
      ¬ box.StrictContains (boxPoint (Affine.affineCombination (1 - t) a t b)))
    (avoidBC : ∀ t : Fraction.Rational, 0 ≤ t → t ≤ 1 →
      ¬ box.StrictContains (boxPoint (Affine.affineCombination (1 - t) b t c)))
    (avoidCA : ∀ t : Fraction.Rational, 0 ≤ t → t ≤ 1 →
      ¬ box.StrictContains (boxPoint (Affine.affineCombination (1 - t) c t a))) :
    ¬ LiesOnTriangle p a b c :=
  outside box p q a b c pInside qInside qOutside avoidAB avoidBC avoidCA

/-- The original diagonal-tangent triangle is classified using the computed outside query. -/
theorem tangent_via_nonzero (p : Point Fraction.Rational)
    (inside : Box.unit.StrictContains (boxPoint p)) :
    ¬ LiesOnTriangle p ⟨2, 0⟩ ⟨0, 2⟩ ⟨2, 2⟩ := by
  let a : Point Fraction.Rational := ⟨2, 0⟩
  let b : Point Fraction.Rational := ⟨0, 2⟩
  let c : Point Fraction.Rational := ⟨2, 2⟩
  let q : Point Fraction.Rational := ⟨1 / 2, 1 / 2⟩
  have qInside : Box.unit.StrictContains (boxPoint q) := by
    change (0 : Fraction.Rational) < 1 / 2 ∧ 1 / 2 < 1 ∧ 0 < 1 / 2 ∧ 1 / 2 < 1
    exact ⟨by decide, by decide, by decide, by decide⟩
  have qOutside : ¬ LiesOnTriangle q a b c := tangent_triangle_outside q qInside
  apply outside Box.unit p q a b c inside qInside qOutside
  · intro t _ _
    exact tangent_diagonal t
  · intro t _ _ strict
    have boundary : (boxPoint (Affine.affineCombination (1 - t) b t c)).im = 2 := by
      dsimp only [a, b, c, boxPoint, Affine.affineCombination]
      ring1
    have upper := strict.2.2.2
    change (boxPoint (Affine.affineCombination (1 - t) b t c)).im < 1 at upper
    rw [boundary] at upper
    exact (by decide : ¬ ((2 : Fraction.Rational) < 1)) upper
  · intro t _ _ strict
    have boundary : (boxPoint (Affine.affineCombination (1 - t) c t a)).re = 2 := by
      dsimp only [a, b, c, boxPoint, Affine.affineCombination]
      ring1
    have upper := strict.2.1
    change (boxPoint (Affine.affineCombination (1 - t) c t a)).re < 1 at upper
    rw [boundary] at upper
    exact (by decide : ¬ ((2 : Fraction.Rational) < 1)) upper

/-- A horizontal closed edge at height two avoids the strict unit box. -/
private theorem horizontal_edge_avoids (a b : Point Fraction.Rational)
    (ha : a.y = 2) (hb : b.y = 2) (t : Fraction.Rational) :
    ¬ Box.unit.StrictContains (boxPoint (Affine.affineCombination (1 - t) a t b)) := by
  intro inside
  have height : (boxPoint (Affine.affineCombination (1 - t) a t b)).im = 2 := by
    dsimp only [boxPoint, Affine.affineCombination]
    rw [ha, hb]
    ring1
  have upper := inside.2.2.2
  change (boxPoint (Affine.affineCombination (1 - t) a t b)).im < 1 at upper
  rw [height] at upper
  exact (by decide : ¬ ((2 : Fraction.Rational) < 1)) upper

/-- Collinear height-two vertices, including repetitions, use the all-input classification. -/
theorem horizontal_triangle_outside (p a b c : Point Fraction.Rational)
    (inside : Box.unit.StrictContains (boxPoint p))
    (ha : a.y = 2) (hb : b.y = 2) (hc : c.y = 2) :
    ¬ LiesOnTriangle p a b c := by
  let q : Point Fraction.Rational := ⟨1 / 2, 1 / 2⟩
  have qInside : Box.unit.StrictContains (boxPoint q) := by
    change (0 : Fraction.Rational) < 1 / 2 ∧ 1 / 2 < 1 ∧ 0 < 1 / 2 ∧ 1 / 2 < 1
    exact ⟨by decide, by decide, by decide, by decide⟩
  have qOutside : ¬ LiesOnTriangle q a b c := by
    intro member
    obtain ⟨u, v, w, _, _, _, normalized, reading⟩ := member
    have height : q.y = 2 := by
      rw [← reading]
      dsimp only [Affine.affineCombinationThree]
      rw [ha, hb, hc]
      calc
        _ = (u + v + w) * 2 := by ring1
        _ = 2 := by rw [normalized]; ring1
    change (1 : Fraction.Rational) / 2 = 2 at height
    exact (by decide : (1 : Fraction.Rational) / 2 ≠ 2) height
  exact outside Box.unit p q a b c inside qInside qOutside
    (fun t _ _ => horizontal_edge_avoids a b ha hb t)
    (fun t _ _ => horizontal_edge_avoids b c hb hc t)
    (fun t _ _ => horizontal_edge_avoids c a hc ha t)

/-- A fully repeated original vertex is covered by the same classification. -/
theorem repeated_vertex_outside (p : Point Fraction.Rational)
    (inside : Box.unit.StrictContains (boxPoint p)) :
    ¬ LiesOnTriangle p ⟨2, 2⟩ ⟨2, 2⟩ ⟨2, 2⟩ :=
  horizontal_triangle_outside p ⟨2, 2⟩ ⟨2, 2⟩ ⟨2, 2⟩ inside rfl rfl rfl

end TestPurelib.Geometry.TriangleBoxSeparation
