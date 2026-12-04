module

import Purelib.Geometry.Triangles.BoxSeparation.ClosedCoverage
import Purelib.Tactic.Ring

/-! Ordinary clients of closed-box triangle coverage, including a tangent corner. -/

namespace TestPurelib.Geometry.TriangleClosedBoxCoverage

open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point
open Purelib.Geometry.Plane.Point.Vector (displacement)
open Purelib.Geometry.Plane.Point.Determinant (positionDeterminant)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.Gaussian
open Purelib.Geometry.Triangles (LiesOnTriangle)
open Purelib.Geometry.Triangles.BoxSeparation
open Purelib.Geometry.Triangles.Crossing.Chain (point)

/-- An arbitrary closed box point retains membership in the original ordered triangle. -/
theorem arbitrary (box : Box) (q p a b c : Point Fraction.Rational)
    (area : positionDeterminant (displacement c a) (displacement c b) ≠ 0)
    (qBox : box.StrictContains (boxPoint q)) (qTriangle : LiesOnTriangle q a b c)
    (pBox : box.Contains (boxPoint p))
    (ab : ∀ t : Fraction.Rational, 0 ≤ t → t ≤ 1 →
      ¬ box.StrictContains (boxPoint (Affine.affineCombination (1 - t) a t b)))
    (bc : ∀ t : Fraction.Rational, 0 ≤ t → t ≤ 1 →
      ¬ box.StrictContains (boxPoint (Affine.affineCombination (1 - t) b t c)))
    (ca : ∀ t : Fraction.Rational, 0 ≤ t → t ≤ 1 →
      ¬ box.StrictContains (boxPoint (Affine.affineCombination (1 - t) c t a))) :
    LiesOnTriangle p a b c := closed_coverage box q p a b c area qBox qTriangle pBox ab bc ca

/-- The same input data produces the original four insertion corner witnesses. -/
theorem arbitrary_corners (box : Box) (q a b c : Point Fraction.Rational)
    (area : positionDeterminant (displacement c a) (displacement c b) ≠ 0)
    (qBox : box.StrictContains (boxPoint q)) (qTriangle : LiesOnTriangle q a b c)
    (ab : ∀ t : Fraction.Rational, 0 ≤ t → t ≤ 1 →
      ¬ box.StrictContains (boxPoint (Affine.affineCombination (1 - t) a t b)))
    (bc : ∀ t : Fraction.Rational, 0 ≤ t → t ≤ 1 →
      ¬ box.StrictContains (boxPoint (Affine.affineCombination (1 - t) b t c)))
    (ca : ∀ t : Fraction.Rational, 0 ≤ t → t ≤ 1 →
      ¬ box.StrictContains (boxPoint (Affine.affineCombination (1 - t) c t a))) :
    ∀ i : Fin 4, LiesOnTriangle (point (Corners.sideStart box i)) a b c :=
  corner_coverage box q a b c area qBox qTriangle ab bc ca

/-- The first original triangle vertex. -/
private def a : Point Fraction.Rational := ⟨-1, 0⟩
/-- The second original triangle vertex. -/
private def b : Point Fraction.Rational := ⟨2, 0⟩
/-- The third original triangle vertex. -/
private def c : Point Fraction.Rational := ⟨-1, 3⟩
/-- The strict interior box query. -/
private def q : Point Fraction.Rational := ⟨1 / 2, 1 / 2⟩

/-- The query is strictly inside the unit box. -/
private theorem q_box : Box.unit.StrictContains (boxPoint q) := by
  exact ⟨by decide, by decide, by decide, by decide⟩

/-- The query has actual barycentric weights in the original triangle. -/
private theorem q_triangle : LiesOnTriangle q a b c := by
  refine LiesOnTriangle.ofWeights q a b c (1 / 3) (1 / 2) (1 / 6)
    (by decide) (by decide) (by decide) (by decide) ?_
  apply Point.ext <;> decide

/-- The horizontal original edge stays on the box boundary. -/
private theorem avoid_ab (t : Fraction.Rational) :
    ¬ Box.unit.StrictContains (boxPoint (Affine.affineCombination (1 - t) a t b)) := by
  intro inside
  have y : (boxPoint (Affine.affineCombination (1 - t) a t b)).im = 0 := by
    dsimp only [a, b, boxPoint, Affine.affineCombination]
    ring1
  have bound := inside.2.2.1
  change (0 : Fraction.Rational) < _ at bound
  rw [y] at bound
  exact bound.2 (Basic.le_refl _)

/-- The diagonal original edge touches only the upper-right box corner. -/
private theorem avoid_bc (t : Fraction.Rational) :
    ¬ Box.unit.StrictContains (boxPoint (Affine.affineCombination (1 - t) b t c)) := by
  intro inside
  have sum := Arithmetic.add_lt_add_direct inside.2.1 inside.2.2.2
  have boundary :
      (boxPoint (Affine.affineCombination (1 - t) b t c)).re +
      (boxPoint (Affine.affineCombination (1 - t) b t c)).im =
        (1 : Fraction.Rational) + 1 := by
    dsimp only [b, c, boxPoint, Affine.affineCombination]
    ring1
  change _ < (1 : Fraction.Rational) + 1 at sum
  rw [boundary] at sum
  exact sum.2 (Basic.le_refl _)

/-- The vertical original edge lies left of the box. -/
private theorem avoid_ca (t : Fraction.Rational) :
    ¬ Box.unit.StrictContains (boxPoint (Affine.affineCombination (1 - t) c t a)) := by
  intro inside
  have x : (boxPoint (Affine.affineCombination (1 - t) c t a)).re = -1 := by
    dsimp only [a, c, boxPoint, Affine.affineCombination]
    ring1
  have bound := inside.1
  change (0 : Fraction.Rational) < _ at bound
  rw [x] at bound
  exact (by decide : ¬ ((0 : Fraction.Rational) < -1)) bound

/-- The upper-right tangent corner and every other closed-box point are covered. -/
theorem tangent_box (p : Point Fraction.Rational) (inside : Box.unit.Contains (boxPoint p)) :
    LiesOnTriangle p a b c := by
  apply closed_coverage Box.unit q p a b c (by decide) q_box q_triangle inside
  · intro t _ _; exact avoid_ab t
  · intro t _ _; exact avoid_bc t
  · intro t _ _; exact avoid_ca t

/-- All four actual corners are covered, including the diagonal contact. -/
theorem tangent_corners : ∀ i : Fin 4, LiesOnTriangle (point (Corners.sideStart Box.unit i)) a b c := by
  apply corner_coverage Box.unit q a b c (by decide) q_box q_triangle
  · intro t _ _; exact avoid_ab t
  · intro t _ _; exact avoid_bc t
  · intro t _ _; exact avoid_ca t

/-- Reversing the same vertices preserves coverage of every closed-box point. -/
theorem reversed_tangent_box (p : Point Fraction.Rational) (inside : Box.unit.Contains (boxPoint p)) :
    LiesOnTriangle p a c b := by
  have reversedQuery : LiesOnTriangle q a c b := by
    refine LiesOnTriangle.ofWeights q a c b (1 / 3) (1 / 6) (1 / 2)
      (by decide) (by decide) (by decide) (by decide) ?_
    apply Point.ext <;> decide
  apply closed_coverage Box.unit q p a c b (by decide) q_box reversedQuery inside
  · intro t _ _ strict
    apply avoid_ca (1 - t)
    have reverse : Affine.affineCombination (1 - (1 - t)) c (1 - t) a =
        Affine.affineCombination (1 - t) a t c := by
      apply Point.ext <;> dsimp only [Affine.affineCombination] <;> ring1
    rw [reverse]
    exact strict
  · intro t _ _ strict
    apply avoid_bc (1 - t)
    have reverse : Affine.affineCombination (1 - (1 - t)) b (1 - t) c =
        Affine.affineCombination (1 - t) c t b := by
      apply Point.ext <;> dsimp only [Affine.affineCombination] <;> ring1
    rw [reverse]
    exact strict
  · intro t _ _ strict
    apply avoid_ab (1 - t)
    have reverse : Affine.affineCombination (1 - (1 - t)) a (1 - t) b =
        Affine.affineCombination (1 - t) b t a := by
      apply Point.ext <;> dsimp only [Affine.affineCombination] <;> ring1
    rw [reverse]
    exact strict

end TestPurelib.Geometry.TriangleClosedBoxCoverage
