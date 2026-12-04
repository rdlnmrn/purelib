module

import Purelib.Geometry.Triangles.BoxSeparation.ClosedStability
import Purelib.Data.Rat.Interval.ConvexCombination
import Purelib.Tactic.Ring

/-! Ordinary-import clients of closed-box triangle membership stability. -/

namespace TestPurelib.Geometry.TriangleClosedBoxStability

open Purelib.Data.Rat
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Triangles
open Purelib.Geometry.Triangles.BoxSeparation
open Purelib.Data.Rat.Fraction.Order

/-- Arbitrary original points and vertices can be compared by an ordinary importer. -/
theorem arbitrary (box : Box) (p q a b c : Point Fraction.Rational)
    (hp : box.Contains (boxPoint p)) (hq : box.Contains (boxPoint q))
    (ab : ∀ t : Fraction.Rational, 0 ≤ t → t ≤ 1 →
      ¬ box.Contains (boxPoint (Affine.affineCombination (1 - t) a t b)))
    (bc : ∀ t : Fraction.Rational, 0 ≤ t → t ≤ 1 →
      ¬ box.Contains (boxPoint (Affine.affineCombination (1 - t) b t c)))
    (ca : ∀ t : Fraction.Rational, 0 ≤ t → t ≤ 1 →
      ¬ box.Contains (boxPoint (Affine.affineCombination (1 - t) c t a))) :
    LiesOnTriangle p a b c ↔ LiesOnTriangle q a b c :=
  membership_iff box p q a b c hp hq ab bc ca

/-- An edge whose endpoints are at least two units right of the origin avoids the unit box. -/
private theorem right_edge (a b : Point Fraction.Rational)
    (ha : 2 ≤ a.x) (hb : 2 ≤ b.x) (t : Fraction.Rational)
    (ht : 0 ≤ t) (htOne : t ≤ 1) :
    ¬ Box.unit.Contains (boxPoint (Affine.affineCombination (1 - t) a t b)) := by
  intro inside
  have bound := Box.coordinate_between (lower := 2) (upper := max a.x b.x)
    ⟨ha, Basic.le_max_left _ _⟩ ⟨hb, Basic.le_max_right _ _⟩ ⟨ht, htOne⟩
  have reading : a.x + t * (b.x - a.x) = (1 - t) * a.x + t * b.x := by ring1
  have impossible : (2 : Fraction.Rational) ≤ 1 := (bound.1.trans_eq reading).trans inside.2.1
  exact (by decide : ¬ (2 : Fraction.Rational) ≤ 1) impossible

/-- The two opposite corners of the unit box agree for a reversed nonzero triangle. -/
theorem reversed_boundary :
    LiesOnTriangle (⟨0, 0⟩ : Point Fraction.Rational) ⟨2, 1⟩ ⟨3, 0⟩ ⟨2, 0⟩ ↔
    LiesOnTriangle (⟨1, 1⟩ : Point Fraction.Rational) ⟨2, 1⟩ ⟨3, 0⟩ ⟨2, 0⟩ := by
  apply membership_iff Box.unit <;> try exact ⟨by decide, by decide, by decide, by decide⟩
  all_goals intro t ht htOne; exact right_edge _ _ (by decide) (by decide) t ht htOne

/-- A collapsed triangle also compares distinct boundary points of the original box. -/
theorem coincident_boundary :
    LiesOnTriangle (⟨0, 1⟩ : Point Fraction.Rational) ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ↔
    LiesOnTriangle (⟨1, 0⟩ : Point Fraction.Rational) ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ := by
  apply membership_iff Box.unit <;> try exact ⟨by decide, by decide, by decide, by decide⟩
  all_goals intro t ht htOne; exact right_edge _ _ (by decide) (by decide) t ht htOne

/-- A collinear triangle with distinct vertices also retains the original edge order. -/
theorem collinear_boundary :
    LiesOnTriangle (⟨0, 0⟩ : Point Fraction.Rational) ⟨2, 0⟩ ⟨3, 0⟩ ⟨4, 0⟩ ↔
    LiesOnTriangle (⟨1, 1⟩ : Point Fraction.Rational) ⟨2, 0⟩ ⟨3, 0⟩ ⟨4, 0⟩ := by
  apply membership_iff Box.unit <;> try exact ⟨by decide, by decide, by decide, by decide⟩
  all_goals intro t ht htOne; exact right_edge _ _ (by decide) (by decide) t ht htOne

end TestPurelib.Geometry.TriangleClosedBoxStability
