module

public import Purelib.Geometry.Triangles.BoxSeparation
import Purelib.Geometry.Triangles.Containment.Decision
import Purelib.Data.Rat.Interval.ConvexCombination
import Purelib.Tactic.Ring

/-! Membership stability in a closed box disjoint from the original triangle edges. -/

public section

namespace Purelib.Geometry.Triangles.BoxSeparation

open Purelib.Data.Rat
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point
open Purelib.Geometry.Plane.Point.Vector (displacement)
open Purelib.Geometry.Plane.Point.Determinant (positionDeterminant)
open Purelib.Geometry.Rational (Box)

/-- The segment joining two points of a closed rational box stays in that box.

The original endpoints and the full closed unit interval are retained, including
box boundary points and coincident endpoints.
-/
theorem closed_segment (box : Box) (p q : Point Fraction.Rational)
    (hp : box.Contains (boxPoint p)) (hq : box.Contains (boxPoint q))
    (s : Fraction.Rational) (lower : 0 ≤ s) (upper : s ≤ 1) :
    box.Contains (boxPoint (Affine.affineCombination (1 - s) p s q)) := by
  have x := Purelib.Geometry.Rational.Box.coordinate_between ⟨hp.1, hp.2.1⟩
    ⟨hq.1, hq.2.1⟩ ⟨lower, upper⟩
  have y := Purelib.Geometry.Rational.Box.coordinate_between ⟨hp.2.2.1, hp.2.2.2⟩
    ⟨hq.2.2.1, hq.2.2.2⟩ ⟨lower, upper⟩
  have xe : p.x + s * (q.x - p.x) = (1 - s) * p.x + s * q.x := by ring1
  have ye : p.y + s * (q.y - p.y) = (1 - s) * p.y + s * q.y := by ring1
  exact ⟨x.1.trans_eq xe, xe.symm.trans_le x.2, y.1.trans_eq ye, ye.symm.trans_le y.2⟩

/-- Two points in a closed box have the same membership in the original triangle.

Every point on each of the three original bounded edges must avoid the closed
box. The statement includes either orientation, boundary points, and triangles
with zero area or coincident vertices.
-/
theorem membership_iff (box : Box) (p q a b c : Point Fraction.Rational)
    (hp : box.Contains (boxPoint p)) (hq : box.Contains (boxPoint q))
    (avoidAB : ∀ t : Fraction.Rational, 0 ≤ t → t ≤ 1 →
      ¬ box.Contains (boxPoint (Affine.affineCombination (1 - t) a t b)))
    (avoidBC : ∀ t : Fraction.Rational, 0 ≤ t → t ≤ 1 →
      ¬ box.Contains (boxPoint (Affine.affineCombination (1 - t) b t c)))
    (avoidCA : ∀ t : Fraction.Rational, 0 ≤ t → t ≤ 1 →
      ¬ box.Contains (boxPoint (Affine.affineCombination (1 - t) c t a))) :
    LiesOnTriangle p a b c ↔ LiesOnTriangle q a b c := by
  have direction (p q : Point Fraction.Rational)
      (hp : box.Contains (boxPoint p)) (hq : box.Contains (boxPoint q))
      (member : LiesOnTriangle p a b c) : LiesOnTriangle q a b c := by
    by_cases zero : positionDeterminant (displacement c a) (displacement c b) = 0
    · have sideZero : Crossing.side c a b = 0 := by
        apply Eq.trans _ zero
        dsimp only [Crossing.side, positionDeterminant, displacement]
        ring1
      obtain ⟨t, ht, htOne, edge⟩ := LiesOnTriangle.zero_area_edge sideZero member
      rcases edge with ab | bc | ca
      · rw [← ab] at hp
        exact (avoidAB t ht htOne hp).elim
      · rw [← bc] at hp
        exact (avoidBC t ht htOne hp).elim
      · rw [← ca] at hp
        exact (avoidCA t ht htOne hp).elim
    · cases LiesOnTriangle.decideMembership q a b c with
      | inside weights => exact weights.contains
      | outside outside =>
        obtain ⟨s, t, hs, hsOne, ht, htOne, edge⟩ :=
          segment_exit_of_nonzero_area p q a b c zero member outside
        have segment := closed_segment box p q hp hq s hs hsOne
        rcases edge with ab | bc | ca
        · rw [ab] at segment
          exact (avoidAB t ht htOne segment).elim
        · rw [bc] at segment
          exact (avoidBC t ht htOne segment).elim
        · rw [ca] at segment
          exact (avoidCA t ht htOne segment).elim
  exact ⟨direction p q hp hq, direction q p hq hp⟩

end Purelib.Geometry.Triangles.BoxSeparation
