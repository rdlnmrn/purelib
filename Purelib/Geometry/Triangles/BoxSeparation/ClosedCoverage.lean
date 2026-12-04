module

public import Purelib.Geometry.Triangles.BoxSeparation
import Purelib.Geometry.Triangles.Containment.Decision
public import Purelib.Geometry.Triangles.Crossing.Chain
public import Purelib.Geometry.Rational.Box.Gaussian.Corners
import Purelib.Geometry.Rational.Box.Convex
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Closed box coverage by an original triangle

A strictly interior triangle point and avoidance of the three bounded original
edges imply containment of the entire closed box, including tangent corners.
-/

public section

namespace Purelib.Geometry.Triangles.BoxSeparation

open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point
open Purelib.Geometry.Plane.Point.Vector (displacement)
open Purelib.Geometry.Plane.Point.Determinant (positionDeterminant)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.Gaussian
open Purelib.Geometry.Triangles.Crossing.Chain (point)

/-- Each bounded original edge belongs to the original closed triangle. -/
private theorem edge_member (a b c : Point Fraction.Rational) (t : Fraction.Rational)
    (lower : 0 ≤ t) (upper : t ≤ 1) :
    LiesOnTriangle (Affine.affineCombination (1 - t) a t b) a b c ∧
    LiesOnTriangle (Affine.affineCombination (1 - t) b t c) a b c ∧
    LiesOnTriangle (Affine.affineCombination (1 - t) c t a) a b c := by
  have complement := Arithmetic.sub_nonneg_direct upper
  constructor
  · refine LiesOnTriangle.ofWeights _ a b c (1 - t) t 0 complement lower (by decide) (by ring1) ?_
    apply Point.ext <;> dsimp only [Affine.affineCombination, Affine.affineCombinationThree] <;> ring1
  constructor
  · refine LiesOnTriangle.ofWeights _ a b c 0 (1 - t) t (by decide) complement lower (by ring1) ?_
    apply Point.ext <;> dsimp only [Affine.affineCombination, Affine.affineCombinationThree] <;> ring1
  · refine LiesOnTriangle.ofWeights _ a b c t 0 (1 - t) lower (by decide) complement (by ring1) ?_
    apply Point.ext <;> dsimp only [Affine.affineCombination, Affine.affineCombinationThree] <;> ring1

/-- The original nonzero-area triangle contains every point of the closed box.

The query lies strictly inside the box and on the triangle. Each bounded edge
of that same ordered triangle avoids the open box. Both orientations and all
closed-box boundary points are included.
-/
theorem closed_coverage (box : Box) (query target a b c : Point Fraction.Rational)
    (nonzero : positionDeterminant (displacement c a) (displacement c b) ≠ 0)
    (queryBox : box.StrictContains (boxPoint query))
    (queryTriangle : LiesOnTriangle query a b c)
    (targetBox : box.Contains (boxPoint target))
    (avoidAB : ∀ t : Fraction.Rational, 0 ≤ t → t ≤ 1 →
      ¬ box.StrictContains (boxPoint (Affine.affineCombination (1 - t) a t b)))
    (avoidBC : ∀ t : Fraction.Rational, 0 ≤ t → t ≤ 1 →
      ¬ box.StrictContains (boxPoint (Affine.affineCombination (1 - t) b t c)))
    (avoidCA : ∀ t : Fraction.Rational, 0 ≤ t → t ≤ 1 →
      ¬ box.StrictContains (boxPoint (Affine.affineCombination (1 - t) c t a))) :
    LiesOnTriangle target a b c := by
  cases LiesOnTriangle.decideMembership target a b c with
  | inside weights => exact weights.contains
  | outside outside =>
    obtain ⟨s, t, hs, hsOne, ht, htOne, edge⟩ :=
      segment_exit_of_nonzero_area query target a b c nonzero queryTriangle outside
    have before : s < 1 := by
      refine ⟨hsOne, ?_⟩
      intro reverse
      have equal : s = 1 := Basic.le_antisymm _ _ hsOne reverse
      have endpoint : Affine.affineCombination (1 - s) query s target = target := by
        rw [equal]
        apply Point.ext <;> dsimp only [Affine.affineCombination] <;> ring1
      have member := edge_member a b c t ht htOne
      rcases edge with ab | bc | ca
      · exact outside (endpoint ▸ ab ▸ member.1)
      · exact outside (endpoint ▸ bc ▸ member.2.1)
      · exact outside (endpoint ▸ ca ▸ member.2.2)
    have strict : box.StrictContains (boxPoint (Affine.affineCombination (1 - s) query s target)) :=
      Box.strictContains_affine queryBox targetBox hs before
    rcases edge with ab | bc | ca
    · rw [ab] at strict
      exact (avoidAB t ht htOne strict).elim
    · rw [bc] at strict
      exact (avoidBC t ht htOne strict).elim
    · rw [ca] at strict
      exact (avoidCA t ht htOne strict).elim

/-- The four actual starting corners lie on the same original triangle.

These witnesses are the containment inputs used by corner insertion; no
separate corner coverage or positivity assumption is required.
-/
theorem corner_coverage (box : Box) (query a b c : Point Fraction.Rational)
    (nonzero : positionDeterminant (displacement c a) (displacement c b) ≠ 0)
    (queryBox : box.StrictContains (boxPoint query))
    (queryTriangle : LiesOnTriangle query a b c)
    (avoidAB : ∀ t : Fraction.Rational, 0 ≤ t → t ≤ 1 →
      ¬ box.StrictContains (boxPoint (Affine.affineCombination (1 - t) a t b)))
    (avoidBC : ∀ t : Fraction.Rational, 0 ≤ t → t ≤ 1 →
      ¬ box.StrictContains (boxPoint (Affine.affineCombination (1 - t) b t c)))
    (avoidCA : ∀ t : Fraction.Rational, 0 ≤ t → t ≤ 1 →
      ¬ box.StrictContains (boxPoint (Affine.affineCombination (1 - t) c t a))) :
    ∀ i : Fin 4, LiesOnTriangle (point (Corners.sideStart box i)) a b c := by
  intro i
  exact closed_coverage box query (point (Corners.sideStart box i)) a b c nonzero
    queryBox queryTriangle (Corners.sideStart_inside box i) avoidAB avoidBC avoidCA

end Purelib.Geometry.Triangles.BoxSeparation
