module

import Purelib.Geometry.Triangles.Crossing.Multiplicity
import Purelib.Tactic.Ring

/-! # Original triangle crossing multiplicities -/

namespace TestPurelib.Geometry.TriangleCrossingMultiplicity

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point
open Purelib.Geometry.Triangles.Crossing

private def a : Point Rational := ⟨0, 0⟩
private def b : Point Rational := ⟨4, 0⟩
private def c : Point Rational := ⟨0, 4⟩

/-- A nonzero determinant excludes the original finite edge. -/
private theorem avoids_of_side_ne (point first last : Point Rational)
    (nonzero : side point first last ≠ 0) :
    ¬ ∃ time : Rational, 0 ≤ time ∧ time ≤ 1 ∧
      Affine.affineCombination (1 - time) first time last = point := by
  intro ⟨time, _, _, reading⟩
  apply nonzero
  rw [← reading]
  dsimp only [side, Determinant.positionDeterminant, Vector.displacement, Affine.affineCombination]
  ring1

/-- A repeated origin cannot contain a query with height one. -/
private theorem avoids_origin_repeat :
    ¬ ∃ time : Rational, 0 ≤ time ∧ time ≤ 1 ∧
      Affine.affineCombination (1 - time) a time a = (⟨0, 1⟩ : Point Rational) := by
  intro ⟨time, _, _, reading⟩
  have height := congrArg Point.y reading
  change (1 - time) * 0 + time * 0 = (1 : Rational) at height
  have zero : (1 - time) * 0 + time * 0 = (0 : Rational) := by ring1
  rw [zero] at height
  exact (by decide : (0 : Rational) ≠ 1) height

/-- The original positive orientation has multiplicity one. -/
example : triangle ⟨1, 1⟩ a b c = 1 :=
  (triangle_multiplicity _ _ _ _ (avoids_of_side_ne _ _ _ (by decide))
    (avoids_of_side_ne _ _ _ (by decide)) (avoids_of_side_ne _ _ _ (by decide))).trans (by decide)

/-- The reversed original orientation has multiplicity negative one. -/
example : triangle ⟨1, 1⟩ a c b = -1 :=
  (triangle_multiplicity _ _ _ _ (avoids_of_side_ne _ _ _ (by decide))
    (avoids_of_side_ne _ _ _ (by decide)) (avoids_of_side_ne _ _ _ (by decide))).trans (by decide)

/-- An exterior query has zero multiplicity. -/
example : triangle ⟨5, 1⟩ a b c = 0 :=
  (triangle_multiplicity _ _ _ _ (avoids_of_side_ne _ _ _ (by decide))
    (avoids_of_side_ne _ _ _ (by decide)) (avoids_of_side_ne _ _ _ (by decide))).trans (by decide)

/-- A triangle collapsed to a repeated vertex has zero multiplicity away from it. -/
example : triangle ⟨0, 1⟩ a a a = 0 :=
  (triangle_multiplicity _ _ _ _ avoids_origin_repeat avoids_origin_repeat avoids_origin_repeat).trans
    (by decide)

/-- A vertex at query height is admitted in positive orientation. -/
example : triangle ⟨1, 1⟩ a ⟨4, 1⟩ c = 1 :=
  (triangle_multiplicity _ _ _ _ (avoids_of_side_ne _ _ _ (by decide))
    (avoids_of_side_ne _ _ _ (by decide)) (avoids_of_side_ne _ _ _ (by decide))).trans (by decide)

/-- The same height tie is admitted in the reversed orientation. -/
example : triangle ⟨1, 1⟩ a c ⟨4, 1⟩ = -1 :=
  (triangle_multiplicity _ _ _ _ (avoids_of_side_ne _ _ _ (by decide))
    (avoids_of_side_ne _ _ _ (by decide)) (avoids_of_side_ne _ _ _ (by decide))).trans (by decide)

end TestPurelib.Geometry.TriangleCrossingMultiplicity
