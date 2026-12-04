module

public import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Cap.Map.RadialPolygon
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Cap.Map.ArcChord
import Purelib.Tactic.Ring

/-! # Bilinear points of an original cap rectangle -/

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic.Sector.Cap.Map.RadialPolygon

open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Plane.Point
open Purelib.RationalFunctions.Curve.RationalCurve

variable {boundaries : Boundaries} {index : Quadrant}

/-- The bilinear combination is the original chord at the interpolated scale. -/
theorem rectangle_chord_eq (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (a b c d u v : Rational) :
    ArcChord.rectangleChord prepared a b c d u v =
      ArcChord.originalCapChord prepared (a + u * (b - a)) c d v := by
  dsimp only [ArcChord.rectangleChord, ArcChord.originalCapChord]
  repeat rewrite [Map.eval]
  apply Point.ext <;> dsimp only [Cap.parameterize, Affine.affineCombination] <;> ring1

/-- Every unit-weight bilinear point belongs to the two original diagonal triangles.

The proof retains all four prepared-map corner occurrences and allows either
scale or time interval to collapse.
-/
theorem rectangle_chord (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (a b c d u v : Rational) (aLower : 0 ≤ a) (ab : a ≤ b)
    (uLower : 0 ≤ u) (uUpper : u ≤ 1) (vLower : 0 ≤ v) (vUpper : v ≤ 1) :
    Contains prepared a b c d (ArcChord.rectangleChord prepared a b c d u v) := by
  have width := Order.Arithmetic.sub_nonneg_direct ab
  have as : a ≤ a + u * (b - a) := by
    apply Order.Arithmetic.le_of_sub_nonneg_direct
    have h := Order.Arithmetic.mul_nonneg_direct uLower width
    have identity : a + u * (b - a) - a = u * (b - a) := by ring1
    exact identity.symm ▸ h
  have sb : a + u * (b - a) ≤ b := by
    apply Order.Arithmetic.le_of_sub_nonneg_direct
    have h := Order.Arithmetic.mul_nonneg_direct (Order.Arithmetic.sub_nonneg_direct uUpper) width
    have identity : b - (a + u * (b - a)) = (1 - u) * (b - a) := by ring1
    exact identity.symm ▸ h
  rewrite [rectangle_chord_eq]
  exact chord prepared a b c d _ v aLower ab as sb vLower vUpper

/-- The interpolated original point has polygon membership and the same squared-distance payment.

Both conclusions use the executable interpolation weights, original prepared
map and rectangle corners, including collapsed intervals.
-/
theorem interpolation (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (a s b c t d : Rational) (aLower : 0 ≤ a) (as : a ≤ s) (sb : s ≤ b)
    (bUpper : b ≤ 1) (cLower : 0 ≤ c) (ct : c ≤ t) (td : t ≤ d) (dUpper : d ≤ 1) :
    Contains prepared a b c d
      (ArcChord.rectangleChord prepared a b c d (ArcChord.weight a s b) (ArcChord.weight c t d)) ∧
    (((Map.ofPrepared prepared).eval ⟨s, t⟩).x -
      (ArcChord.rectangleChord prepared a b c d (ArcChord.weight a s b) (ArcChord.weight c t d)).x) ^ 2 +
      (((Map.ofPrepared prepared).eval ⟨s, t⟩).y -
        (ArcChord.rectangleChord prepared a b c d (ArcChord.weight a s b) (ArcChord.weight c t d)).y) ^ 2 ≤
      72 * (d - c) ^ 4 := by
  have h := ArcChord.rectangle_chord_interpolation prepared a s b c t d aLower as sb bUpper cLower ct td dUpper
  exact ⟨rectangle_chord prepared a b c d _ _ aLower (as.trans sb) h.1 h.2.1 h.2.2.1 h.2.2.2.1,
    h.2.2.2.2.2⟩

end Purelib.Geometry.Space.Sphere.Stereographic.Sector.Cap.Map.RadialPolygon
