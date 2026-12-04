module

import Purelib.Geometry.Triangles.AffineCut
import Purelib.Geometry.Triangles.ClippedTriangle

/-! Ordinary-import clients for normalized three-point line readings. -/

namespace TestPurelib.Geometry.AffineCutBarycentric

open Purelib.Geometry.Triangles
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Triangles.AffineCut

example (side : Bool) (first last a b c : Canonical) (wa wb wc : Rational)
    (sum : wa + wb + wc = 1) :
    let p := Point.Affine.affineCombinationThree wa (⟨a.re, a.im⟩ : Point Rational)
      wb ⟨b.re, b.im⟩ wc ⟨c.re, c.im⟩
    reading side first last ⟨p.x, p.y⟩ =
      wa * reading side first last a + wb * reading side first last b +
        wc * reading side first last c :=
  reading_affineCombinationThree side first last a b c wa wb wc sum

example (side : Bool) (first last point : Canonical) (onLine : level first last point = 0) :
    reading side first last point = 0 := level_zero onLine

private def first : Canonical := ClippedTriangle.lineStart .x 0
private def last : Canonical := ClippedTriangle.lineEnd .x 0
private def a : Canonical := ⟨0, 2⟩
private def b : Canonical := ⟨1, -1⟩
private def c : Canonical := ⟨2, 3⟩

example :
    let p := Point.Affine.affineCombinationThree (2 : Rational) (⟨a.re, a.im⟩ : Point Rational)
      (-1) ⟨b.re, b.im⟩ 0 ⟨c.re, c.im⟩
    reading true first last ⟨p.x, p.y⟩ = 1 := by
  dsimp only
  rw [reading_affineCombinationThree true first last a b c 2 (-1) 0 (by decide +kernel)]
  change 2 * reading true (ClippedTriangle.lineStart .x 0) (ClippedTriangle.lineEnd .x 0) a +
    (-1) * reading true (ClippedTriangle.lineStart .x 0) (ClippedTriangle.lineEnd .x 0) b +
    0 * reading true (ClippedTriangle.lineStart .x 0) (ClippedTriangle.lineEnd .x 0) c = 1
  rw [ClippedTriangle.reading_axis, ClippedTriangle.reading_axis, ClippedTriangle.reading_axis]
  decide +kernel

example :
    let p := Point.Affine.affineCombinationThree (2 : Rational) (⟨a.re, a.im⟩ : Point Rational)
      (-1) ⟨b.re, b.im⟩ 0 ⟨c.re, c.im⟩
    reading false first last ⟨p.x, p.y⟩ = -1 := by
  dsimp only
  rw [reading_affineCombinationThree false first last a b c 2 (-1) 0 (by decide +kernel)]
  rw [show reading false first last a = -reading true first last a from reading_opposite true first last a,
    show reading false first last b = -reading true first last b from reading_opposite true first last b,
    show reading false first last c = -reading true first last c from reading_opposite true first last c]
  change 2 * -reading true (ClippedTriangle.lineStart .x 0) (ClippedTriangle.lineEnd .x 0) a +
    (-1) * -reading true (ClippedTriangle.lineStart .x 0) (ClippedTriangle.lineEnd .x 0) b +
    0 * -reading true (ClippedTriangle.lineStart .x 0) (ClippedTriangle.lineEnd .x 0) c = -1
  rw [ClippedTriangle.reading_axis, ClippedTriangle.reading_axis, ClippedTriangle.reading_axis]
  decide +kernel

example : reading false first last a = 0 := level_zero (by
  change level (ClippedTriangle.lineStart .x 0) (ClippedTriangle.lineEnd .x 0) a = 0
  rw [ClippedTriangle.level_x]
  decide +kernel)

end TestPurelib.Geometry.AffineCutBarycentric
