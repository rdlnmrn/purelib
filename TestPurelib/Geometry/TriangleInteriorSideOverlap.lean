module

import Purelib.Geometry.Triangles.InteriorPoint.SideOverlap
meta import Purelib.Geometry.Triangles.InteriorPoint.SideOverlap
meta import Purelib.Data.Rat.Fraction

/-! Original ordered triangles with oppositely ordered vertical edges. -/

namespace TestPurelib.Geometry.TriangleInteriorSideOverlap

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Triangles
open Purelib.Geometry.Triangles.InteriorPoint

private def a : Point Rational := ⟨0, -2⟩
private def b : Point Rational := ⟨0, 2⟩
private def c : Point Rational := ⟨2, 1⟩
private def d : Point Rational := ⟨0, 3⟩
private def e : Point Rational := ⟨0, -3⟩
private def f : Point Rational := ⟨3, -1⟩
private def p : Point Rational := ⟨0, 0⟩

/-- Opposite original edge orders still yield witnesses with the identical point. -/
example : ∃ first : InteriorPoint a b c, ∃ second : InteriorPoint d e f,
    first.point = second.point :=
  shared_vertical_right (p := p) (1 / 2) (1 / 2)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

private def cLeft : Point Rational := ⟨-2, -1⟩
private def fLeft : Point Rational := ⟨-3, 1⟩
private def ha : Point Rational := ⟨-2, 0⟩
private def hb : Point Rational := ⟨2, 0⟩
private def hd : Point Rational := ⟨3, 0⟩
private def he : Point Rational := ⟨-3, 0⟩
private def hcUp : Point Rational := ⟨1, 2⟩
private def hfUp : Point Rational := ⟨-1, 3⟩
private def hcDown : Point Rational := ⟨1, -2⟩
private def hfDown : Point Rational := ⟨-1, -3⟩

/-- Left-hand original triangles retain a common point with opposite edge orders. -/
example : ∃ first : InteriorPoint a b cLeft, ∃ second : InteriorPoint d e fLeft,
    first.point = second.point :=
  shared_vertical_left (p := p) (1 / 2) (1 / 2)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

/-- Upper original triangles retain a common point with opposite edge orders. -/
example : ∃ first : InteriorPoint ha hb hcUp, ∃ second : InteriorPoint hd he hfUp,
    first.point = second.point :=
  shared_horizontal_up (p := p) (1 / 2) (1 / 2)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

/-- Lower original triangles retain a common point with opposite edge orders. -/
example : ∃ first : InteriorPoint ha hb hcDown, ∃ second : InteriorPoint hd he hfDown,
    first.point = second.point :=
  shared_horizontal_down (p := p) (1 / 2) (1 / 2)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

end TestPurelib.Geometry.TriangleInteriorSideOverlap
