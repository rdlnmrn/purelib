module

import Purelib.Geometry.Triangles.BoxRefinement.FourPoint
import Purelib.Tactic.Ring

/-! Ordinary-import clients for balanced diagonal crossings. -/

namespace TestPurelib.Geometry.TriangleFourPoint

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point
open Purelib.Geometry.Triangles
open Purelib.Geometry.Triangles.BoxRefinement
open Purelib.Geometry.Triangles.Crossing.Chain (point)

/-- A client can construct the original crossing from an affine balance. -/
example (a b c d : Canonical) (wa wb wc wd : Rational)
    (ha : 0 ≤ wa) (hb : 0 ≤ wb) (hc : 0 ≤ wc) (hd : 0 ≤ wd)
    (positive : 0 < wa + wc) (balance : wa + wc = wb + wd)
    (reading : Affine.affineCombination wa (point a) wc (point c) =
      Affine.affineCombination wb (point b) wd (point d)) :
    DiagonalCrossing a b c d :=
  DiagonalCrossing.ofBalancedWeights a b c d wa wb wc wd ha hb hc hd positive balance reading

/-- Opposite diagonals of a square share their midpoint. -/
example : Nonempty (DiagonalCrossing ⟨0, 0⟩ ⟨1, 0⟩ ⟨1, 1⟩ ⟨0, 1⟩) :=
  ⟨DiagonalCrossing.ofBalancedWeights _ _ _ _ 1 1 1 1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩

/-- Collinear original segments can meet at an original endpoint. -/
example : Nonempty (DiagonalCrossing ⟨0, 0⟩ ⟨1, 0⟩ ⟨2, 0⟩ ⟨1, 0⟩) :=
  ⟨DiagonalCrossing.ofBalancedWeights _ _ _ _ 1 1 1 1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩

/-- Coincident original endpoints also admit the same exact construction. -/
example : Nonempty (DiagonalCrossing ⟨0, 0⟩ ⟨0, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩) :=
  ⟨DiagonalCrossing.ofBalancedWeights _ _ _ _ 1 1 1 1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩

/-- An ordinary import exposes the unrestricted four-point theorem. -/
example (a b c d : Canonical) :
    LiesOnTriangle (point d) (point a) (point b) (point c) ∨
    LiesOnTriangle (point a) (point d) (point b) (point c) ∨
    LiesOnTriangle (point b) (point d) (point a) (point c) ∨
    LiesOnTriangle (point c) (point d) (point a) (point b) ∨
    Nonempty (DiagonalCrossing a b c d) ∨ Nonempty (DiagonalCrossing a b d c) ∨
    Nonempty (DiagonalCrossing a c b d) := fourPoint a b c d

/-- The proposition names the exact original four-point alternatives. -/
private abbrev alternative (a b c d : Canonical) : Prop :=
    LiesOnTriangle (point d) (point a) (point b) (point c) ∨
    LiesOnTriangle (point a) (point d) (point b) (point c) ∨
    LiesOnTriangle (point b) (point d) (point a) (point c) ∨
    LiesOnTriangle (point c) (point d) (point a) (point b) ∨
    Nonempty (DiagonalCrossing a b c d) ∨ Nonempty (DiagonalCrossing a b d c) ∨
    Nonempty (DiagonalCrossing a c b d)

/-- The general theorem includes four coincident coordinates. -/
example : alternative ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ := fourPoint _ _ _ _

/-- The general theorem includes vertical collinear coordinates with ties. -/
example : alternative ⟨1, 0⟩ ⟨1, 2⟩ ⟨1, 1⟩ ⟨1, 2⟩ := fourPoint _ _ _ _

/-- A collinear original triple also permits the fourth point off its line. -/
example : alternative ⟨0, 0⟩ ⟨2, 0⟩ ⟨3, 0⟩ ⟨0, 1⟩ := fourPoint _ _ _ _

private def a : Canonical := ⟨0, 0⟩
private def b : Canonical := ⟨1, 0⟩
private def c : Canonical := ⟨1, 1⟩
private def d : Canonical := ⟨0, 1⟩

/-- The square's fourth corner is outside the closed triangle of the others. -/
private theorem outsideD : ¬ LiesOnTriangle (point d) (point a) (point b) (point c) := by
  rintro ⟨u, v, w, hu, hv, hw, sum, reading⟩
  have hx := congrArg Point.x reading
  have hy := congrArg Point.y reading
  change u * 0 + v * 1 + w * 1 = 0 at hx
  change u * 0 + v * 0 + w * 1 = 1 at hy
  have vx : v + w = 0 := (show v + w = u * 0 + v * 1 + w * 1 by ring1).trans hx
  have wy : w = 1 := (show w = u * 0 + v * 0 + w * 1 by ring1).trans hy
  have neg : v = -1 := by calc
    _ = (v + w) - w := by ring1
    _ = -1 := by rw [vx, wy]; ring1
  rw [neg] at hv
  exact (by decide : ¬ ((0 : Rational) ≤ -1)) hv

/-- The square's first corner is outside the closed triangle of the others. -/
private theorem outsideA : ¬ LiesOnTriangle (point a) (point d) (point b) (point c) := by
  rintro ⟨u, v, w, hu, hv, hw, sum, reading⟩
  have hx := congrArg Point.x reading
  have hy := congrArg Point.y reading
  change u * 0 + v * 1 + w * 1 = 0 at hx
  change u * 1 + v * 0 + w * 1 = 0 at hy
  have vx : v + w = 0 := (show v + w = u * 0 + v * 1 + w * 1 by ring1).trans hx
  have uy : u + w = 0 := (show u + w = u * 1 + v * 0 + w * 1 by ring1).trans hy
  have neg : w = -1 := by calc
    _ = (u + w) + (v + w) - (u + v + w) := by ring1
    _ = -1 := by rw [uy, vx, sum]; ring1
  rw [neg] at hw
  exact (by decide : ¬ ((0 : Rational) ≤ -1)) hw

/-- The square's second corner is outside the closed triangle of the others. -/
private theorem outsideB : ¬ LiesOnTriangle (point b) (point d) (point a) (point c) := by
  rintro ⟨u, v, w, hu, hv, hw, sum, reading⟩
  have hx := congrArg Point.x reading
  have hy := congrArg Point.y reading
  change u * 0 + v * 0 + w * 1 = 1 at hx
  change u * 1 + v * 0 + w * 1 = 0 at hy
  have wx : w = 1 := (show w = u * 0 + v * 0 + w * 1 by ring1).trans hx
  have uy : u + w = 0 := (show u + w = u * 1 + v * 0 + w * 1 by ring1).trans hy
  have neg : u = -1 := by calc
    _ = (u + w) - w := by ring1
    _ = -1 := by rw [uy, wx]; ring1
  rw [neg] at hu
  exact (by decide : ¬ ((0 : Rational) ≤ -1)) hu

/-- The square's third corner is outside the closed triangle of the others. -/
private theorem outsideC : ¬ LiesOnTriangle (point c) (point d) (point a) (point b) := by
  rintro ⟨u, v, w, hu, hv, hw, sum, reading⟩
  have hx := congrArg Point.x reading
  have hy := congrArg Point.y reading
  change u * 0 + v * 0 + w * 1 = 1 at hx
  change u * 1 + v * 0 + w * 0 = 1 at hy
  have wx : w = 1 := (show w = u * 0 + v * 0 + w * 1 by ring1).trans hx
  have uy : u = 1 := (show u = u * 1 + v * 0 + w * 0 by ring1).trans hy
  have neg : v = -1 := by calc
    _ = (u + v + w) - u - w := by ring1
    _ = -1 := by rw [sum, uy, wx]; ring1
  rw [neg] at hv
  exact (by decide : ¬ ((0 : Rational) ≤ -1)) hv

/-- With all four square corners outside the opposing triangles, the general
alternative supplies a crossing of one of their original diagonal pairs. -/
example : Nonempty (DiagonalCrossing a b c d) ∨ Nonempty (DiagonalCrossing a b d c) ∨
    Nonempty (DiagonalCrossing a c b d) := by
  rcases fourPoint a b c d with h | h | h | h | h | h | h
  · exact False.elim (outsideD h)
  · exact False.elim (outsideA h)
  · exact False.elim (outsideB h)
  · exact False.elim (outsideC h)
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr h)

end TestPurelib.Geometry.TriangleFourPoint
