module

import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle.Radial.Region

/-! Ordinary clients retain the original map, bounds, and ordered corners. -/

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle.Radial

example (q : Quadrant) (a b c d s t : Rational) (ha : 0 ≤ a) (hab : a ≤ b)
    (hcd : c ≤ d) (has : a ≤ s) (hsb : s ≤ b) (hct : c ≤ t) (htd : t ≤ d) :
    Region.Contains q a b c d ((Map.ofQuadrant q).eval ⟨s, t⟩) :=
  Region.image_contains q a b c d s t ha hab hcd has hsb hct htd

example : Region.Contains 0 (1 / 4) 1 2 4 ((Map.ofQuadrant 0).eval ⟨1 / 2, 3⟩) :=
  Region.image_contains 0 _ _ _ _ _ _ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

example : Region.Contains 1 (1 / 4) 1 2 4 ((Map.ofQuadrant 1).eval ⟨1, 4⟩) :=
  Region.image_contains 1 _ _ _ _ _ _ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

example : Region.Contains 2 (1 / 2) (1 / 2) 2 4 ((Map.ofQuadrant 2).eval ⟨1 / 2, 3⟩) :=
  Region.image_contains 2 _ _ _ _ _ _ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

example : Region.Contains 3 0 1 2 2 ((Map.ofQuadrant 3).eval ⟨0, 2⟩) :=
  Region.image_contains 3 _ _ _ _ _ _ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

example : Region.Contains 0 0 0 2 4 ((Map.ofQuadrant 0).eval ⟨0, 3⟩) :=
  Region.image_contains 0 _ _ _ _ _ _ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

example (q : Quadrant) (a b c d : Rational) (p : Point Rational)
    (ha : 0 ≤ a) (hab : a ≤ b) (hcd : c ≤ d) :
    Region.Contains q a b c d p ↔
      ∃ s t : Rational, a ≤ s ∧ s ≤ b ∧ c ≤ t ∧ t ≤ d ∧
        (Map.ofQuadrant q).eval ⟨s, t⟩ = p :=
  Region.contains_iff_image q a b c d p ha hab hcd

example (q : Quadrant) (p : Point Rational) (inside : Region.Contains q 0 0 2 4 p) :
    ∃ s t : Rational, (0 : Rational) ≤ s ∧ s ≤ 0 ∧ 2 ≤ t ∧ t ≤ 4 ∧
      (Map.ofQuadrant q).eval ⟨s, t⟩ = p :=
  Region.contains_image q 0 0 2 4 p (by decide) (by decide) (by decide) inside

example (q : Quadrant) (p : Point Rational) (inside : Region.Contains q (1 / 2) (1 / 2) 2 2 p) :
    ∃ s t : Rational, (1 / 2 : Rational) ≤ s ∧ s ≤ 1 / 2 ∧ 2 ≤ t ∧ t ≤ 2 ∧
      (Map.ofQuadrant q).eval ⟨s, t⟩ = p :=
  Region.contains_image q (1 / 2) (1 / 2) 2 2 p (by decide) (by decide) (by decide) inside

example (p : Point Rational) (inside : Region.Contains 3 0 1 2 4 p) :
    ∃ s t : Rational, (0 : Rational) ≤ s ∧ s ≤ 1 ∧ 2 ≤ t ∧ t ≤ 4 ∧
      (Map.ofQuadrant 3).eval ⟨s, t⟩ = p :=
  Region.contains_image 3 0 1 2 4 p (by decide) (by decide) (by decide) inside
