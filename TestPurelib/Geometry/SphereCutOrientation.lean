module

import Purelib.Geometry.Triangles.ClippedTriangle.Fan.Orientation
import Purelib.Geometry.Rational.Affine

/-! Ordinary-import clients of continued truncated-triangle comparisons. -/

namespace TestPurelib.Geometry.SphereCutOrientation

open Purelib.Geometry.Triangles
open Purelib.Geometry.Triangles.ClippedTriangle.Fan
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational

/-- Both fan triangulations agree for arbitrary original vertices and continuation. -/
example (steps : List (ClippedTriangle.Axis × Rational × Bool)) (a b c : Canonical)
    (u v : Rational) (ul : 0 ≤ u) (uu : u ≤ 1) (vl : 0 ≤ v) (vu : v ≤ 1) :
    let p := Affine.line a (b - a) u
    let q := Affine.line a (c - a) v
    continuationReading steps ⟨p, b, c⟩ + continuationReading steps ⟨p, c, q⟩ =
      continuationReading steps ⟨p, b, q⟩ + continuationReading steps ⟨b, c, q⟩ :=
  continuationReading_truncated_flip steps a b c u v ul uu vl vu

/-- Arbitrary original vertices and cut suffixes retain their reversed orientation. -/
example (steps : List (ClippedTriangle.Axis × Rational × Bool)) (a b c : Canonical) :
    continuationReading steps ⟨a, c, b⟩ = -continuationReading steps ⟨a, b, c⟩ :=
  continuationReading_reverse steps a b c

/-- A strict crossing reverses through an arbitrary remaining cut sequence. -/
example (steps : List (ClippedTriangle.Axis × Rational × Bool)) :
    continuationReading ((.x, 0, true) :: steps) ⟨⟨-1, 0⟩, ⟨1, 1⟩, ⟨1, -1⟩⟩ =
      -continuationReading ((.x, 0, true) :: steps) ⟨⟨-1, 0⟩, ⟨1, -1⟩, ⟨1, 1⟩⟩ :=
  continuationReading_reverse _ _ _ _

/-- Coincident boundary vertices reverse through both selected sides and later cuts. -/
example (steps : List (ClippedTriangle.Axis × Rational × Bool)) :
    continuationReading ((.x, 0, false) :: (.y, 0, true) :: steps)
        ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩⟩ =
      -continuationReading ((.x, 0, false) :: (.y, 0, true) :: steps)
        ⟨⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩⟩ :=
  continuationReading_reverse _ _ _ _

end TestPurelib.Geometry.SphereCutOrientation
