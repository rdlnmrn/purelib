module

import Purelib.Geometry.Polygons.SignedArea.CoordinateFan
import Purelib.Geometry.Triangles.AffineCut

/-! # Ordinary-import coordinate fan clients -/

namespace TestPurelib.Geometry.PolygonCoordinateFan

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Polygons.SignedArea
open Purelib.Geometry.Triangles
open CoordinateFan

/-- Three original occurrences form three ordered edges, including the closing edge. -/
private theorem triangle_occurrences (o a b c : Point Rational) :
    triangles o [a, b, c] = [triangle o a b, triangle o b c, triangle o c a] := rfl

/-- Four original occurrences form four ordered edges. -/
private theorem quadrilateral_occurrences (o a b c d : Point Rational) :
    triangles o [a, b, c, d] =
      [triangle o a b, triangle o b c, triangle o c d, triangle o d a] := rfl

/-- Empty, singleton, pair and repeated occurrences remain distinct in the traversal. -/
private theorem degenerate_occurrences (o a b : Point Rational) :
    triangles o [] = [] ∧
    triangles o [a] = [triangle o a a] ∧
    triangles o [a, b] = [triangle o a b, triangle o b a] ∧
    triangles o [a, b, b] = [triangle o a b, triangle o b b, triangle o b a] :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The exact area law applies to the retained quadrilateral fan. -/
private theorem quadrilateral_area (o a b c d : Point Rational) :
    areaSum [triangle o a b, triangle o b c, triangle o c d, triangle o d a] =
      Basic.polygonSignedArea [a, b, c, d] := signed_area o [a, b, c, d]

/-- Each fan occurrence is directly accepted by the original affine cutter. -/
private def cutFan (first last : Canonical) (o : Point Rational) (vertices : List (Point Rational)) :=
  (triangles o vertices).map (fun t => (⟨t, AffineCut.build first last t⟩ :
    Sigma (AffineCut.Cut first last)))

/-- The cutter retains the actual selected fan triangle as its input. -/
private theorem cut_original (first last : Canonical) (o a b : Point Rational) :
    (AffineCut.build first last (triangle o a b)).original = triangle o a b :=
  AffineCut.Cut.original_eq _

end TestPurelib.Geometry.PolygonCoordinateFan
