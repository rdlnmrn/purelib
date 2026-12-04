module

import Purelib.Geometry.Polygons.SignedArea.EdgeRefinement
import Purelib.Tactic.Ring

/-! # Indexed directed edge subdivision regressions -/

namespace TestPurelib.Geometry.CoordinateEdgeRefinement

open Purelib.Geometry.Polygons.SignedArea.EdgeRefinement
open Purelib.Topology.Polygon.Stokes (OrientedEdge)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Triangles

local instance : Zero Int := ⟨0⟩

/-- Arbitrary original indices retain their chain and its actual endpoints. -/
example {n : Nat} (coordinates : Fin n → Canonical) (first last : Fin n)
    (middle : List (Fin n)) :
    Purelib.Geometry.Polygons.SignedArea.BoxChains.Chain coordinates (fun _ => True)
      first (edges first middle last) last := edges_chain coordinates first last middle

/-- Reversal keeps repeated indices and reverses each occurrence. -/
example {n : Nat} (first last : Fin n) (middle : List (Fin n)) :
    edges last middle.reverse first = (edges first middle last).reverse.map OrientedEdge.reverse :=
  edges_reverse first last middle

/-- A collapsed original edge still has one fine occurrence. -/
example {n : Nat} (vertex : Fin n) : edges vertex [] vertex = [⟨vertex, vertex⟩] := rfl

/-- A repeated intermediate vertex remains an actual zero-length fine occurrence. -/
example {n : Nat} (first last : Fin n) :
    edges first [first] last = [⟨first, first⟩, ⟨first, last⟩] := rfl

/-- The ordered residual identity applies to arbitrary points and original indices. -/
example {n : Nat} (coordinates : Fin n → Canonical) (query : Point Rational)
    (first last : Fin n) (middle : List (Fin n)) := crossings_sum coordinates query first last middle

/-- A finite indexed sample table retains the exact original edge endpoints. -/
example {n count : Nat} (coordinates : Fin n → Canonical) (original : OrientedEdge n)
    (middle : Fin count → Fin n) :
    Purelib.Geometry.Polygons.SignedArea.BoxChains.Chain coordinates (fun _ => True)
      original.start (indexed original middle) original.finish := indexed_chain coordinates original middle

/-- Any scalar cut reads the original occurrence after subdivision. -/
example {n : Nat} (coordinate : Fin n → Rational) (cut : Rational)
    (first last : Fin n) (middle : List (Fin n)) := interval_crossings coordinate cut first last middle

/-- Indexed arbitrary affine witnesses preserve the actual geometric crossing. -/
example {n count : Nat} (coordinates : Fin n → Canonical) (query : Point Rational)
    (original : OrientedEdge n) (middle : Fin count → Fin n)
    (affine : ∀ i, ∃ t : Rational, point (coordinates (middle i)) =
      Affine.affineCombination (1 - t) (point (coordinates original.start)) t
        (point (coordinates original.finish))) :=
  indexed_crossings_affine coordinates query original middle affine

/-- Reversed occurrence order and directions retain the same crossing theorem. -/
example {n : Nat} (coordinates : Fin n → Canonical) (query : Point Rational)
    (first last : Fin n) (middle : List (Fin n))
    (affine : ∀ i ∈ middle.reverse, ∃ t : Rational, point (coordinates i) =
      Affine.affineCombination (1 - t) (point (coordinates last)) t (point (coordinates first))) :
    ((edges last middle.reverse first).map (fun edge =>
      Crossing.edge query (point (coordinates edge.start)) (point (coordinates edge.finish)))).sum =
      Crossing.edge query (point (coordinates last)) (point (coordinates first)) :=
  crossings_affine coordinates query last first middle.reverse affine

/-- A collapsed chord retains repeated occurrences and preserves its crossing. -/
example {n : Nat} (coordinates : Fin n → Canonical) (query : Point Rational) (vertex : Fin n) :
    ((edges vertex [vertex, vertex] vertex).map (fun edge =>
      Crossing.edge query (point (coordinates edge.start)) (point (coordinates edge.finish)))).sum =
      Crossing.edge query (point (coordinates vertex)) (point (coordinates vertex)) := by
  apply crossings_affine
  intro i member
  have same : i = vertex := by
    cases member with
    | head => rfl
    | tail _ tail =>
      cases tail with
      | head => rfl
      | tail _ impossible => nomatch impossible
  rw [same]
  refine ⟨0, ?_⟩
  apply Point.ext <;> dsimp only [Affine.affineCombination] <;> ring1

end TestPurelib.Geometry.CoordinateEdgeRefinement
