module

import Purelib.Geometry.Polygons.SignedArea.CoordinateBoundary
import Purelib.Topology.Mesh.EdgeCancellation

/-! # Ordinary-import occurrence boundary client -/

namespace TestPurelib.Geometry.PolygonCoordinateBoundary

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Polygons.SignedArea
open Purelib.Topology.Polygon
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)
open CoordinateBoundary

/-- Indexed faces include a duplicate and a degenerate occurrence. -/
private def indexed : Fin 4 → Stokes.OrientedTriangle 4 :=
  fun i => ([⟨0, 1, 2⟩, ⟨0, 2, 3⟩, ⟨0, 1, 2⟩, ⟨0, 0, 0⟩] :
    List (Stokes.OrientedTriangle 4)).get i

/-- Coordinate faces retain the original indexed order. -/
private def faces (point : Fin 4 → Canonical) : List CoordinateTriangle :=
  [⟨point 0, point 1, point 2⟩, ⟨point 0, point 2, point 3⟩,
    ⟨point 0, point 1, point 2⟩, ⟨point 0, point 0, point 0⟩]

/-- Ordered edges left after removing one reversed pair and the loops. -/
private def boundary : List (Stokes.OrientedEdge 4) :=
  [⟨0, 1⟩, ⟨1, 2⟩, ⟨2, 3⟩, ⟨3, 0⟩, ⟨0, 1⟩, ⟨1, 2⟩, ⟨2, 0⟩]

/-- One directed edge from the reversed shared pair. -/
private def pairs : List (Stokes.OrientedEdge 4) := [⟨2, 0⟩]
/-- The three edges of the degenerate face remain distinct occurrences. -/
private def loops : List (Stokes.OrientedEdge 4) := [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩]

/-- Move two consecutive occurrences past a finite retained list. -/
private theorem movePair {n : Nat} (a b : Stokes.OrientedEdge n)
    (middle tail : List (Stokes.OrientedEdge n)) :
    Stokes.EdgeReordering (a :: b :: (middle ++ tail)) (middle ++ a :: b :: tail) := by
  induction middle with
  | nil => exact Purelib.Topology.Mesh.EdgeCancellation.EdgeReordering.refl _
  | cons edge rest ih =>
      exact .trans (.cons a (.swap b edge _))
        (.trans (.swap a edge _) (.cons edge ih))

/-- The shared edge occurs in opposite directions; the duplicate face and three loops remain present. -/
private theorem occurrences : Stokes.EdgeReordering (Stokes.triangleEdgeOccurrences indexed)
    (boundary ++ Stokes.pairedEdgeOccurrences pairs ++ loops) := by
  apply Stokes.EdgeReordering.cons
  apply Stokes.EdgeReordering.cons
  exact movePair ⟨2, 0⟩ ⟨0, 2⟩
    [⟨2, 3⟩, ⟨3, 0⟩, ⟨0, 1⟩, ⟨1, 2⟩, ⟨2, 0⟩] loops

/-- The actual face fold reduces to the retained boundary after the exhibited cancellation. -/
private theorem example_area (point : Fin 4 → Canonical) :
    CoordinateFan.areaSum (faces point) = edgeSum point boundary := by
  apply areaSum_eq_boundary (faces point) point indexed
  · intro i
    change Fin 4 at i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · refine Fin.cases ?_ (fun j => ?_) j
      · rfl
      · refine Fin.cases ?_ (fun j => ?_) j
        · rfl
        · refine Fin.cases ?_ (fun j => Fin.elim0 j) j
          rfl
  · intro i
    change Fin 4 at i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · refine Fin.cases ?_ (fun j => ?_) j
      · rfl
      · refine Fin.cases ?_ (fun j => ?_) j
        · rfl
        · refine Fin.cases ?_ (fun j => Fin.elim0 j) j
          rfl
  · intro i
    change Fin 4 at i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · refine Fin.cases ?_ (fun j => ?_) j
      · rfl
      · refine Fin.cases ?_ (fun j => ?_) j
        · rfl
        · refine Fin.cases ?_ (fun j => Fin.elim0 j) j
          rfl
  · exact occurrences
  · intro edge member
    change edge ∈ [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩] at member
    cases member with
    | head => rfl
    | tail _ member =>
        cases member with
        | head => rfl
        | tail _ member =>
            cases member with
            | head => rfl
            | tail _ member => exact (List.not_mem_nil member).elim

end TestPurelib.Geometry.PolygonCoordinateBoundary
