module

import Purelib.Geometry.Surfaces.Triangulation.Occurrence.SpatialPreparation
import Purelib.Data.Vector.Basic

/-! # Spatial occurrence surface with parallel boundary cells -/

namespace TestPurelib.Geometry.OccurrenceSpatialRepeatedEndpoints

open Purelib.Geometry.Surfaces.Triangulation
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector.Basic (vectorOfFn)
open Purelib.Data.Rat.Fraction (Rational)

/-- Two oppositely oriented original faces share the same three vertex labels. -/
private def faces (index : Fin 2) : Stokes.OrientedTriangle 3 :=
  if index.val = 0 then ⟨0, 1, 2⟩ else ⟨1, 0, 2⟩

/-- The two original boundary occurrences remain separate; the other edges are paired. -/
private def owner : Stokes.Triangulation 3 2 where
  faces := faces
  boundary := [⟨0, 1⟩, ⟨1, 0⟩]
  internalEdges := [⟨1, 2⟩, ⟨2, 0⟩]
  incidence := by
    apply Stokes.EdgeReordering.trans
      (Stokes.EdgeReordering.cons _ (Stokes.EdgeReordering.cons _
        (Stokes.EdgeReordering.swap _ _ _)))
    apply Stokes.EdgeReordering.trans
      (Stokes.EdgeReordering.cons _ (Stokes.EdgeReordering.swap _ _ _))
    apply Stokes.EdgeReordering.cons _
    apply Stokes.EdgeReordering.cons _
    apply Stokes.EdgeReordering.cons _
    apply Stokes.EdgeReordering.trans
      (Stokes.EdgeReordering.cons _ (Stokes.EdgeReordering.swap _ _ _))
    exact Stokes.EdgeReordering.swap _ _ _

/-- The forward table retains each of the six original slots. -/
private def slots (index : Fin 6) : Fin 6 :=
  if index.val = 0 then 0 else if index.val = 1 then 2
  else if index.val = 2 then 4 else if index.val = 3 then 1
  else if index.val = 4 then 5 else 3

/-- The inverse table retains each of the six original corner occurrences. -/
private def corners (index : Fin 6) : Fin 6 :=
  if index.val = 0 then 0 else if index.val = 1 then 3
  else if index.val = 2 then 1 else if index.val = 3 then 5
  else if index.val = 4 then 2 else 4

/-- The original corner and slot maps record both boundary and internal occurrences. -/
private def gluing : Gluing owner := Gluing.ofMaps slots corners

/-- The original links follow the two paired edges, with a closed link at vertex two. -/
private def orders : VectorData (LinkOrder owner) 3 := vectorOfFn fun vertex =>
  if vertex.val = 0 then LinkOrder.path [Corner.ofCode owner 4, Corner.ofCode owner 0]
  else if vertex.val = 1 then LinkOrder.path [Corner.ofCode owner 1, Corner.ofCode owner 3]
  else LinkOrder.cycle [Corner.ofCode owner 2, Corner.ofCode owner 5]

/-- The three original spatial vertices form a nondegenerate rational triangle. -/
private def positions : VectorData (Vector3 Rational) 3 := vectorOfFn fun index =>
  if index.val = 0 then ⟨0, 0, 0⟩ else if index.val = 1 then ⟨1, 0, 0⟩ else ⟨0, 1, 0⟩

/-- Both distinct boundary cells have the same endpoint labels in opposite orders. -/
theorem distinctCells :
    (Slot.boundary (owner := owner) ⟨0, by decide⟩).edge.start =
      (Slot.boundary (owner := owner) ⟨1, by decide⟩).edge.finish ∧
    (Slot.boundary (owner := owner) ⟨0, by decide⟩).edge.finish =
      (Slot.boundary (owner := owner) ⟨1, by decide⟩).edge.start ∧
    (Slot.boundary (owner := owner) ⟨0, by decide⟩).cell ≠
      (Slot.boundary (owner := owner) ⟨1, by decide⟩).cell := by
  exact ⟨rfl, rfl, by decide⟩

/-- The original occurrence surface succeeds with its chart-derived quadrances. -/
theorem prepared :
    (match Occurrence.prepareSpatial gluing orders positions with
    | .surface _ surface _ => ∀ index position,
      (surface.matching.bank.get index).quadrances position =
        (Spatial.edge positions (⟨index, position⟩ : Corner owner)).quadrance
    | _ => False) := by
  intro index position
  exact Spatial.faceBank_quadrance _ index position

/-- The returned incidence keeps both boundary cells at their original face corners. -/
theorem retainedCells :
    (match Occurrence.prepareSpatial gluing orders positions with
    | .surface _ surface _ =>
      surface.incidence.slot (Corner.ofCode owner 0) = Slot.boundary ⟨0, by decide⟩ ∧
      surface.incidence.slot (Corner.ofCode owner 3) = Slot.boundary ⟨1, by decide⟩
    | _ => False) := by
  exact ⟨rfl, rfl⟩

/-- The two retained boundary occurrences both have unit spatial quadrance. -/
theorem boundaryQuadrances :
    (match Occurrence.prepareSpatial gluing orders positions with
    | .surface _ surface _ =>
      (surface.matching.bank.get 0).quadrances 0 = 1 ∧
      (surface.matching.bank.get 1).quadrances 0 = 1
    | _ => False) := by
  constructor
  · exact (Spatial.faceBank_quadrance _ 0 0).trans (by decide)
  · exact (Spatial.faceBank_quadrance _ 1 0).trans (by decide)

/-- Every refined child retains the original face of its parent occurrence. -/
theorem parentFace :
    (match Occurrence.prepareSpatial gluing orders positions with
    | .surface _ surface _ => ∀ corner side, surface.parentFace
        (OccurrenceRefinement.child corner side) = corner.face
    | _ => False) := by
  intro corner side
  exact OccurrenceRefinement.parentFace_child corner side

end TestPurelib.Geometry.OccurrenceSpatialRepeatedEndpoints
