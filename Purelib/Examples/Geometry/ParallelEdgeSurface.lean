module

public import Purelib.Geometry.Surfaces.Triangulation.Occurrence.SpatialPreparation
public import Purelib.Data.Vector.Basic

/-! # A suspension with parallel equatorial cells

The four faces suspend a two-edge digon. The two equatorial cells have the
same endpoint labels but are distinct original cell positions; their slots
pair northern and southern occurrences. The rational positions make every
face noncollinear.
-/

public section

namespace Purelib.Examples.Geometry.ParallelEdgeSurface

open Purelib.Geometry.Surfaces.Triangulation
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector.Basic (vectorOfFn)
open Purelib.Data.Rat.Fraction (Rational)

/-- The four original oriented faces. -/
@[expose] def faces (index : Fin 4) : Stokes.OrientedTriangle 4 :=
  if index.val = 0 then ⟨0, 1, 2⟩ else if index.val = 1 then ⟨1, 0, 2⟩
  else if index.val = 2 then ⟨0, 1, 3⟩ else ⟨1, 0, 3⟩

/-- The original triangulation retains both occurrences of the internal edge 01. -/
@[expose] def owner : Stokes.Triangulation 4 4 where
  faces := faces
  boundary := []
  internalEdges := [⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 2⟩, ⟨2, 0⟩, ⟨1, 3⟩, ⟨3, 0⟩]
  incidence := by
    apply Stokes.EdgeReordering.trans
      (Stokes.EdgeReordering.cons _
      (Stokes.EdgeReordering.cons _ (Stokes.EdgeReordering.swap _ _ _)))
    apply Stokes.EdgeReordering.trans (Stokes.EdgeReordering.cons _ (Stokes.EdgeReordering.swap _ _ _))
    apply Stokes.EdgeReordering.trans
      (Stokes.EdgeReordering.cons _
      (Stokes.EdgeReordering.cons _
      (Stokes.EdgeReordering.cons _
      (Stokes.EdgeReordering.cons _
      (Stokes.EdgeReordering.cons _ (Stokes.EdgeReordering.swap _ _ _))))))
    apply Stokes.EdgeReordering.trans
      (Stokes.EdgeReordering.cons _
      (Stokes.EdgeReordering.cons _
      (Stokes.EdgeReordering.cons _
      (Stokes.EdgeReordering.cons _ (Stokes.EdgeReordering.swap _ _ _)))))
    apply Stokes.EdgeReordering.trans
      (Stokes.EdgeReordering.cons _
      (Stokes.EdgeReordering.cons _
      (Stokes.EdgeReordering.cons _ (Stokes.EdgeReordering.swap _ _ _))))
    apply Stokes.EdgeReordering.trans
      (Stokes.EdgeReordering.cons _
      (Stokes.EdgeReordering.cons _ (Stokes.EdgeReordering.swap _ _ _)))
    apply Stokes.EdgeReordering.trans
      (Stokes.EdgeReordering.cons _
      (Stokes.EdgeReordering.cons _
      (Stokes.EdgeReordering.cons _
      (Stokes.EdgeReordering.cons _
      (Stokes.EdgeReordering.cons _
      (Stokes.EdgeReordering.cons _
      (Stokes.EdgeReordering.cons _
      (Stokes.EdgeReordering.cons _ (Stokes.EdgeReordering.swap _ _ _)))))))))
    apply Stokes.EdgeReordering.trans
      (Stokes.EdgeReordering.cons _
      (Stokes.EdgeReordering.cons _
      (Stokes.EdgeReordering.cons _
      (Stokes.EdgeReordering.cons _
      (Stokes.EdgeReordering.cons _
      (Stokes.EdgeReordering.cons _
      (Stokes.EdgeReordering.cons _ (Stokes.EdgeReordering.swap _ _ _))))))))
    apply Stokes.EdgeReordering.trans
      (Stokes.EdgeReordering.cons _
      (Stokes.EdgeReordering.cons _
      (Stokes.EdgeReordering.cons _
      (Stokes.EdgeReordering.cons _
      (Stokes.EdgeReordering.cons _
      (Stokes.EdgeReordering.cons _ (Stokes.EdgeReordering.swap _ _ _)))))))
    apply Stokes.EdgeReordering.trans
      (Stokes.EdgeReordering.cons _
      (Stokes.EdgeReordering.cons _
      (Stokes.EdgeReordering.cons _
      (Stokes.EdgeReordering.cons _
      (Stokes.EdgeReordering.cons _ (Stokes.EdgeReordering.swap _ _ _))))))
    apply Stokes.EdgeReordering.trans
      (Stokes.EdgeReordering.cons _
      (Stokes.EdgeReordering.cons _
      (Stokes.EdgeReordering.cons _
      (Stokes.EdgeReordering.cons _ (Stokes.EdgeReordering.swap _ _ _)))))
    apply Stokes.EdgeReordering.trans
      (Stokes.EdgeReordering.cons _
      (Stokes.EdgeReordering.cons _
      (Stokes.EdgeReordering.cons _ (Stokes.EdgeReordering.swap _ _ _))))
    apply Stokes.EdgeReordering.trans
      (Stokes.EdgeReordering.cons _
      (Stokes.EdgeReordering.cons _
      (Stokes.EdgeReordering.cons _
      (Stokes.EdgeReordering.cons _
      (Stokes.EdgeReordering.cons _
      (Stokes.EdgeReordering.cons _ (Stokes.EdgeReordering.swap _ _ _)))))))
    apply Stokes.EdgeReordering.trans
      (Stokes.EdgeReordering.cons _
      (Stokes.EdgeReordering.cons _
      (Stokes.EdgeReordering.cons _
      (Stokes.EdgeReordering.cons _
      (Stokes.EdgeReordering.cons _ (Stokes.EdgeReordering.swap _ _ _))))))
    apply Stokes.EdgeReordering.trans
      (Stokes.EdgeReordering.cons _
      (Stokes.EdgeReordering.cons _
      (Stokes.EdgeReordering.cons _
      (Stokes.EdgeReordering.cons _
      (Stokes.EdgeReordering.cons _
      (Stokes.EdgeReordering.cons _
      (Stokes.EdgeReordering.cons _
      (Stokes.EdgeReordering.cons _
      (Stokes.EdgeReordering.cons _
      (Stokes.EdgeReordering.cons _ (Stokes.EdgeReordering.swap _ _ _)))))))))))
    apply Stokes.EdgeReordering.trans
      (Stokes.EdgeReordering.cons _
      (Stokes.EdgeReordering.cons _
      (Stokes.EdgeReordering.cons _
      (Stokes.EdgeReordering.cons _
      (Stokes.EdgeReordering.cons _
      (Stokes.EdgeReordering.cons _
      (Stokes.EdgeReordering.cons _
      (Stokes.EdgeReordering.cons _
      (Stokes.EdgeReordering.cons _ (Stokes.EdgeReordering.swap _ _ _))))))))))
    apply Stokes.EdgeReordering.cons _
    apply Stokes.EdgeReordering.cons _
    apply Stokes.EdgeReordering.cons _
    apply Stokes.EdgeReordering.cons _
    apply Stokes.EdgeReordering.cons _
    apply Stokes.EdgeReordering.cons _
    apply Stokes.EdgeReordering.cons _
    apply Stokes.EdgeReordering.cons _
    apply Stokes.EdgeReordering.cons _
    apply Stokes.EdgeReordering.cons _
    apply Stokes.EdgeReordering.cons _
    apply Stokes.EdgeReordering.cons _
    exact Stokes.EdgeReordering.nil

/-- Each original face-edge occurrence maps to its retained oriented slot. -/
@[expose] def slots (index : Fin 12) : Fin 12 :=
  if index.val = 0 then 0 else
  if index.val = 1 then 4 else
  if index.val = 2 then 6 else
  if index.val = 3 then 3 else
  if index.val = 4 then 7 else
  if index.val = 5 then 5 else
  if index.val = 6 then 2 else
  if index.val = 7 then 8 else
  if index.val = 8 then 10 else
  if index.val = 9 then 1 else
  if index.val = 10 then 11 else 9

/-- Each retained oriented slot maps back to its original face-edge occurrence. -/
@[expose] def corners (index : Fin 12) : Fin 12 :=
  if index.val = 0 then 0 else
  if index.val = 1 then 9 else
  if index.val = 2 then 6 else
  if index.val = 3 then 3 else
  if index.val = 4 then 1 else
  if index.val = 5 then 5 else
  if index.val = 6 then 2 else
  if index.val = 7 then 4 else
  if index.val = 8 then 7 else
  if index.val = 9 then 11 else
  if index.val = 10 then 8 else 10

/-- The actual occurrence tables pair the two 01 cells across the face pairs. -/
@[expose] def gluing : Gluing owner := Gluing.ofMaps slots corners

/-- The actual occurrence tables pass the incidence check. -/
theorem incidenceAccepted : (prepareOccurrence gluing).Accepted := by
  change True
  exact True.intro

/-- Incidence extracted from the original occurrence tables. -/
theorem incidence : OccurrenceIncidence gluing := (prepareOccurrence gluing).value incidenceAccepted

/-- The original corners in successor order form a cycle at every vertex. -/
@[expose] def orders : VectorData (LinkOrder owner) 4 := vectorOfFn fun vertex =>
  if vertex.val = 0 then LinkOrder.cycle [Corner.ofCode owner 0, Corner.ofCode owner 10,
    Corner.ofCode owner 6, Corner.ofCode owner 4]
  else if vertex.val = 1 then LinkOrder.cycle [Corner.ofCode owner 1, Corner.ofCode owner 3,
    Corner.ofCode owner 7, Corner.ofCode owner 9]
  else if vertex.val = 2 then LinkOrder.cycle [Corner.ofCode owner 2, Corner.ofCode owner 5]
  else LinkOrder.cycle [Corner.ofCode owner 8, Corner.ofCode owner 11]

/-- Each submitted cycle is the exhaustive actual link of its original vertex. -/
theorem links (vertex : Fin 4) : incidence.VertexLink vertex (orders vertex) := by
  have cases : vertex = 0 ∨ vertex = 1 ∨ vertex = 2 ∨ vertex = 3 :=
    (by decide : ∀ vertex : Fin 4, vertex = 0 ∨ vertex = 1 ∨ vertex = 2 ∨ vertex = 3) vertex
  rcases cases with rfl | rfl | rfl | rfl <;>
    exact (incidence.prepareLink _ _).value (by change True; exact True.intro)

/-- The four rational spatial vertices. -/
@[expose] def positions : VectorData (Vector3 Rational) 4 := vectorOfFn fun index =>
  if index.val = 0 then ⟨0, 0, 0⟩ else if index.val = 1 then ⟨1, 0, 0⟩
  else if index.val = 2 then ⟨0, 1, 0⟩ else ⟨0, -1, 0⟩

/-- The two original internal cells have the same endpoints but distinct identities. -/
theorem distinctCells :
    (Slot.interior (owner := owner) ⟨0, by decide⟩ false).edge.start =
      (Slot.interior (owner := owner) ⟨1, by decide⟩ false).edge.start ∧
    (Slot.interior (owner := owner) ⟨0, by decide⟩ false).edge.finish =
      (Slot.interior (owner := owner) ⟨1, by decide⟩ false).edge.finish ∧
    (Slot.interior (owner := owner) ⟨0, by decide⟩ false).cell ≠
      (Slot.interior (owner := owner) ⟨1, by decide⟩ false).cell := by
  exact ⟨rfl, rfl, by decide⟩

/-- Every original face has a nonzero spatial cross product. -/
theorem nondegenerate (index : Fin 4) :
    Vector3.cross (Spatial.firstEdge owner positions index)
      (Spatial.secondEdge owner positions index) ≠ ⟨0, 0, 0⟩ := by
  have cases : index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 :=
    (by decide : ∀ index : Fin 4, index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3) index
  rcases cases with h | h | h | h <;> subst index <;> decide

/-- The original gluing, links and positions pass spatial preparation. -/
theorem spatialAccepted : (Occurrence.prepareSpatial gluing orders positions).Accepted :=
  Occurrence.prepareSpatial_accepted gluing orders positions incidence links nondegenerate

end Purelib.Examples.Geometry.ParallelEdgeSurface
