module

public import Purelib.Topology.Surface.Triangulation.Euler
public import Purelib.Topology.Mesh.EdgeCancellation
import Purelib.Topology.Polygon.Stokes
import Purelib.Data.Vector.Basic

/-!
# Original finite octahedral incidence and manifold

The six original vertex labels and eight cyclic face occurrences retain their
checked incidence and link caches. No metric or curved-cell interpretation is
part of this independent finite topology owner.
-/

public section

namespace Purelib.Topology.Surface.Triangulation.Octahedron

open Purelib.Topology.Polygon
open Purelib.Topology.Mesh
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector.Basic (vectorOfFn)

/-- The original eight cyclic face occurrences use two pole labels and four cyclic equatorial labels. -/
@[expose] def faces (index : Fin 8) : Stokes.OrientedTriangle 6 :=
  if index.val = 0 then ⟨0, 2, 3⟩
  else if index.val = 1 then ⟨0, 3, 4⟩
  else if index.val = 2 then ⟨0, 4, 5⟩
  else if index.val = 3 then ⟨0, 5, 2⟩
  else if index.val = 4 then ⟨1, 2, 5⟩
  else if index.val = 5 then ⟨1, 5, 4⟩
  else if index.val = 6 then ⟨1, 4, 3⟩
  else ⟨1, 3, 2⟩

/-- Retain the original finite incidence owner constructed from that same face bank. -/
@[expose] def owner : Stokes.Triangulation 6 8 := EdgeCancellation.triangulateFaces faces

/-- The original bounded corner occurrence reads its actual retained edge-cell slot. -/
@[expose] def slots (index : Fin 24) : Fin 24 :=
  if index.val = 0 then 0
  else if index.val = 1 then 2
  else if index.val = 2 then 4
  else if index.val = 3 then 5
  else if index.val = 4 then 6
  else if index.val = 5 then 8
  else if index.val = 6 then 9
  else if index.val = 7 then 10
  else if index.val = 8 then 12
  else if index.val = 9 then 13
  else if index.val = 10 then 14
  else if index.val = 11 then 1
  else if index.val = 12 then 16
  else if index.val = 13 then 15
  else if index.val = 14 then 18
  else if index.val = 15 then 19
  else if index.val = 16 then 11
  else if index.val = 17 then 20
  else if index.val = 18 then 21
  else if index.val = 19 then 7
  else if index.val = 20 then 22
  else if index.val = 21 then 23
  else if index.val = 22 then 3
  else 17

/-- The original bounded edge-cell slot reads its same retained corner occurrence. -/
@[expose] def corners (index : Fin 24) : Fin 24 :=
  if index.val = 0 then 0
  else if index.val = 1 then 11
  else if index.val = 2 then 1
  else if index.val = 3 then 22
  else if index.val = 4 then 2
  else if index.val = 5 then 3
  else if index.val = 6 then 4
  else if index.val = 7 then 19
  else if index.val = 8 then 5
  else if index.val = 9 then 6
  else if index.val = 10 then 7
  else if index.val = 11 then 16
  else if index.val = 12 then 8
  else if index.val = 13 then 9
  else if index.val = 14 then 10
  else if index.val = 15 then 13
  else if index.val = 16 then 12
  else if index.val = 17 then 23
  else if index.val = 18 then 14
  else if index.val = 19 then 15
  else if index.val = 20 then 17
  else if index.val = 21 then 18
  else if index.val = 22 then 20
  else 21

/-- Materialize both original bounded incidence maps once in their retained lookup caches. -/
@[expose] def gluing : Gluing owner := Gluing.ofMaps slots corners

/-- Each original vertex retains its actual exhaustive oriented cycle of incident corner occurrences. -/
@[expose] def orders : VectorData (LinkOrder owner) 6 := vectorOfFn fun vertex =>
  if vertex.val = 0 then LinkOrder.cycle [Corner.ofCode owner 0,
      Corner.ofCode owner 9,
      Corner.ofCode owner 6,
      Corner.ofCode owner 3]
  else if vertex.val = 1 then LinkOrder.cycle [Corner.ofCode owner 12,
      Corner.ofCode owner 21,
      Corner.ofCode owner 18,
      Corner.ofCode owner 15]
  else if vertex.val = 2 then LinkOrder.cycle [Corner.ofCode owner 1,
      Corner.ofCode owner 23,
      Corner.ofCode owner 13,
      Corner.ofCode owner 11]
  else if vertex.val = 3 then LinkOrder.cycle [Corner.ofCode owner 2,
      Corner.ofCode owner 4,
      Corner.ofCode owner 20,
      Corner.ofCode owner 22]
  else if vertex.val = 4 then LinkOrder.cycle [Corner.ofCode owner 5,
      Corner.ofCode owner 7,
      Corner.ofCode owner 17,
      Corner.ofCode owner 19]
  else LinkOrder.cycle [Corner.ofCode owner 8,
      Corner.ofCode owner 10,
      Corner.ofCode owner 14,
      Corner.ofCode owner 16]

/-- The same original incidence and every original vertex cycle pass the actual executable checker. -/
private theorem accepted : (Manifold.prepare gluing orders).Accepted := by
  change True
  exact True.intro

/-- Read the original closed surface refinement from that same retained successful preparation. -/
theorem surface : Manifold gluing orders := Manifold.Preparation.value _ accepted

/-- The original boundary and internal-edge occurrence banks retain their independently computed sizes. -/
theorem cell_counts : owner.boundary.length = 0 ∧ owner.internalEdges.length = 12 := by
  constructor <;> decide

/-- The original vertex/edge/face count independently gives Euler characteristic two. -/
theorem euler : owner.eulerCharacteristic = 2 := by decide

/-- Every original bounded vertex link is the retained closed cyclic link from the original preparation. -/
theorem closed_links (vertex : Fin 6) : (orders vertex).closed = true := by
  have positions : ∀ index : Fin 6, index = 0 ∨ index = 1 ∨ index = 2 ∨
      index = 3 ∨ index = 4 ∨ index = 5 := by decide
  rcases positions vertex with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

end Purelib.Topology.Surface.Triangulation.Octahedron
