module

public import Purelib.Topology.Surface.Triangulation.Euler
import Purelib.Topology.Surface.Triangulation.Boundary.Components
public import Purelib.Topology.Mesh.EdgeCancellation
import Purelib.Topology.Polygon.Stokes
import Purelib.Data.Vector.Basic

/-!
# Original annulus topology regression

The producer is untrusted. The original incidence and every actual vertex link
are checked by the executable Lean procedure, and the kernel verifies success.
-/

public section

namespace TestPurelib.Topology.Surface.Annulus

open Purelib.Topology.Polygon
open Purelib.Topology.Mesh
open Purelib.Topology.Surface.Triangulation
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector.Basic (vectorOfFn)
open Purelib.Data.Fin.Bijection (Component)

/-- The original cyclic triangle bank of this displayed finite surface. -/
@[expose] def faces (index : Fin 6) : Stokes.OrientedTriangle 6 :=
  if index.val = 0 then ⟨0, 1, 4⟩
  else if index.val = 1 then ⟨0, 4, 3⟩
  else if index.val = 2 then ⟨1, 2, 5⟩
  else if index.val = 3 then ⟨1, 5, 4⟩
  else if index.val = 4 then ⟨2, 0, 3⟩
  else ⟨2, 3, 5⟩

/-- Retain the original incidence owner built from those same indexed faces. -/
@[expose] def owner : Stokes.Triangulation 6 6 := EdgeCancellation.triangulateFaces faces

/-- Match each original bounded corner occurrence to its retained original cell slot. -/
@[expose] def slots (index : Fin 18) : Fin 18 :=
  if index.val = 0 then 0
  else if index.val = 1 then 6
  else if index.val = 2 then 8
  else if index.val = 3 then 9
  else if index.val = 4 then 1
  else if index.val = 5 then 10
  else if index.val = 6 then 2
  else if index.val = 7 then 12
  else if index.val = 8 then 14
  else if index.val = 9 then 15
  else if index.val = 10 then 3
  else if index.val = 11 then 7
  else if index.val = 12 then 4
  else if index.val = 13 then 11
  else if index.val = 14 then 16
  else if index.val = 15 then 17
  else if index.val = 16 then 5
  else 13

/-- Recover the same original corner occurrence from its retained original cell slot. -/
@[expose] def corners (index : Fin 18) : Fin 18 :=
  if index.val = 0 then 0
  else if index.val = 1 then 4
  else if index.val = 2 then 6
  else if index.val = 3 then 10
  else if index.val = 4 then 12
  else if index.val = 5 then 16
  else if index.val = 6 then 1
  else if index.val = 7 then 11
  else if index.val = 8 then 2
  else if index.val = 9 then 3
  else if index.val = 10 then 5
  else if index.val = 11 then 13
  else if index.val = 12 then 7
  else if index.val = 13 then 17
  else if index.val = 14 then 8
  else if index.val = 15 then 9
  else if index.val = 16 then 14
  else 15

/-- Materialize both actual original incidence maps once in their retained bounded tables. -/
@[expose] def gluing : Gluing owner := Gluing.ofMaps slots corners

/-- Each original vertex keeps its exhaustive actual corner order in the original gluing. -/
@[expose] def orders : VectorData (LinkOrder owner) 6 := vectorOfFn fun vertex =>
  if vertex.val = 0 then LinkOrder.path [Corner.ofCode owner 13, Corner.ofCode owner 3, Corner.ofCode owner 0]
  else if vertex.val = 1 then LinkOrder.path [Corner.ofCode owner 1, Corner.ofCode owner 9, Corner.ofCode owner 6]
  else if vertex.val = 2 then LinkOrder.path [Corner.ofCode owner 7, Corner.ofCode owner 15, Corner.ofCode owner 12]
  else if vertex.val = 3 then LinkOrder.path [Corner.ofCode owner 5, Corner.ofCode owner 14, Corner.ofCode owner 16]
  else if vertex.val = 4 then LinkOrder.path [Corner.ofCode owner 11, Corner.ofCode owner 2, Corner.ofCode owner 4]
  else LinkOrder.path [Corner.ofCode owner 17, Corner.ofCode owner 8, Corner.ofCode owner 10]

/-- The same original incidence and all actual original vertex links pass executable preparation. -/
private theorem accepted : (Manifold.prepare gluing orders).Accepted := by
  change True
  exact True.intro

/-- Read the complete original surface certificate from that same retained successful preparation. -/
theorem surface : Manifold gluing orders := Manifold.Preparation.value _ accepted

/-- The original face, boundary and internal-cell banks retain their computed finite sizes. -/
private theorem original_cell_counts : owner.boundary.length = 6 ∧
    owner.internalEdges.length = 6 := by
  constructor <;> decide

/-- The original signed vertex/edge/face count has the actual Euler value of this surface. -/
private theorem original_euler : owner.eulerCharacteristic = 0 :=
  by decide

/-- The actual original boundary traversal follows the displayed separate boundary components. -/
private theorem boundary_traversal : ∀ index : Fin owner.boundary.length,
    (surface.boundaryPermutation.forward index).val =
      if index.val = 0 then 2
      else if index.val = 1 then 5
      else if index.val = 2 then 4
      else if index.val = 3 then 1
      else if index.val = 4 then 0
      else 3 := by decide

/-- The retained interior bank contains exactly the original vertices with actual closed links. -/
private theorem interior_vertex_bank : surface.interiorVertices = [] := by decide

/-- The original boundary vertices and cells have their independently derived equal count. -/
private theorem boundary_count : surface.boundaryVertices.length = owner.boundary.length := surface.boundary_count

/-- The original weighted vertex/face coefficient equals twice the independently computed original Euler count. -/
private theorem weighted_count :
    2 * (surface.interiorVertices.length : Int) + (surface.boundaryVertices.length : Int) - 6 =
      2 * owner.eulerCharacteristic := surface.weighted_vertex_face_count

/-- Retain the same original traversal and its actual exhaustive boundary component cycles. -/
private def boundaryComponents : BoundaryComponents surface := BoundaryComponents.ofManifold surface

/-- The actual original boundary decomposition retains the displayed separate component cycles. -/
private theorem boundary_component_lists :
    boundaryComponents.decomposition.components.map (fun component => component.nodes.map Fin.val) =
      [[0, 2, 4], [1, 5, 3]] := by decide

/-- Each original boundary cell occurs exactly once across the actual retained component-cycle lists. -/
private theorem boundary_components_unique :
    (boundaryComponents.decomposition.components.flatMap Component.nodes).Nodup :=
  boundaryComponents.unique

/-- Every original boundary cell is covered by the actual retained component-cycle lists. -/
private theorem boundary_components_exhaustive (index : Fin owner.boundary.length) :
    index ∈ boundaryComponents.decomposition.components.flatMap Component.nodes :=
  boundaryComponents.exhaustive index

end TestPurelib.Topology.Surface.Annulus
