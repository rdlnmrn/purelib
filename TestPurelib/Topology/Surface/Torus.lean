module

public import Purelib.Topology.Surface.Triangulation.Euler
import Purelib.Topology.Surface.Triangulation.Boundary.Components
public import Purelib.Topology.Mesh.EdgeCancellation
import Purelib.Topology.Polygon.Stokes
import Purelib.Data.Vector.Basic

/-!
# Original torus topology regression

The producer is untrusted. The original incidence and every actual vertex link
are checked by the executable Lean procedure, and the kernel verifies success.
-/

public section

namespace TestPurelib.Topology.Surface.Torus

open Purelib.Topology.Polygon
open Purelib.Topology.Mesh
open Purelib.Topology.Surface.Triangulation
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector.Basic (vectorOfFn)
open Purelib.Data.Fin.Bijection (Component)

/-- The original cyclic triangle bank of this displayed finite surface. -/
@[expose] def faces (index : Fin 18) : Stokes.OrientedTriangle 9 :=
  if index.val = 0 then ⟨0, 1, 4⟩
  else if index.val = 1 then ⟨0, 4, 3⟩
  else if index.val = 2 then ⟨1, 2, 5⟩
  else if index.val = 3 then ⟨1, 5, 4⟩
  else if index.val = 4 then ⟨2, 0, 3⟩
  else if index.val = 5 then ⟨2, 3, 5⟩
  else if index.val = 6 then ⟨3, 4, 7⟩
  else if index.val = 7 then ⟨3, 7, 6⟩
  else if index.val = 8 then ⟨4, 5, 8⟩
  else if index.val = 9 then ⟨4, 8, 7⟩
  else if index.val = 10 then ⟨5, 3, 6⟩
  else if index.val = 11 then ⟨5, 6, 8⟩
  else if index.val = 12 then ⟨6, 7, 1⟩
  else if index.val = 13 then ⟨6, 1, 0⟩
  else if index.val = 14 then ⟨7, 8, 2⟩
  else if index.val = 15 then ⟨7, 2, 1⟩
  else if index.val = 16 then ⟨8, 6, 0⟩
  else ⟨8, 0, 2⟩

/-- Retain the original incidence owner built from those same indexed faces. -/
@[expose] def owner : Stokes.Triangulation 9 18 := EdgeCancellation.triangulateFaces faces

/-- Match each original bounded corner occurrence to its retained original cell slot. -/
@[expose] def slots (index : Fin 54) : Fin 54 :=
  if index.val = 0 then 0
  else if index.val = 1 then 2
  else if index.val = 2 then 4
  else if index.val = 3 then 5
  else if index.val = 4 then 6
  else if index.val = 5 then 8
  else if index.val = 6 then 10
  else if index.val = 7 then 12
  else if index.val = 8 then 14
  else if index.val = 9 then 15
  else if index.val = 10 then 16
  else if index.val = 11 then 3
  else if index.val = 12 then 18
  else if index.val = 13 then 9
  else if index.val = 14 then 20
  else if index.val = 15 then 21
  else if index.val = 16 then 22
  else if index.val = 17 then 13
  else if index.val = 18 then 7
  else if index.val = 19 then 24
  else if index.val = 20 then 26
  else if index.val = 21 then 27
  else if index.val = 22 then 28
  else if index.val = 23 then 30
  else if index.val = 24 then 17
  else if index.val = 25 then 32
  else if index.val = 26 then 34
  else if index.val = 27 then 35
  else if index.val = 28 then 36
  else if index.val = 29 then 25
  else if index.val = 30 then 23
  else if index.val = 31 then 31
  else if index.val = 32 then 38
  else if index.val = 33 then 39
  else if index.val = 34 then 40
  else if index.val = 35 then 33
  else if index.val = 36 then 29
  else if index.val = 37 then 42
  else if index.val = 38 then 44
  else if index.val = 39 then 45
  else if index.val = 40 then 1
  else if index.val = 41 then 46
  else if index.val = 42 then 37
  else if index.val = 43 then 48
  else if index.val = 44 then 50
  else if index.val = 45 then 51
  else if index.val = 46 then 11
  else if index.val = 47 then 43
  else if index.val = 48 then 41
  else if index.val = 49 then 47
  else if index.val = 50 then 52
  else if index.val = 51 then 53
  else if index.val = 52 then 19
  else 49

/-- Recover the same original corner occurrence from its retained original cell slot. -/
@[expose] def corners (index : Fin 54) : Fin 54 :=
  if index.val = 0 then 0
  else if index.val = 1 then 40
  else if index.val = 2 then 1
  else if index.val = 3 then 11
  else if index.val = 4 then 2
  else if index.val = 5 then 3
  else if index.val = 6 then 4
  else if index.val = 7 then 18
  else if index.val = 8 then 5
  else if index.val = 9 then 13
  else if index.val = 10 then 6
  else if index.val = 11 then 46
  else if index.val = 12 then 7
  else if index.val = 13 then 17
  else if index.val = 14 then 8
  else if index.val = 15 then 9
  else if index.val = 16 then 10
  else if index.val = 17 then 24
  else if index.val = 18 then 12
  else if index.val = 19 then 52
  else if index.val = 20 then 14
  else if index.val = 21 then 15
  else if index.val = 22 then 16
  else if index.val = 23 then 30
  else if index.val = 24 then 19
  else if index.val = 25 then 29
  else if index.val = 26 then 20
  else if index.val = 27 then 21
  else if index.val = 28 then 22
  else if index.val = 29 then 36
  else if index.val = 30 then 23
  else if index.val = 31 then 31
  else if index.val = 32 then 25
  else if index.val = 33 then 35
  else if index.val = 34 then 26
  else if index.val = 35 then 27
  else if index.val = 36 then 28
  else if index.val = 37 then 42
  else if index.val = 38 then 32
  else if index.val = 39 then 33
  else if index.val = 40 then 34
  else if index.val = 41 then 48
  else if index.val = 42 then 37
  else if index.val = 43 then 47
  else if index.val = 44 then 38
  else if index.val = 45 then 39
  else if index.val = 46 then 41
  else if index.val = 47 then 49
  else if index.val = 48 then 43
  else if index.val = 49 then 53
  else if index.val = 50 then 44
  else if index.val = 51 then 45
  else if index.val = 52 then 50
  else 51

/-- Materialize both actual original incidence maps once in their retained bounded tables. -/
@[expose] def gluing : Gluing owner := Gluing.ofMaps slots corners

/-- Each original vertex keeps its exhaustive actual corner order in the original gluing. -/
@[expose] def orders : VectorData (LinkOrder owner) 9 := vectorOfFn fun vertex =>
  if vertex.val = 0 then LinkOrder.cycle [
    Corner.ofCode owner 0,
    Corner.ofCode owner 41,
    Corner.ofCode owner 50,
    Corner.ofCode owner 52,
    Corner.ofCode owner 13,
    Corner.ofCode owner 3]
  else if vertex.val = 1 then LinkOrder.cycle [
    Corner.ofCode owner 1,
    Corner.ofCode owner 9,
    Corner.ofCode owner 6,
    Corner.ofCode owner 47,
    Corner.ofCode owner 38,
    Corner.ofCode owner 40]
  else if vertex.val = 2 then LinkOrder.cycle [
    Corner.ofCode owner 7,
    Corner.ofCode owner 15,
    Corner.ofCode owner 12,
    Corner.ofCode owner 53,
    Corner.ofCode owner 44,
    Corner.ofCode owner 46]
  else if vertex.val = 3 then LinkOrder.cycle [
    Corner.ofCode owner 5,
    Corner.ofCode owner 14,
    Corner.ofCode owner 16,
    Corner.ofCode owner 31,
    Corner.ofCode owner 21,
    Corner.ofCode owner 18]
  else if vertex.val = 4 then LinkOrder.cycle [
    Corner.ofCode owner 2,
    Corner.ofCode owner 4,
    Corner.ofCode owner 19,
    Corner.ofCode owner 27,
    Corner.ofCode owner 24,
    Corner.ofCode owner 11]
  else if vertex.val = 5 then LinkOrder.cycle [
    Corner.ofCode owner 8,
    Corner.ofCode owner 10,
    Corner.ofCode owner 25,
    Corner.ofCode owner 33,
    Corner.ofCode owner 30,
    Corner.ofCode owner 17]
  else if vertex.val = 6 then LinkOrder.cycle [
    Corner.ofCode owner 23,
    Corner.ofCode owner 32,
    Corner.ofCode owner 34,
    Corner.ofCode owner 49,
    Corner.ofCode owner 39,
    Corner.ofCode owner 36]
  else if vertex.val = 7 then LinkOrder.cycle [
    Corner.ofCode owner 20,
    Corner.ofCode owner 22,
    Corner.ofCode owner 37,
    Corner.ofCode owner 45,
    Corner.ofCode owner 42,
    Corner.ofCode owner 29]
  else LinkOrder.cycle [
    Corner.ofCode owner 26,
    Corner.ofCode owner 28,
    Corner.ofCode owner 43,
    Corner.ofCode owner 51,
    Corner.ofCode owner 48,
    Corner.ofCode owner 35]

/-- The same original incidence and all actual original vertex links pass executable preparation. -/
private theorem accepted : (Manifold.prepare gluing orders).Accepted := by
  change True
  exact True.intro

/-- Read the complete original surface certificate from that same retained successful preparation. -/
theorem surface : Manifold gluing orders := Manifold.Preparation.value _ accepted

/-- The original face, boundary and internal-cell banks retain their computed finite sizes. -/
private theorem original_cell_counts : owner.boundary.length = 0 ∧
    owner.internalEdges.length = 27 := by
  constructor <;> decide

/-- The original signed vertex/edge/face count has the actual Euler value of this surface. -/
private theorem original_euler : owner.eulerCharacteristic = 0 :=
  by decide

/-- The actual original boundary traversal follows the displayed separate boundary components. -/
private theorem boundary_traversal : ∀ index : Fin owner.boundary.length,
    (surface.boundaryPermutation.forward index).val =
      Fin.elim0 index := fun index => Fin.elim0 index

/-- The retained interior bank contains exactly the original vertices with actual closed links. -/
private theorem interior_vertex_bank : surface.interiorVertices = [0, 1, 2, 3, 4, 5, 6, 7, 8] := by decide

/-- The original boundary vertices and cells have their independently derived equal count. -/
private theorem boundary_count : surface.boundaryVertices.length = owner.boundary.length := surface.boundary_count

/-- The original weighted vertex/face coefficient equals twice the independently computed original Euler count. -/
private theorem weighted_count :
    2 * (surface.interiorVertices.length : Int) + (surface.boundaryVertices.length : Int) - 18 =
      2 * owner.eulerCharacteristic := surface.weighted_vertex_face_count

/-- Retain the same original traversal and its actual exhaustive boundary component cycles. -/
private def boundaryComponents : BoundaryComponents surface := BoundaryComponents.ofManifold surface

/-- The actual original boundary decomposition retains the displayed separate component cycles. -/
private theorem boundary_component_lists :
    boundaryComponents.decomposition.components.map (fun component => component.nodes.map Fin.val) =
      [] := by decide

/-- Each original boundary cell occurs exactly once across the actual retained component-cycle lists. -/
private theorem boundary_components_unique :
    (boundaryComponents.decomposition.components.flatMap Component.nodes).Nodup :=
  boundaryComponents.unique

/-- Every original boundary cell is covered by the actual retained component-cycle lists. -/
private theorem boundary_components_exhaustive (index : Fin owner.boundary.length) :
    index ∈ boundaryComponents.decomposition.components.flatMap Component.nodes :=
  boundaryComponents.exhaustive index

end TestPurelib.Topology.Surface.Torus
