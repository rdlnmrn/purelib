module

public import Purelib.Topology.Surface.Triangulation.Boundary
public import Purelib.Data.Fin.Bijection.Decomposition
import Purelib.Topology.Polygon.Stokes
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.OfFn.Nodup
import Purelib.Data.List.Permutation
import Purelib.Data.List.Nodup
import Purelib.Data.List.Map
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Exhaustive actual boundary component cycles

The boundary traversal is materialized once and retained as the original
permutation cache. Its stored first-return components contain each original
boundary cell exactly once. Every component step matches the original oriented
finish/start endpoints, including its actual closing step.
-/

public section

namespace Purelib.Topology.Surface.Triangulation

open Purelib.Topology.Polygon
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Fin (Bijection)
open Purelib.Data.Fin.Bijection (Component Decomposition)
open Purelib.Data.List

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Gluing owner} {orders : VectorData (LinkOrder owner) vertexCount}

set_option genInjectivity false in
/-- Actual boundary components retain the same original traversal cache and its exhaustive disjoint cycle lists.

The stored permutation is the original surface's actual boundary traversal.
The component decomposition preserves every original bounded boundary-cell
index and its first-return certificate. -/
structure BoundaryComponents (surface : Manifold gluing orders) where
  /-- The materialized original boundary traversal and inverse tables. -/
  traversal : Bijection owner.boundary.length owner.boundary.length
  /-- The retained tables are that same original surface's actual boundary permutation. -/
  traversal_eq : traversal = surface.boundaryPermutation
  /-- The actual stored component cycles exhaust the original boundary-cell bank without repeats. -/
  decomposition : Decomposition traversal (List.ofFn fun index : Fin owner.boundary.length => index)

constructive_injectivity BoundaryComponents

namespace BoundaryComponents

variable {surface : Manifold gluing orders}

/-- Build exhaustive original boundary component cycles while retaining the same once-computed traversal tables. -/
@[expose] def ofManifold (surface : Manifold gluing orders) : BoundaryComponents surface :=
  let traversal := surface.boundaryPermutation
  let decomposition := Decomposition.ofPermutation traversal
  ⟨traversal, rfl, decomposition⟩

/-- Read one actual stored original component at its retained bounded list coordinate. -/
@[expose] def component (boundary : BoundaryComponents surface)
    (index : Fin boundary.decomposition.components.length) : Component boundary.traversal :=
  boundary.decomposition.components[index.val]'index.isLt

/-- The retained traversal table reads the actual original boundary successor cell. -/
theorem traversal_forward (boundary : BoundaryComponents surface) (index : Fin owner.boundary.length) :
    boundary.traversal.forward index = surface.nextBoundary index :=
  (congrArg (fun traversal => traversal.forward index) boundary.traversal_eq).trans
    (surface.boundaryPermutation_forward index)

/-- The same retained traversal joins each original boundary cell to its actual oriented endpoint successor. -/
theorem traversal_endpoints (boundary : BoundaryComponents surface) (index : Fin owner.boundary.length) :
    (owner.boundary[(boundary.traversal.forward index).val]'(boundary.traversal.forward index).isLt).start =
      (owner.boundary[index.val]'index.isLt).finish :=
  (congrArg (fun cell : Fin owner.boundary.length => (owner.boundary[cell.val]'cell.isLt).start)
    (boundary.traversal_forward index)).trans (surface.nextBoundary_endpoints index)

/-- Every original boundary cell belongs to the actual retained component-cycle lists. -/
theorem exhaustive (boundary : BoundaryComponents surface) (index : Fin owner.boundary.length) :
    index ∈ boundary.decomposition.components.flatMap Component.nodes :=
  (boundary.decomposition.covered index).mpr (OfFn.Basic.mem_ofFn.mpr ⟨index, rfl⟩)

/-- The actual component lists have no repeated original boundary-cell indices across their full enumeration. -/
theorem unique (boundary : BoundaryComponents surface) :
    (boundary.decomposition.components.flatMap Component.nodes).Nodup := boundary.decomposition.unique

/-- The actual successor permutes one retained boundary component's same original occurrence list.

The stored first-return cycle supplies its forward permutation. The
retained traversal equation identifies those same steps with the original
surface successor, including the final-to-initial step.
-/
theorem component_successor_permutation (boundary : BoundaryComponents surface)
    (component : Component boundary.traversal) :
    List.Perm (component.nodes.map surface.nextBoundary) component.nodes := by
  have retained := component.orbit.nodes_forward_permutation
  change List.Perm (component.nodes.map boundary.traversal.forward) component.nodes at retained
  have same : component.nodes.map surface.nextBoundary = component.nodes.map boundary.traversal.forward :=
    Map.map_congr_left (fun cell _member => (boundary.traversal_forward cell).symm)
  rewrite [← same] at retained
  exact retained

/-- The same stored component inventory permutes the original complete bounded boundary-cell carrier. -/
theorem inventory_permutation (boundary : BoundaryComponents surface) :
    List.Perm (boundary.decomposition.components.flatMap Component.nodes)
      (List.ofFn fun index : Fin owner.boundary.length => index) :=
  Permutation.of_nodup_mem_iff boundary.unique
    (OfFn.Nodup.nodup_ofFn_of_injective (fun _ _ same => same)) boundary.decomposition.covered

/-- The original boundary successor permutes the full original cell carrier through its same retained component cycles.

Each component's cached forward cycle is folded structurally. Exhaustive
original occurrence ownership then transports that permutation to the
canonical bounded carrier, without reconstructing any cycle or boundary.
-/
theorem successor_permutation (boundary : BoundaryComponents surface) :
    List.Perm ((List.ofFn fun index : Fin owner.boundary.length => index).map surface.nextBoundary)
      (List.ofFn fun index : Fin owner.boundary.length => index) := by
  have all : ∀ components : List (Component boundary.traversal),
      List.Perm ((components.flatMap Component.nodes).map surface.nextBoundary)
        (components.flatMap Component.nodes) := by
    intro components
    induction components with
    | nil => exact .nil
    | cons component remaining retained =>
        change List.Perm ((component.nodes ++ remaining.flatMap Component.nodes).map surface.nextBoundary)
          (component.nodes ++ remaining.flatMap Component.nodes)
        rewrite [Map.map_append]
        exact (Permutation.append_right _ (boundary.component_successor_permutation component)).trans
          (Permutation.append_left _ retained)
  have inventory := boundary.inventory_permutation
  exact (Permutation.map surface.nextBoundary inventory).symm.trans
    ((all boundary.decomposition.components).trans inventory)

/-- Every stored component's actual next step shares the original oriented boundary finish/start vertex.

The same law includes the last-to-first closing step of each original retained
component. Its coordinate and cell identities come from the cached orbit. -/
theorem component_endpoints (boundary : BoundaryComponents surface)
    (component : Component boundary.traversal) (index : Fin component.orbit.length) :
    (owner.boundary[(component.orbit.node (component.orbit.nextIndex index)).val]'
      (component.orbit.node (component.orbit.nextIndex index)).isLt).start =
    (owner.boundary[(component.orbit.node index).val]'(component.orbit.node index).isLt).finish := by
  have next := (component.orbit.node_nextIndex index).trans
    (boundary.traversal_forward (component.orbit.node index))
  exact (congrArg (fun cell : Fin owner.boundary.length => (owner.boundary[cell.val]'cell.isLt).start) next).trans
    (surface.nextBoundary_endpoints (component.orbit.node index))

/-- Read the original boundary vertices in the retained component and cell order, preserving every component. -/
@[expose] def vertices (boundary : BoundaryComponents surface) : List (Fin vertexCount) :=
  (boundary.decomposition.components.flatMap Component.nodes).map (fun cell => (surface.boundaryStart cell).val)

/-- The retained component inventory enumerates the same original boundary vertices exactly once.

The actual outgoing-cell map is inverse to the original boundary-start map.
It derives occurrence injectivity and exhaustive coverage from the retained
component decomposition, without recognizing components from coordinates.
-/
theorem vertices_permutation (boundary : BoundaryComponents surface) :
    List.Perm boundary.vertices surface.boundaryVertices := by
  have injective : Function.Injective (fun cell : Fin owner.boundary.length =>
      (surface.boundaryStart cell).val) := by
    intro left right same
    have vertexEq : surface.boundaryStart left = surface.boundaryStart right := Subtype.ext same
    have recovered := congrArg surface.outgoingBoundary vertexEq
    rewrite [surface.outgoing_boundaryStart, surface.outgoing_boundaryStart] at recovered
    exact recovered
  apply Permutation.of_nodup_mem_iff (Nodup.nodup_map_of_injective injective boundary.unique)
    surface.boundaryVertices_unique
  intro vertex
  constructor
  · intro member
    rcases Map.mem_map.mp member with ⟨cell, _cellMember, same⟩
    exact (surface.mem_boundaryVertices vertex).mpr
      (same ▸ (surface.boundaryStart cell).property)
  · intro member
    let original : surface.BoundaryVertex := ⟨vertex, (surface.mem_boundaryVertices vertex).mp member⟩
    exact Map.mem_map.mpr ⟨surface.outgoingBoundary original, boundary.exhaustive _,
      congrArg Subtype.val (surface.boundaryStart_outgoing original)⟩

/-- All original closed links and all retained boundary components exhaust the same bounded vertex bank. -/
theorem vertex_inventory_permutation (boundary : BoundaryComponents surface) :
    List.Perm (surface.interiorVertices ++ boundary.vertices)
      (List.ofFn (fun vertex : Fin vertexCount => vertex)) :=
  (Permutation.append_left surface.interiorVertices boundary.vertices_permutation).trans surface.vertex_permutation

/-- Construct actual boundary cycles in a supplied checked order of the original boundary cells.

The original traversal and inverse tables are computed once. Its same
first-return decomposition follows the supplied cell order; the retained
permutation proves coverage of the complete original bounded carrier.
No coordinate, source, winding or Euler relation selects the order.
-/
def ofOrder (surface : Manifold gluing orders) (order : List (Fin owner.boundary.length))
    (original : List.Perm order (List.ofFn fun cell : Fin owner.boundary.length => cell)) :
    BoundaryComponents surface :=
  let traversal := surface.boundaryPermutation
  let cached := Decomposition.ofClosedList traversal order.length order (Nat.le_refl _)
    (Permutation.nodup (Permutation.symm original)
      (OfFn.Nodup.nodup_ofFn_of_injective (fun _ _ same => same)))
    (fun cell _ => (Permutation.mem_iff original (traversal.forward cell)).mpr
      (OfFn.Basic.mem_ofFn.mpr ⟨traversal.forward cell, rfl⟩))
  ⟨traversal, rfl, cached.components, cached.unique,
    fun cell => (cached.covered cell).trans (Permutation.mem_iff original cell)⟩

/-- The ordered constructor retains the complete original traversal, component list and coverage certificate. -/
private theorem ofOrder_original_proof (surface : Manifold gluing orders) (order : List (Fin owner.boundary.length))
    (original : List.Perm order (List.ofFn fun cell : Fin owner.boundary.length => cell)) :
    ofOrder surface order original =
      (let traversal := surface.boundaryPermutation
       let cached := Decomposition.ofClosedList traversal order.length order (Nat.le_refl _)
         (Permutation.nodup (Permutation.symm original)
           (OfFn.Nodup.nodup_ofFn_of_injective (fun _ _ same => same)))
         (fun cell _ => (Permutation.mem_iff original (traversal.forward cell)).mpr
           (OfFn.Basic.mem_ofFn.mpr ⟨traversal.forward cell, rfl⟩))
       ⟨traversal, rfl, cached.components, cached.unique,
         fun cell => (cached.covered cell).trans (Permutation.mem_iff original cell)⟩) := rfl

/-- The ordered constructor retains the complete original traversal, component list and coverage certificate. -/
theorem ofOrder_original (surface : Manifold gluing orders) (order : List (Fin owner.boundary.length))
    (original : List.Perm order (List.ofFn fun cell : Fin owner.boundary.length => cell)) :
    ofOrder surface order original =
      (let traversal := surface.boundaryPermutation
       let cached := Decomposition.ofClosedList traversal order.length order (Nat.le_refl _)
         (Permutation.nodup (Permutation.symm original)
           (OfFn.Nodup.nodup_ofFn_of_injective (fun _ _ same => same)))
         (fun cell _ => (Permutation.mem_iff original (traversal.forward cell)).mpr
           (OfFn.Basic.mem_ofFn.mpr ⟨traversal.forward cell, rfl⟩))
       ⟨traversal, rfl, cached.components, cached.unique,
         fun cell => (cached.covered cell).trans (Permutation.mem_iff original cell)⟩) :=
  ofOrder_original_proof surface order original

/-- The retained forward and inverse tables are the same original surface traversal for every checked cell order. -/
theorem ofOrder_traversal (surface : Manifold gluing orders) (order : List (Fin owner.boundary.length))
    (original : List.Perm order (List.ofFn fun cell : Fin owner.boundary.length => cell)) :
    (ofOrder surface order original).traversal = surface.boundaryPermutation :=
  congrArg BoundaryComponents.traversal (ofOrder_original surface order original)

end BoundaryComponents

end Purelib.Topology.Surface.Triangulation
