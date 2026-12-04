module

import TestPurelib.Topology.Surface.Tetrahedron
meta import TestPurelib.Topology.Surface.Tetrahedron
import Purelib.Topology.Surface.Triangulation.Link.Preparation
import Purelib.Topology.Surface.Triangulation.Components
meta import Purelib.Topology.Surface.Triangulation.Components
import Purelib.Topology.Surface.Triangulation.Incidence.Permutation
meta import Purelib.Topology.Surface.Triangulation.Incidence.Permutation
import Purelib.Topology.Surface.Triangulation.Preparation
import Purelib.Topology.Surface.Triangulation.Boundary
import Purelib.Topology.Surface.Triangulation.Boundary.Components
import Purelib.Topology.Surface.Triangulation.Corners
import Purelib.Topology.Mesh.EdgeCancellation
import Purelib.Topology.Polygon.Stokes
import Purelib.Topology.Polygon.Stokes.Relabeling
meta import Purelib.Topology.Polygon.Stokes.Relabeling
import Purelib.Data.Vector.Basic

/-!
# Original surface occurrence and link regressions

Two triangles form a disk with one original internal cell. Their checked
occurrence tables retain both opposite slots and the actual boundary vertex
paths. Duplicate endpoint pairs in separate original boundary cells stay
distinct. Malformed maps and link orders return their actual failed condition.
-/

namespace TestPurelib.Topology.Surface.Triangulation

open TestPurelib.Topology.Surface
open Purelib.Topology.Polygon
open Purelib.Topology.Mesh
open Purelib.Topology.Surface.Triangulation
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn)
open Purelib.Data.Fin.Bijection (Component)

/-- The two original oriented disk faces share the zero-to-two diagonal oppositely. -/
private def diskFaces (face : Fin 2) : Stokes.OrientedTriangle 4 :=
  if face.val = 0 then ⟨0, 1, 2⟩ else ⟨0, 2, 3⟩

/-- The original incidence owner constructs its boundary and internal banks from those same raw faces. -/
private def disk : Stokes.Triangulation 4 2 := EdgeCancellation.triangulateFaces diskFaces

/-- Match the six original face-edge positions to the four boundary and two internal-cell slots. -/
private def matching (index : Fin 6) : Fin 6 :=
  if index.val = 0 then 0 else if index.val = 1 then 1 else if index.val = 2 then 4
  else if index.val = 3 then 5 else if index.val = 4 then 2 else 3

/-- Materialize the actual original disk occurrence maps once in their retained bounded tables. -/
private def gluing : Gluing disk := Gluing.ofMaps matching matching

/-- The same original disk maps satisfy the exact face, inverse and endpoint conditions. -/
private theorem checked : Incidence gluing := Incidence.ofConditions
  (by unfold Corner.DistinctFaces; decide) (by decide) (by decide) (by decide)

/-- The two original opposite diagonal occurrences have their retained original face-corner identities. -/
theorem diagonal_mates : checked.mate (Corner.ofCode disk 2) = some (Corner.ofCode disk 3) ∧
    checked.mate (Corner.ofCode disk 3) = some (Corner.ofCode disk 2) := by
  constructor <;> decide

/-- Actual link movement at vertex zero crosses the original diagonal and retains the same original vertex. -/
theorem zero_link_step : checked.successor (Corner.ofCode disk 3) = some (Corner.ofCode disk 0) := by decide

/-- The original diagonal's two slots have the same retained edge-cell identity. -/
theorem diagonal_cell : (checked.slot (Corner.ofCode disk 2)).cell =
    (checked.slot (Corner.ofCode disk 3)).cell := by decide

/-- The original boundary occurrence has no incident mate. -/
theorem boundary_absent : checked.mate (Corner.ofCode disk 0) = none := by decide

/-- The actual original disk incidence derives its three-edges-per-face count. -/
theorem disk_count : 3 * 2 = disk.boundary.length + 2 * disk.internalEdges.length := checked.cell_count

/-- The actual vertex-zero boundary path lists its two original incident corners in successor order. -/
private def zeroOrder : LinkOrder disk := LinkOrder.path [Corner.ofCode disk 3, Corner.ofCode disk 0]

/-- The computed disk link starts at the true incoming boundary gap and follows the original diagonal. -/
example : checked.linkOrder 0 = zeroOrder := rfl

/-- The original disk incidence alone constructs all accepted boundary-vertex orders. -/
example : (Manifold.prepareFromIncidence checked).Accepted := by
  change True
  exact True.intro

/-- The original vertex-zero path passes the complete link preparation. -/
theorem zero_link :
    (match VertexLink.prepare checked 0 zeroOrder with
    | .link _ => True
    | _ => False) := by
  change True
  exact True.intro

/-- A one-corner boundary vertex retains its nonempty original link path. -/
theorem singleton_link :
    (match VertexLink.prepare checked 1 (LinkOrder.path [Corner.ofCode disk 1]) with
    | .link _ => True
    | _ => False) := by
  change True
  exact True.intro

/-- Claiming cycle closure for the same actual boundary path reports the failed endpoint condition. -/
theorem reject_boundary_cycle :
    (match VertexLink.prepare checked 0 (LinkOrder.cycle zeroOrder.corners) with
    | .endpoints _ => True
    | _ => False) := by
  change True
  exact True.intro

/-- Omitting an actual incident corner retains the original missing occurrence and its correct vertex. -/
theorem reject_missing :
    (match VertexLink.prepare checked 0 (LinkOrder.path [Corner.ofCode disk 0]) with
    | .missing corner _ _ => corner.code = 3
    | _ => False) := by
  rfl

/-- Repeating one original incident corner reports a duplicate link-order violation. -/
theorem reject_duplicate :
    (match VertexLink.prepare checked 0 (LinkOrder.path [Corner.ofCode disk 0, Corner.ofCode disk 0]) with
    | .duplicate _ => True
    | _ => False) := by
  change True
  exact True.intro

/-- A corner from a different original vertex reports its exact submitted position. -/
theorem reject_wrong_vertex :
    (match VertexLink.prepare checked 0 (LinkOrder.path [Corner.ofCode disk 1]) with
    | .wrongVertex index _ => index.val = 0
    | _ => False) := by
  rfl

/-- Reversing the actual boundary link order fails its original gluing adjacency. -/
theorem reject_bad_adjacency :
    (match VertexLink.prepare checked 0 (LinkOrder.path [Corner.ofCode disk 0, Corner.ofCode disk 3]) with
    | .adjacency index _ => index.val = 0
    | _ => False) := by
  rfl

/-- An empty submitted link reports its actual empty-order violation. -/
theorem reject_empty :
    (match VertexLink.prepare checked 0 (LinkOrder.path []) with
    | .empty _ => True
    | _ => False) := by
  change True
  exact True.intro

/-- The valid original disk gluing passes all finite incidence checks. -/
theorem incidence_prepared :
    (match prepare gluing with
    | .incidence _ => True
    | _ => False) := by
  change True
  exact True.intro

/-- A collided submitted lookup is rejected at the original bounded inverse occurrence. -/
theorem reject_collided_map :
    (match prepare (Gluing.ofMaps (owner := disk) (fun _ => ⟨0, by decide⟩) matching) with
    | .cornerInverse index _ => index.val = 1
    | _ => False) := by
  rfl

/-- An otherwise invertible submitted identity map reports its original endpoint mismatch. -/
theorem reject_wrong_endpoints :
    (match prepare (Gluing.ofMaps (owner := disk) (fun index => index) (fun index => index)) with
    | .endpoints index _ => index.val = 2
    | _ => False) := by
  rfl

/-- Two separate original triangles may have the same three projected global vertices. -/
private def duplicateFaces (_face : Fin 2) : Stokes.OrientedTriangle 3 := ⟨0, 1, 2⟩

/-- The original owner retains all six distinct boundary-cell positions despite duplicated endpoints. -/
private def parallel : Stokes.Triangulation 3 2 := EdgeCancellation.triangulateFaces duplicateFaces

/-- Two original boundary cells with the same endpoints remain distinct by their retained bank positions. -/
theorem parallel_cells :
    (Slot.boundary (owner := parallel) ⟨0, by decide⟩).edge.start =
      (Slot.boundary (owner := parallel) ⟨3, by decide⟩).edge.start ∧
      (Slot.boundary (owner := parallel) ⟨0, by decide⟩).edge.finish =
        (Slot.boundary (owner := parallel) ⟨3, by decide⟩).edge.finish ∧
        (Slot.boundary (owner := parallel) ⟨0, by decide⟩).cell ≠
          (Slot.boundary (owner := parallel) ⟨3, by decide⟩).cell := by
  constructor
  · rfl
  · constructor
    · rfl
    · decide

/-- The original duplicated faces retain a complete six-position occurrence correspondence. -/
private def parallelGluing : Gluing parallel := Gluing.ofMaps (fun index => index) (fun index => index)

/-- The distinct original boundary cells still have correct face-edge incidence despite equal endpoints. -/
private theorem parallelChecked : Incidence parallelGluing := Incidence.ofConditions
  (by unfold Corner.DistinctFaces; decide) (by decide) (by decide) (by decide)

/-- Joining the two separate original vertex fans without an actual paired edge reports bad adjacency. -/
theorem disconnected_vertex_fans :
    (match VertexLink.prepare parallelChecked 0
      (LinkOrder.path [Corner.ofCode parallel 0, Corner.ofCode parallel 3]) with
    | .adjacency index _ => index.val = 0
    | _ => False) := by
  rfl

/-- The actual closed tetrahedron vertex cycle visits all three original incident corners and closes through gluing. -/
theorem tetrahedron_cycle :
    (match VertexLink.prepare Tetrahedron.surface.incidence 0
      (LinkOrder.cycle [Corner.ofCode Tetrahedron.owner 0, Corner.ofCode Tetrahedron.owner 6,
        Corner.ofCode Tetrahedron.owner 3]) with
    | .link _ => True
    | _ => False) := by
  change True
  exact True.intro

/-- The original closed tetrahedron derives the count of twelve face edges and six paired cells. -/
theorem tetrahedron_count :
    3 * 4 = Tetrahedron.owner.boundary.length + 2 * Tetrahedron.owner.internalEdges.length :=
  Tetrahedron.surface.incidence.cell_count

/-- The original closed tetrahedron incidence alone constructs all accepted closed vertex orders. -/
example : (Manifold.prepareFromIncidence Tetrahedron.surface.incidence).Accepted := by
  change True
  exact True.intro

/-- The entirely empty original face bank has no original cells or corners. -/
private def emptyOwner : Stokes.Triangulation 0 0 := EdgeCancellation.triangulateFaces Fin.elim0

/-- The empty original occurrence and cell banks have their unique empty retained lookup tables. -/
private def emptyGluing : Gluing emptyOwner := Gluing.ofMaps Fin.elim0 Fin.elim0

/-- Empty original incidence is handled explicitly and passes its vacuous finite checks. -/
theorem empty_incidence :
    (match prepare emptyGluing with
    | .incidence _ => True
    | _ => False) := by
  change True
  exact True.intro

/-- Every original disk vertex keeps its actual exhaustive boundary link path. -/
private def diskOrders : VectorData (LinkOrder disk) 4 := vectorOfFn fun vertex =>
  if vertex.val = 0 then zeroOrder
  else if vertex.val = 1 then LinkOrder.path [Corner.ofCode disk 1]
  else if vertex.val = 2 then LinkOrder.path [Corner.ofCode disk 2, Corner.ofCode disk 4]
  else LinkOrder.path [Corner.ofCode disk 5]

/-- The original disk succeeds after checking incidence and all four actual vertex links. -/
theorem disk_manifold_prepared : (Manifold.prepare gluing diskOrders).Accepted := by
  change True
  exact True.intro

/-- Retain the same successful topology certificate returned by the whole-disk procedure. -/
private theorem diskManifold : Manifold gluing diskOrders :=
  Manifold.Preparation.value _ disk_manifold_prepared

/-- Reading an incident corner uses the first actual entry of the same original retained link order. -/
theorem disk_first_corner : (diskManifold.firstCorner 0).val.code = 3 := rfl

/-- The successful original surface still derives its unchanged original cell count. -/
theorem disk_manifold_count :
    3 * 2 = disk.boundary.length + 2 * disk.internalEdges.length := diskManifold.cell_count

/-- A later original vertex retains its full missing-corner diagnostic after earlier vertices pass. -/
theorem reject_later_vertex :
    (match Manifold.prepare gluing (vectorOfFn fun vertex =>
      if vertex.val = 2 then LinkOrder.path [Corner.ofCode disk 2] else diskOrders vertex) with
    | .link _ vertex result _ => vertex.val = 2 ∧
        (match result with | .missing corner _ _ => corner.code = 4 | _ => False)
    | _ => False) := by
  constructor <;> rfl

/-- Whole-surface preparation preserves the original incidence diagnostic before checking links. -/
theorem reject_manifold_incidence :
    (match Manifold.prepare
      (Gluing.ofMaps (owner := disk) (fun index => index) (fun index => index)) diskOrders with
    | .incidence result _ =>
        (match result with | .endpoints index _ => index.val = 2 | _ => False)
    | _ => False) := rfl

/-- An entirely empty original surface explicitly passes vacuous incidence and vertex checks. -/
theorem empty_manifold_prepared :
    (Manifold.prepare emptyGluing (vectorOfFn Fin.elim0)).Accepted := by
  change True
  exact True.intro

/-- An original vertex with no incident faces remains present in the submitted topology. -/
private def isolatedOwner : Stokes.Triangulation 1 0 := EdgeCancellation.triangulateFaces Fin.elim0

/-- The empty incidence bank of the same original isolated-vertex input has its unique lookup tables. -/
private def isolatedGluing : Gluing isolatedOwner := Gluing.ofMaps Fin.elim0 Fin.elim0

/-- An isolated original vertex is rejected by its empty link instead of being discarded from the owner. -/
theorem reject_isolated_vertex :
    (match Manifold.prepare isolatedGluing (vectorOfFn fun _ => LinkOrder.path []) with
    | .link _ vertex result _ => vertex.val = 0 ∧
        (match result with | .empty _ => True | _ => False)
    | _ => False) := by
  constructor
  · rfl
  · exact True.intro

/-- The same original disk link reads its actual first and final retained corner coordinates. -/
theorem disk_link_endpoints : (diskManifold.links 0).first.code = 3 ∧ (diskManifold.links 0).last.code = 0 := by
  constructor <;> rfl

/-- The original boundary-vertex enumeration retains all four actual disk vertices in their original order. -/
theorem disk_boundary_vertices : diskManifold.boundaryVertices = [0, 1, 2, 3] := by decide

/-- The disk's original boundary traversal follows all four actual original cells and closes at its start. -/
theorem disk_boundary_cycle :
    (diskManifold.boundaryPermutation.forward ⟨0, by decide⟩).val = 1 ∧
      (diskManifold.boundaryPermutation.forward ⟨1, by decide⟩).val = 2 ∧
        (diskManifold.boundaryPermutation.forward ⟨2, by decide⟩).val = 3 ∧
          (diskManifold.boundaryPermutation.forward ⟨3, by decide⟩).val = 0 := by
  constructor
  · decide
  · constructor
    · decide
    · constructor <;> decide

/-- The checked disk's original boundary vertices and cells have the derived same count. -/
theorem disk_boundary_count : diskManifold.boundaryVertices.length = disk.boundary.length :=
  diskManifold.boundary_count

/-- The cached original boundary correspondence sends each disk vertex to its actual outgoing cell. -/
theorem disk_boundary_correspondence :
    (diskManifold.boundaryBijection.forward ⟨0, by decide⟩).val = 0 ∧
      (diskManifold.boundaryBijection.backward ⟨3, by decide⟩).val = 3 := by
  constructor <;> decide

/-- The closed tetrahedron has no boundary vertices and keeps all four original vertices in its interior bank. -/
theorem tetrahedron_vertex_banks : Tetrahedron.surface.boundaryVertices = [] ∧
    Tetrahedron.surface.interiorVertices = [0, 1, 2, 3] := by
  constructor <;> decide

/-- Derive the empty original boundary count of a closed surface from its checked boundary correspondence. -/
theorem tetrahedron_boundary_count :
    Tetrahedron.surface.boundaryVertices.length = Tetrahedron.owner.boundary.length :=
  Tetrahedron.surface.boundary_count

/-- Two original triangles on disjoint original vertex banks give two separate disk components. -/
private def disconnectedFaces (face : Fin 2) : Stokes.OrientedTriangle 6 :=
  if face.val = 0 then ⟨0, 1, 2⟩ else ⟨3, 4, 5⟩

/-- Retain the same original disconnected topology and its six distinct boundary cells. -/
private def disconnected : Stokes.Triangulation 6 2 := EdgeCancellation.triangulateFaces disconnectedFaces

/-- Every original disconnected face-edge occurrence keeps its own original boundary slot. -/
private def disconnectedGluing : Gluing disconnected := Gluing.ofMaps (fun index => index) (fun index => index)

/-- Every original vertex has its actual singleton boundary link on its own component. -/
private def disconnectedOrders : VectorData (LinkOrder disconnected) 6 := vectorOfFn fun vertex =>
  LinkOrder.path [Corner.ofCode disconnected vertex]

/-- Both original disk components pass the same complete surface preparation. -/
private theorem disconnectedAccepted : (Manifold.prepare disconnectedGluing disconnectedOrders).Accepted := by
  change True
  exact True.intro

/-- Read the same retained original two-component surface refinement. -/
private theorem disconnectedManifold : Manifold disconnectedGluing disconnectedOrders :=
  Manifold.Preparation.value _ disconnectedAccepted

/-- Actual boundary traversal closes two separate three-cell components rather than joining their endpoints. -/
theorem disconnected_boundary_cycles :
    (disconnectedManifold.boundaryPermutation.forward ⟨0, by decide⟩).val = 1 ∧
      (disconnectedManifold.boundaryPermutation.forward ⟨1, by decide⟩).val = 2 ∧
        (disconnectedManifold.boundaryPermutation.forward ⟨2, by decide⟩).val = 0 ∧
          (disconnectedManifold.boundaryPermutation.forward ⟨3, by decide⟩).val = 4 ∧
            (disconnectedManifold.boundaryPermutation.forward ⟨4, by decide⟩).val = 5 ∧
              (disconnectedManifold.boundaryPermutation.forward ⟨5, by decide⟩).val = 3 := by
  constructor
  · decide
  · constructor
    · decide
    · constructor
      · decide
      · constructor
        · decide
        · constructor <;> decide

/-- The two-component input retains all six original boundary vertices and derives their actual cell count. -/
theorem disconnected_boundary_count : disconnectedManifold.boundaryVertices.length = disconnected.boundary.length :=
  disconnectedManifold.boundary_count

/-- Retain the disk's same once-computed traversal and exhaustive actual component cycles. -/
private def diskBoundary : BoundaryComponents diskManifold := BoundaryComponents.ofManifold diskManifold

/-- The original disk's complete boundary is one actual stored four-cell cycle. -/
theorem disk_boundary_components :
    diskBoundary.decomposition.components.map (fun component => component.nodes.map Fin.val) = [[0, 1, 2, 3]] :=
  by decide

/-- Retain the closed tetrahedron's same original empty boundary traversal and decomposition. -/
private def tetraBoundary : BoundaryComponents Tetrahedron.surface :=
  BoundaryComponents.ofManifold Tetrahedron.surface

/-- A closed original surface has an explicit empty stored boundary component list. -/
theorem closed_boundary_components : tetraBoundary.decomposition.components = [] := rfl

/-- Retain both actual disconnected original boundary components from the same traversal cache. -/
private def disconnectedBoundary : BoundaryComponents disconnectedManifold :=
  BoundaryComponents.ofManifold disconnectedManifold

/-- The exhaustive original boundary decomposition separates the two actual disconnected three-cell cycles. -/
theorem disconnected_boundary_components :
    disconnectedBoundary.decomposition.components.map (fun component => component.nodes.map Fin.val) =
      [[0, 1, 2], [3, 4, 5]] := by decide

/-- Every original disk boundary cell belongs to the actual stored exhaustive component list. -/
theorem disk_boundary_exhaustive (index : Fin disk.boundary.length) :
    index ∈ diskBoundary.decomposition.components.flatMap Component.nodes :=
  diskBoundary.exhaustive index

/-- Retain the disk's actual original vertex-link and face-major corner lists once. -/
private def diskCorners : CornerEnumeration diskManifold := CornerEnumeration.ofManifold diskManifold

/-- The same original corner occurrences retain their actual two different enumeration orders. -/
theorem disk_corner_orders : diskCorners.vertices.map (fun corner => corner.code.val) = [3, 0, 1, 2, 4, 5] ∧
    diskCorners.faces.map (fun corner => corner.code.val) = [0, 1, 2, 3, 4, 5] := by
  constructor <;> decide

/-- The stored original disk orders have their independently derived finite corner-interchange certificate. -/
theorem disk_corner_interchange : List.Perm diskCorners.vertices diskCorners.faces := diskCorners.ordering

/-- Two closed tetrahedral boundaries use two disjoint copies of the four original vertex labels. -/
private def disjointFaces (face : Fin 8) : Stokes.OrientedTriangle 8 :=
  let triangle := Tetrahedron.faces ⟨face.val % 4, Nat.mod_lt _ (by decide +kernel)⟩
  if face.val < 4 then triangle.map (Fin.castAdd 4) else triangle.map (Fin.natAdd 4)

/-- The disjoint union retains the actual eight original triangular face occurrences. -/
private def disjointOwner : Stokes.Triangulation 8 8 := EdgeCancellation.triangulateFaces disjointFaces

/-- Check the original gluing of the two disjoint closed tetrahedral boundaries. -/
private def disjointGluing : {original : Gluing disjointOwner // Incidence original} :=
  Gluing.ofTriangulation disjointOwner (by unfold Corner.DistinctFaces; decide +kernel)

/-- The complete checked face bank keeps the two distinct original tetrahedral components. -/
private def checksTwoClosedComponents : Bool :=
  let partition := disjointGluing.property.components
  let walk := (partition.walk 1).dualWalk.faceIndices
  decide (disjointOwner.boundary.length = 0 ∧ partition.roots = [0, 4] ∧
    List.ofFn partition.root = [0, 0, 0, 0, 4, 4, 4, 4] ∧ walk.head? = some 0 ∧ walk.getLast? = some 1)

#guard checksTwoClosedComponents

/-- A complete candidate cannot separate the actual original paired corners of the disk. -/
private def rejectsCutMate : Bool :=
  let candidate : Incidence.PartialComponents checked :=
    DependentVector.ofFn fun face => some ⟨face, .nil face⟩
  match checked.checkComponents candidate with
  | .openMate _ original paired _ _ => decide (original.code = 2 ∧ paired.code = 3)
  | _ => false

#guard rejectsCutMate

/-- The one-entry allowance retains the exact original tetrahedral worklist. -/
private def reportsPendingComponent : Bool :=
  match Tetrahedron.surface.incidence.prepareComponents 1 with
  | .exhausted candidate root allowance attempt _ =>
    decide (root = 0 ∧ allowance = 1 ∧ attempt.reached.length = 1 ∧ attempt.pending.length = 3 ∧
      attempt.remaining = 0 ∧ (candidate.get root).isSome = true ∧ (candidate.get 1).isSome = false)
  | _ => false

#guard reportsPendingComponent

/-- The shared traversal preserves the original connected result and bounded shared-edge diagnostics. -/
private def checksOriginalDualTraversal : Bool :=
  let incidence := Tetrahedron.surface.incidence
  match incidence.prepareConnection 0, incidence.prepareConnection 0 1 with
  | .connected connected _, .unresolved attempt face _ =>
    let walk := (connected.paths 1).faceIndices
    decide (connected.root = 0 ∧ walk.head? = some 0 ∧ walk.getLast? = some 1 ∧
      face = 1 ∧ attempt.pending.length = 3 ∧ attempt.remaining = 0)
  | _, _ => false

#guard checksOriginalDualTraversal

end TestPurelib.Topology.Surface.Triangulation
