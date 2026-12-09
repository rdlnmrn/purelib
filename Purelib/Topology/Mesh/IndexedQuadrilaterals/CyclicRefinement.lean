module

public import Purelib.Topology.Mesh.IndexedQuadrilaterals.Refinement
public import Purelib.Topology.Polygon.Stokes.Family
import Purelib.Topology.Mesh.IndexedQuadrilaterals
import Purelib.Topology.Mesh.EdgeCancellation
import Purelib.Data.Vector.Basic
public import Purelib.Data.Vector.Dependent
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Reverse
import Purelib.Data.List.Flatten
import Purelib.Topology.Chain.PathBoundary.Cyclic
import Purelib.Data.Fin.Product.Code
import Purelib.Tactic.QuotientFreeOmega

/-! Outer-only cyclic refinements retain every old bounded vertex and
materialize only the new interior outer labels. Actual checked row patches
supply all faces and local radial/diagonal seams before cyclic cancellation. -/

namespace Purelib.Topology.Mesh.IndexedQuadrilaterals

open Purelib.Data
open Purelib.Data.List
open Purelib.Data.Fin.Cyclic
open Purelib.Data.Fin.Product
open Purelib.Topology.Polygon
open Purelib.Topology.Mesh
open Purelib.Topology.Surface.Sewing.SewingTree
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)

namespace IndexedQuadrilateral

/-- The retained outer subdivision word follows every intermediate vertex once in its original order. -/
public theorem outerChain_path {count : Nat} (first last : Fin count) :
    (middle : List (Fin count)) →
      PathEndpoints Stokes.OrientedEdge.start Stokes.OrientedEdge.finish (outerChain first last middle) first last
  | [] => .cons (.nil last)
  | next :: remaining => .cons (outerChain_path next last remaining)

/-- The retained outer subdivision has one more edge than its actual intermediate vertex list. -/
public theorem outerChain_length {count : Nat} (first last : Fin count) :
    (middle : List (Fin count)) → (outerChain first last middle).length = middle.length + 1
  | [] => rfl
  | next :: remaining => congrArg Nat.succ (outerChain_length next last remaining)

/-- The first side of each actual outer subtriangle is exactly its corresponding original outer-chain occurrence. -/
public theorem outerFaces_outer_word {count : Nat} (first last inner : Fin count) :
    (middle : List (Fin count)) →
      List.ofFn (fun face : Fin (middle.length + 1) => (outerFaces first last inner middle face).edge 0) =
        outerChain first last middle
  | [] => by
      rewrite [OfFn.Basic.ofFn_succ, List.ofFn_zero]
      rfl
  | next :: remaining => by
      rewrite [OfFn.Basic.ofFn_succ]
      exact congrArg (List.cons (⟨first, next⟩ : Stokes.OrientedEdge count))
        (outerFaces_outer_word next last inner remaining)

end IndexedQuadrilateral

/-- Keep the original doubled cyclic bank and append one bounded interior-node block per old edge. -/
@[expose] public def refinedVertexCount (count interior : Nat) : Nat := 2 * count + interior * count

/-- Embed the same original outer and inner vertex labels without changing their numeric values. -/
@[expose] public def retainVertex {count : Nat} (interior : Nat) (vertex : Fin (2 * count)) :
    Fin (refinedVertexCount count interior) :=
  ⟨vertex.val, vertex.isLt.trans_le (Nat.le_add_right _ _)⟩

/-- Label one genuinely new outer node by its original joined edge and native interior position. -/
@[expose] public def outerMiddle {count interior : Nat} (edge : Fin count) (position : Fin interior) :
    Fin (refinedVertexCount count interior) :=
  let code := Code.encode edge position
  ⟨2 * count + code.val, Nat.add_lt_add_left code.isLt _⟩

/-- Retained original vertex labels remain injective in the enlarged actual bank. -/
public theorem retainVertex_injective {count : Nat} (interior : Nat) :
    Function.Injective (retainVertex (count := count) interior) := by
  intro first last same
  exact Fin.ext (congrArg (fun vertex : Fin (refinedVertexCount count interior) => vertex.val) same)

/-- No genuinely new outer label is an original retained vertex label. -/
public theorem outerMiddle_ne_retained {count interior : Nat} (edge : Fin count) (position : Fin interior)
    (vertex : Fin (2 * count)) : outerMiddle edge position ≠ retainVertex interior vertex := by
  intro same
  have values := congrArg Fin.val same
  have bounded := vertex.isLt
  change 2 * count + (Code.encode edge position).val = vertex.val at values
  omega0

/-- Lift the same actual original cyclic quadrilateral through the old-label embedding. -/
@[expose] public def refinedQuadrilateral {count : Nat} (positive : 0 < count) (interior : Nat)
    (index : Fin count) : IndexedQuadrilateral (refinedVertexCount count interior) :=
  let original := cyclicQuadrilateral positive index
  ⟨retainVertex interior original.first, retainVertex interior original.second,
    retainVertex interior original.third, retainVertex interior original.fourth⟩

/-- The new outer-node word follows the reversed original outer traversal within the same old joined edge. -/
@[expose] public def outerMiddleWord {count : Nat} (interior : Nat) (index : Fin count) :
    List (Fin (refinedVertexCount count interior)) :=
  List.ofFn fun position : Fin interior => outerMiddle index position.rev

/-- The retained new outer word has exactly the supplied number of genuine interior nodes. -/
public theorem outerMiddleWord_length {count : Nat} (interior : Nat) (index : Fin count) :
    (outerMiddleWord interior index).length = interior :=
  OfFn.Basic.length_ofFn (function := fun position : Fin interior => outerMiddle index position.rev)

/-- The complete refined outer word reverses original row order and preserves each row's reversed native node order. -/
@[expose] public def refinedOuterBoundary {count : Nat} (positive : 0 < count) (interior : Nat) :
    List (Stokes.OrientedEdge (refinedVertexCount count interior)) :=
  (List.ofFn fun index : Fin count => index).reverse.flatMap fun index =>
    let original := refinedQuadrilateral positive interior index
    IndexedQuadrilateral.outerChain original.first original.second (outerMiddleWord interior index)

/-- The original inner boundary keeps every old bounded cyclic vertex and its forward source order. -/
@[expose] public def retainedInnerBoundary {count : Nat} (positive : 0 < count) (interior : Nat) :
    List (Stokes.OrientedEdge (refinedVertexCount count interior)) :=
  List.ofFn fun index : Fin count =>
    ⟨retainVertex interior (innerIndex index),
      retainVertex interior (innerIndex (Successor.cyclicSuccessor positive index))⟩

/-- The complete refined outer word closes at the same retained original outer zero vertex. -/
public theorem refinedOuterBoundary_closed {count : Nat} (positive : 0 < count) (interior : Nat) :
    PathEndpoints Stokes.OrientedEdge.start Stokes.OrientedEdge.finish (refinedOuterBoundary positive interior)
      (retainVertex interior (outerIndex ⟨0, positive⟩))
      (retainVertex interior (outerIndex ⟨0, positive⟩)) :=
  (PathEndpoints.cyclic_indices positive).reverseOrder.flatMap
    (fun index => retainVertex interior (outerIndex index))
    (fun index => IndexedQuadrilateral.outerChain
      (refinedQuadrilateral positive interior index).first
      (refinedQuadrilateral positive interior index).second (outerMiddleWord interior index))
    (fun _index => IndexedQuadrilateral.outerChain_path _ _ _)

/-- The same unchanged inner boundary closes at its retained original inner zero vertex. -/
public theorem retainedInnerBoundary_closed {count : Nat} (positive : 0 < count) (interior : Nat) :
    PathEndpoints Stokes.OrientedEdge.start Stokes.OrientedEdge.finish (retainedInnerBoundary positive interior)
      (retainVertex interior (innerIndex ⟨0, positive⟩))
      (retainVertex interior (innerIndex ⟨0, positive⟩)) :=
  PathEndpoints.ofFn_cyclic positive (fun index : Fin count =>
    (⟨retainVertex interior (innerIndex index),
      retainVertex interior (innerIndex (Successor.cyclicSuccessor positive index))⟩ :
        Stokes.OrientedEdge (refinedVertexCount count interior))) (fun _index => rfl)

/-- The new ordered outer word has one edge per native child of every original joined edge. -/
public theorem refinedOuterBoundary_length {count : Nat} (positive : 0 < count) (interior : Nat) :
    (refinedOuterBoundary positive interior).length = count * (interior + 1) :=
  (Flatten.flatMap_length_of_constant
    (List.ofFn fun index : Fin count => index).reverse
    (fun index => IndexedQuadrilateral.outerChain
      (refinedQuadrilateral positive interior index).first
      (refinedQuadrilateral positive interior index).second (outerMiddleWord interior index))
    (interior + 1) (fun index _member =>
      (IndexedQuadrilateral.outerChain_length _ _ _).trans
        (congrArg (fun size => size + 1) (outerMiddleWord_length interior index)))).trans
    (congrArg (fun size => size * (interior + 1))
      ((Reverse.length_reverse _).trans (OfFn.Basic.length_ofFn (function := fun index : Fin count => index))))

/-- One actual cyclic row keeps its new outer word, checked local patch and same materialized triangulation.

The original second triangle and all old vertex labels are unchanged.
The final face-count transport changes only its index bound, preserving
all actual faces, boundary occurrences and selected local seam values.
-/
@[expose] public def RefinedCyclicRow {count : Nat} (positive : 0 < count) (interior : Nat)
    (index : Fin count) : Type :=
  (middle : {values : List (Fin (refinedVertexCount count interior)) //
    values = outerMiddleWord interior index}) ×
  (patch : IndexedQuadrilateral.OuterRefinement (refinedQuadrilateral positive interior index) middle.val) ×
  {mesh : Stokes.Triangulation (refinedVertexCount count interior) (interior + 2) //
    mesh = Eq.ndrec (motive := fun size => Stokes.Triangulation (refinedVertexCount count interior) size)
      patch.triangulation (congrArg (fun size => size + 2)
        ((congrArg List.length middle.property).trans (outerMiddleWord_length interior index)))}

/-- Prepare one cyclic row with actual checked radial/diagonal sewing and no supplied incidence certificate. -/
public def prepareRefinedCyclicRow {count : Nat} (positive : 0 < count) (interior : Nat)
    (index : Fin count) : RefinedCyclicRow positive interior index :=
  let middle := outerMiddleWord interior index
  let original := refinedQuadrilateral positive interior index
  let patch := original.refineOuter middle
  let mesh := Eq.ndrec (motive := fun size => Stokes.Triangulation (refinedVertexCount count interior) size)
    patch.triangulation (congrArg (fun size => size + 2) (outerMiddleWord_length interior index))
  ⟨⟨middle, rfl⟩, patch, mesh, rfl⟩

namespace RefinedCyclicRow

variable {count : Nat} {positive : 0 < count} {interior : Nat} {index : Fin count}

/-- Read the same saved genuinely new outer-node label list. -/
@[expose] public def middle (row : RefinedCyclicRow positive interior index) :
    List (Fin (refinedVertexCount count interior)) := row.1.val

/-- Read the same actual checked local radial and diagonal sewing. -/
@[expose] public def patch (row : RefinedCyclicRow positive interior index) :
    IndexedQuadrilateral.OuterRefinement (refinedQuadrilateral positive interior index) row.middle := row.2.1

/-- Read the same materialized row triangulation at its common face-count bound. -/
@[expose] public def mesh (row : RefinedCyclicRow positive interior index) :
    Stokes.Triangulation (refinedVertexCount count interior) (interior + 2) := row.2.2.val

/-- The saved row outer word retains exactly the reversed native interior-node order. -/
public theorem middle_eq (row : RefinedCyclicRow positive interior index) :
    row.middle = outerMiddleWord interior index := row.1.property

/-- The actual row face count is the saved outer-node count plus its two original face positions. -/
public theorem faceCount (row : RefinedCyclicRow positive interior index) :
    row.middle.length + 2 = interior + 2 :=
  congrArg (fun size => size + 2)
    ((congrArg List.length row.middle_eq).trans (outerMiddleWord_length interior index))

/-- The retained triangulation is the same original checked patch with only its numeric bound transported. -/
public theorem mesh_eq (row : RefinedCyclicRow positive interior index) :
    row.mesh = Eq.ndrec (motive := fun size => Stokes.Triangulation (refinedVertexCount count interior) size)
      row.patch.triangulation row.faceCount := row.2.2.property

/-- Each common bounded face reads the same actual local patch face at the inverse-transported bound. -/
public theorem mesh_faces (row : RefinedCyclicRow positive interior index) (face : Fin (interior + 2)) :
    row.mesh.faces face = row.patch.1 (Fin.cast row.faceCount.symm face) :=
  (congrArg (fun mesh : Stokes.Triangulation (refinedVertexCount count interior) (interior + 2) => mesh.faces face)
    row.mesh_eq).trans
      ((Stokes.Triangulation.cast_faces row.faceCount row.patch.triangulation face).trans
        (row.patch.triangulation_faces _))

/-- The row retains the exact selected boundary from its original checked patch. -/
public theorem mesh_boundary (row : RefinedCyclicRow positive interior index) :
    row.mesh.boundary = row.patch.2.val.boundary :=
  (congrArg Stokes.Triangulation.boundary row.mesh_eq).trans
    ((Stokes.Triangulation.cast_boundary row.faceCount row.patch.triangulation).trans row.patch.triangulation_boundary)

end RefinedCyclicRow

set_option genInjectivity false in
/-- Actual cyclic rows, their stored mesh views and one retained original boundary cancellation.

Each row patch is prepared once before assembly. The final boundary cancellation consumes only the assembled row
boundaries. All selected local diagonal and new radial seams remain in
the row caches; no triangle-edge cancellation is repeated.
-/
public structure CyclicOuterRefinement {count : Nat} (positive : 0 < count) (interior : Nat) : Type 1 where
  /-- Materialized refined cyclic rows indexed by original joined edge. -/
  rows : Vector.DependentVector (fun index : Fin count => RefinedCyclicRow positive interior index)
  /-- Materialized row mesh views for every cyclic index. -/
  meshes : Data.Vector (Stokes.Triangulation (refinedVertexCount count interior) (interior + 2)) count
  /-- Each stored mesh view agrees with its retained refined row's triangulation. -/
  meshes_read : ∀ index, meshes index = (rows.get index).mesh
  /-- Assembled triangulation combining all retained row meshes before cyclic cancellation. -/
  assembled : Stokes.Triangulation (refinedVertexCount count interior)
    (Fin.Family.total count (fun _ => interior + 2))
  /-- Exact identity of the assembled triangulation over the stored row meshes. -/
  assembled_eq : assembled = Stokes.Triangulation.assemble count (fun _ => interior + 2)
    (Fin.Family.total count (fun _ => interior + 2)) rfl (fun index => meshes index)
  /-- Retained cyclic boundary cancellation of the assembled row-boundary word. -/
  cancellation : EdgeCancellation assembled.boundary
  /-- Final triangulation after applying the saved cyclic boundary cancellation. -/
  mesh : Stokes.Triangulation (refinedVertexCount count interior)
    (Fin.Family.total count (fun _ => interior + 2))
  /-- Exact identity of the final triangulation from the assembled mesh and cancellation. -/
  mesh_eq : mesh = assembled.withBoundaryCancellation cancellation

/-- Materialize every refined cyclic row once, then compute only the remaining cyclic boundary cancellation.

The original checked row patches remain saved. Assembly forwards their
actual mesh values, boundaries and local seam lists. The same one finite
cancellation result supplies the final boundary and additional seam pairs.
-/
public def refineCyclicOuter {count : Nat} (positive : 0 < count) (interior : Nat) :
    CyclicOuterRefinement positive interior :=
  let rows := Vector.DependentVector.ofFn (prepareRefinedCyclicRow positive interior)
  let meshes := Vector.Basic.vectorOfFn fun index => (rows.get index).mesh
  let assembled := Stokes.Triangulation.assemble count (fun _ => interior + 2)
    (Fin.Family.total count (fun _ => interior + 2)) rfl (fun index => meshes index)
  let cancellation := EdgeCancellation.cancelEdges assembled.boundary
  let mesh := assembled.withBoundaryCancellation cancellation
  ⟨rows, meshes, fun index => Vector.Basic.vectorOfFn_apply _ index, assembled, rfl, cancellation, mesh, rfl⟩

namespace CyclicOuterRefinement

variable {count : Nat} {positive : 0 < count} {interior : Nat}

/-- Read the same actual checked refined row at its retained original joined-edge index. -/
@[expose] public def row (retained : CyclicOuterRefinement positive interior) (index : Fin count) :
    RefinedCyclicRow positive interior index := retained.rows.get index

/-- Each retained mesh view belongs to the same original actual row patch. -/
public theorem meshes_eq (retained : CyclicOuterRefinement positive interior) (index : Fin count) :
    retained.meshes index = (retained.row index).mesh := retained.meshes_read index

/-- Every original row and bounded local face is retained at its exact consecutive global face index. -/
public theorem mesh_encoded_face (retained : CyclicOuterRefinement positive interior)
    (index : Fin count) (face : Fin (interior + 2)) :
    retained.mesh.faces (Fin.Family.encode count (fun _ => interior + 2) ⟨index, face⟩) =
      (retained.row index).patch.1 (Fin.cast (retained.row index).faceCount.symm face) := by
  let selected := Fin.Family.encode count (fun _ => interior + 2) ⟨index, face⟩
  have final := congrArg (fun mesh : Stokes.Triangulation (refinedVertexCount count interior)
    (Fin.Family.total count (fun _ => interior + 2)) => mesh.faces selected) retained.mesh_eq
  have first := Stokes.Triangulation.withBoundaryCancellation_faces
    retained.assembled retained.cancellation selected
  have assembled := congrArg (fun mesh : Stokes.Triangulation (refinedVertexCount count interior)
    (Fin.Family.total count (fun _ => interior + 2)) => mesh.faces selected) retained.assembled_eq
  have actual := Stokes.Triangulation.assemble_encode count (fun _ => interior + 2)
    (Fin.Family.total count (fun _ => interior + 2)) rfl (fun index => retained.meshes index) index face
  have row := congrArg (fun mesh : Stokes.Triangulation (refinedVertexCount count interior) (interior + 2) =>
    mesh.faces face) (retained.meshes_eq index)
  exact final.trans (first.trans (assembled.trans (actual.trans (row.trans ((retained.row index).mesh_faces face)))))

/-- The actual final boundary is exactly the boundary returned by its same retained finite cancellation. -/
public theorem mesh_boundary (retained : CyclicOuterRefinement positive interior) :
    retained.mesh.boundary = retained.cancellation.boundary := by
  exact (congrArg Stokes.Triangulation.boundary retained.mesh_eq).trans rfl

/-- The final internal list appends every original selected local radial and diagonal seam after its cyclic pairs. -/
public theorem mesh_internalEdges (retained : CyclicOuterRefinement positive interior) :
    retained.mesh.internalEdges = retained.cancellation.internalEdges ++ retained.assembled.internalEdges := by
  exact (congrArg Stokes.Triangulation.internalEdges retained.mesh_eq).trans rfl

/-- The actual final boundary contains no remaining reversed edge pair. -/
public theorem mesh_noReversePair (retained : CyclicOuterRefinement positive interior) :
    retained.mesh.boundary.Pairwise (fun first last => first ≠ last.reverse) :=
  Eq.mpr (congrArg (fun edges : List (Stokes.OrientedEdge (refinedVertexCount count interior)) =>
    edges.Pairwise (fun first last => first ≠ last.reverse)) retained.mesh_boundary) retained.cancellation.noReversePair

end CyclicOuterRefinement

end Purelib.Topology.Mesh.IndexedQuadrilaterals
