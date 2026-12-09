module
import Purelib.Topology.Surface.Cut.VertexGluing
public import Purelib.Topology.Surface.Cut.VertexGluing.PairedBoundary
import Purelib.Topology.Surface.Sewing.VertexSewing
import Purelib.Topology.Surface.Sewing.SewingProjection
import Purelib.Topology.Surface.Word.ProjectedEdgePairs
import Purelib.Topology.Surface.Cut.PairedBoundary
import Purelib.Topology.Surface.Cut.PairedBoundary.Splits

public import Purelib.Topology.Mesh.IndexedQuadrilaterals.CyclicRefinement
import Purelib.Topology.Surface.Sewing.Reindex
import Purelib.Data.Fin.Product.Code
import Purelib.Data.List.OfFn.Reverse
import Purelib.Data.List.OfFn.Nodup
import Purelib.Data.List.Nodup
import Purelib.Data.Fin.Cyclic.Bijection
import Purelib.Topology.Surface.Sewing.SimpleBoundaryCycles
import Purelib.Topology.Polygon.Stokes.EdgeReordering
import Purelib.Topology.Chain.PathBoundary
import Purelib.Data.Gaussian.Basic
import Purelib.Topology.Surface.Sewing.SewingTree
import Purelib.Topology.Surface.Sewing.SewingSearch
import Purelib.Topology.Surface.Sewing.SewingRetraction
import Purelib.Topology.Surface.Sewing.PolygonSewing
import Purelib.Topology.Surface.Sewing.PolygonSewing.BoundarySplit
import Purelib.Data.List.Reverse
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Flatten
import Purelib.Data.List.Map
import Purelib.Data.List.Append
import Purelib.Data.List.Membership
import Purelib.Data.Fin.Family
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Tactic.QuotientFreeOmega

/-! The same retained refined cyclic row patches embed in their actual
assembled face bank and join through the original selected radial sides.
The final cut patch retains every face and its closing radial pair. -/

namespace Purelib.Topology.Mesh.IndexedQuadrilaterals.CyclicOuterRefinement

open Purelib.Data
open Purelib.Data.List
open Purelib.Data.Fin.Cyclic
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Sewing
open Purelib.Topology.Surface.Sewing.SewingTree
open Purelib.Topology.Surface.Sewing.PolygonSewing.PolygonStokes (BoundarySplit)

variable {count : Nat} {positive : 0 < count} {interior : Nat}

/-- The original source radial keeps its retained outer and inner vertex labels. -/
@[expose] public def sourceRadial (interior : Nat) (index : Fin count) :
    Stokes.OrientedEdge (refinedVertexCount count interior) :=
  ⟨retainVertex interior (outerIndex index), retainVertex interior (innerIndex index)⟩

/-- The original target radial reverses the source radial at the same cyclic successor. -/
@[expose] public def targetRadial (positive : 0 < count) (interior : Nat) (index : Fin count) :
    Stokes.OrientedEdge (refinedVertexCount count interior) :=
  (sourceRadial interior (Successor.cyclicSuccessor positive index)).reverse

/-- The retained global bank reads the same local patch face through its numeric index transport. -/
private theorem embedded_face (retained : CyclicOuterRefinement positive interior) (index : Fin count)
    (face : Fin ((retained.row index).middle.length + 2)) :
    retained.mesh.faces (Fin.Family.encode count (fun _ => interior + 2)
      ⟨index, Fin.cast (retained.row index).faceCount face⟩) = (retained.row index).patch.1 face := by
  have actual := retained.mesh_encoded_face index (Fin.cast (retained.row index).faceCount face)
  have same : Fin.cast (retained.row index).faceCount.symm
      (Fin.cast (retained.row index).faceCount face) = face := Fin.ext rfl
  exact actual.trans (congrArg (retained.row index).patch.1 same)

/-- Embed one same saved row patch into its actual retained global face bank.

The original bounded local face positions are transported through their
numeric count equality and the original family encoding. Reindexing keeps
the row's cut vertices, triangles, boundary, seams and checked assembly.
-/
public def embeddedRow (retained : CyclicOuterRefinement positive interior) (index : Fin count) :
    SewnPatch retained.mesh.faces :=
  let row := retained.row index
  let encode := fun face : Fin (row.middle.length + 2) =>
    Fin.Family.encode count (fun _ => interior + 2) ⟨index, Fin.cast row.faceCount face⟩
  row.patch.2.val.reindex retained.mesh.faces encode (embedded_face retained index)

/-- The reindexed row boundary is exactly its same saved outer chain and three original frame sides. -/
public theorem embeddedRow_boundary (retained : CyclicOuterRefinement positive interior) (index : Fin count) :
    (retained.embeddedRow index).boundary =
      IndexedQuadrilateral.outerChain (refinedQuadrilateral positive interior index).first
        (refinedQuadrilateral positive interior index).second (retained.row index).middle ++
      [sourceRadial interior index,
        ⟨(refinedQuadrilateral positive interior index).third,
          (refinedQuadrilateral positive interior index).fourth⟩,
        targetRadial positive interior index] := by
  change ((retained.row index).patch.2.val.reindex retained.mesh.faces
    (fun face => Fin.Family.encode count (fun _ => interior + 2)
      ⟨index, Fin.cast (retained.row index).faceCount face⟩) (embedded_face retained index)).boundary = _
  exact (SewnPatch.reindex_boundary (retained.row index).patch.2.val retained.mesh.faces
    (fun face => Fin.Family.encode count (fun _ => interior + 2)
      ⟨index, Fin.cast (retained.row index).faceCount face⟩) (embedded_face retained index)).trans
      (retained.row index).patch.2.property.2.2.1

/-- The reindexed row keeps every original selected local seam in its original order. -/
public theorem embeddedRow_seams (retained : CyclicOuterRefinement positive interior) (index : Fin count) :
    (retained.embeddedRow index).seams = (retained.row index).patch.2.val.seams :=
  SewnPatch.reindex_seams (retained.row index).patch.2.val retained.mesh.faces
    (fun face => Fin.Family.encode count (fun _ => interior + 2)
      ⟨index, Fin.cast (retained.row index).faceCount face⟩) (embedded_face retained index)

/-- The reindexed row visits precisely its actual consecutive globally encoded face occurrences. -/
public theorem embeddedRow_faceIndices (retained : CyclicOuterRefinement positive interior) (index : Fin count) :
    (retained.embeddedRow index).faceIndices =
      List.ofFn (fun face : Fin (interior + 2) =>
        Fin.Family.encode count (fun _ => interior + 2) ⟨index, face⟩) := by
  let encode := fun face : Fin ((retained.row index).middle.length + 2) =>
    Fin.Family.encode count (fun _ => interior + 2)
      ⟨index, Fin.cast (retained.row index).faceCount face⟩
  have old := (retained.row index).patch.2.property.2.2.2.2
  refine (SewnPatch.reindex_faceIndices (retained.row index).patch.2.val retained.mesh.faces
    encode (embedded_face retained index)).trans
    ((congrArg (List.map encode) old).trans ?_)
  refine (OfFn.Basic.map_ofFn
    (function := fun face : Fin ((retained.row index).middle.length + 2) => face)
    (transform := encode)).trans ?_
  apply OfFn.Basic.ofFn_congr_size (retained.row index).faceCount
  intro first last same
  exact congrArg (fun face : Fin (interior + 2) =>
    Fin.Family.encode count (fun _ => interior + 2) ⟨index, face⟩) (Fin.ext same)

/-- The original source radial occurs in the same reindexed row boundary. -/
private theorem row_source_mem (retained : CyclicOuterRefinement positive interior) (index : Fin count) :
    sourceRadial interior index ∈ (retained.embeddedRow index).boundary :=
  Eq.mpr (congrArg (fun edges => sourceRadial interior index ∈ edges)
    (retained.embeddedRow_boundary index))
      (Membership.mem_append.mpr (Or.inr (List.Mem.head _)))

/-- The original closing radial occurs in the same reindexed row boundary. -/
private theorem row_target_mem (retained : CyclicOuterRefinement positive interior) (index : Fin count) :
    targetRadial positive interior index ∈ (retained.embeddedRow index).boundary :=
  Eq.mpr (congrArg (fun edges => targetRadial positive interior index ∈ edges)
    (retained.embeddedRow_boundary index))
      (Membership.mem_append.mpr (Or.inr (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head [])))))

/-- Original outer and inner layers distinguish source radials from every target radial. -/
private theorem source_ne_target (first last : Fin count) :
    sourceRadial interior first ≠ targetRadial positive interior last := by
  intro same
  have values := congrArg (fun edge : Stokes.OrientedEdge (refinedVertexCount count interior) => edge.start.val) same
  have bounded := first.isLt
  change first.val = count + (Successor.cyclicSuccessor positive last).val at values
  omega0

/-- The same initial row-major family positions, before a final consecutive-index reading. -/
private def prefixIndices (interior last : Nat) (bound : last < count) :
    List (Fin (Fin.Family.total count (fun _ => interior + 2))) :=
  (List.ofFn fun position : Fin (last + 1) =>
    List.ofFn fun face : Fin (interior + 2) =>
      Fin.Family.encode count (fun _ => interior + 2)
        ⟨⟨position.val, Nat.lt_of_lt_of_le position.isLt (Nat.succ_le_of_lt bound)⟩, face⟩).flatten

/-- The initial family prefix contains precisely the original zero row. -/
private theorem prefixIndices_zero (bound : 0 < count) :
    prefixIndices interior 0 bound = List.ofFn (fun face : Fin (interior + 2) =>
      Fin.Family.encode count (fun _ => interior + 2) ⟨⟨0, bound⟩, face⟩) := by
  unfold prefixIndices
  rewrite [OfFn.Basic.ofFn_succ, List.ofFn_zero]
  exact Append.append_nil _

/-- One next original row appends precisely its retained common bounded face positions. -/
private theorem prefixIndices_succ (last : Nat) (bound : last + 1 < count) :
    prefixIndices interior (last + 1) bound =
      prefixIndices interior last (Nat.lt_trans (Nat.lt_succ_self last) bound) ++
        List.ofFn (fun face : Fin (interior + 2) =>
          Fin.Family.encode count (fun _ => interior + 2) ⟨⟨last + 1, bound⟩, face⟩) := by
  let row := fun position : Fin (last + 2) =>
    List.ofFn fun face : Fin (interior + 2) =>
      Fin.Family.encode count (fun _ => interior + 2)
        ⟨⟨position.val, Nat.lt_of_lt_of_le position.isLt (Nat.succ_le_of_lt bound)⟩, face⟩
  exact (congrArg List.flatten (OfFn.Basic.ofFn_succ_last (function := row))).trans
    ((Flatten.flatten_append (List.ofFn fun position : Fin (last + 1) => row position.castSucc)
      [row (Fin.last (last + 1))]).trans
        (congrArg (List.append (prefixIndices interior last (Nat.lt_trans (Nat.lt_succ_self last) bound)))
          (Append.append_nil (row (Fin.last (last + 1))))))

/-- Join the same consecutive saved rows, retaining the actual open source and closing radial occurrences. -/
private def sewPrefix (retained : CyclicOuterRefinement positive interior) :
    (last : Nat) → (bound : last < count) →
      {patch : SewnPatch retained.mesh.faces //
        patch.faceIndices = prefixIndices interior last bound ∧
        sourceRadial interior ⟨0, positive⟩ ∈ patch.boundary ∧
        targetRadial positive interior ⟨last, bound⟩ ∈ patch.boundary}
  | 0, bound =>
      ⟨retained.embeddedRow ⟨0, bound⟩,
        (retained.embeddedRow_faceIndices ⟨0, bound⟩).trans (prefixIndices_zero bound).symm,
        row_source_mem retained ⟨0, bound⟩, row_target_mem retained ⟨0, bound⟩⟩
  | last + 1, bound => by
      let before : last < count := Nat.lt_trans (Nat.lt_succ_self last) bound
      let prior : Fin count := ⟨last, before⟩
      let current : Fin count := ⟨last + 1, bound⟩
      let first := sewPrefix retained last before
      let second := retained.embeddedRow current
      let firstAt := BoundarySplit.of_mem (targetRadial positive interior prior) first.val.boundary first.property.2.2
      let secondAt := BoundarySplit.of_mem (sourceRadial interior current) second.boundary
        (row_source_mem retained current)
      have next : Successor.cyclicSuccessor positive prior = current := by
        unfold Successor.cyclicSuccessor
        exact dite_eq_left bound
      have radial : sourceRadial interior current = (targetRadial positive interior prior).reverse :=
        (congrArg (sourceRadial interior) next).symm.trans
          (Stokes.OrientedEdge.reverse_reverse (sourceRadial interior (Successor.cyclicSuccessor positive prior))).symm
      have opposite : secondAt.val.edge = firstAt.val.edge.reverse :=
        secondAt.property.trans (radial.trans (congrArg Stokes.OrientedEdge.reverse firstAt.property).symm)
      let patch := first.val.sew second firstAt.val secondAt.val opposite
      have oldSource : sourceRadial interior ⟨0, positive⟩ ∈ firstAt.val.rest :=
        SewingRetraction.mem_rest firstAt.val first.property.2.1 (by
          intro same
          exact source_ne_target ⟨0, positive⟩ prior (same.trans firstAt.property))
      have newTarget : targetRadial positive interior current ∈ secondAt.val.rest :=
        SewingRetraction.mem_rest secondAt.val (row_target_mem retained current) (by
          intro same
          exact source_ne_target current current (secondAt.property.symm.trans same.symm))
      have indices : patch.faceIndices = prefixIndices interior (last + 1) bound :=
        (congrArg₂ List.append first.property.1 (retained.embeddedRow_faceIndices current)).trans
          (prefixIndices_succ last bound).symm
      exact ⟨patch, indices, Membership.mem_append.mpr (Or.inl oldSource),
        Membership.mem_append.mpr (Or.inr newTarget)⟩

/-- Sew every same saved refined row once into an actual checked cut patch over the retained global face bank.

Every global face occurs once in its original row-major order. The source
radial at zero and its reverse remain as the original closing cut pair.
Only the original occurrence lookup and sew operations select the n−1
intermediate radial joins; no row preparation or cancellation is replayed.
-/
public def sewRows (retained : CyclicOuterRefinement positive interior) :
    {patch : SewnPatch retained.mesh.faces //
      patch.faceIndices = List.ofFn (fun face : Fin (Fin.Family.total count (fun _ => interior + 2)) => face) ∧
      sourceRadial interior ⟨0, positive⟩ ∈ patch.boundary ∧
      (sourceRadial interior ⟨0, positive⟩).reverse ∈ patch.boundary} := by
  cases count with
  | zero => exact False.elim (Nat.not_lt_zero _ positive)
  | succ last =>
      let stitched := sewPrefix retained last (Nat.lt_succ_self last)
      have allIndices : prefixIndices interior last (Nat.lt_succ_self last) =
          List.ofFn (fun face : Fin (Fin.Family.total (last + 1) (fun _ => interior + 2)) => face) := by
        have families := Fin.Family.ofFn_decode (last + 1) (fun _ => interior + 2)
          (fun row face => Fin.Family.encode (last + 1) (fun _ => interior + 2) ⟨row, face⟩)
        refine families.symm.trans ?_
        apply OfFn.Basic.ofFn_congr
        intro face
        exact Fin.Family.encode_decode (last + 1) (fun _ => interior + 2) face
      have closing : targetRadial positive interior ⟨last, Nat.lt_succ_self last⟩ =
          (sourceRadial interior ⟨0, positive⟩).reverse :=
        congrArg (fun index : Fin (last + 1) => (sourceRadial interior index).reverse)
          (Successor.cyclicSuccessor_last positive)
      exact ⟨stitched.val, stitched.property.1.trans allIndices, stitched.property.2.1,
        Eq.mp (congrArg (fun edge => edge ∈ stitched.val.boundary) closing) stitched.property.2.2⟩

/-- The original outer-chain sources are its first vertex followed by the same retained middle word. -/
private theorem outer_starts {vertices : Nat} (first last : Fin vertices) :
    (middle : List (Fin vertices)) →
      (IndexedQuadrilateral.outerChain first last middle).map Stokes.OrientedEdge.start = first :: middle
  | [] => rfl
  | next :: remaining => congrArg (List.cons first) (outer_starts next last remaining)

/-- The original outer-chain targets are the same retained middle word followed by its final vertex. -/
private theorem outer_finishes {vertices : Nat} (first last : Fin vertices) :
    (middle : List (Fin vertices)) →
      (IndexedQuadrilateral.outerChain first last middle).map Stokes.OrientedEdge.finish = middle ++ [last]
  | [] => rfl
  | next :: remaining => congrArg (List.cons next) (outer_finishes next last remaining)

/-- The same saved row's outer-chain word, without another row or middle preparation. -/
private def rowOuter (retained : CyclicOuterRefinement positive interior) (index : Fin count) :=
  IndexedQuadrilateral.outerChain (refinedQuadrilateral positive interior index).first
    (refinedQuadrilateral positive interior index).second (retained.row index).middle

/-- The unchanged original directed inner side of one retained cyclic row. -/
private def innerSide (positive : 0 < count) (interior : Nat) (index : Fin count) :
    Stokes.OrientedEdge (refinedVertexCount count interior) :=
  ⟨retainVertex interior (innerIndex index),
    retainVertex interior (innerIndex (Successor.cyclicSuccessor positive index))⟩

/-- Original outer and inner labels stay in their disjoint retained layers. -/
private theorem outer_ne_inner (first last : Fin count) :
    retainVertex interior (outerIndex first) ≠ retainVertex interior (innerIndex last) := by
  intro same
  have values := congrArg Fin.val same
  have bounded := first.isLt
  change first.val = count + last.val at values
  omega0

/-- No same saved middle-word vertex belongs to the original inner layer. -/
private theorem middle_ne_inner (retained : CyclicOuterRefinement positive interior) (row index : Fin count) :
    retainVertex interior (innerIndex index) ∉ (retained.row row).middle := by
  intro member
  have actual := Eq.mp (congrArg (fun vertices => retainVertex interior (innerIndex index) ∈ vertices)
    (retained.row row).middle_eq) member
  rcases OfFn.Basic.mem_ofFn.mp actual with ⟨position, same⟩
  exact outerMiddle_ne_retained row position.rev (innerIndex index) same

/-- Every same saved outer-chain source lies outside the original inner layer. -/
private theorem outer_start_ne_inner (retained : CyclicOuterRefinement positive interior) (row index : Fin count) :
    retainVertex interior (innerIndex index) ∉ (rowOuter retained row).map Stokes.OrientedEdge.start := by
  intro member
  have actual := Eq.mp (congrArg (fun vertices => retainVertex interior (innerIndex index) ∈ vertices)
    (outer_starts (refinedQuadrilateral positive interior row).first
      (refinedQuadrilateral positive interior row).second (retained.row row).middle)) member
  rcases Membership.mem_cons.mp actual with same | middle
  · exact outer_ne_inner (Successor.cyclicSuccessor positive row) index same.symm
  · exact middle_ne_inner retained row index middle

/-- Every same saved outer-chain target lies outside the original inner layer. -/
private theorem outer_finish_ne_inner (retained : CyclicOuterRefinement positive interior) (row index : Fin count) :
    retainVertex interior (innerIndex index) ∉ (rowOuter retained row).map Stokes.OrientedEdge.finish := by
  intro member
  have actual := Eq.mp (congrArg (fun vertices => retainVertex interior (innerIndex index) ∈ vertices)
    (outer_finishes (refinedQuadrilateral positive interior row).first
      (refinedQuadrilateral positive interior row).second (retained.row row).middle)) member
  rcases Membership.mem_append.mp actual with middle | last
  · exact middle_ne_inner retained row index middle
  · exact outer_ne_inner row index (Membership.mem_singleton.mp last).symm

/-- A source radial cannot be an outer-chain occurrence because its target lies in the inner layer. -/
private theorem source_not_outer (retained : CyclicOuterRefinement positive interior) (row index : Fin count) :
    sourceRadial interior index ∉ rowOuter retained row := by
  intro member
  exact outer_finish_ne_inner retained row index (Map.mem_map_of_mem (f := Stokes.OrientedEdge.finish) member)

/-- A target radial cannot be an outer-chain occurrence because its source lies in the inner layer. -/
private theorem target_not_outer (retained : CyclicOuterRefinement positive interior) (row index : Fin count) :
    targetRadial positive interior index ∉ rowOuter retained row := by
  intro member
  exact outer_start_ne_inner retained row (Successor.cyclicSuccessor positive index)
    (Map.mem_map_of_mem (f := Stokes.OrientedEdge.start) member)

/-- A source radial cannot equal an original inner side because their sources lie in different layers. -/
private theorem source_ne_innerSide (first last : Fin count) :
    sourceRadial interior first ≠ innerSide positive interior last := by
  intro same
  exact outer_ne_inner first last (congrArg Stokes.OrientedEdge.start same)

/-- A target radial cannot equal an original inner side because their targets lie in different layers. -/
private theorem target_ne_innerSide (first last : Fin count) :
    targetRadial positive interior first ≠ innerSide positive interior last := by
  intro same
  exact outer_ne_inner (Successor.cyclicSuccessor positive first) (Successor.cyclicSuccessor positive last)
    (congrArg Stokes.OrientedEdge.finish same)

/-- A source radial differs from its reverse in the same original disjoint layers. -/
private theorem source_ne_reverse (index : Fin count) :
    sourceRadial interior index ≠ (sourceRadial interior index).reverse := by
  intro same
  exact outer_ne_inner index index (congrArg Stokes.OrientedEdge.start same)

/-- The same complete forward inner prefix, one original side per visited row. -/
private def innerPrefix (positive : 0 < count) (interior : Nat) :
    (last : Nat) → last < count → List (Stokes.OrientedEdge (refinedVertexCount count interior))
  | 0, bound => [innerSide positive interior ⟨0, bound⟩]
  | last + 1, bound =>
      innerPrefix positive interior last (Nat.lt_trans (Nat.lt_succ_self last) bound) ++
        [innerSide positive interior ⟨last + 1, bound⟩]

/-- The zero row has no outer suffix; every later actual frame retains its current outer word there. -/
private def outerAfter (retained : CyclicOuterRefinement positive interior) :
    (last : Nat) → last < count → List (Stokes.OrientedEdge (refinedVertexCount count interior))
  | 0, _bound => []
  | last + 1, bound => rowOuter retained ⟨last + 1, bound⟩

/-- The original seam rests accumulate the preceding actual outer blocks in their retained order. -/
private def outerBefore (retained : CyclicOuterRefinement positive interior) :
    (last : Nat) → last < count → List (Stokes.OrientedEdge (refinedVertexCount count interior))
  | 0, bound => rowOuter retained ⟨0, bound⟩
  | last + 1, bound =>
      outerAfter retained last (Nat.lt_trans (Nat.lt_succ_self last) bound) ++
        outerBefore retained last (Nat.lt_trans (Nat.lt_succ_self last) bound)

/-- An edge absent from every original inner side is absent from the exact retained inner prefix. -/
private theorem innerPrefix_absent (edge : Stokes.OrientedEdge (refinedVertexCount count interior))
    (absent : ∀ index : Fin count, edge ≠ innerSide positive interior index) :
    (last : Nat) → (bound : last < count) → edge ∉ innerPrefix positive interior last bound
  | 0, bound => fun member => absent ⟨0, bound⟩ (Membership.mem_singleton.mp member)
  | last + 1, bound => by
      intro member
      rcases Membership.mem_append.mp member with earlier | current
      · exact innerPrefix_absent edge absent last _ earlier
      · exact absent ⟨last + 1, bound⟩ (Membership.mem_singleton.mp current)

/-- An edge absent from every same saved outer row is absent from both actual outer frame pieces. -/
private theorem outerParts_absent (retained : CyclicOuterRefinement positive interior)
    (edge : Stokes.OrientedEdge (refinedVertexCount count interior))
    (absent : ∀ index : Fin count, edge ∉ rowOuter retained index) :
    (last : Nat) → (bound : last < count) →
      edge ∉ outerAfter retained last bound ∧ edge ∉ outerBefore retained last bound
  | 0, bound => ⟨fun member => List.not_mem_nil member, absent ⟨0, bound⟩⟩
  | last + 1, bound => by
      have earlier := outerParts_absent retained edge absent last (Nat.lt_trans (Nat.lt_succ_self last) bound)
      refine ⟨absent ⟨last + 1, bound⟩, ?_⟩
      intro member
      rcases Membership.mem_append.mp member with after | before
      · exact earlier.1 after
      · exact earlier.2 before

/-- The same actual prefix boundary exposes its initial and current radial occurrences at their retained pieces. -/
private theorem sewPrefix_frame (retained : CyclicOuterRefinement positive interior) :
    (last : Nat) → (bound : last < count) →
      (sewPrefix retained last bound).val.boundary =
        outerBefore retained last bound ++ sourceRadial interior ⟨0, positive⟩ ::
          (innerPrefix positive interior last bound ++
            targetRadial positive interior ⟨last, bound⟩ :: outerAfter retained last bound)
  | 0, bound => retained.embeddedRow_boundary ⟨0, bound⟩
  | last + 1, bound => by
      let before : last < count := Nat.lt_trans (Nat.lt_succ_self last) bound
      let prior : Fin count := ⟨last, before⟩
      let current : Fin count := ⟨last + 1, bound⟩
      let first := sewPrefix retained last before
      let second := retained.embeddedRow current
      let firstAt := BoundarySplit.of_mem (targetRadial positive interior prior) first.val.boundary first.property.2.2
      let secondAt := BoundarySplit.of_mem (sourceRadial interior current) second.boundary
        (row_source_mem retained current)
      have firstEquation : first.val.boundary =
          (outerBefore retained last before ++ sourceRadial interior ⟨0, positive⟩ ::
            innerPrefix positive interior last before) ++
          targetRadial positive interior prior :: outerAfter retained last before :=
        (sewPrefix_frame retained last before).trans
          (Append.append_assoc (outerBefore retained last before)
            (sourceRadial interior ⟨0, positive⟩ :: innerPrefix positive interior last before)
            (targetRadial positive interior prior :: outerAfter retained last before)).symm
      have absent := outerParts_absent retained (targetRadial positive interior prior)
        (fun index => target_not_outer retained index prior) last before
      have firstBefore : targetRadial positive interior prior ∉
          outerBefore retained last before ++ sourceRadial interior ⟨0, positive⟩ ::
            innerPrefix positive interior last before := by
        intro member
        rcases Membership.mem_append.mp member with outer | inner
        · exact absent.2 outer
        · rcases Membership.mem_cons.mp inner with same | inner
          · exact source_ne_target ⟨0, positive⟩ prior same.symm
          · exact innerPrefix_absent (targetRadial positive interior prior)
              (fun index => target_ne_innerSide prior index) last before inner
      have firstRest := BoundarySplit.of_mem_rest (targetRadial positive interior prior) first.property.2.2
        (outerBefore retained last before ++ sourceRadial interior ⟨0, positive⟩ ::
          innerPrefix positive interior last before)
        (outerAfter retained last before) firstEquation firstBefore absent.1
      have secondAfter : sourceRadial interior current ∉
          [innerSide positive interior current, targetRadial positive interior current] := by
        intro member
        rcases Membership.mem_cons.mp member with same | rest
        · exact source_ne_innerSide current current same
        · exact source_ne_target current current (Membership.mem_singleton.mp rest)
      have secondRest := BoundarySplit.of_mem_rest (sourceRadial interior current) (row_source_mem retained current)
        (rowOuter retained current) [innerSide positive interior current, targetRadial positive interior current]
        (retained.embeddedRow_boundary current) (source_not_outer retained current current) secondAfter
      change firstAt.val.rest ++ secondAt.val.rest = _
      refine (congrArg₂ List.append firstRest secondRest).trans ?_
      change (outerAfter retained last before ++
          (outerBefore retained last before ++ sourceRadial interior ⟨0, positive⟩ ::
          innerPrefix positive interior last before)) ++
          ([innerSide positive interior current, targetRadial positive interior current] ++ rowOuter retained current) =
        (outerAfter retained last before ++ outerBefore retained last before) ++
          sourceRadial interior ⟨0, positive⟩ ::
            ((innerPrefix positive interior last before ++ [innerSide positive interior current]) ++
              targetRadial positive interior current :: rowOuter retained current)
      rewrite [Append.append_assoc, Append.append_assoc, Append.append_assoc, Append.append_assoc]
      rfl

/-- The same retained inner prefix reads every original bounded side in forward order. -/
private theorem innerPrefix_word : (last : Nat) → (bound : last < count) →
    innerPrefix positive interior last bound =
      List.ofFn (fun position : Fin (last + 1) => innerSide positive interior
        ⟨position.val, Nat.lt_of_lt_of_le position.isLt (Nat.succ_le_of_lt bound)⟩)
  | 0, _bound => by
      rewrite [OfFn.Basic.ofFn_succ, List.ofFn_zero]
      rfl
  | last + 1, bound =>
      (congrArg (fun edges => edges ++ [innerSide positive interior ⟨last + 1, bound⟩])
        (innerPrefix_word last (Nat.lt_trans (Nat.lt_succ_self last) bound))).trans
          (OfFn.Basic.ofFn_succ_last
            (function := fun position : Fin (last + 2) => innerSide positive interior
              ⟨position.val, Nat.lt_of_lt_of_le position.isLt (Nat.succ_le_of_lt bound)⟩)).symm

/-- The two actual outer frame pieces concatenate into the complete reverse original row order. -/
private theorem outerParts_word (retained : CyclicOuterRefinement positive interior) :
    (last : Nat) → (bound : last < count) →
      outerAfter retained last bound ++ outerBefore retained last bound =
        (List.ofFn (fun position : Fin (last + 1) => rowOuter retained
          ⟨position.val, Nat.lt_of_lt_of_le position.isLt (Nat.succ_le_of_lt bound)⟩)).reverse.flatten
  | 0, _bound => by
      rewrite [OfFn.Basic.ofFn_succ, List.ofFn_zero]
      exact (Append.append_nil _).symm
  | last + 1, bound => by
      let row := fun position : Fin (last + 2) => rowOuter retained
        ⟨position.val, Nat.lt_of_lt_of_le position.isLt (Nat.succ_le_of_lt bound)⟩
      have previous := outerParts_word retained last (Nat.lt_trans (Nat.lt_succ_self last) bound)
      have table := congrArg (fun blocks : List (List (Stokes.OrientedEdge (refinedVertexCount count interior))) =>
        blocks.reverse.flatten) (OfFn.Basic.ofFn_succ_last (function := row))
      have reordered : (List.ofFn row).reverse.flatten =
          row (Fin.last (last + 1)) ++
            (List.ofFn (fun position : Fin (last + 1) => row position.castSucc)).reverse.flatten := by
        refine table.trans ?_
        rewrite [Reverse.reverse_append]
        rfl
      exact (congrArg (List.append (rowOuter retained ⟨last + 1, bound⟩)) previous).trans reordered.symm

/-- The same saved row words read exactly the original complete refined outer boundary. -/
private theorem rowOuter_word (retained : CyclicOuterRefinement positive interior) :
    (List.ofFn (rowOuter retained)).reverse.flatten = refinedOuterBoundary positive interior := by
  let indices := List.ofFn (fun index : Fin count => index)
  have blocks : (List.ofFn (rowOuter retained)).reverse = indices.reverse.map (rowOuter retained) :=
    (congrArg List.reverse
      (OfFn.Basic.map_ofFn (function := fun index : Fin count => index)
        (transform := rowOuter retained)).symm).trans
          (Reverse.map_reverse (rowOuter retained) indices).symm
  refine (congrArg List.flatten blocks).trans
    ((Flatten.flatMap_eq indices.reverse (rowOuter retained)).symm.trans ?_)
  apply Flatten.flatMap_congr_direct
  intro index _member
  exact congrArg (IndexedQuadrilateral.outerChain (refinedQuadrilateral positive interior index).first
    (refinedQuadrilateral positive interior index).second) (retained.row index).middle_eq

/-- Select both same closing radial occurrences from an actual saved complete row cut.

The supplied cut is a retained value with its original `sewRows` identity.
Only the two original occurrence selectors run. The second selector reads
the first actual cyclic remainder; no row, cut, mesh or cancellation is rebuilt.
-/
public def closingPair (retained : CyclicOuterRefinement positive interior)
    (cut : SewnPatch retained.mesh.faces) (same : cut = retained.sewRows.val) :
    (first : {split : BoundarySplit cut.boundary // split.edge = sourceRadial interior ⟨0, positive⟩}) ×
      {second : BoundarySplit first.val.rest // second.edge = (sourceRadial interior ⟨0, positive⟩).reverse} := by
  have sourceMember : sourceRadial interior ⟨0, positive⟩ ∈ cut.boundary :=
    Eq.mpr (congrArg (fun patch : SewnPatch retained.mesh.faces =>
      sourceRadial interior ⟨0, positive⟩ ∈ patch.boundary) same) retained.sewRows.property.2.1
  have targetMember : (sourceRadial interior ⟨0, positive⟩).reverse ∈ cut.boundary :=
    Eq.mpr (congrArg (fun patch : SewnPatch retained.mesh.faces =>
      (sourceRadial interior ⟨0, positive⟩).reverse ∈ patch.boundary) same) retained.sewRows.property.2.2
  let first := BoundarySplit.of_mem (sourceRadial interior ⟨0, positive⟩) cut.boundary sourceMember
  have remaining : (sourceRadial interior ⟨0, positive⟩).reverse ∈ first.val.rest :=
    SewingRetraction.mem_rest first.val targetMember (by
      intro equal
      exact source_ne_reverse ⟨0, positive⟩ (equal.trans first.property).symm)
  let rest := first.val.rest
  let second := BoundarySplit.of_mem (sourceRadial interior ⟨0, positive⟩).reverse rest remaining
  exact ⟨first, second⟩

/-- The second actual split retains the fine outer word after its seam and the original inner word before it.

The first retained rest starts after the original source radial. The
second starts after its reverse, at original outer zero. Both real split
pieces follow from the same saved row sewing and supply their actual words
without producing independent canonical boundary lists.
-/
public theorem closingPair_words (retained : CyclicOuterRefinement positive interior)
    (cut : SewnPatch retained.mesh.faces) (same : cut = retained.sewRows.val) :
    (retained.closingPair cut same).2.val.after = refinedOuterBoundary positive interior ∧
      (retained.closingPair cut same).2.val.before = retainedInnerBoundary positive interior := by
  cases count with
  | zero => exact False.elim (Nat.not_lt_zero _ positive)
  | succ last =>
      let bound := Nat.lt_succ_self last
      let opening := sourceRadial interior (⟨0, positive⟩ : Fin (last + 1))
      let first := (retained.closingPair cut same).1
      let second := (retained.closingPair cut same).2
      have closing : targetRadial positive interior ⟨last, bound⟩ = opening.reverse :=
        congrArg (fun index : Fin (last + 1) => (sourceRadial interior index).reverse)
          (Successor.cyclicSuccessor_last positive)
      have frame : cut.boundary = outerBefore retained last bound ++ opening ::
          (innerPrefix positive interior last bound ++ opening.reverse :: outerAfter retained last bound) :=
        (congrArg SewnPatch.boundary same).trans
          ((sewPrefix_frame retained last bound).trans
            (congrArg (fun edge => outerBefore retained last bound ++ opening ::
              (innerPrefix positive interior last bound ++ edge :: outerAfter retained last bound)) closing))
      have sourceAbsent := outerParts_absent retained opening
        (fun index => source_not_outer retained index ⟨0, positive⟩) last bound
      have targetAbsent := outerParts_absent retained (targetRadial positive interior ⟨last, bound⟩)
        (fun index => target_not_outer retained index ⟨last, bound⟩) last bound
      have sourceAfter : opening ∉ innerPrefix positive interior last bound ++
          opening.reverse :: outerAfter retained last bound := by
        intro member
        rcases Membership.mem_append.mp member with inner | tail
        · exact innerPrefix_absent opening (fun index => source_ne_innerSide ⟨0, positive⟩ index) last bound inner
        · rcases Membership.mem_cons.mp tail with equal | outer
          · exact source_ne_reverse ⟨0, positive⟩ equal
          · exact sourceAbsent.1 outer
      have firstFields := BoundarySplit.fields_of_unique first.val (outerBefore retained last bound)
        opening (innerPrefix positive interior last bound ++ opening.reverse :: outerAfter retained last bound)
        frame first.property sourceAbsent.2 sourceAfter
      have firstRest : first.val.rest =
          (innerPrefix positive interior last bound ++ opening.reverse :: outerAfter retained last bound) ++
            outerBefore retained last bound :=
        congrArg₂ List.append firstFields.2.2 firstFields.1
      have secondEquation : first.val.rest = innerPrefix positive interior last bound ++
          opening.reverse :: (outerAfter retained last bound ++ outerBefore retained last bound) :=
        firstRest.trans (Append.append_assoc (innerPrefix positive interior last bound)
          (opening.reverse :: outerAfter retained last bound) (outerBefore retained last bound))
      have targetBefore : opening.reverse ∉ innerPrefix positive interior last bound := by
        intro member
        exact innerPrefix_absent (targetRadial positive interior ⟨last, bound⟩)
          (fun index => target_ne_innerSide ⟨last, bound⟩ index) last bound
            (Eq.mpr (congrArg (fun edge => edge ∈ innerPrefix positive interior last bound) closing) member)
      have targetAfter : opening.reverse ∉ outerAfter retained last bound ++ outerBefore retained last bound := by
        intro member
        have actual := Eq.mpr (congrArg (fun edge =>
          edge ∈ outerAfter retained last bound ++ outerBefore retained last bound) closing) member
        rcases Membership.mem_append.mp actual with after | before
        · exact targetAbsent.1 after
        · exact targetAbsent.2 before
      have secondFields := BoundarySplit.fields_of_unique second.val (innerPrefix positive interior last bound)
        opening.reverse (outerAfter retained last bound ++ outerBefore retained last bound)
        secondEquation second.property targetBefore targetAfter
      have outerRead : outerAfter retained last bound ++ outerBefore retained last bound =
          refinedOuterBoundary positive interior :=
        (outerParts_word retained last bound).trans (rowOuter_word retained)
      have innerRead : innerPrefix positive interior last bound = retainedInnerBoundary positive interior :=
        innerPrefix_word last bound
      exact ⟨secondFields.2.2.trans outerRead, secondFields.1.trans innerRead⟩

/-- The two actual closing rests leave the complete ordered fine outer word followed by the same inner word.

The original split's actual suffix and prefix supply both words. Their
pointwise readbacks identify the retained cyclic remainder directly.
-/
public theorem closingPair_rest (retained : CyclicOuterRefinement positive interior)
    (cut : SewnPatch retained.mesh.faces) (same : cut = retained.sewRows.val) :
    (retained.closingPair cut same).2.val.rest =
      refinedOuterBoundary positive interior ++ retainedInnerBoundary positive interior := by
  have words := retained.closingPair_words cut same
  exact congrArg₂ List.append words.1 words.2

open Purelib.Data.Fin.Product

/-- Reversal of an original bounded index is injective by its retained scalar bounds. -/
private theorem rev_index_injective {size : Nat} : Function.Injective (fun index : Fin size => index.rev) := by
  intro first last same
  have values := congrArg Fin.val same
  have firstBound := first.isLt
  have lastBound := last.isLt
  apply Fin.ext
  change size - (first.val + 1) = size - (last.val + 1) at values
  omega0

/-- The original row-major readbacks distinguish both retained coordinates of every new middle label. -/
public theorem middle_indices {first last : Fin count} {left right : Fin interior}
    (same : outerMiddle first left = outerMiddle last right) : first = last ∧ left = right := by
  have values := congrArg Fin.val same
  change 2 * count + (Code.encode first left).val = 2 * count + (Code.encode last right).val at values
  have code : Code.encode first left = Code.encode last right := Fin.ext (Nat.add_left_cancel values)
  have positive : 0 < interior := (Nat.zero_le left.val).trans_lt left.isLt
  exact ⟨(Code.first_encode positive first left).symm.trans
      ((congrArg (Code.first positive) code).trans (Code.first_encode positive last right)),
    (Code.second_encode positive first left).symm.trans
      ((congrArg (Code.second positive) code).trans (Code.second_encode positive last right))⟩

/-- A same saved outer middle word has distinct original bounded node labels. -/
private theorem middleWord_unique (index : Fin count) : (outerMiddleWord interior index).Nodup := by
  apply OfFn.Nodup.nodup_ofFn_of_injective
  intro first last same
  exact rev_index_injective (middle_indices same).2

/-- The retained original cyclic outer sources remain injective after the old-label embedding. -/
private theorem outer_source_injective :
    Function.Injective (fun index : Fin count =>
      retainVertex interior (outerIndex (Successor.cyclicSuccessor positive index))) := by
  intro first last same
  have next : Successor.cyclicSuccessor positive first = Successor.cyclicSuccessor positive last :=
    Fin.ext (congrArg (fun vertex : Fin (refinedVertexCount count interior) => vertex.val) same)
  exact (Successor.predecessor_successor positive first).symm.trans
    ((congrArg (Predecessor.cyclicPredecessor positive) next).trans
      (Successor.predecessor_successor positive last))

/-- The source block of a row contains its original first outer vertex and same native-reversed middle labels. -/
private def outerSourceBlock (positive : 0 < count) (interior : Nat) (index : Fin count) :=
  retainVertex interior (outerIndex (Successor.cyclicSuccessor positive index)) :: outerMiddleWord interior index

/-- Every same original outer row has a duplicate-free source block. -/
private theorem outerSourceBlock_unique (index : Fin count) : (outerSourceBlock positive interior index).Nodup := by
  apply List.pairwise_cons.mpr
  refine ⟨?_, middleWord_unique index⟩
  intro vertex member same
  rcases OfFn.Basic.mem_ofFn.mp member with ⟨position, selected⟩
  exact outerMiddle_ne_retained index position.rev (outerIndex (Successor.cyclicSuccessor positive index))
    (selected.trans same.symm)

/-- Different original rows retain disjoint complete outer source blocks. -/
private theorem outerSourceBlock_disjoint (first last : Fin count) (different : first ≠ last)
    (left : Fin (refinedVertexCount count interior)) (leftMember : left ∈ outerSourceBlock positive interior first)
    (right : Fin (refinedVertexCount count interior)) (rightMember : right ∈ outerSourceBlock positive interior last) :
    left ≠ right := by
  intro same
  rcases Membership.mem_cons.mp leftMember with leftHead | leftMiddle
  · rcases Membership.mem_cons.mp rightMember with rightHead | rightMiddle
    · exact different (outer_source_injective (leftHead.symm.trans (same.trans rightHead)))
    · rcases OfFn.Basic.mem_ofFn.mp rightMiddle with ⟨position, selected⟩
      exact outerMiddle_ne_retained last position.rev (outerIndex (Successor.cyclicSuccessor positive first))
        (selected.trans (same.symm.trans leftHead))
  · rcases Membership.mem_cons.mp rightMember with rightHead | rightMiddle
    · rcases OfFn.Basic.mem_ofFn.mp leftMiddle with ⟨position, selected⟩
      exact outerMiddle_ne_retained first position.rev (outerIndex (Successor.cyclicSuccessor positive last))
        (selected.trans (same.trans rightHead))
    · rcases OfFn.Basic.mem_ofFn.mp leftMiddle with ⟨leftPosition, leftRead⟩
      rcases OfFn.Basic.mem_ofFn.mp rightMiddle with ⟨rightPosition, rightRead⟩
      exact different (middle_indices (leftRead.trans (same.trans rightRead.symm))).1

/-- The complete refined outer source word keeps all actual rows in reverse original order. -/
private theorem refinedOuterBoundary_sources :
    (refinedOuterBoundary positive interior).map Stokes.OrientedEdge.start =
      (List.ofFn (fun index : Fin count => outerSourceBlock positive interior index.rev)).flatten := by
  let indices := List.ofFn (fun index : Fin count => index)
  let group := fun index : Fin count => IndexedQuadrilateral.outerChain
    (refinedQuadrilateral positive interior index).first (refinedQuadrilateral positive interior index).second
      (outerMiddleWord interior index)
  have point (index : Fin count) : (group index).map Stokes.OrientedEdge.start =
      outerSourceBlock positive interior index := outer_starts _ _ _
  have blocks : ((indices.reverse.map group).map (List.map Stokes.OrientedEdge.start)) =
      indices.reverse.map (outerSourceBlock positive interior) :=
    (Map.map_map (List.map Stokes.OrientedEdge.start) group indices.reverse).trans
      (Map.map_congr_left (fun index _member => point index))
  have mapped : (refinedOuterBoundary positive interior).map Stokes.OrientedEdge.start =
      (indices.reverse.map (outerSourceBlock positive interior)).flatten :=
    (congrArg (List.map Stokes.OrientedEdge.start) (Flatten.flatMap_eq indices.reverse group)).trans
      ((Flatten.map_flatten Stokes.OrientedEdge.start (indices.reverse.map group)).trans
        (congrArg List.flatten blocks))
  have indexed : indices.reverse.map (outerSourceBlock positive interior) =
      List.ofFn (fun index : Fin count => outerSourceBlock positive interior index.rev) :=
    (congrArg (List.map (outerSourceBlock positive interior))
      (OfFn.reverse_ofFn (fun index : Fin count => index))).trans OfFn.Basic.map_ofFn
  exact mapped.trans (congrArg List.flatten indexed)

/-- The complete original fine outer word has globally distinct source vertices. -/
private theorem refinedOuterBoundary_sources_unique :
    ((refinedOuterBoundary positive interior).map Stokes.OrientedEdge.start).Nodup := by
  refine Eq.mpr (congrArg (fun vertices : List (Fin (refinedVertexCount count interior)) => vertices.Nodup)
    refinedOuterBoundary_sources) ?_
  apply OfFn.Nodup.nodup_flatten_ofFn
  · intro index
    exact outerSourceBlock_unique index.rev
  · intro first last different left leftMember right rightMember
    exact outerSourceBlock_disjoint first.rev last.rev
      (fun equal => different (rev_index_injective equal)) left leftMember right rightMember

/-- The original inner source word remains the same complete forward bounded vertex table. -/
private theorem retainedInnerBoundary_sources :
    (retainedInnerBoundary positive interior).map Stokes.OrientedEdge.start =
      List.ofFn (fun index : Fin count => retainVertex interior (innerIndex index)) := OfFn.Basic.map_ofFn

/-- The retained original inner source table is injective in the enlarged label carrier. -/
private theorem inner_source_injective :
    Function.Injective (fun index : Fin count => retainVertex interior (innerIndex index)) := by
  intro first last same
  exact Fin.ext (Nat.add_left_cancel
    (congrArg (fun vertex : Fin (refinedVertexCount count interior) => vertex.val) same))

/-- Both complete physical boundary words have distinct source vertices, including across their two layers. -/
public theorem physical_sources_unique :
    ((refinedOuterBoundary positive interior ++ retainedInnerBoundary positive interior).map
      Stokes.OrientedEdge.start).Nodup := by
  have innerUnique : ((retainedInnerBoundary positive interior).map Stokes.OrientedEdge.start).Nodup :=
    Eq.mpr (congrArg (fun vertices : List (Fin (refinedVertexCount count interior)) => vertices.Nodup)
      retainedInnerBoundary_sources)
      (OfFn.Nodup.nodup_ofFn_of_injective inner_source_injective)
  rewrite [Map.map_append]
  apply Nodup.nodup_append refinedOuterBoundary_sources_unique innerUnique
  intro left leftMember right rightMember same
  have outside := Eq.mp (congrArg (fun vertices => left ∈ vertices) refinedOuterBoundary_sources) leftMember
  have inside := Eq.mp (congrArg (fun vertices => right ∈ vertices) retainedInnerBoundary_sources) rightMember
  rcases Flatten.block_of_member _ outside with ⟨block, blockMember, member⟩
  rcases OfFn.Basic.mem_ofFn.mp blockMember with ⟨row, blockRead⟩
  have retainedMember : left ∈ outerSourceBlock positive interior row.rev :=
    Eq.mpr (congrArg (fun values => left ∈ values) blockRead) member
  rcases OfFn.Basic.mem_ofFn.mp inside with ⟨index, innerRead⟩
  rcases Membership.mem_cons.mp retainedMember with head | middle
  · exact outer_ne_inner (Successor.cyclicSuccessor positive row.rev) index
      (head.symm.trans (same.trans innerRead.symm))
  · rcases OfFn.Basic.mem_ofFn.mp middle with ⟨position, selected⟩
    exact outerMiddle_ne_retained row.rev position.rev (innerIndex index)
      (selected.trans (same.trans innerRead.symm))

/-- Proper original cyclic size makes the complete ordered fine outer and retained inner word contain no opposite pair.

The same actual directed cycles have closed paths, at least three edges
and globally distinct source labels. No cancellation procedure or geometric
accuracy request is needed to exclude every reversed occurrence.
-/
public theorem physical_reverse_absent (large : 3 ≤ count)
    (edge : Stokes.OrientedEdge (refinedVertexCount count interior))
    (member : edge ∈ refinedOuterBoundary positive interior ++ retainedInnerBoundary positive interior) :
    edge.reverse ∉ refinedOuterBoundary positive interior ++ retainedInnerBoundary positive interior := by
  let outer := refinedOuterBoundary positive interior
  let inner := retainedInnerBoundary positive interior
  have flatten : ([outer, inner] : List (List (Stokes.OrientedEdge (refinedVertexCount count interior)))).flatten =
      outer ++ inner := congrArg (List.append outer) (Append.append_nil inner)
  have closed : ∀ word ∈ [outer, inner], ∃ anchor,
      PathEndpoints Stokes.OrientedEdge.start Stokes.OrientedEdge.finish
        word anchor anchor := by
    intro word member
    rcases Membership.mem_cons.mp member with same | tail
    · cases same
      exact ⟨retainVertex interior (outerIndex ⟨0, positive⟩), refinedOuterBoundary_closed positive interior⟩
    · rcases Membership.mem_singleton.mp tail with same
      cases same
      exact ⟨retainVertex interior (innerIndex ⟨0, positive⟩), retainedInnerBoundary_closed positive interior⟩
  have simple : (([outer, inner] : List (List (Stokes.OrientedEdge (refinedVertexCount count interior)))).flatten.map
      Stokes.OrientedEdge.start).Nodup :=
    Eq.mpr (congrArg (fun edges => (edges.map Stokes.OrientedEdge.start).Nodup) flatten) physical_sources_unique
  have long : ∀ word ∈ [outer, inner], 3 ≤ word.length := by
    intro word member
    rcases Membership.mem_cons.mp member with same | tail
    · cases same
      have atLeast : count ≤ count * (interior + 1) :=
        (Nat.mul_one count).symm.trans_le (Nat.mul_le_mul_left count (Nat.succ_le_succ (Nat.zero_le interior)))
      exact (large.trans atLeast).trans_eq (refinedOuterBoundary_length positive interior).symm
    · rcases Membership.mem_singleton.mp tail with same
      cases same
      exact large.trans_eq (OfFn.Basic.length_ofFn
        (function := fun index : Fin count =>
          (⟨retainVertex interior (innerIndex index),
            retainVertex interior (innerIndex (Successor.cyclicSuccessor positive index))⟩ :
              Stokes.OrientedEdge (refinedVertexCount count interior)))).symm
  have retained := Eq.mpr (congrArg (fun edges => edge ∈ edges) flatten) member
  have absent := SimpleBoundaryCycles.flatten_no_reverse closed simple long retained
  intro reversed
  exact absent (Eq.mpr (congrArg (fun edges => edge.reverse ∈ edges) flatten) reversed)

/-- The same complete ordered physical word is reduced without a cancellation scan. -/
public theorem physical_reduced (large : 3 ≤ count) :
    (refinedOuterBoundary positive interior ++ retainedInnerBoundary positive interior).Pairwise
      (fun first last => first ≠ last.reverse) :=
  EdgeCancellation.reduced_of_reverse_absent _ (fun edge member => physical_reverse_absent large edge member)

/-- The supplied same retained split pair reads the original exact ordered residual without selecting again. -/
private theorem selected_rest (retained : CyclicOuterRefinement positive interior)
    (cut : SewnPatch retained.mesh.faces) (same : cut = retained.sewRows.val)
    (pair : (first : {split : BoundarySplit cut.boundary // split.edge = sourceRadial interior ⟨0, positive⟩}) ×
      {second : BoundarySplit first.val.rest // second.edge = (sourceRadial interior ⟨0, positive⟩).reverse})
    (pair_eq : pair = retained.closingPair cut same) :
    pair.2.val.rest = refinedOuterBoundary positive interior ++ retainedInnerBoundary positive interior :=
  (congrArg (fun saved :
    (first : {split : BoundarySplit cut.boundary // split.edge = sourceRadial interior ⟨0, positive⟩}) ×
      {second : BoundarySplit first.val.rest // second.edge = (sourceRadial interior ⟨0, positive⟩).reverse} =>
    saved.2.val.rest) pair_eq).trans (retained.closingPair_rest cut same)

/-- Proper cyclic size pays reducedness of the same actual saved second remainder. -/
private theorem selected_reduced (retained : CyclicOuterRefinement positive interior) (large : 3 ≤ count)
    (cut : SewnPatch retained.mesh.faces) (same : cut = retained.sewRows.val)
    (pair : (first : {split : BoundarySplit cut.boundary // split.edge = sourceRadial interior ⟨0, positive⟩}) ×
      {second : BoundarySplit first.val.rest // second.edge = (sourceRadial interior ⟨0, positive⟩).reverse})
    (pair_eq : pair = retained.closingPair cut same) :
    pair.2.val.rest.Pairwise (fun first last => first ≠ last.reverse) :=
  Eq.mpr (congrArg (fun edges => edges.Pairwise (fun first last => first ≠ last.reverse))
    (selected_rest retained cut same pair pair_eq)) (physical_reduced large)

/-- Declare the same saved closing pair cancelled at its exact ordered physical residual.

Both the cut and its two selected original splits are retained value
arguments with their original identities. Proper cyclic size proves
reducedness internally. The original paired-boundary constructor keeps
the selected first occurrence as its sole representative without a scan.
-/
public def closingCancellation (retained : CyclicOuterRefinement positive interior) (large : 3 ≤ count)
    (cut : SewnPatch retained.mesh.faces) (same : cut = retained.sewRows.val)
    (pair : (first : {split : BoundarySplit cut.boundary // split.edge = sourceRadial interior ⟨0, positive⟩}) ×
      {second : BoundarySplit first.val.rest // second.edge = (sourceRadial interior ⟨0, positive⟩).reverse})
    (pair_eq : pair = retained.closingPair cut same) : EdgeCancellation cut.boundary :=
  pair.1.val.pairedRest pair.2.val
    (pair.2.property.trans (congrArg Stokes.OrientedEdge.reverse pair.1.property).symm)
    (selected_reduced retained large cut same pair pair_eq)

/-- The same declared closing cancellation stores precisely the complete ordered original physical words. -/
public theorem closingCancellation_boundary (retained : CyclicOuterRefinement positive interior) (large : 3 ≤ count)
    (cut : SewnPatch retained.mesh.faces) (same : cut = retained.sewRows.val)
    (pair : (first : {split : BoundarySplit cut.boundary // split.edge = sourceRadial interior ⟨0, positive⟩}) ×
      {second : BoundarySplit first.val.rest // second.edge = (sourceRadial interior ⟨0, positive⟩).reverse})
    (pair_eq : pair = retained.closingPair cut same) :
    (retained.closingCancellation large cut same pair pair_eq).boundary =
      refinedOuterBoundary positive interior ++ retainedInnerBoundary positive interior :=
  (BoundarySplit.pairedRest_boundary pair.1.val pair.2.val
    (pair.2.property.trans (congrArg Stokes.OrientedEdge.reverse pair.1.property).symm)
    (selected_reduced retained large cut same pair pair_eq)).trans (selected_rest retained cut same pair pair_eq)

/-- The declared closing pair retains its same original source radial as its sole signed representative. -/
public theorem closingCancellation_internalEdges
    (retained : CyclicOuterRefinement positive interior) (large : 3 ≤ count)
    (cut : SewnPatch retained.mesh.faces) (same : cut = retained.sewRows.val)
    (pair : (first : {split : BoundarySplit cut.boundary // split.edge = sourceRadial interior ⟨0, positive⟩}) ×
      {second : BoundarySplit first.val.rest // second.edge = (sourceRadial interior ⟨0, positive⟩).reverse})
    (pair_eq : pair = retained.closingPair cut same) :
    (retained.closingCancellation large cut same pair pair_eq).internalEdges = [sourceRadial interior ⟨0, positive⟩] :=
  (BoundarySplit.pairedRest_internalEdges pair.1.val pair.2.val
    (pair.2.property.trans (congrArg Stokes.OrientedEdge.reverse pair.1.property).symm)
    (selected_reduced retained large cut same pair pair_eq)).trans (congrArg List.singleton pair.1.property)

/-- Every occurrence of the complete original physical word has distinct endpoints. -/
private theorem physical_nonloop (large : 3 ≤ count)
    (edge : Stokes.OrientedEdge (refinedVertexCount count interior))
    (member : edge ∈ refinedOuterBoundary positive interior ++ retainedInnerBoundary positive interior) :
    edge.start ≠ edge.finish := by
  intro same
  have reversed : edge.reverse = edge := EdgeCancellation.edge_eq_of_endpoints same.symm same
  exact physical_reverse_absent large edge member
    (Eq.mpr (congrArg (fun selected => selected ∈
      refinedOuterBoundary positive interior ++ retainedInnerBoundary positive interior) reversed) member)

/-- Each saved row's original outer occurrence is in the same complete reversed-row outer word. -/
private theorem row_outer_member (retained : CyclicOuterRefinement positive interior) (index : Fin count)
    {edge : Stokes.OrientedEdge (refinedVertexCount count interior)} (member : edge ∈ rowOuter retained index) :
    edge ∈ refinedOuterBoundary positive interior := by
  have rowMember : rowOuter retained index ∈ List.ofFn (rowOuter retained) :=
    OfFn.Basic.mem_ofFn.mpr ⟨index, rfl⟩
  have reversed := (Reverse.mem_reverse (List.ofFn (rowOuter retained))).mpr rowMember
  have flattened : edge ∈ (List.ofFn (rowOuter retained)).reverse.flatten :=
    SimpleBoundaryCycles.mem_flatten.mpr ⟨rowOuter retained index, reversed, member⟩
  exact Eq.mp (congrArg (fun edges => edge ∈ edges) (rowOuter_word retained)) flattened

/-- Each same original row boundary is loop-free before any cyclic cancellation. -/
private theorem row_boundary_nonloop (retained : CyclicOuterRefinement positive interior) (large : 3 ≤ count)
    (index : Fin count) (edge : Stokes.OrientedEdge (refinedVertexCount count interior))
    (member : edge ∈ (retained.row index).mesh.boundary) : edge.start ≠ edge.finish := by
  have rowRead := (retained.row index).mesh_boundary.trans (retained.row index).patch.2.property.2.2.1
  have displayed : edge ∈ rowOuter retained index ++
      [sourceRadial interior index, innerSide positive interior index, targetRadial positive interior index] :=
    Eq.mp (congrArg (fun edges => edge ∈ edges) rowRead) member
  rcases Membership.mem_append.mp displayed with outer | frame
  · exact physical_nonloop large edge (Membership.mem_append.mpr (Or.inl (row_outer_member retained index outer)))
  · rcases Membership.mem_cons.mp frame with source | remaining
    · exact Eq.mpr (congrArg (fun selected => selected.start ≠ selected.finish) source)
        (outer_ne_inner index index)
    · rcases Membership.mem_cons.mp remaining with inside | target
      · have original : innerSide positive interior index ∈ retainedInnerBoundary positive interior :=
          OfFn.Basic.mem_ofFn.mpr ⟨index, rfl⟩
        exact Eq.mpr (congrArg (fun selected => selected.start ≠ selected.finish) inside)
          (physical_nonloop large (innerSide positive interior index)
            (Membership.mem_append.mpr (Or.inr original)))
      · have selected := Membership.mem_singleton.mp target
        exact Eq.mpr (congrArg (fun selected => selected.start ≠ selected.finish) selected)
          (Ne.symm (outer_ne_inner (Successor.cyclicSuccessor positive index)
            (Successor.cyclicSuccessor positive index)))

/-- The same saved global cancellation retains only loop-free original row occurrences. -/
private theorem mesh_boundary_nonloop (retained : CyclicOuterRefinement positive interior) (large : 3 ≤ count)
    (edge : Stokes.OrientedEdge (refinedVertexCount count interior)) (member : edge ∈ retained.mesh.boundary) :
    edge.start ≠ edge.finish := by
  have cancelled := Eq.mp (congrArg (fun edges => edge ∈ edges) retained.mesh_boundary) member
  have original := retained.cancellation.boundary_subset edge cancelled
  have assembled := (congrArg Stokes.Triangulation.boundary retained.assembled_eq).trans
    (Stokes.Triangulation.assemble_boundary count (fun _ => interior + 2)
      (Fin.Family.total count (fun _ => interior + 2)) rfl (fun index => retained.meshes index))
  have family := Eq.mp (congrArg (fun edges => edge ∈ edges) assembled) original
  rcases SimpleBoundaryCycles.mem_flatten.mp family with ⟨boundary, inTable, inBoundary⟩
  rcases OfFn.Basic.mem_ofFn.mp inTable with ⟨index, boundaryRead⟩
  have rowRead := (congrArg Stokes.Triangulation.boundary (retained.meshes_eq index)).symm.trans boundaryRead
  exact row_boundary_nonloop retained large index edge
    (Eq.mpr (congrArg (fun edges => edge ∈ edges) rowRead) inBoundary)

/-- The same saved full row cut and final mesh have identical primitive boundary readings. -/
private theorem cut_mesh_readings (retained : CyclicOuterRefinement positive interior)
    (cut : SewnPatch retained.mesh.faces) (same : cut = retained.sewRows.val)
    (points : Fin (refinedVertexCount count interior) → Stokes.PrimitivePoint) :
    Stokes.edgeListArea points retained.mesh.boundary = Stokes.edgeListArea points cut.boundary := by
  have indices : cut.faceIndices =
      List.ofFn (fun face : Fin (Fin.Family.total count (fun _ => interior + 2)) => face) :=
    (congrArg SewnPatch.faceIndices same).trans retained.sewRows.property.1
  have mapped :
      (List.ofFn (fun face : Fin (Fin.Family.total count (fun _ => interior + 2)) => face)).map
        retained.mesh.faces = List.ofFn retained.mesh.faces :=
    OfFn.Basic.map_ofFn
      (function := fun index : Fin (Fin.Family.total count (fun _ => interior + 2)) => index)
      (transform := retained.mesh.faces)
  have faces : cut.faceIndices.flatMap (fun index => (retained.mesh.faces index).boundary) =
      Stokes.triangleEdgeOccurrences retained.mesh.faces :=
    (congrArg (List.flatMap (fun index => (retained.mesh.faces index).boundary)) indices).trans
      ((Flatten.flatMap_map Stokes.OrientedTriangle.boundary retained.mesh.faces
        (List.ofFn fun index : Fin (Fin.Family.total count (fun _ => interior + 2)) => index)).symm.trans
          (congrArg (List.flatMap Stokes.OrientedTriangle.boundary) mapped))
  exact (Stokes.Triangulation.wedgeSum_eq_boundaryArea retained.mesh points).symm.trans
    ((Stokes.triangleWedgeSum_eq_edgeListArea points retained.mesh.faces).trans
      ((congrArg (Stokes.edgeListArea points) faces).symm.trans (cut.boundary_area points).symm))

/-- An actual retained cancellation has the same primitive readings as its original input. -/
private theorem cancelled_readings {vertices : Nat} {edges : List (Stokes.OrientedEdge vertices)}
    (cancelled : EdgeCancellation edges) (points : Fin vertices → Stokes.PrimitivePoint) :
    Stokes.edgeListArea points edges = Stokes.edgeListArea points cancelled.boundary :=
  (Stokes.edgeListArea_reordering points cancelled.incidence).trans
    ((Stokes.edgeListArea_append points cancelled.boundary (Stokes.pairedEdgeOccurrences cancelled.internalEdges)).trans
      ((congrArg (fun value => Stokes.edgeListArea points cancelled.boundary + value)
        (Stokes.pairedEdgeOccurrences_area_zero points cancelled.internalEdges)).trans
          (Gaussian.Basic.add_zero _)))

/-- The same saved global boundary admits an exact occurrence reordering to the actual selected closing cancellation.

Both cancellations remain retained values. Their complete primitive
readings agree through the same full saved row cut; loop-freeness and
reducedness then use the original constructive occurrence theorem.
No list permutation or new cancellation execution is supplied or inferred.
-/
public theorem boundary_order (retained : CyclicOuterRefinement positive interior) (large : 3 ≤ count)
    (cut : SewnPatch retained.mesh.faces) (same : cut = retained.sewRows.val)
    (pair : (first : {split : BoundarySplit cut.boundary // split.edge = sourceRadial interior ⟨0, positive⟩}) ×
      {second : BoundarySplit first.val.rest // second.edge = (sourceRadial interior ⟨0, positive⟩).reverse})
    (pair_eq : pair = retained.closingPair cut same) (cancelled : EdgeCancellation cut.boundary)
    (cancelled_eq : cancelled = retained.closingCancellation large cut same pair pair_eq) :
    Stokes.EdgeReordering retained.mesh.boundary cancelled.boundary := by
  have physical : cancelled.boundary =
      refinedOuterBoundary positive interior ++ retainedInnerBoundary positive interior :=
    (congrArg EdgeCancellation.boundary cancelled_eq).trans
      (retained.closingCancellation_boundary large cut same pair pair_eq)
  apply Stokes.EdgeReordering.of_readings retained.mesh.boundary cancelled.boundary
    (mesh_boundary_nonloop retained large)
  · intro edge member
    exact physical_nonloop large edge (Eq.mp (congrArg (fun edges => edge ∈ edges) physical) member)
  · exact retained.mesh_noReversePair
  · exact cancelled.noReversePair
  · intro points
    exact (cut_mesh_readings retained cut same points).trans (cancelled_readings cancelled points)

open Purelib.Topology.Surface.Cut
open Purelib.Topology.Surface.Word.ProjectedEdgePairs (ProjectedEdgePair ProjectedEdgePairing)

/-- The same retained selected second split reads both original physical words without another selector. -/
private theorem selected_words (retained : CyclicOuterRefinement positive interior)
    (cut : SewnPatch retained.mesh.faces) (same : cut = retained.sewRows.val)
    (pair : (first : {split : BoundarySplit cut.boundary // split.edge = sourceRadial interior ⟨0, positive⟩}) ×
      {second : BoundarySplit first.val.rest // second.edge = (sourceRadial interior ⟨0, positive⟩).reverse})
    (pair_eq : pair = retained.closingPair cut same) :
    pair.2.val.after = refinedOuterBoundary positive interior ∧
      pair.2.val.before = retainedInnerBoundary positive interior := by
  cases pair_eq
  exact retained.closingPair_words cut same

/-- Retain the same cut's two lifted closing occurrences, original projected pairing and two actual physical paths.

The original boundary projection lifts each already selected global split
once. The two actual cut edges remain separate, project to opposite
original radials, and form the sole pair in the original pairing owner.
The original Split retains those same actual lifted pieces; no edge lookup,
pairing scan, row preparation, sewing run or vertex quotient is performed.
-/
public def closingCut (retained : CyclicOuterRefinement positive interior) (large : 3 ≤ count)
    (cut : SewnPatch retained.mesh.faces) (same : cut = retained.sewRows.val)
    (pair : (first : {split : BoundarySplit cut.boundary // split.edge = sourceRadial interior ⟨0, positive⟩}) ×
      {second : BoundarySplit first.val.rest // second.edge = (sourceRadial interior ⟨0, positive⟩).reverse})
    (pair_eq : pair = retained.closingPair cut same) :
    (pairing : ProjectedEdgePairing cut.cut.vertexLabels cut.cut.boundary) ×
      (actual : {edgePair : ProjectedEdgePair cut.cut.vertexLabels //
        pairing.pairs = [edgePair] ∧
          VertexSewing.OrientedEdge.map cut.cut.vertexLabels edgePair.first = sourceRadial interior ⟨0, positive⟩ ∧
          VertexSewing.OrientedEdge.map cut.cut.vertexLabels edgePair.second =
            (sourceRadial interior ⟨0, positive⟩).reverse ∧ edgePair.first ≠ edgePair.second}) ×
        {paths : PairedBoundary.Split pairing actual.val //
          paths.2.2.val.before.map (VertexSewing.OrientedEdge.map cut.cut.vertexLabels) = pair.2.val.before ∧
          paths.2.2.val.after.map (VertexSewing.OrientedEdge.map cut.cut.vertexLabels) = pair.2.val.after ∧
          pairing.boundary.map (VertexSewing.OrientedEdge.map cut.cut.vertexLabels) = pair.2.val.rest} := by
  let labels := cut.cut.vertexLabels
  let first := SewingProjection.BoundarySplit.lift labels pair.1.val cut.cut.boundary cut.cut.boundary_eq
  let remaining := first.split.rest
  let second := SewingProjection.BoundarySplit.lift labels pair.2.val remaining first.rest_eq
  have globalOpposite : pair.2.val.edge = pair.1.val.edge.reverse :=
    pair.2.property.trans (congrArg Stokes.OrientedEdge.reverse pair.1.property).symm
  have opposite : VertexSewing.OrientedEdge.map labels second.split.edge =
      (VertexSewing.OrientedEdge.map labels first.split.edge).reverse :=
    second.edge_eq.trans (globalOpposite.trans (congrArg Stokes.OrientedEdge.reverse first.edge_eq).symm)
  have residual : second.split.rest.map (VertexSewing.OrientedEdge.map labels) =
      refinedOuterBoundary positive interior ++ retainedInnerBoundary positive interior :=
    second.rest_eq.trans (selected_rest retained cut same pair pair_eq)
  have noReverse : ∀ left ∈ second.split.rest, ∀ right ∈ second.split.rest,
      VertexSewing.OrientedEdge.map labels right ≠ (VertexSewing.OrientedEdge.map labels left).reverse := by
    intro left leftMember right rightMember equal
    have leftGlobal := Eq.mp (congrArg (fun edges => VertexSewing.OrientedEdge.map labels left ∈ edges) residual)
      (Map.mem_map_of_mem leftMember)
    have rightGlobal := Eq.mp (congrArg (fun edges => VertexSewing.OrientedEdge.map labels right ∈ edges) residual)
      (Map.mem_map_of_mem rightMember)
    exact physical_reverse_absent large (VertexSewing.OrientedEdge.map labels left) leftGlobal
      (Eq.mp (congrArg (fun edge => edge ∈
        refinedOuterBoundary positive interior ++ retainedInnerBoundary positive interior) equal) rightGlobal)
  have words := selected_words retained cut same pair pair_eq
  have beforeLength : second.split.before.length = count :=
    ((Map.length_map (VertexSewing.OrientedEdge.map labels) second.split.before).symm.trans
      (congrArg List.length second.before_eq)).trans
        ((congrArg List.length words.2).trans (OfFn.Basic.length_ofFn
          (function := fun index : Fin count =>
            (⟨retainVertex interior (innerIndex index),
              retainVertex interior (innerIndex (Successor.cyclicSuccessor positive index))⟩ :
                Stokes.OrientedEdge (refinedVertexCount count interior)))))
  have afterLength : second.split.after.length = count * (interior + 1) :=
    ((Map.length_map (VertexSewing.OrientedEdge.map labels) second.split.after).symm.trans
      (congrArg List.length second.after_eq)).trans
        ((congrArg List.length words.1).trans (refinedOuterBoundary_length positive interior))
  have atLeast : count ≤ count * (interior + 1) :=
    (Nat.mul_one count).symm.trans_le (Nat.mul_le_mul_left count (Nat.succ_le_succ (Nat.zero_le interior)))
  have beforePositive : 0 < second.split.before.length := positive.trans_eq beforeLength.symm
  have afterPositive : 0 < second.split.after.length := (positive.trans_le atLeast).trans_eq afterLength.symm
  let prepared := PairedBoundary.ofSplits labels first.split remaining rfl second.split opposite noReverse
    cut.cut.closed beforePositive afterPositive
  have actualEdges := PairedBoundary.ofSplits_edges labels first.split remaining rfl second.split opposite noReverse
    cut.cut.closed beforePositive afterPositive
  have firstProjection : VertexSewing.OrientedEdge.map labels prepared.2.1.val.first =
      sourceRadial interior ⟨0, positive⟩ :=
    (congrArg (VertexSewing.OrientedEdge.map labels) actualEdges.1).trans (first.edge_eq.trans pair.1.property)
  have secondProjection : VertexSewing.OrientedEdge.map labels prepared.2.1.val.second =
      (sourceRadial interior ⟨0, positive⟩).reverse :=
    (congrArg (VertexSewing.OrientedEdge.map labels) actualEdges.2).trans (second.edge_eq.trans pair.2.property)
  have distinct : prepared.2.1.val.first ≠ prepared.2.1.val.second := by
    intro equal
    exact source_ne_reverse ⟨0, positive⟩
      (firstProjection.symm.trans ((congrArg (VertexSewing.OrientedEdge.map labels) equal).trans secondProjection))
  have actualWords := PairedBoundary.ofSplits_words labels first.split remaining rfl second.split opposite noReverse
    cut.cut.closed beforePositive afterPositive
  have boundary := PairedBoundary.ofSplits_boundary labels first.split remaining rfl second.split opposite noReverse
    cut.cut.closed beforePositive afterPositive
  exact ⟨prepared.1,
    ⟨prepared.2.1.val, prepared.2.1.property, firstProjection, secondProjection, distinct⟩,
    prepared.2.2,
    (congrArg (List.map (VertexSewing.OrientedEdge.map labels)) actualWords.1).trans second.before_eq,
    (congrArg (List.map (VertexSewing.OrientedEdge.map labels)) actualWords.2).trans second.after_eq,
    (congrArg (List.map (VertexSewing.OrientedEdge.map labels)) boundary).trans second.rest_eq⟩

/-- The same original selected closing pair and projected cut residual have precisely the active vertex fibres.

All supplied values are the original pairing and Split returned by
closingCut. Their residual projection is its retained scalar readback.
Original physical-source uniqueness and the same cut assembly discharge
the complete active-fibre contract without constructing a face walk.
-/
public theorem vertexJoin_iff (retained : CyclicOuterRefinement positive interior)
    (cut : SewnPatch retained.mesh.faces) (same : cut = retained.sewRows.val)
    (pair : (first : {split : BoundarySplit cut.boundary // split.edge = sourceRadial interior ⟨0, positive⟩}) ×
      {second : BoundarySplit first.val.rest // second.edge = (sourceRadial interior ⟨0, positive⟩).reverse})
    (pair_eq : pair = retained.closingPair cut same)
    (pairing : ProjectedEdgePairing cut.cut.vertexLabels cut.cut.boundary)
    (actual : ProjectedEdgePair cut.cut.vertexLabels) (single : pairing.pairs = [actual])
    (paths : PairedBoundary.Split pairing actual)
    (residual : pairing.boundary.map (VertexSewing.OrientedEdge.map cut.cut.vertexLabels) = pair.2.val.rest)
    {first last : Fin cut.cut.count}
    (firstActive : VertexGluing.CutPatch.ActiveVertex cut.cut first)
    (lastActive : VertexGluing.CutPatch.ActiveVertex cut.cut last) :
    VertexGluing.PairVertexJoin pairing.pairs first last ↔
      cut.cut.vertexLabels first = cut.cut.vertexLabels last := by
  have physical : pairing.boundary.map (VertexSewing.OrientedEdge.map cut.cut.vertexLabels) =
      refinedOuterBoundary positive interior ++ retainedInnerBoundary positive interior :=
    residual.trans (selected_rest retained cut same pair pair_eq)
  have unique : ((pairing.boundary.map (VertexSewing.OrientedEdge.map cut.cut.vertexLabels)).map
      Stokes.OrientedEdge.start).Nodup :=
    Eq.mpr (congrArg (fun edges => (edges.map Stokes.OrientedEdge.start).Nodup) physical)
      (physical_sources_unique (positive := positive) (interior := interior))
  exact VertexGluing.CutPatch.vertexJoin_iff_of_split cut.cut cut.assembly pairing actual single paths unique
    firstActive lastActive

end Purelib.Topology.Mesh.IndexedQuadrilaterals.CyclicOuterRefinement
