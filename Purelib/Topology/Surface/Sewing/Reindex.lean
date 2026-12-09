module

public import Purelib.Topology.Surface.Sewing.SewingTree
public import Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts
import Purelib.Topology.Surface.Sewing.SewnPrimitiveBoundary
import Purelib.Data.List.Map

/-!
# Reindexing retained sewn patches

A pointwise reading of a second face bank transports the original face
indices and checked sewing history. The materialized cut vertices, triangles,
boundary and seam occurrences remain the same retained data.
-/

public section

namespace Purelib.Topology.Surface

open Purelib.Data.List
open Purelib.Topology.Polygon
open Sewing.PolygonSewing
open Sewing.VertexSewing

namespace Cut.Patch.CutPatch

open Sewing.SewnPrimitiveContacts
open Sewing.SewnPrimitiveBoundary (boundaryOwner)

variable {vertexCount sourceCount targetCount : Nat}
  {faces : Fin sourceCount → Stokes.OrientedTriangle vertexCount}
  {indices : List (Fin sourceCount)} {boundary : List (Stokes.OrientedEdge vertexCount)}

/-- Reading mapped face indices recovers their original ordered face list. -/
theorem mapped_faces (target : Fin targetCount → Stokes.OrientedTriangle vertexCount)
    (indexMap : Fin sourceCount → Fin targetCount) (reading : ∀ index, target (indexMap index) = faces index) :
    (indices : List (Fin sourceCount)) → (indices.map indexMap).map target = indices.map faces
  | [] => rfl
  | index :: indices =>
      congrArg₂ List.cons (reading index) (mapped_faces target indexMap reading indices)

/-- Reindex the original face occurrences without changing the materialized cut realization.

Only the selected face-index list changes. Every retained cut vertex, triangle,
boundary occurrence and seam is copied directly from the original patch.
-/
@[expose] def reindex (patch : CutPatch faces indices boundary)
    (target : Fin targetCount → Stokes.OrientedTriangle vertexCount)
    (indexMap : Fin sourceCount → Fin targetCount) (reading : ∀ index, target (indexMap index) = faces index) :
    CutPatch target (indices.map indexMap) boundary :=
  { count := patch.count
    vertexLabels := patch.vertexLabels
    triangles := patch.triangles
    boundary := patch.boundary
    seams := patch.seams
    anchor := patch.anchor
    laws := by
      exact
        { triangles_eq := patch.triangles_eq.trans (mapped_faces target indexMap reading indices).symm
          boundary_eq := patch.boundary_eq
          incidence := patch.incidence
          closed := patch.closed
          nonloop := patch.nonloop
          simple := patch.simple } }

/-- Reindexing retains the original number of cut-vertex slots. -/
theorem reindex_count (patch : CutPatch faces indices boundary)
    (target : Fin targetCount → Stokes.OrientedTriangle vertexCount)
    (indexMap : Fin sourceCount → Fin targetCount) (reading : ∀ index, target (indexMap index) = faces index) :
    (patch.reindex target indexMap reading).count = patch.count := rfl

/-- Reindexing retains the original cut-vertex labels. -/
theorem reindex_vertexLabels (patch : CutPatch faces indices boundary)
    (target : Fin targetCount → Stokes.OrientedTriangle vertexCount)
    (indexMap : Fin sourceCount → Fin targetCount) (reading : ∀ index, target (indexMap index) = faces index) :
    (patch.reindex target indexMap reading).vertexLabels = patch.vertexLabels := rfl

/-- Reindexing retains the original ordered triangles on the cut vertices. -/
theorem reindex_triangles (patch : CutPatch faces indices boundary)
    (target : Fin targetCount → Stokes.OrientedTriangle vertexCount)
    (indexMap : Fin sourceCount → Fin targetCount) (reading : ∀ index, target (indexMap index) = faces index) :
    (patch.reindex target indexMap reading).triangles = patch.triangles := rfl

/-- Reindexing retains the original boundary on the cut vertices. -/
theorem reindex_boundary (patch : CutPatch faces indices boundary)
    (target : Fin targetCount → Stokes.OrientedTriangle vertexCount)
    (indexMap : Fin sourceCount → Fin targetCount) (reading : ∀ index, target (indexMap index) = faces index) :
    (patch.reindex target indexMap reading).boundary = patch.boundary := rfl

/-- Reindexing retains the original seams on the cut vertices. -/
theorem reindex_seams (patch : CutPatch faces indices boundary)
    (target : Fin targetCount → Stokes.OrientedTriangle vertexCount)
    (indexMap : Fin sourceCount → Fin targetCount) (reading : ∀ index, target (indexMap index) = faces index) :
    (patch.reindex target indexMap reading).seams = patch.seams := rfl

/-- Transport the same cached seam lifts to the reindexed cut-patch owners.

The original boundary splits and both retained cut occurrences are unchanged;
this transport performs no occurrence lookup.
-/
private def Seam.reindex {firstIndices secondIndices : List (Fin sourceCount)}
    {firstBoundary secondBoundary : List (Stokes.OrientedEdge vertexCount)}
    {first : CutPatch faces firstIndices firstBoundary} {second : CutPatch faces secondIndices secondBoundary}
    {firstBase : PolygonStokes.BoundarySplit firstBoundary}
    {secondBase : PolygonStokes.BoundarySplit secondBoundary} (seam : Seam first second firstBase secondBase)
    (target : Fin targetCount → Stokes.OrientedTriangle vertexCount)
    (indexMap : Fin sourceCount → Fin targetCount) (reading : ∀ index, target (indexMap index) = faces index) :
    Seam (first.reindex target indexMap reading) (second.reindex target indexMap reading) firstBase secondBase :=
  ⟨seam.firstLift, seam.secondLift⟩

/-- Equal retained data identify cut patches with the same original face and boundary indices. -/
private theorem eq_of_data {first last : CutPatch faces indices boundary}
    (count : first.count = last.count) (labels : HEq first.vertexLabels last.vertexLabels)
    (triangles : HEq first.triangles last.triangles) (boundary : HEq first.boundary last.boundary)
    (seams : HEq first.seams last.seams) (anchor : HEq first.anchor last.anchor) : first = last := by
  cases first
  cases last
  cases count
  cases labels
  cases triangles
  cases boundary
  cases seams
  cases anchor
  rfl

/-- Transport a checked assembly through exact indices and the same retained cut data. -/
def Assembly.of_data {firstIndices lastIndices : List (Fin sourceCount)}
    {firstBoundary lastBoundary : List (Stokes.OrientedEdge vertexCount)}
    {first : CutPatch faces firstIndices firstBoundary} {last : CutPatch faces lastIndices lastBoundary}
    (indices : firstIndices = lastIndices) (boundary : firstBoundary = lastBoundary)
    (count : first.count = last.count) (labels : HEq first.vertexLabels last.vertexLabels)
    (triangles : HEq first.triangles last.triangles) (cutBoundary : HEq first.boundary last.boundary)
    (seams : HEq first.seams last.seams) (anchor : HEq first.anchor last.anchor)
    (assembly : Assembly faces first) : Assembly faces last := by
  cases indices
  cases boundary
  exact Eq.mp (congrArg (Assembly faces) (eq_of_data count labels triangles cutBoundary seams anchor)) assembly

/-- Reindex the checked assembly while retaining each original selected seam.

Structural recursion follows the existing assembly. Its triangle labels are
read in the target bank, and every join keeps the same two boundary splits
and cached cut occurrences rather than replaying the sewing procedure.
-/
def Assembly.reindex (target : Fin targetCount → Stokes.OrientedTriangle vertexCount)
    (indexMap : Fin sourceCount → Fin targetCount) (reading : ∀ index, target (indexMap index) = faces index) :
    {indices : List (Fin sourceCount)} → {boundary : List (Stokes.OrientedEdge vertexCount)} →
    {patch : CutPatch faces indices boundary} → (assembly : Assembly faces patch) →
      Assembly target (patch.reindex target indexMap reading)
  | _, _, _, .triangle index =>
      Assembly.of_data (faces := target)
        (first := CutPatch.triangle target (indexMap index))
        (last := (CutPatch.triangle faces index).reindex target indexMap reading)
        rfl (congrArg Stokes.OrientedTriangle.boundary (reading index)) rfl
        (heq_of_eq (congrArg (fun triangle : Stokes.OrientedTriangle vertexCount =>
          Data.Vector.cons triangle.first (Data.Vector.cons triangle.second
            (Data.Vector.cons triangle.third Data.Vector.nil))) (reading index)))
        (HEq.refl _) (HEq.refl _) (HEq.refl _) (HEq.refl _) (.triangle (indexMap index))
  | _, _, _, @Assembly.sew _ _ _ firstIndices secondIndices _ _ first second left right
      firstBase secondBase opposite seam =>
      Assembly.of_data (faces := target)
        (first := (first.reindex target indexMap reading).sew (second.reindex target indexMap reading)
          firstBase secondBase opposite (seam.reindex target indexMap reading))
        (last := (first.sew second firstBase secondBase opposite seam).reindex target indexMap reading)
        (Map.map_append indexMap firstIndices secondIndices).symm rfl rfl
        (HEq.refl _) (HEq.refl _) (HEq.refl _) (HEq.refl _) (HEq.refl _)
        (.sew (left.reindex target indexMap reading) (right.reindex target indexMap reading)
          firstBase secondBase opposite (seam.reindex target indexMap reading))

/-- Transporting a checked assembly along equal retained data preserves its exact ordered contact list. -/
theorem Assembly.sourceContacts_of_data {firstIndices lastIndices : List (Fin sourceCount)}
    {firstBoundary lastBoundary : List (Stokes.OrientedEdge vertexCount)}
    {first : CutPatch faces firstIndices firstBoundary} {last : CutPatch faces lastIndices lastBoundary}
    (indices : firstIndices = lastIndices) (boundary : firstBoundary = lastBoundary)
    (count : first.count = last.count) (labels : HEq first.vertexLabels last.vertexLabels)
    (triangles : HEq first.triangles last.triangles) (cutBoundary : HEq first.boundary last.boundary)
    (seams : HEq first.seams last.seams) (anchor : HEq first.anchor last.anchor)
    (assembly : Assembly faces first) :
    sourceContacts (Assembly.of_data indices boundary count labels triangles cutBoundary seams anchor assembly) =
      sourceContacts assembly := by
  cases indices
  cases boundary
  change sourceContacts (Eq.mp (congrArg (Assembly faces)
    (eq_of_data count labels triangles cutBoundary seams anchor)) assembly) = _
  generalize eq_of_data count labels triangles cutBoundary seams anchor = equal
  cases equal
  rfl

/-- Reindexing the unchanged local edge owner maps only its original face position. -/
private theorem sourceEdge_reindex (patch : CutPatch faces indices boundary)
    (target : Fin targetCount → Stokes.OrientedTriangle vertexCount)
    (indexMap : Fin sourceCount → Fin targetCount) (reading : ∀ index, target (indexMap index) = faces index)
    {edge : Stokes.OrientedEdge patch.count}
    (owner : Sewing.SewnPrimitiveBoundary.TriangleEdgeOwner patch.triangles edge) :
    TriangleEdgeOwner.sourceEdge (patch := patch.reindex target indexMap reading) owner =
      ⟨indexMap (TriangleEdgeOwner.sourceEdge (patch := patch) owner).source, owner.first, owner.last⟩ := by
  have bound : owner.position.val < indices.length := owner.position.isLt.trans_eq patch.triangles_length
  have mappedBound : owner.position.val < (indices.map indexMap).length :=
    owner.position.isLt.trans_eq (patch.reindex target indexMap reading).triangles_length
  exact congrArg (fun face => SourceEdge.mk face owner.first owner.last)
    (Map.getElem_map indexMap indices owner.position.val bound mappedBound)

/-- The original assembly contact list keeps its order and corner pairs under a map of its face indices. -/
theorem Assembly.sourceContact_pairs_reindex (assembly : Assembly faces patch)
    (target : Fin targetCount → Stokes.OrientedTriangle vertexCount)
    (indexMap : Fin sourceCount → Fin targetCount) (reading : ∀ index, target (indexMap index) = faces index) :
    (sourceContacts (assembly.reindex target indexMap reading)).map (fun contact => (contact.left, contact.right)) =
      (sourceContacts assembly).map (fun contact =>
        ((⟨indexMap contact.left.source, contact.left.first, contact.left.last⟩ : SourceEdge targetCount),
          (⟨indexMap contact.right.source, contact.right.first, contact.right.last⟩ : SourceEdge targetCount))) := by
  induction assembly with
  | triangle index =>
      rw [Assembly.reindex]
      erw [Assembly.sourceContacts_of_data]
      rfl
  | @sew firstIndices secondIndices firstBoundary secondBoundary first second left right
      firstBase secondBase opposite seam ihLeft ihRight =>
      rw [Assembly.reindex]
      erw [Assembly.sourceContacts_of_data]
      change (SourceContact.ofSeam (seam.reindex target indexMap reading) opposite :: _).map _ =
        (SourceContact.ofSeam seam opposite :: _).map _
      rw [List.map_cons, List.map_cons, Map.map_append, Map.map_append, ihLeft, ihRight]
      let leftOwner := boundaryOwner first seam.firstLift.split.edge seam.firstLift.split.edge_mem
      let rightOwner := boundaryOwner second seam.secondLift.split.edge seam.secondLift.split.edge_mem
      apply congrArg (fun head => head :: _)
      apply Prod.ext
      · dsimp only [SourceContact.ofSeam, Prod.fst, Prod.snd, Seam.reindex, boundaryOwner]
        exact sourceEdge_reindex first target indexMap reading leftOwner
      · dsimp only [SourceContact.ofSeam, Prod.fst, Prod.snd, Seam.reindex, boundaryOwner]
        exact sourceEdge_reindex second target indexMap reading rightOwner

end Cut.Patch.CutPatch

namespace Sewing.SewingTree

/-- Transport the original schedule through a map of its bounded face indices.

Every join retains its two requested boundary positions and ordered child
schedules. Only the labels stored at the original leaves change.
-/
def reindex {sourceCount targetCount : Nat} (indexMap : Fin sourceCount → Fin targetCount) :
    SewingTree sourceCount → SewingTree targetCount
  | .leaf index => .leaf (indexMap index)
  | .join first second firstPosition secondPosition =>
      .join (first.reindex indexMap) (second.reindex indexMap) firstPosition secondPosition

/-- The reindexed schedule retains exactly the mapped original leaf occurrences. -/
theorem reindex_leaves {sourceCount targetCount : Nat} (indexMap : Fin sourceCount → Fin targetCount) :
    (tree : SewingTree sourceCount) → (tree.reindex indexMap).leaves = tree.leaves.map indexMap
  | .leaf _ => rfl
  | .join first second _ _ =>
      (congrArg₂ List.append (first.reindex_leaves indexMap) (second.reindex_leaves indexMap)).trans
        (Map.map_append indexMap first.leaves second.leaves).symm

namespace SewingHistory

/-- Reindex the original checked history while preserving its boundary and seams.

Each original leaf uses its pointwise target-face reading. The original joins
retain their exact boundary splits, requested positions and opposite-edge proof.
-/
theorem reindex {vertexCount sourceCount targetCount : Nat}
    {faces : Fin sourceCount → Stokes.OrientedTriangle vertexCount}
    (target : Fin targetCount → Stokes.OrientedTriangle vertexCount)
    (indexMap : Fin sourceCount → Fin targetCount) (reading : ∀ index, target (indexMap index) = faces index)
    {tree : SewingTree sourceCount} {boundary seams : List (Stokes.OrientedEdge vertexCount)}
    (history : SewingHistory faces tree boundary seams) :
    SewingHistory target (tree.reindex indexMap) boundary seams := by
  induction history with
  | leaf index =>
      exact Eq.mp (congrArg (fun triangle : Stokes.OrientedTriangle vertexCount =>
        SewingHistory target (.leaf (indexMap index)) triangle.boundary []) (reading index)) (.leaf (indexMap index))
  | join first second firstSplit secondSplit opposite firstRetained secondRetained =>
      exact .join firstRetained secondRetained firstSplit secondSplit opposite

end SewingHistory

namespace SewnPatch

variable {vertexCount sourceCount targetCount : Nat}
  {faces : Fin sourceCount → Stokes.OrientedTriangle vertexCount}

/-- Reindex the same already-sewn patch in a second original face bank.

The target bank reads every mapped original face exactly. The face-index cache
and tree leaves are mapped in place; the boundary, seam list, cut realization
and selected sewing history retain their original data and order.
-/
@[expose] def reindex (patch : SewnPatch faces) (target : Fin targetCount → Stokes.OrientedTriangle vertexCount)
    (indexMap : Fin sourceCount → Fin targetCount) (reading : ∀ index, target (indexMap index) = faces index) :
    SewnPatch target :=
  { tree := patch.tree.reindex indexMap
    faceIndices := patch.faceIndices.map indexMap
    faceIndices_eq := (congrArg (List.map indexMap) patch.faceIndices_eq).trans
      (patch.tree.reindex_leaves indexMap).symm
    boundary := patch.boundary
    seams := patch.seams
    history := patch.history.reindex target indexMap reading
    anchor := patch.anchor
    closed := patch.closed
    cut := patch.cut.reindex target indexMap reading
    assembly := patch.assembly.reindex target indexMap reading }

/-- Reindexing maps the original cached face occurrences in their retained order. -/
theorem reindex_faceIndices (patch : SewnPatch faces)
    (target : Fin targetCount → Stokes.OrientedTriangle vertexCount)
    (indexMap : Fin sourceCount → Fin targetCount) (reading : ∀ index, target (indexMap index) = faces index) :
    (patch.reindex target indexMap reading).faceIndices = patch.faceIndices.map indexMap := rfl

/-- Reindexing retains the original schedule with only its bounded leaf labels mapped. -/
theorem reindex_tree (patch : SewnPatch faces)
    (target : Fin targetCount → Stokes.OrientedTriangle vertexCount)
    (indexMap : Fin sourceCount → Fin targetCount) (reading : ∀ index, target (indexMap index) = faces index) :
    (patch.reindex target indexMap reading).tree = patch.tree.reindex indexMap := rfl

/-- Reindexing leaves the retained original surface boundary unchanged. -/
theorem reindex_boundary (patch : SewnPatch faces)
    (target : Fin targetCount → Stokes.OrientedTriangle vertexCount)
    (indexMap : Fin sourceCount → Fin targetCount) (reading : ∀ index, target (indexMap index) = faces index) :
    (patch.reindex target indexMap reading).boundary = patch.boundary := rfl

/-- Reindexing leaves the retained original surface seams unchanged. -/
theorem reindex_seams (patch : SewnPatch faces)
    (target : Fin targetCount → Stokes.OrientedTriangle vertexCount)
    (indexMap : Fin sourceCount → Fin targetCount) (reading : ∀ index, target (indexMap index) = faces index) :
    (patch.reindex target indexMap reading).seams = patch.seams := rfl

/-- Reindexing keeps the same original surface anchor. -/
theorem reindex_anchor (patch : SewnPatch faces)
    (target : Fin targetCount → Stokes.OrientedTriangle vertexCount)
    (indexMap : Fin sourceCount → Fin targetCount) (reading : ∀ index, target (indexMap index) = faces index) :
    (patch.reindex target indexMap reading).anchor = patch.anchor := rfl

/-- Reindexing keeps the original materialized cut patch under the same face-index transport. -/
theorem reindex_cut (patch : SewnPatch faces)
    (target : Fin targetCount → Stokes.OrientedTriangle vertexCount)
    (indexMap : Fin sourceCount → Fin targetCount) (reading : ∀ index, target (indexMap index) = faces index) :
    (patch.reindex target indexMap reading).cut = patch.cut.reindex target indexMap reading := rfl

end SewnPatch

end Sewing.SewingTree

end Purelib.Topology.Surface
