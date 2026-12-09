module

import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Curves.Superelliptic.Branches.Grid
public import Purelib.Curves.Superelliptic.Branches.Holes
public import Purelib.Polynomial.Geometry.Grid.FramedClearGrid.BoundaryCells
public import Purelib.Curves.Superelliptic.Branches.MeshBoundary
import Purelib.Curves.Superelliptic.Branches.Mesh.Occurrences
import Purelib.Curves.Superelliptic.Branches.Mesh.Sides
import Purelib.Curves.Superelliptic.Branches.Mesh
import Purelib.Polynomial.Geometry.Grid.CellBoundary.Sides
import Purelib.Polynomial.Geometry.Grid.ClearGrid
import Purelib.Polynomial.Geometry.Grid.AxisNeighbors
import Purelib.Data.Vector.Dependent
import Purelib.Geometry.Rectangle.Partition.PreparedBoxBoundary.Walk
import Purelib.Geometry.Rational.Box.Separation
import Purelib.Geometry.Rational.Box.Boundary
import Purelib.Geometry.Rational.Affine
import Purelib.Data.Rat.Fraction
import Purelib.Topology.Polygon.Stokes.EdgeReordering
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.OfFn.Nodup
import Purelib.Data.List.Nodup
import Purelib.Data.List.Pairwise
import Purelib.Data.List.Map
import Purelib.Data.List.Filter
import Purelib.Data.List.Flatten
import Purelib.Data.List.Membership
import Purelib.Data.List.Permutation
import Purelib.Data.List.Search
import Purelib.Data.Gaussian.Components.Basic
import Purelib.Curves.Superelliptic.Branches.Punctures.Location
import Purelib.Curves.Superelliptic.Branches.Mesh.Sewing
import Purelib.Polynomial.Geometry.Grid.Walks.Refinement
import Purelib.Polynomial.Geometry.Grid.FramedClearGrid

/-! The same ordinary incidence boundary partitions into the complete
retained hole occurrence-by-sheet words and its frame-targeted positions.
Exact original occurrence and sheet identities preserve multiplicity;
frame positions keep their original residual-spine order. -/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.List
open Purelib.Polynomial
open Purelib.Geometry.Rational
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rectangle.Partition
open Purelib.Riemann.Meshes.GridLiftedDualSteps (GridSide)
open Purelib.Topology.Polygon

variable {chosenDepth : Nat} {sheets : Nat}
  {DegreeShape : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors

variable {faces : PuncturedFaces bank} {degree : Nat.Positive.RootDegree}
  {frames : RootIsolation.Power.Grid.FrameBank bank.grid degree}
  {edges : RootIsolation.Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : Refinement cells chosenDepth} {exteriors : Exteriors refined}
  {sewing : exteriors.Sewing} {vertices : VertexBank refined} {identified : sewing.Vertices vertices}
  {meshes : identified.Meshes}

namespace HoleBoundary

variable {holeNeighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}

/-- Equal mapped inward lifts identify their original bounded hole position and source sheet.

The original signed occurrence identifies its coordinate key, whose same
retained hole word has distinct positions. Source-sheet injectivity then
retains the original label at that exact position.
-/
theorem occurrenceEdge_eq_iff (boundary : exteriors.HoleBoundary holeNeighbors hole)
    (identified : sewing.Vertices vertices) (first last : Fin boundary.keys.length)
    (firstSheet lastSheet : Fin degree.value) :
    identified.occurrenceEdge (boundary.occurrence first) firstSheet =
      identified.occurrenceEdge (boundary.occurrence last) lastSheet ↔
        first = last ∧ firstSheet = lastSheet := by
  constructor
  · intro same
    have equal := (identified.occurrenceEdge_eq_iff _ _ firstSheet lastSheet).mp same
    have keys := (boundary.key_eq first).symm.trans
      ((congrArg Occurrence.key equal.1).trans (boundary.key_eq last))
    exact ⟨Fin.ext (Nodup.getElem_index_injective boundary.keys_nodup first.isLt last.isLt keys), equal.2⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Enumerate each retained inward hole occurrence at each original source sheet, in that order.

The stored signed occurrence and the supplied common-bank identification
remain the actual parents of every edge. Each bounded position reads its
occurrence once before constructing the edges at all original sheets.
-/
@[expose] def indexedEdges (boundary : exteriors.HoleBoundary holeNeighbors hole)
    (identified : sewing.Vertices vertices) : List (Stokes.OrientedEdge vertices.count) :=
  (List.ofFn fun position : Fin boundary.keys.length =>
    let occurrence := boundary.occurrence position
    List.ofFn fun sheet : Fin degree.value => identified.occurrenceEdge occurrence sheet).flatten

/-- Membership in the complete retained inward lift word keeps its original bounded position and source sheet. -/
theorem mem_indexedEdges (boundary : exteriors.HoleBoundary holeNeighbors hole)
    (identified : sewing.Vertices vertices) (edge : Stokes.OrientedEdge vertices.count) :
    edge ∈ boundary.indexedEdges identified ↔
      ∃ position : Fin boundary.keys.length, ∃ sheet : Fin degree.value,
        identified.occurrenceEdge (boundary.occurrence position) sheet = edge := by
  constructor
  · intro member
    change edge ∈ (List.ofFn fun position : Fin boundary.keys.length =>
      List.ofFn fun sheet : Fin degree.value =>
        identified.occurrenceEdge (boundary.occurrence position) sheet).flatten at member
    have flattened := Flatten.flatten_eq_flatMap
      (List.ofFn fun position : Fin boundary.keys.length =>
        List.ofFn fun sheet : Fin degree.value => identified.occurrenceEdge (boundary.occurrence position) sheet)
    rcases Flatten.mem_flatMap.mp (flattened ▸ member) with ⟨block, blockMember, edgeMember⟩
    rcases OfFn.Basic.mem_ofFn.mp blockMember with ⟨position, same⟩
    cases same
    rcases OfFn.Basic.mem_ofFn.mp edgeMember with ⟨sheet, same⟩
    exact ⟨position, sheet, same⟩
  · rintro ⟨position, sheet, same⟩
    exact mem_flatten_of_mem (OfFn.Basic.mem_ofFn.mpr ⟨position, rfl⟩)
      (OfFn.Basic.mem_ofFn.mpr ⟨sheet, same⟩)

/-- Every original inward position and source sheet occurs exactly once in the complete retained lift word. -/
theorem indexedEdges_nodup (boundary : exteriors.HoleBoundary holeNeighbors hole)
    (identified : sewing.Vertices vertices) : (boundary.indexedEdges identified).Nodup := by
  apply OfFn.Nodup.nodup_flatten_ofFn
  · intro position
    apply OfFn.Nodup.nodup_ofFn_of_injective
    intro first last same
    exact ((boundary.occurrenceEdge_eq_iff identified position position first last).mp same).2
  · intro first last different edge firstMember other lastMember same
    rcases OfFn.Basic.mem_ofFn.mp firstMember with ⟨firstSheet, firstRead⟩
    rcases OfFn.Basic.mem_ofFn.mp lastMember with ⟨lastSheet, lastRead⟩
    have equal := (boundary.occurrenceEdge_eq_iff identified first last firstSheet lastSheet).mp
      (firstRead.trans (same.trans lastRead.symm))
    exact different equal.1

/-- Every member of the complete original inward lift word belongs to the same retained ordinary incidence boundary. -/
theorem indexedEdges_mem {assembly : Sewing.Vertices.Meshes.Incidence meshes}
    (boundary : exteriors.HoleBoundary holeNeighbors hole) (edge : Stokes.OrientedEdge vertices.count)
    (member : edge ∈ boundary.indexedEdges identified) : edge ∈ assembly.triangulation.boundary := by
  rcases (boundary.mem_indexedEdges identified edge).mp member with ⟨position, sheet, same⟩
  exact same ▸ boundary.edge_mem assembly position sheet

end HoleBoundary

namespace HoleBoundaries

variable {holeNeighbors : faces.HoleNeighborBank}

/-- Concatenate the same complete inward occurrence-by-sheet words in their original bounded hole order. -/
@[expose] def indexedEdges (boundaries : exteriors.HoleBoundaries holeNeighbors)
    (identified : sewing.Vertices vertices) : List (Stokes.OrientedEdge vertices.count) :=
  (List.ofFn fun hole : Fin faces.holes.length => (boundaries.get hole).indexedEdges identified).flatten

/-- The concatenated inward word retains the exact original hole, bounded occurrence and source sheet of each edge. -/
theorem mem_indexedEdges (boundaries : exteriors.HoleBoundaries holeNeighbors)
    (identified : sewing.Vertices vertices) (edge : Stokes.OrientedEdge vertices.count) :
    edge ∈ boundaries.indexedEdges identified ↔
      ∃ hole : Fin faces.holes.length, ∃ position : Fin (boundaries.get hole).keys.length,
        ∃ sheet : Fin degree.value,
          identified.occurrenceEdge ((boundaries.get hole).occurrence position) sheet = edge := by
  constructor
  · intro member
    change edge ∈ (List.ofFn fun hole : Fin faces.holes.length =>
      (boundaries.get hole).indexedEdges identified).flatten at member
    have flattened := Flatten.flatten_eq_flatMap
      (List.ofFn fun hole : Fin faces.holes.length => (boundaries.get hole).indexedEdges identified)
    rcases Flatten.mem_flatMap.mp (flattened ▸ member) with ⟨block, blockMember, edgeMember⟩
    rcases OfFn.Basic.mem_ofFn.mp blockMember with ⟨hole, same⟩
    cases same
    rcases ((boundaries.get hole).mem_indexedEdges identified edge).mp edgeMember with ⟨position, sheet, same⟩
    exact ⟨hole, position, sheet, same⟩
  · rintro ⟨hole, position, sheet, same⟩
    exact mem_flatten_of_mem (OfFn.Basic.mem_ofFn.mpr ⟨hole, rfl⟩)
      (((boundaries.get hole).mem_indexedEdges identified edge).mpr ⟨position, sheet, same⟩)

/-- Complete original inward words of distinct holes have no common directed indexed occurrence. -/
private theorem indexedEdges_disjoint (boundaries : exteriors.HoleBoundaries holeNeighbors)
    (identified : sewing.Vertices vertices) (first last : Fin faces.holes.length) (different : first ≠ last)
    (edge : Stokes.OrientedEdge vertices.count) (firstMember : edge ∈ (boundaries.get first).indexedEdges identified)
    (other : Stokes.OrientedEdge vertices.count) (lastMember : other ∈ (boundaries.get last).indexedEdges identified)
    (same : edge = other) : False := by
  rcases ((boundaries.get first).mem_indexedEdges identified edge).mp firstMember with
    ⟨firstPosition, firstSheet, firstRead⟩
  rcases ((boundaries.get last).mem_indexedEdges identified other).mp lastMember with
    ⟨lastPosition, lastSheet, lastRead⟩
  have keyEqual := (identified.occurrenceEdge_coordinates
    ((boundaries.get first).occurrence firstPosition) firstSheet).symm.trans
      ((congrArg (fun current : Stokes.OrientedEdge vertices.count =>
        (vertices.coordinate current.start, vertices.coordinate current.finish))
          (firstRead.trans (same.trans lastRead.symm))).trans
        (identified.occurrenceEdge_coordinates ((boundaries.get last).occurrence lastPosition) lastSheet))
  have separated : (faces.holes[first.val]'first.isLt).cell.box.InteriorSeparated
      (faces.holes[last.val]'last.isLt).cell.box := by
    rcases Nat.lt_trichotomy first.val last.val with before | equal | after
    · exact List.Pairwise.pairwise_getElem faces.holes_separated _ _ first.isLt last.isLt before
    · exact (different (Fin.ext equal)).elim
    · exact Geometry.Rational.Box.interiorSeparated_symm
        (List.Pairwise.pairwise_getElem faces.holes_separated _ _ last.isLt first.isLt after)
  exact GridSide.boundaryEdges_disjoint chosenDepth chosenDepth
    (faces.holes[first.val]'first.isLt).cell.box_proper (faces.holes[last.val]'last.isLt).cell.box_proper separated
    ((boundaries.get first).key_hole_member firstPosition)
    ((congrArg Prod.swap keyEqual).symm ▸ (boundaries.get last).key_hole_member lastPosition)

/-- Every original hole, inward occurrence and source sheet contributes one distinct member of the concatenated word. -/
theorem indexedEdges_nodup (boundaries : exteriors.HoleBoundaries holeNeighbors)
    (identified : sewing.Vertices vertices) : (boundaries.indexedEdges identified).Nodup := by
  apply OfFn.Nodup.nodup_flatten_ofFn
  · intro hole
    exact (boundaries.get hole).indexedEdges_nodup identified
  · exact boundaries.indexedEdges_disjoint identified

/-- Every member of the original concatenated inward word survives in the same retained incidence boundary. -/
theorem indexedEdges_mem {assembly : Sewing.Vertices.Meshes.Incidence meshes}
    (boundaries : exteriors.HoleBoundaries holeNeighbors) (edge : Stokes.OrientedEdge vertices.count)
    (member : edge ∈ boundaries.indexedEdges identified) : edge ∈ assembly.triangulation.boundary := by
  rcases (boundaries.mem_indexedEdges identified edge).mp member with ⟨hole, position, sheet, same⟩
  exact same ▸ (boundaries.get hole).edge_mem assembly position sheet

end HoleBoundaries

open Purelib.Polynomial.Geometry.Grid
open Purelib.Polynomial.Geometry.Grid.FramedClearGrid (AmbientFrame)
open Purelib.Data.Gaussian.Components.Basic (point)

namespace Sewing.Vertices.Meshes.Incidence.BoundaryPreparation

variable {assembly : Incidence meshes} {neighbors : faces.NeighborBank} {sides : sewing.Sides neighbors}

/-- Select exactly the same residual positions whose retained attachment targets the original ambient frame.

The complete bounded residual spine is filtered by its already saved
attachment sum. Original order, edge multiplicity and provenance are
retained; neither classification nor provenance lookup is repeated.
-/
@[expose] def framePositions (prepared : assembly.BoundaryPreparation sides) :
    List (Fin assembly.triangulation.boundary.length) :=
  (List.ofFn fun index : Fin assembly.triangulation.boundary.length => index).filter fun index =>
    match prepared.attachments.get index with
    | .inl _ => false
    | .inr _ => true

/-- Read the original residual edge at every same frame-targeted position, retaining their original order. -/
@[expose] def frameEdges (prepared : assembly.BoundaryPreparation sides) :
    List (Stokes.OrientedEdge vertices.count) :=
  prepared.framePositions.map fun index => assembly.triangulation.boundary[index.val]'index.isLt

/-- The retained frame word contains no pair of opposite original boundary occurrences.

Filtering keeps the original residual positions in their original order.
Their edge readings inherit the same ordinary incidence boundary's
pairwise exclusion of opposite edges.
-/
theorem frameEdges_noReversePair (prepared : assembly.BoundaryPreparation sides) :
    prepared.frameEdges.Pairwise (fun first last => first ≠ last.reverse) := by
  let read := fun index : Fin assembly.triangulation.boundary.length =>
    assembly.triangulation.boundary[index.val]'index.isLt
  have readback : (List.ofFn (fun index : Fin assembly.triangulation.boundary.length => index)).map read =
      assembly.triangulation.boundary :=
    (OfFn.Basic.map_ofFn
      (function := fun index : Fin assembly.triangulation.boundary.length => index)
      (transform := read)).trans (OfFn.Basic.ofFn_getElem assembly.triangulation.boundary)
  have original :
      ((List.ofFn (fun index : Fin assembly.triangulation.boundary.length => index)).map read).Pairwise
        (fun first last => first ≠ last.reverse) :=
    Eq.mpr (congrArg (fun edges : List (Stokes.OrientedEdge vertices.count) =>
      edges.Pairwise (fun first last => first ≠ last.reverse)) readback) assembly.boundary_noReversePair
  apply Pairwise.pairwise_map.mpr
  exact Filter.pairwise_filter _ (Pairwise.pairwise_map.mp original)

/-- A selected frame position is exactly a right branch of the same retained attachment sum. -/
private theorem mem_framePositions (prepared : assembly.BoundaryPreparation sides)
    (index : Fin assembly.triangulation.boundary.length) :
    index ∈ prepared.framePositions ↔
      (match prepared.attachments.get index with | .inl _ => false | .inr _ => true) = true := by
  constructor
  · intro member
    exact (Filter.mem_filter.mp member).2
  · intro selected
    exact Filter.mem_filter.mpr ⟨OfFn.Basic.mem_ofFn.mpr ⟨index, rfl⟩, selected⟩

/-- The selected ambient word reads only actual retained ordinary-boundary occurrences. -/
private theorem frameEdges_mem (prepared : assembly.BoundaryPreparation sides)
    (edge : Stokes.OrientedEdge vertices.count) (member : edge ∈ prepared.frameEdges) :
    edge ∈ assembly.triangulation.boundary := by
  rcases Map.mem_map.mp member with ⟨index, _, same⟩
  exact same ▸ List.getElem_mem index.isLt

/-- Reading frame-targeted residual positions does not repeat any original directed occurrence. -/
private theorem frameEdges_nodup (prepared : assembly.BoundaryPreparation sides) : prepared.frameEdges.Nodup := by
  apply Nodup.nodup_map_of_injective
  · intro first last same
    exact Fin.ext (Nodup.getElem_index_injective assembly.boundary_nodup first.isLt last.isLt same)
  · apply Filter.pairwise_filter
    exact OfFn.Nodup.nodup_ofFn_of_injective (fun _ _ same => same)

/-- The hole branch retains membership in the same indexed original hole perimeter. -/
private theorem hole_target_member {occurrence : exteriors.Occurrence}
    (classified : occurrence.Classification neighbors) (hole : Fin faces.holes.length)
    (target : classified.HoleTarget hole) :
    occurrence.key.swap ∈ PreparedBoxBoundary.boundaryEdges chosenDepth
      (faces.holes[hole.val]'hole.isLt).cell.box := by
  unfold Occurrence.Classification.HoleTarget at target
  generalize same : classified.neighbor = neighbor at target
  clear same
  cases neighbor with
  | mk geometry location =>
      cases geometry with
      | adjacent cell member matching =>
          cases location with
          | regular position equal => exact target.elim
          | hole position equal => exact target.2
      | exterior equal => exact target.elim

/-- The frame branch retains both original coordinate endpoints on the same ambient side. -/
private theorem frame_target_read {occurrence : exteriors.Occurrence}
    (classified : occurrence.Classification neighbors) (target : classified.FrameTarget) :
    classified.side.FrameEdge (bank.ambient)
      occurrence.key := by
  unfold Occurrence.Classification.FrameTarget at target
  generalize same : classified.neighbor = neighbor at target
  clear same
  cases neighbor with
  | mk geometry location =>
      cases geometry with
      | adjacent cell member matching => exact target.elim
      | exterior equal => exact target

/-- A saved frame-facing residual occurrence cannot be any same complete inward hole lift. -/
private theorem frame_ne_hole (prepared : assembly.BoundaryPreparation sides)
    (index : Fin assembly.triangulation.boundary.length)
    (frame : (sides.get (prepared.origins.get index).occurrenceIndex).FrameTarget)
    {holeNeighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}
    (boundary : exteriors.HoleBoundary holeNeighbors hole) (position : Fin boundary.keys.length)
    (sheet : Fin degree.value)
    (same : assembly.triangulation.boundary[index.val]'index.isLt =
      identified.occurrenceEdge (boundary.occurrence position) sheet) : False := by
  let origin := prepared.origins.get index
  let classified := sides.get origin.occurrenceIndex
  have keyEqual : origin.occurrence.key = (boundary.occurrence position).key :=
    origin.key_eq.trans ((congrArg (fun edge : Stokes.OrientedEdge vertices.count =>
      (vertices.coordinate edge.start, vertices.coordinate edge.finish)) same).trans
        (identified.occurrenceEdge_coordinates (boundary.occurrence position) sheet))
  have absent := classified.side.frame_reverse_absent chosenDepth chosenDepth
    (faces.regularAt origin.occurrence.face).cell.box_proper
    (faces.holes[hole.val]'hole.isLt).cell.box_proper (faces.holes[hole.val]'hole.isLt).cell.box_refines
    classified.side_member (frame_target_read classified frame)
  exact absent ((congrArg Prod.swap keyEqual).symm ▸ boundary.key_hole_member position)

/-- Every saved hole-facing residual occurrence has an exact original bounded inward position and source sheet.

The retained target supplies the same reversed coordinate key. The complete
hole word supplies its bounded position, and original key injectivity
identifies the actual signed source; its original sheet is unchanged.
-/
private theorem hole_edge_mem (prepared : assembly.BoundaryPreparation sides)
    (index : Fin assembly.triangulation.boundary.length) {holeNeighbors : faces.HoleNeighborBank}
    (boundaries : exteriors.HoleBoundaries holeNeighbors) (hole : Fin faces.holes.length)
    (target : (sides.get (prepared.origins.get index).occurrenceIndex).HoleTarget hole) :
    assembly.triangulation.boundary[index.val]'index.isLt ∈ boundaries.indexedEdges identified := by
  let origin := prepared.origins.get index
  let boundary := boundaries.get hole
  have holeMember := hole_target_member (sides.get origin.occurrenceIndex) hole target
  have inwardMember : origin.occurrence.key ∈ boundary.keys := by
    apply Eq.mp (congrArg (fun keys => origin.occurrence.key ∈ keys) boundary.keys_eq.symm)
    exact (PreparedBoxBoundary.mem_reverseEdges _ origin.occurrence.key.swap).mpr holeMember
  have indexedMember := (OfFn.Basic.ofFn_getElem boundary.keys).symm ▸ inwardMember
  rcases OfFn.Basic.mem_ofFn.mp indexedMember with ⟨position, keyRead⟩
  have occurrenceEqual := (boundary.occurrence position).eq_of_key origin.occurrence
    ((boundary.key_eq position).trans keyRead)
  have edgeRead : identified.occurrenceEdge (boundary.occurrence position) origin.sheet =
      assembly.triangulation.boundary[index.val]'index.isLt :=
    (congrArg (fun occurrence => identified.occurrenceEdge occurrence origin.sheet) occurrenceEqual).trans
      origin.edge_eq
  exact (boundaries.mem_indexedEdges identified _).mpr ⟨hole, position, origin.sheet, edgeRead⟩

/-- The retained ordinary boundary reorders to all complete inward hole lifts followed by its original frame positions.

Every original bounded hole position and source sheet occurs once, and
all remaining frame-targeted positions keep their residual-spine order.
The same saved provenance and attachment bank proves full coverage;
separate injectivity proofs preserve exact occurrence multiplicities.
-/
theorem boundary_reordering (prepared : assembly.BoundaryPreparation sides)
    {holeNeighbors : faces.HoleNeighborBank} (boundaries : exteriors.HoleBoundaries holeNeighbors) :
    Stokes.EdgeReordering assembly.triangulation.boundary
      (boundaries.indexedEdges identified ++ prepared.frameEdges) := by
  have unique : (boundaries.indexedEdges identified ++ prepared.frameEdges).Nodup := by
    apply Nodup.nodup_append (boundaries.indexedEdges_nodup identified) prepared.frameEdges_nodup
    intro edge holeMember other frameMember same
    rcases (boundaries.mem_indexedEdges identified edge).mp holeMember with ⟨hole, position, sheet, holeRead⟩
    rcases Map.mem_map.mp frameMember with ⟨index, selected, frameRead⟩
    have accepted := (prepared.mem_framePositions index).mp selected
    cases attachmentRead : prepared.attachments.get index with
    | inl target =>
        have impossible : false = true := by
          change (match prepared.attachments.get index with | .inl _ => false | .inr _ => true) = true at accepted
          rewrite [attachmentRead] at accepted
          exact accepted
        exact Bool.noConfusion impossible
    | inr frame =>
        exact prepared.frame_ne_hole index frame.property (boundaries.get hole) position sheet
          (frameRead.trans (same.symm.trans holeRead.symm))
  apply Stokes.EdgeReordering.ofPerm
  apply Permutation.of_nodup_mem_iff assembly.boundary_nodup unique
  intro edge
  constructor
  · intro member
    have indexedMember := (OfFn.Basic.ofFn_getElem assembly.triangulation.boundary).symm ▸ member
    rcases OfFn.Basic.mem_ofFn.mp indexedMember with ⟨index, edgeRead⟩
    cases attachmentRead : prepared.attachments.get index with
    | inl target =>
        exact Membership.mem_append.mpr (.inl (edgeRead ▸ prepared.hole_edge_mem index boundaries target.val
          target.property))
    | inr frame =>
        apply Membership.mem_append.mpr
        apply Or.inr
        apply Map.mem_map.mpr
        refine ⟨index, (prepared.mem_framePositions index).mpr ?_, edgeRead⟩
        change (match prepared.attachments.get index with | .inl _ => false | .inr _ => true) = true
        rewrite [attachmentRead]
        rfl
  · intro member
    rcases Membership.mem_append.mp member with holeMember | frameMember
    · exact boundaries.indexedEdges_mem edge holeMember
    · exact prepared.frameEdges_mem edge frameMember

/-- The same source occurrence has the same retained frame classification in every cached view. -/
private theorem frameTarget_transport {first last : exteriors.Occurrence}
    (same : first = last) (source : first.Classification neighbors) (target : last.Classification neighbors)
    (frame : source.FrameTarget) : target.FrameTarget := by
  cases same
  have sideEqual := source.side_eq.trans target.side_eq.symm
  rcases source with ⟨⟨sourceSide, sourceMember⟩, sourceNeighbor, sourceEqual⟩
  rcases target with ⟨⟨targetSide, targetMember⟩, targetNeighbor, targetEqual⟩
  change sourceSide = targetSide at sideEqual
  cases sideEqual
  cases sourceEqual
  cases targetEqual
  exact frame

/-- A frame-facing cached side cannot be a regular target. -/
private theorem frame_not_regular {occurrence : exteriors.Occurrence}
    (classified : occurrence.Classification neighbors) (frame : classified.FrameTarget) : classified.NotRegular := by
  unfold Occurrence.Classification.FrameTarget at frame
  unfold Occurrence.Classification.NotRegular
  generalize same : classified.neighbor = neighbor at frame ⊢
  clear same
  cases neighbor with
  | mk geometry location =>
      cases geometry with
      | adjacent cell member matching => exact frame.elim
      | exterior equal => exact True.intro

/-- The frame and hole branches of one retained original classification are disjoint. -/
private theorem frame_not_hole {occurrence : exteriors.Occurrence}
    (classified : occurrence.Classification neighbors) (frame : classified.FrameTarget)
    (hole : Fin faces.holes.length) (target : classified.HoleTarget hole) : False := by
  unfold Occurrence.Classification.FrameTarget at frame
  unfold Occurrence.Classification.HoleTarget at target
  generalize same : classified.neighbor = neighbor at frame target
  clear same
  cases neighbor with
  | mk geometry location =>
      cases geometry with
      | adjacent cell member matching => exact frame.elim
      | exterior equal => exact target.elim

/-- A selected residual frame position retains the right branch's original frame evidence. -/
private theorem framePosition_target (prepared : assembly.BoundaryPreparation sides)
    (index : Fin assembly.triangulation.boundary.length) (member : index ∈ prepared.framePositions) :
    (sides.get (prepared.origins.get index).occurrenceIndex).FrameTarget := by
  have selected := (prepared.mem_framePositions index).mp member
  cases retained : prepared.attachments.get index with
  | inl target =>
      change (match prepared.attachments.get index with | .inl _ => false | .inr _ => true) = true at selected
      rewrite [retained] at selected
      exact (Bool.noConfusion selected : False).elim
  | inr frame => exact frame.property

/-- Every original sheet lift of a retained frame source remains in the same residual frame word. -/
private theorem frame_lift_mem (prepared : assembly.BoundaryPreparation sides)
    (index : Fin assembly.triangulation.boundary.length) (member : index ∈ prepared.framePositions)
    (sheet : Fin degree.value) :
    identified.occurrenceEdge (prepared.origins.get index).occurrence sheet ∈ prepared.frameEdges := by
  let origin := prepared.origins.get index
  let classified := sides.get origin.occurrenceIndex
  have frame := prepared.framePosition_target index member
  have surviving := (assembly.occurrence_boundary_iff classified sheet).mpr (frame_not_regular classified frame)
  have indexed := Eq.mpr (congrArg
    (fun word => identified.occurrenceEdge origin.occurrence sheet ∈ word)
    (OfFn.Basic.ofFn_getElem assembly.triangulation.boundary)) surviving
  rcases OfFn.Basic.mem_ofFn.mp indexed with ⟨position, edgeRead⟩
  let other := prepared.origins.get position
  have lifts : identified.occurrenceEdge origin.occurrence sheet =
      identified.occurrenceEdge other.occurrence other.sheet := edgeRead.symm.trans other.edge_eq.symm
  have occurrenceSame := ((identified.occurrenceEdge_eq_iff
    origin.occurrence other.occurrence sheet other.sheet).mp lifts).1
  have otherFrame := frameTarget_transport occurrenceSame classified
    (sides.get other.occurrenceIndex) frame
  have selected : position ∈ prepared.framePositions := by
    apply (prepared.mem_framePositions position).mpr
    cases retained : prepared.attachments.get position with
    | inl target => exact (frame_not_hole (sides.get other.occurrenceIndex)
        otherFrame target.val target.property).elim
    | inr target => rfl
  exact Map.mem_map.mpr ⟨position, selected, edgeRead⟩

/-- Retain the existing residual frame positions whose original source sheet is zero.

Each signed source has every original sheet lift in the same residual word.
The zero-sheet positions therefore retain exactly one representative per
source, in their original residual order, without a new root or source lookup.
-/
@[expose] def frameSourcePositions (prepared : assembly.BoundaryPreparation sides) :
    List (Fin assembly.triangulation.boundary.length) :=
  prepared.framePositions.filter fun index => decide ((prepared.origins.get index).sheet.val = 0)

/-- A representative is the original selected frame position at its retained zero source sheet. -/
theorem mem_frameSourcePositions (prepared : assembly.BoundaryPreparation sides)
    (index : Fin assembly.triangulation.boundary.length) :
    index ∈ prepared.frameSourcePositions ↔ index ∈ prepared.framePositions ∧
      (prepared.origins.get index).sheet = (⟨0, degree.positive⟩ : Fin degree.value) := by
  constructor
  · intro member
    have selected := Filter.mem_filter.mp member
    exact ⟨selected.1, Fin.ext (of_decide_eq_true selected.2)⟩
  · rintro ⟨member, same⟩
    exact Filter.mem_filter.mpr ⟨member, decide_eq_true (congrArg Fin.val same)⟩

/-- The retained representative positions do not repeat any original residual occurrence. -/
private theorem frameSourcePositions_nodup (prepared : assembly.BoundaryPreparation sides) :
    prepared.frameSourcePositions.Nodup := by
  apply Filter.pairwise_filter
  apply Filter.pairwise_filter
  exact OfFn.Nodup.nodup_ofFn_of_injective (fun _ _ same => same)

/-- Equal retained representative sources identify the same original residual position. -/
private theorem frameSourcePosition_injective (prepared : assembly.BoundaryPreparation sides)
    {first last : Fin assembly.triangulation.boundary.length}
    (firstMember : first ∈ prepared.frameSourcePositions) (lastMember : last ∈ prepared.frameSourcePositions)
    (same : (prepared.origins.get first).occurrence = (prepared.origins.get last).occurrence) : first = last := by
  have firstZero := (prepared.mem_frameSourcePositions first).mp firstMember
  have lastZero := (prepared.mem_frameSourcePositions last).mp lastMember
  have sheets := firstZero.2.trans lastZero.2.symm
  have edgeSame : assembly.triangulation.boundary[first.val]'first.isLt =
      assembly.triangulation.boundary[last.val]'last.isLt :=
    (prepared.origins.get first).edge_eq.symm.trans
      ((congrArg₂ (fun occurrence sheet => identified.occurrenceEdge occurrence sheet) same sheets).trans
        (prepared.origins.get last).edge_eq)
  exact Fin.ext (Nodup.getElem_index_injective assembly.boundary_nodup first.isLt last.isLt edgeSame)

/-- Every original frame source has one representative at its same original zero-sheet occurrence. -/
private theorem frameSourcePosition_exists (prepared : assembly.BoundaryPreparation sides)
    (index : Fin assembly.triangulation.boundary.length) (member : index ∈ prepared.framePositions) :
    ∃ representative ∈ prepared.frameSourcePositions,
      (prepared.origins.get representative).occurrence = (prepared.origins.get index).occurrence := by
  let zero : Fin degree.value := ⟨0, degree.positive⟩
  have included := prepared.frame_lift_mem index member zero
  rcases Map.mem_map.mp included with ⟨representative, selected, read⟩
  have lifts : identified.occurrenceEdge (prepared.origins.get representative).occurrence
      (prepared.origins.get representative).sheet =
        identified.occurrenceEdge (prepared.origins.get index).occurrence zero :=
    (prepared.origins.get representative).edge_eq.trans read
  have recovered := (identified.occurrenceEdge_eq_iff _ _ _ _).mp lifts
  exact ⟨representative, (prepared.mem_frameSourcePositions representative).mpr
    ⟨selected, recovered.2⟩, recovered.1⟩

/-- Expand supplied retained frame representatives over every unchanged original source sheet.

The representative list is a value argument. Each callback reads that same
stored source once and then enumerates its original bounded sheet labels;
no boundary-origin, root, move, inverse or vertex preparation is repeated.
-/
@[expose] def frameSourceEdges (prepared : assembly.BoundaryPreparation sides)
    (positions : List (Fin assembly.triangulation.boundary.length)) :
    List (Stokes.OrientedEdge vertices.count) :=
  (List.ofFn fun source : Fin positions.length =>
    let occurrence := (prepared.origins.get (positions[source.val]'source.isLt)).occurrence
    List.ofFn fun sheet : Fin degree.value => identified.occurrenceEdge occurrence sheet).flatten

/-- Each expanded edge retains its exact original representative and original bounded source sheet. -/
theorem mem_frameSourceEdges (prepared : assembly.BoundaryPreparation sides)
    (positions : List (Fin assembly.triangulation.boundary.length)) (edge : Stokes.OrientedEdge vertices.count) :
    edge ∈ prepared.frameSourceEdges positions ↔
      ∃ source : Fin positions.length, ∃ sheet : Fin degree.value,
        identified.occurrenceEdge
          (prepared.origins.get (positions[source.val]'source.isLt)).occurrence sheet = edge := by
  constructor
  · intro member
    change edge ∈ (List.ofFn fun source : Fin positions.length =>
      List.ofFn fun sheet : Fin degree.value => identified.occurrenceEdge
        (prepared.origins.get (positions[source.val]'source.isLt)).occurrence sheet).flatten at member
    have flattened := Flatten.flatten_eq_flatMap (List.ofFn fun source : Fin positions.length =>
      List.ofFn fun sheet : Fin degree.value => identified.occurrenceEdge
        (prepared.origins.get (positions[source.val]'source.isLt)).occurrence sheet)
    rcases Flatten.mem_flatMap.mp (flattened ▸ member) with ⟨block, blockMember, edgeMember⟩
    rcases OfFn.Basic.mem_ofFn.mp blockMember with ⟨source, same⟩
    cases same
    rcases OfFn.Basic.mem_ofFn.mp edgeMember with ⟨sheet, read⟩
    exact ⟨source, sheet, read⟩
  · rintro ⟨source, sheet, same⟩
    exact mem_flatten_of_mem (OfFn.Basic.mem_ofFn.mpr ⟨source, rfl⟩)
      (OfFn.Basic.mem_ofFn.mpr ⟨sheet, same⟩)

/-- Expanding the retained representatives keeps every original indexed edge occurrence distinct. -/
private theorem frameSourceEdges_nodup (prepared : assembly.BoundaryPreparation sides)
    (positions : List (Fin assembly.triangulation.boundary.length))
    (same : positions = prepared.frameSourcePositions) : (prepared.frameSourceEdges positions).Nodup := by
  have unique : positions.Nodup :=
    (congrArg (fun entries : List (Fin assembly.triangulation.boundary.length) => entries.Nodup) same).mpr
      prepared.frameSourcePositions_nodup
  apply OfFn.Nodup.nodup_flatten_ofFn
  · intro source
    apply OfFn.Nodup.nodup_ofFn_of_injective
    intro first last equal
    exact ((identified.occurrenceEdge_eq_iff _ _ first last).mp equal).2
  · intro first last different edge firstMember other lastMember equal
    rcases OfFn.Basic.mem_ofFn.mp firstMember with ⟨firstSheet, firstRead⟩
    rcases OfFn.Basic.mem_ofFn.mp lastMember with ⟨lastSheet, lastRead⟩
    have recovered := (identified.occurrenceEdge_eq_iff _ _ firstSheet lastSheet).mp
      (firstRead.trans (equal.trans lastRead.symm))
    have firstListed : positions[first.val]'first.isLt ∈ prepared.frameSourcePositions :=
      (congrArg (fun entries => positions[first.val]'first.isLt ∈ entries) same).mp (List.getElem_mem first.isLt)
    have lastListed : positions[last.val]'last.isLt ∈ prepared.frameSourcePositions :=
      (congrArg (fun entries => positions[last.val]'last.isLt ∈ entries) same).mp (List.getElem_mem last.isLt)
    have sourceSame := prepared.frameSourcePosition_injective firstListed lastListed recovered.1
    exact different (Fin.ext (Nodup.getElem_index_injective unique first.isLt last.isLt sourceSame))

/-- The actual residual frame word reorders exactly to its original source-by-sheet expansion.

A retained zero-sheet representative identifies each signed source. Original
occurrence-edge injectivity recovers the same source and sheet on both sides,
so the reordering retains every original occurrence and its multiplicity.
The supplied equality identifies only the already-retained representative
cache; it is not a boundary coverage or analytic gluing premise.
-/
theorem frame_reordering_sources (prepared : assembly.BoundaryPreparation sides)
    (positions : List (Fin assembly.triangulation.boundary.length))
    (same : positions = prepared.frameSourcePositions) :
    Stokes.EdgeReordering prepared.frameEdges (prepared.frameSourceEdges positions) := by
  apply Stokes.EdgeReordering.ofPerm
  apply Permutation.of_nodup_mem_iff prepared.frameEdges_nodup (prepared.frameSourceEdges_nodup positions same)
  intro edge
  constructor
  · intro member
    rcases Map.mem_map.mp member with ⟨index, selected, read⟩
    rcases prepared.frameSourcePosition_exists index selected with ⟨representative, retained, occurrenceSame⟩
    have positionMember : representative ∈ positions :=
      (congrArg (fun entries => representative ∈ entries) same).mpr retained
    have listed : representative ∈ List.ofFn (fun source : Fin positions.length => positions[source.val]'source.isLt) :=
      (congrArg (fun entries => representative ∈ entries) (OfFn.Basic.ofFn_getElem positions)).mpr positionMember
    rcases OfFn.Basic.mem_ofFn.mp listed with ⟨source, sourceRead⟩
    apply (prepared.mem_frameSourceEdges positions edge).mpr
    refine ⟨source, (prepared.origins.get index).sheet, ?_⟩
    have sameSource := (congrArg (fun position => (prepared.origins.get position).occurrence) sourceRead).trans
      occurrenceSame
    exact (congrArg (fun occurrence => identified.occurrenceEdge occurrence (prepared.origins.get index).sheet)
      sameSource).trans ((prepared.origins.get index).edge_eq.trans read)
  · intro member
    rcases (prepared.mem_frameSourceEdges positions edge).mp member with ⟨source, sheet, read⟩
    have positionMember : positions[source.val]'source.isLt ∈ prepared.frameSourcePositions :=
      (congrArg (fun entries => positions[source.val]'source.isLt ∈ entries) same).mp (List.getElem_mem source.isLt)
    have selected := ((prepared.mem_frameSourcePositions _).mp positionMember).1
    exact read ▸ prepared.frame_lift_mem _ selected sheet

/-- An actual ambient side forces the same cached classification to target the frame. -/
private theorem frameTarget_of_exterior {occurrence : exteriors.Occurrence}
    (classified : occurrence.Classification neighbors)
    (exterior : classified.side.Exterior (faces.regularAt occurrence.face).cell.box
      (bank.ambient)) : classified.FrameTarget := by
  have target := classified.target_boundary
  unfold Occurrence.Classification.TargetBoundary at target
  unfold Occurrence.Classification.FrameTarget
  generalize retained : classified.neighbor = neighbor at target ⊢
  clear retained
  cases neighbor with
  | mk geometry location =>
      cases geometry with
      | adjacent cell member matching =>
          exact (classified.side.exterior_not_matching exterior cell.box_proper cell.box_refines matching).elim
      | exterior equal => exact target

/-- A complete original frame source has an actual retained zero-sheet residual representative. -/
private theorem frameSourcePosition_of_target (prepared : assembly.BoundaryPreparation sides)
    (occurrence : exteriors.Occurrence) (classified : occurrence.Classification neighbors)
    (frame : classified.FrameTarget) :
    ∃ position ∈ prepared.frameSourcePositions, (prepared.origins.get position).occurrence = occurrence := by
  let zero : Fin degree.value := ⟨0, degree.positive⟩
  have surviving := (assembly.occurrence_boundary_iff classified zero).mpr (frame_not_regular classified frame)
  have indexed := (OfFn.Basic.ofFn_getElem assembly.triangulation.boundary).symm ▸ surviving
  rcases OfFn.Basic.mem_ofFn.mp indexed with ⟨position, edgeRead⟩
  let origin := prepared.origins.get position
  have lifts : identified.occurrenceEdge origin.occurrence origin.sheet =
      identified.occurrenceEdge occurrence zero := origin.edge_eq.trans edgeRead
  have recovered := (identified.occurrenceEdge_eq_iff _ _ _ _).mp lifts
  have frameAt := frameTarget_transport recovered.1.symm classified (sides.get origin.occurrenceIndex) frame
  have selected : position ∈ prepared.framePositions := by
    apply (prepared.mem_framePositions position).mpr
    cases retained : prepared.attachments.get position with
    | inl target =>
        exact (frame_not_hole (sides.get origin.occurrenceIndex) frameAt target.val target.property).elim
    | inr target => rfl
  exact ⟨position, (prepared.mem_frameSourcePositions position).mpr ⟨selected, recovered.2⟩, recovered.1⟩

/-- Locate an original frame cell in the same ordinary-face cache without preparing any analytic face. -/
private def frameCell_regular
    (interior : ∀ hole : BranchHole bank, hole.cell.box.StrictInterior
      (bank.ambient))
    (entry : ClearGrid.Cell curve.polynomial
      (bank.ambient) × GridSide)
    (member : entry.1 ∈ bank.grid.cells)
    (exterior : entry.2.Exterior entry.1.box
      (bank.ambient)) :
    {face : Fin faces.regulars.length // (faces.regularAt face).cell = entry.1} :=
  match faces.locate entry.1 member with
  | .regular face same => ⟨face, same⟩
  | .hole hole same => False.elim (by
      have onFrame : entry.2.Exterior (faces.holes[hole.val]'hole.isLt).cell.box
          (bank.ambient) :=
        Eq.mpr (congrArg (fun cell => entry.2.Exterior cell.box
          (bank.ambient)) same) exterior
      exact entry.2.strictInterior_not_exterior (interior _) onFrame)

/-- A native frame key identifies its same original source-cache occurrence. -/
private theorem frameKey_source (prepared : assembly.BoundaryPreparation sides)
    (interior : ∀ hole : BranchHole bank, hole.cell.box.StrictInterior
      (bank.ambient))
    (entry : ClearGrid.Cell curve.polynomial
      (bank.ambient) × GridSide)
    (member : entry.1 ∈ bank.grid.cells)
    (exterior : entry.2.Exterior entry.1.box
      (bank.ambient))
    (key : PreparedBoxBoundary.Edge) (included : key ∈ entry.2.edges chosenDepth entry.1.box) :
    ∃ position ∈ prepared.frameSourcePositions, (prepared.origins.get position).occurrence.key = key := by
  let regular := frameCell_regular (faces := faces) interior entry member exterior
  have boundaryMember : key ∈ PreparedBoxBoundary.boundaryEdges chosenDepth (faces.regularAt regular.val).cell.box :=
    Eq.mpr (congrArg (fun cell => key ∈ PreparedBoxBoundary.boundaryEdges chosenDepth cell.box)
      regular.property) (entry.2.edges_mem_boundary chosenDepth entry.1.box included)
  let selected := Occurrence.atKey exteriors regular.val key boundaryMember
  let position := sewing.locateOccurrence selected.val
  let occurrence := sewing.occurrences[position.val.val]'position.val.isLt
  let classified := sides.get position.val
  have keyEqual : occurrence.key = key := (congrArg Occurrence.key position.property).trans selected.property.2
  have faceEqual : occurrence.face = regular.val :=
    (congrArg Occurrence.face position.property).trans selected.property.1
  have cellEqual : (faces.regularAt occurrence.face).cell = entry.1 :=
    (congrArg (fun face => (faces.regularAt face).cell) faceEqual).trans regular.property
  have sideEqual : classified.side = entry.2 := classified.side_eq.trans
    ((congrArg GridSide.edgeSide keyEqual).trans
      (entry.2.edgeSide_eq chosenDepth entry.1.box entry.1.box_proper included))
  have sourceExterior : classified.side.Exterior (faces.regularAt occurrence.face).cell.box
      (bank.ambient) := by
    apply Eq.mpr (congrArg (fun side => side.Exterior (faces.regularAt occurrence.face).cell.box
      (bank.ambient)) sideEqual)
    exact Eq.mpr (congrArg (fun cell => entry.2.Exterior cell.box
      (bank.ambient)) cellEqual) exterior
  rcases prepared.frameSourcePosition_of_target occurrence classified
    (frameTarget_of_exterior classified sourceExterior) with ⟨source, present, same⟩
  exact ⟨source, present, (congrArg Occurrence.key same).trans keyEqual⟩

include exteriors in
/-- Equal native keys on original outer cells recover both the complete cell and its same side. -/
private theorem frameKey_entry_eq
    (interior : ∀ hole : BranchHole bank, hole.cell.box.StrictInterior
      (bank.ambient))
    (first last : ClearGrid.Cell curve.polynomial
      (bank.ambient) × GridSide)
    (firstMember : first.1 ∈ bank.grid.cells) (lastMember : last.1 ∈ bank.grid.cells)
    (firstExterior : first.2.Exterior first.1.box
      (bank.ambient))
    (lastExterior : last.2.Exterior last.1.box
      (bank.ambient))
    (key other : PreparedBoxBoundary.Edge) (firstKey : key ∈ first.2.edges chosenDepth first.1.box)
    (lastKey : other ∈ last.2.edges chosenDepth last.1.box) (same : key = other) : first = last := by
  let before := frameCell_regular (faces := faces) interior first firstMember firstExterior
  let after := frameCell_regular (faces := faces) interior last lastMember lastExterior
  have firstBoundary : key ∈ PreparedBoxBoundary.boundaryEdges chosenDepth (faces.regularAt before.val).cell.box :=
    Eq.mpr (congrArg (fun cell => key ∈ PreparedBoxBoundary.boundaryEdges chosenDepth cell.box)
      before.property) (first.2.edges_mem_boundary chosenDepth first.1.box firstKey)
  have lastBoundary : other ∈ PreparedBoxBoundary.boundaryEdges chosenDepth (faces.regularAt after.val).cell.box :=
    Eq.mpr (congrArg (fun cell => other ∈ PreparedBoxBoundary.boundaryEdges chosenDepth cell.box)
      after.property) (last.2.edges_mem_boundary chosenDepth last.1.box lastKey)
  let firstOccurrence := Occurrence.atKey exteriors before.val key firstBoundary
  let lastOccurrence := Occurrence.atKey exteriors after.val other lastBoundary
  have faceSame := firstOccurrence.val.face_eq_of_key lastOccurrence.val
    (firstOccurrence.property.2.trans (same.trans lastOccurrence.property.2.symm))
  have positions : before.val = after.val := firstOccurrence.property.1.symm.trans
    (faceSame.trans lastOccurrence.property.1)
  have cellsSame := before.property.symm.trans
    ((congrArg (fun face => (faces.regularAt face).cell) positions).trans after.property)
  have sidesSame : first.2 = last.2 := (first.2.edgeSide_eq chosenDepth first.1.box
    first.1.box_proper firstKey).symm.trans ((congrArg GridSide.edgeSide same).trans
      (last.2.edgeSide_eq chosenDepth last.1.box last.1.box_proper lastKey))
  exact Prod.ext cellsSame sidesSame

/-- The supplied exact outer-cell table retains every original frame source key and no other source. -/
private theorem frameKeys_mem_iff (prepared : assembly.BoundaryPreparation sides)
    (interior : ∀ hole : BranchHole bank, hole.cell.box.StrictInterior
      (bank.ambient))
    (entries : List (ClearGrid.Cell curve.polynomial
      (bank.ambient) × GridSide))
    (complete : ∀ entry, entry ∈ entries ↔ entry.1 ∈ bank.grid.cells ∧ entry.2.Exterior entry.1.box
      (bank.ambient))
    (key : PreparedBoxBoundary.Edge) :
    key ∈ entries.flatMap (fun entry => entry.2.edges chosenDepth entry.1.box) ↔
      ∃ position ∈ prepared.frameSourcePositions, (prepared.origins.get position).occurrence.key = key := by
  constructor
  · intro member
    rcases Flatten.mem_flatMap.mp member with ⟨entry, selected, included⟩
    have geometry := (complete entry).mp selected
    exact prepared.frameKey_source interior entry geometry.1 geometry.2 key included
  · rintro ⟨position, selected, same⟩
    let occurrence := (prepared.origins.get position).occurrence
    let classified := sides.get (prepared.origins.get position).occurrenceIndex
    have frame := prepared.framePosition_target position
      ((prepared.mem_frameSourcePositions position).mp selected).1
    have exterior := classified.side.exterior_of_frameEdge chosenDepth
      (faces.regularAt occurrence.face).cell.box_proper classified.side_member (frame_target_read classified frame)
    apply Flatten.mem_flatMap.mpr
    refine ⟨((faces.regularAt occurrence.face).cell, classified.side),
      (complete _).mpr ⟨(faces.regularAt occurrence.face).member, exterior⟩, ?_⟩
    exact same ▸ classified.side_member

include exteriors in
/-- The same original outer-cell table has no repeated native signed key. -/
private theorem frameKeys_nodup
    (interior : ∀ hole : BranchHole bank, hole.cell.box.StrictInterior
      (bank.ambient))
    (entries : List (ClearGrid.Cell curve.polynomial
      (bank.ambient) × GridSide))
    (unique : entries.Nodup)
    (complete : ∀ entry ∈ entries, entry.1 ∈ bank.grid.cells ∧ entry.2.Exterior entry.1.box
      (bank.ambient)) :
    (entries.flatMap (fun entry => entry.2.edges chosenDepth entry.1.box)).Nodup := by
  have blocks : (List.ofFn fun index : Fin entries.length =>
      (entries[index.val]'index.isLt).2.edges chosenDepth (entries[index.val]'index.isLt).1.box).flatten.Nodup := by
    apply OfFn.Nodup.nodup_flatten_ofFn
    · intro index
      exact (entries[index.val]'index.isLt).2.edges_nodup chosenDepth _
        (entries[index.val]'index.isLt).1.box_proper
    · intro first last different key firstKey other lastKey same
      have before := complete (entries[first.val]'first.isLt) (List.getElem_mem first.isLt)
      have after := complete (entries[last.val]'last.isLt) (List.getElem_mem last.isLt)
      have entrySame := frameKey_entry_eq (exteriors := exteriors) interior _ _ before.1 after.1 before.2 after.2
        key other firstKey lastKey same
      exact different (Fin.ext (Nodup.getElem_index_injective unique first.isLt last.isLt entrySame))
  have table : List.ofFn (fun index : Fin entries.length =>
      (entries[index.val]'index.isLt).2.edges chosenDepth (entries[index.val]'index.isLt).1.box) =
        entries.map (fun entry => entry.2.edges chosenDepth entry.1.box) :=
    (OfFn.Basic.map_ofFn (function := fun index : Fin entries.length => entries[index.val]'index.isLt)
      (transform := fun entry => entry.2.edges chosenDepth entry.1.box)).symm.trans
        (congrArg (List.map (fun entry => entry.2.edges chosenDepth entry.1.box))
          (OfFn.Basic.ofFn_getElem entries))
  exact Eq.mpr (congrArg (fun word : List PreparedBoxBoundary.Edge => word.Nodup)
    ((Flatten.flatMap_eq _ _).trans (congrArg List.flatten table.symm))) blocks

/-- Select existing source positions in a supplied exact, duplicate-free native key order. -/
private def orderFrameSources (prepared : assembly.BoundaryPreparation sides)
    (sources : List (Fin assembly.triangulation.boundary.length)) (sources_eq : sources = prepared.frameSourcePositions)
    (keys : List PreparedBoxBoundary.Edge) (unique : keys.Nodup)
    (complete : ∀ key, key ∈ keys ↔ ∃ source ∈ sources, (prepared.origins.get source).occurrence.key = key) :
    {positions : List (Fin assembly.triangulation.boundary.length) //
      List.Perm positions sources ∧
        positions.map (fun source => (prepared.origins.get source).occurrence.key) = keys} := by
  let select := fun index : Fin keys.length => Search.selectIndex
    (fun source => (prepared.origins.get source).occurrence.key = keys[index.val]'index.isLt) sources
      ((complete _).mp (List.getElem_mem index.isLt))
  let positions := List.ofFn fun index : Fin keys.length => sources[(select index).val.val]'(select index).val.isLt
  have read : positions.map (fun source => (prepared.origins.get source).occurrence.key) = keys :=
    (OfFn.Basic.map_ofFn (function := fun index : Fin keys.length =>
      sources[(select index).val.val]'(select index).val.isLt)
      (transform := fun source => (prepared.origins.get source).occurrence.key)).trans
        ((OfFn.Basic.ofFn_congr (fun index => (select index).property)).trans (OfFn.Basic.ofFn_getElem keys))
  have positionsUnique : positions.Nodup := by
    apply OfFn.Nodup.nodup_ofFn_of_injective
    intro first last equal
    have keysSame := (select first).property.symm.trans
      ((congrArg (fun source => (prepared.origins.get source).occurrence.key) equal).trans (select last).property)
    exact Fin.ext (Nodup.getElem_index_injective unique first.isLt last.isLt keysSame)
  have sourcesUnique : sources.Nodup := Eq.mpr
    (congrArg (fun values : List (Fin assembly.triangulation.boundary.length) => values.Nodup) sources_eq)
      prepared.frameSourcePositions_nodup
  refine ⟨positions, Permutation.of_nodup_mem_iff positionsUnique sourcesUnique ?_, read⟩
  intro source
  constructor
  · intro member
    rcases OfFn.Basic.mem_ofFn.mp member with ⟨index, equal⟩
    exact equal ▸ List.getElem_mem (select index).val.isLt
  · intro member
    have keyMember := (complete (prepared.origins.get source).occurrence.key).mpr ⟨source, member, rfl⟩
    have indexed := (OfFn.Basic.ofFn_getElem keys).symm ▸ keyMember
    rcases OfFn.Basic.mem_ofFn.mp indexed with ⟨index, keyRead⟩
    let selected := sources[(select index).val.val]'(select index).val.isLt
    have selectedMember : selected ∈ prepared.frameSourcePositions :=
      Eq.mp (congrArg (fun values => selected ∈ values) sources_eq) (List.getElem_mem (select index).val.isLt)
    have sourceMember : source ∈ prepared.frameSourcePositions :=
      Eq.mp (congrArg (fun values => source ∈ values) sources_eq) member
    have occurrenceSame := (prepared.origins.get selected).occurrence.eq_of_key
      (prepared.origins.get source).occurrence ((select index).property.trans keyRead)
    have same := prepared.frameSourcePosition_injective selectedMember sourceMember occurrenceSame
    exact OfFn.Basic.mem_ofFn.mpr ⟨index, same⟩

section

open Purelib.Polynomial.Geometry.Grid

set_option genInjectivity false in
/-- The original endpoint, coarse-side, native-key and ordered-source caches for one retained frame walk.

Every numerical value is retained beside its defining scalar readback.
The original ordered position permutation and signed-key contract are
preserved, while later side words consume the same already computed
endpoint intervals and coarse cell table.
-/
structure FrameSources (prepared : assembly.BoundaryPreparation sides)
    (frame : AmbientFrame bank.grid)
    (walk : Walks.Walk bank.grid
      (point (bank.ambient).xLower (bank.ambient).yLower)
      (point (bank.ambient).xLower (bank.ambient).yLower)) : Type where
  /-- The four retained boundary endpoint intervals with their selector equality. -/
  endpointsData : {value :
    AxisNeighbors.AtEndpoint bank.grid.xIntervals
      (bank.ambient).xLower false ×
    AxisNeighbors.AtEndpoint bank.grid.xIntervals
      (bank.ambient).xUpper true ×
    AxisNeighbors.AtEndpoint bank.grid.yIntervals
      (bank.ambient).yLower false ×
    AxisNeighbors.AtEndpoint bank.grid.yIntervals
      (bank.ambient).yUpper true //
        value = frame.boundaryEndpoints bank.ambient_proper}
  /-- The retained coarse cell-side table in positive perimeter order. -/
  entriesData : {value : List (ClearGrid.Cell curve.polynomial
      (bank.ambient) × GridSide) //
        value = AmbientFrame.boundaryCells
          endpointsData.val.1 endpointsData.val.2.1 endpointsData.val.2.2.1 endpointsData.val.2.2.2}
  /-- The retained native signed key word with its walk refinement and strict-interior certificates. -/
  keysData : {value : List PreparedBoxBoundary.Edge //
    value = entriesData.val.flatMap (fun entry => entry.2.edges chosenDepth entry.1.box) ∧
      value = walk.refinedKeys chosenDepth ∧
        ∀ hole : BranchHole bank, hole.cell.box.StrictInterior
          (bank.ambient)}
  /-- The retained ordered residual source positions with permutation and key readback certificates. -/
  positionsData : {positions : List (Fin assembly.triangulation.boundary.length) //
    List.Perm positions prepared.frameSourcePositions ∧
      positions.map (fun source => (prepared.origins.get source).occurrence.key) = keysData.val}

namespace FrameSources

variable {prepared : assembly.BoundaryPreparation sides} {frame : AmbientFrame bank.grid}
  {walk : Walks.Walk bank.grid
    (point (bank.ambient).xLower (bank.ambient).yLower)
    (point (bank.ambient).xLower (bank.ambient).yLower)}

/-- Read the same four stored original endpoint intervals without running their selectors again. -/
@[expose] def endpoints (saved : prepared.FrameSources frame walk) := saved.endpointsData.val

/-- The retained endpoint tuple is the original frame selector's same complete result. -/
theorem endpoints_eq (saved : prepared.FrameSources frame walk) :
    saved.endpoints = frame.boundaryEndpoints bank.ambient_proper := saved.endpointsData.property

/-- Read the same stored coarse cell-side occurrences in their original positive perimeter order. -/
@[expose] def entries (saved : prepared.FrameSources frame walk) := saved.entriesData.val

/-- The retained cell-side table is the original boundary enumeration on its same saved intervals. -/
theorem entries_eq (saved : prepared.FrameSources frame walk) :
    saved.entries = AmbientFrame.boundaryCells saved.endpoints.1 saved.endpoints.2.1
      saved.endpoints.2.2.1 saved.endpoints.2.2.2 := saved.entriesData.property

/-- Read the same stored native signed key word without refining the coarse cell sides again. -/
@[expose] def keys (saved : prepared.FrameSources frame walk) := saved.keysData.val

/-- The native key cache concatenates the actual retained cell-side words with their original signs. -/
theorem keys_eq (saved : prepared.FrameSources frame walk) :
    saved.keys = saved.entries.flatMap (fun entry => entry.2.edges chosenDepth entry.1.box) :=
  saved.keysData.property.1

/-- The retained native word is the same supplied original walk's exact dyadic refinement. -/
theorem keys_walk (saved : prepared.FrameSources frame walk) :
    saved.keys = walk.refinedKeys chosenDepth := saved.keysData.property.2.1

/-- Every actual removed branch cell retains the same strict frame-interior certificate. -/
theorem interior (saved : prepared.FrameSources frame walk) (hole : BranchHole bank) :
    hole.cell.box.StrictInterior (bank.ambient) := saved.keysData.property.2.2 hole

/-- Read the same ordered original residual source positions without another finite key search. -/
@[expose] def positions (saved : prepared.FrameSources frame walk) := saved.positionsData.val

/-- The saved ordered positions preserve every original zero-sheet frame source exactly once. -/
theorem positions_permutation (saved : prepared.FrameSources frame walk) :
    List.Perm saved.positions prepared.frameSourcePositions := saved.positionsData.property.1

/-- The actual cached sources read the same stored native signed keys in their complete retained order. -/
theorem positions_keys (saved : prepared.FrameSources frame walk) :
    saved.positions.map (fun source => (prepared.origins.get source).occurrence.key) = saved.keys :=
  saved.positionsData.property.2

/-- The original ordered-source key contract is retained for the same supplied saved walk. -/
theorem positions_walk (saved : prepared.FrameSources frame walk) :
    saved.positions.map (fun source => (prepared.origins.get source).occurrence.key) =
      walk.refinedKeys chosenDepth := saved.positions_keys.trans saved.keys_walk

/-- Membership in the actual stored coarse table retains its original grid cell and ambient-side witness. -/
theorem mem_entries (saved : prepared.FrameSources frame walk)
    (entry : ClearGrid.Cell curve.polynomial (bank.ambient) × GridSide) :
    entry ∈ saved.entries ↔ entry.1 ∈ bank.grid.cells ∧
      entry.2.Exterior entry.1.box (bank.ambient) := by
  have original := AmbientFrame.mem_boundaryCells saved.endpoints.1 saved.endpoints.2.1
    saved.endpoints.2.2.1 saved.endpoints.2.2.2 entry
  exact Eq.mpr (congrArg (fun values => entry ∈ values ↔ entry.1 ∈ bank.grid.cells ∧
    entry.2.Exterior entry.1.box (bank.ambient)) saved.entries_eq) original

/-- Both actual endpoints of a saved native frame key belong to the same retained ambient boundary. -/
theorem key_boundary (saved : prepared.FrameSources frame walk)
    (key : PreparedBoxBoundary.Edge) (member : key ∈ saved.keys) :
    Geometry.Rational.Box.Boundary.OnBoxBoundary bank.ambient key.1 ∧
      Geometry.Rational.Box.Boundary.OnBoxBoundary bank.ambient key.2 := by
  have sourceMember := Eq.mp (congrArg (fun keys => key ∈ keys) saved.keys_eq) member
  rcases Flatten.mem_flatMap.mp sourceMember with ⟨⟨cell, side⟩, entryMember, keyMember⟩
  have exterior := ((saved.mem_entries (cell, side)).mp entryMember).2
  have contained := PreparedBoxBoundary.boundaryEdges_contains chosenDepth cell.box
    (side.edges_mem_boundary chosenDepth cell.box keyMember)
  have first := cell.box_refines.contains contained.1
  have last := cell.box_refines.contains contained.2
  have onFrame := side.edges_on_frame chosenDepth cell.box_proper keyMember exterior
  cases side with
  | bottom => exact ⟨⟨first, .inr (.inr (.inl onFrame.1))⟩, ⟨last, .inr (.inr (.inl onFrame.2))⟩⟩
  | right => exact ⟨⟨first, .inr (.inl onFrame.1)⟩, ⟨last, .inr (.inl onFrame.2)⟩⟩
  | top => exact ⟨⟨first, .inr (.inr (.inr onFrame.1))⟩, ⟨last, .inr (.inr (.inr onFrame.2))⟩⟩
  | left => exact ⟨⟨first, .inl onFrame.1⟩, ⟨last, .inl onFrame.2⟩⟩

/-- The same actual source-key endpoints pay the square of the retained source-grid radius. -/
theorem key_norm_lower (saved : prepared.FrameSources frame walk)
    (key : PreparedBoxBoundary.Edge) (member : key ∈ saved.keys) :
    bank.radius ^ 2 ≤ Gaussian.Norm.Basic.normSq key.1 ∧
      bank.radius ^ 2 ≤ Gaussian.Norm.Basic.normSq key.2 :=
  let boundary := saved.key_boundary key member
  ⟨bank.boundary_norm_lower boundary.1, bank.boundary_norm_lower boundary.2⟩

/-- Every unit affine reading of an actual saved signed frame key lies on the same retained ambient boundary.

The cached key word identifies one actual stored coarse cell and its
specific exterior side. That side's original dyadic frame law fixes the
supporting coordinate; the saved endpoint law supplies containment.
-/
theorem key_line_boundary (saved : prepared.FrameSources frame walk)
    (key : PreparedBoxBoundary.Edge) (member : key ∈ saved.keys) {time : Rational}
    (unit : 0 ≤ time ∧ time ≤ 1) :
    Box.Boundary.OnBoxBoundary bank.ambient (Affine.line key.1 (key.2 - key.1) time) := by
  have sourceMember := Eq.mp (congrArg (fun keys => key ∈ keys) saved.keys_eq) member
  rcases Flatten.mem_flatMap.mp sourceMember with ⟨⟨cell, side⟩, entryMember, keyMember⟩
  have exterior := ((saved.mem_entries (cell, side)).mp entryMember).2
  have onFrame := side.edges_on_frame chosenDepth cell.box_proper keyMember exterior
  have endpoints := saved.key_boundary key member
  exact GridSide.FrameEdge.line_onBoundary (side := side) onFrame endpoints.1.1 endpoints.2.1 unit

/-- Every unit affine reading of an actual saved frame key pays the same retained grid-radius square.

The lower bound follows from that reading's actual symmetric-frame
membership, rather than from endpoint norm bounds or a substituted
parameter circle.
-/
theorem key_line_norm_lower (saved : prepared.FrameSources frame walk)
    (key : PreparedBoxBoundary.Edge) (member : key ∈ saved.keys) {time : Rational}
    (unit : 0 ≤ time ∧ time ≤ 1) :
    bank.radius ^ 2 ≤ Gaussian.Norm.Basic.normSq (Affine.line key.1 (key.2 - key.1) time) :=
  bank.boundary_norm_lower (saved.key_line_boundary key member unit)

/-- The same saved coarse cell-side table contains no repeated original occurrence. -/
theorem entries_nodup (saved : prepared.FrameSources frame walk) : saved.entries.Nodup :=
  Eq.mpr (congrArg (fun entries => entries.Nodup) saved.entries_eq)
    (AmbientFrame.boundaryCells_nodup saved.endpoints.1 saved.endpoints.2.1
      saved.endpoints.2.2.1 saved.endpoints.2.2.2)

/-- Select each actual saved outer cell's same original ordinary face once.

The cached coarse table supplies its original cell and exterior side.
The retained strict-interior certificate excludes removed branch cells,
so every row uses the original regular-face selector without preparing a
mesh, root owner, exterior or coordinate family.
-/
def prepareSides (saved : prepared.FrameSources frame walk) :
    Data.Vector.DependentVector (fun index : Fin saved.entries.length =>
      {face : Fin faces.regulars.length //
        (faces.regularAt face).cell = (saved.entries[index.val]'index.isLt).1}) :=
  Data.Vector.DependentVector.ofFn fun index =>
    let entry := saved.entries[index.val]'index.isLt
    have geometry := (saved.mem_entries entry).mp (List.getElem_mem index.isLt)
    frameCell_regular (faces := faces) saved.interior entry geometry.1 geometry.2

end FrameSources

end

/-- Put the saved frame sources in the exact signed order of the supplied original ambient walk.

The four original endpoint intervals and native key word are materialized
once and retained in the same result. Finite search reads only the existing
residual origins, returning a permutation of their zero-sheet source
representatives beside those exact caches. The supplied walk
identity identifies the same retained frame cache, not an analytic gluing
or coverage certificate. Interior branch holes are provided by its original
framed-bank certificate.
-/
def prepareFrameSources (prepared : assembly.BoundaryPreparation sides)
    (frame : AmbientFrame bank.grid)
    (walk : Walks.Walk bank.grid
      (point
        (bank.ambient).xLower
        (bank.ambient).yLower)
      (point
        (bank.ambient).xLower
        (bank.ambient).yLower))
    (walk_eq : walk = frame.boundary)
    (interior : ∀ hole : BranchHole bank, hole.cell.box.StrictInterior
      (bank.ambient)) :
    prepared.FrameSources frame walk := by
  let endpoints := frame.boundaryEndpoints bank.ambient_proper
  let entries := AmbientFrame.boundaryCells
    endpoints.1 endpoints.2.1 endpoints.2.2.1 endpoints.2.2.2
  let keys := entries.flatMap (fun entry => entry.2.edges chosenDepth entry.1.box)
  let sources := prepared.frameSourcePositions
  have complete := AmbientFrame.mem_boundaryCells
    endpoints.1 endpoints.2.1 endpoints.2.2.1 endpoints.2.2.2
  have unique := frameKeys_nodup (chosenDepth := chosenDepth) (exteriors := exteriors) interior entries
    (AmbientFrame.boundaryCells_nodup
      endpoints.1 endpoints.2.1 endpoints.2.2.1 endpoints.2.2.2)
    (fun entry member => (complete entry).mp member)
  let ordered := prepared.orderFrameSources sources rfl keys unique
    (fun key => prepared.frameKeys_mem_iff interior entries complete key)
  have native : keys = walk.refinedKeys chosenDepth :=
    (AmbientFrame.boundaryCells_refinedKeys frame chosenDepth
      endpoints.1 endpoints.2.1 endpoints.2.2.1 endpoints.2.2.2).trans
        (congrArg (fun saved => saved.refinedKeys chosenDepth) walk_eq).symm
  exact ⟨⟨endpoints, rfl⟩, ⟨entries, rfl⟩, ⟨keys, rfl, native, interior⟩, ordered⟩

/-- The supplied source list expands by literal ordered flat-map of the same cached occurrences. -/
private theorem frameSourceEdges_eq_flatMap (prepared : assembly.BoundaryPreparation sides)
    (positions : List (Fin assembly.triangulation.boundary.length)) :
    prepared.frameSourceEdges positions = positions.flatMap (fun position =>
      List.ofFn fun sheet : Fin degree.value =>
        identified.occurrenceEdge (prepared.origins.get position).occurrence sheet) := by
  have table := (OfFn.Basic.map_ofFn
    (function := fun source : Fin positions.length => positions[source.val]'source.isLt)
    (transform := fun position => List.ofFn fun sheet : Fin degree.value =>
      identified.occurrenceEdge (prepared.origins.get position).occurrence sheet)).symm.trans
        (congrArg (List.map (fun position => List.ofFn fun sheet : Fin degree.value =>
          identified.occurrenceEdge (prepared.origins.get position).occurrence sheet))
          (OfFn.Basic.ofFn_getElem positions))
  exact (congrArg List.flatten table).trans (Flatten.flatMap_eq _ _).symm

/-- Any exact reordering of the same saved frame sources retains the complete original occurrence-by-sheet boundary.

Each original source contributes its full original sheet family. Lifting
the source permutation moves whole blocks, so every signed occurrence and
sheet label is retained, including all components of the actual return
permutation. No single-cycle or coprimality assumption is used.
-/
theorem frame_reordering_ordered (prepared : assembly.BoundaryPreparation sides)
    (positions : List (Fin assembly.triangulation.boundary.length))
    (ordering : List.Perm positions prepared.frameSourcePositions) :
    Stokes.EdgeReordering prepared.frameEdges (prepared.frameSourceEdges positions) := by
  have blocks := Permutation.flatMap (fun position => List.ofFn fun sheet : Fin degree.value =>
    identified.occurrenceEdge (prepared.origins.get position).occurrence sheet) ordering
  have permutation : List.Perm (prepared.frameSourceEdges positions)
      (prepared.frameSourceEdges prepared.frameSourcePositions) :=
    Eq.mpr (congrArg₂ List.Perm (prepared.frameSourceEdges_eq_flatMap positions)
      (prepared.frameSourceEdges_eq_flatMap prepared.frameSourcePositions)) blocks
  exact (prepared.frame_reordering_sources prepared.frameSourcePositions rfl).trans
    (Stokes.EdgeReordering.ofPerm (Permutation.symm permutation))

namespace FrameSources

variable {prepared : assembly.BoundaryPreparation sides} {frame : AmbientFrame bank.grid}
  {walk : Walks.Walk bank.grid
    (point (bank.ambient).xLower (bank.ambient).yLower)
    (point (bank.ambient).xLower (bank.ambient).yLower)}

/-- The actual retained ordered source cache preserves the complete original residual all-sheet boundary. -/
theorem reordering (saved : prepared.FrameSources frame walk) :
    Stokes.EdgeReordering prepared.frameEdges (prepared.frameSourceEdges saved.positions) :=
  prepared.frame_reordering_ordered saved.positions saved.positions_permutation

end FrameSources

end Sewing.Vertices.Meshes.Incidence.BoundaryPreparation

end PuncturedFaces.CellMeshes.Refinement.Exteriors

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

end
