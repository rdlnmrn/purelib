module

import Purelib.Curves.Superelliptic.Branches.CollarFilling.Preparation.Images
import Purelib.Topology.Mesh.IndexedQuadrilaterals.CyclicRefinement
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Refinement
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Preparation.NativeBoundary
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates.Labels
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates.FacePositions
import Purelib.Topology.Mesh.IndexedQuadrilaterals.CyclicRefinement.Edges.Outer
import Purelib.Data.Fin.Family.Prefix
import Purelib.Data.List.Map
import Purelib.Topology.Surface.Sewing.VertexSewing

open Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.PuncturedFaces

/-! # Shared-label sides of the saved refined cap -/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Geometry.Rational (Box)
open Purelib.Data
open Purelib.Data.List
open Purelib.Data.Rat
open Purelib.Polynomial
open Purelib.RootIsolation
open Purelib.Topology.Mesh.IndexedQuadrilaterals
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Sewing
open Framed (ChartDomains)

variable {sheets : Nat}
  {DegreeShape : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original} {faces : PuncturedFaces domains.val.bank}
  {frames : Power.Grid.FrameBank domains.val.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : CellMeshes.Refinement cells}
  {exteriors : CellMeshes.Refinement.Exteriors refined}
  {neighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}
  {sewing : exteriors.Sewing} {vertices : CellMeshes.Refinement.VertexBank refined}
  {identified : sewing.Vertices vertices} {boundary : exteriors.HoleBoundary neighbors hole}
  {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {base : Fin sheets}
  {common : Nat} {fine : CellMeshes.Refinement cells (cells.depth + common)}
  {fineExteriors : CellMeshes.Refinement.Exteriors fine}
  {fineSewing : fineExteriors.Sewing}
  {fineVertices : CellMeshes.Refinement.VertexBank fine}

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

variable {cycle : lifted.Cycle base} {start : Nat} {square : Box}
  {overlaps : BranchOverlaps cycle start square}
  {budget : Fraction.Rational} {path : ParameterPath overlaps budget}
  {polygon : ParameterPath.Polygon path} {directions : polygon.CornerDirections}
  {collar : ParameterPath.Polygon.Collar polygon directions}
  {fineIdentified : fineSewing.Vertices fineVertices}
  {blockCount : Nat} {blockSizes : Nat → Nat} {blockTotal : Nat}
  {blockTotal_eq : blockTotal = Fin.Family.total blockCount blockSizes} {block : Fin blockCount}
  {blockSize_eq : collar.count = blockSizes block.val}

namespace ParameterPath.Polygon.Collar.SeparatedBalancedPreparation.PreparedCapAt

/-- Mapping a native triangle maps any one of its three original directed sides. -/
private theorem edge_map {source target : Nat} (labels : Fin source → Fin target)
    (triangle : Stokes.OrientedTriangle source) (side : Fin 3) :
    (VertexSewing.OrientedTriangle.map labels triangle).edge side =
      VertexSewing.OrientedEdge.map labels (triangle.edge side) := by
  unfold Stokes.OrientedTriangle.edge VertexSewing.OrientedTriangle.map VertexSewing.OrientedEdge.map
  split
  · rfl
  · split <;> rfl

/-- Lifting a local inner label appends it after the full shared prefix. -/
private theorem inner_above {shared count total localCount : Nat} {sizes : Nat → Nat} {block : Fin count}
    (total_eq : total = Fin.Family.total count sizes) (local_eq : localCount = sizes block.val)
    (inner : Fin localCount) (label : Fin (shared + total))
    (reading : label = Fin.cast (congrArg (Nat.add shared) total_eq.symm)
      (Fin.Family.lift shared count sizes block
        (Fin.cast (congrArg (Nat.add shared) local_eq) (Fin.natAdd shared inner)))) :
    shared ≤ label.val := by
  let localIndex := Fin.cast local_eq inner
  have input : Fin.cast (congrArg (Nat.add shared) local_eq) (Fin.natAdd shared inner) =
      Fin.natAdd shared localIndex := Fin.ext rfl
  have lifted := (congrArg (Fin.Family.lift shared count sizes block) input).trans
    (Fin.Family.lift_inner shared count sizes block localIndex)
  have scalar : label.val = shared + (Fin.Family.encode count sizes ⟨block, localIndex⟩).val :=
    congrArg Fin.val (reading.trans (congrArg (Fin.cast (congrArg (Nat.add shared) total_eq.symm)) lifted))
  exact scalar.symm ▸ Nat.le_add_right shared _

/-- A cap side with two shared labels retains its original collar row and outer fan.

The face decoder locates the native annular occurrence. An inner vertex
would have an appended label, so the occurrence is a fan face and the
directed side is its first side.
-/
theorem shared_edge_location
    (prepared : PreparedCapAt path polygon collar common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    (face : Fin prepared.triangles.length) (side : Fin 3)
    (startShared : ((prepared.indexed.triangulation.faces face).edge side).start.val < fineVertices.count)
    (finishShared : ((prepared.indexed.triangulation.faces face).edge side).finish.val < fineVertices.count) :
    ∃ (row : Fin collar.count) (fan : Fin (prepared.interior + 1)),
      prepared.decodeFace face = Sum.inl ⟨row, fan.castSucc⟩ ∧ side = 0 := by
  let filling := prepared.subdivisionTail.fillingTail
  let result := filling.closureTail.labelledResult
  let labels := prepared.labels
  let source := prepared.sourceFace face
  have faceRead := (prepared.indexed.triangulation_faces face).trans (prepared.indexed_face face)
  have edgeRead := (congrArg (fun triangle => triangle.edge side) faceRead).trans (edge_map labels source side)
  have innerLabel (inner : Fin collar.count) :
      fineVertices.count ≤ (labels (retainVertex prepared.interior (innerIndex inner))).val := by
    have read := prepared.inner_label inner
    exact inner_above blockTotal_eq blockSize_eq inner _
      (read.trans (result.2.1.1.property (Fin.natAdd fineVertices.count inner)))
  have noStart (inner : Fin collar.count) :
      (source.edge side).start ≠ retainVertex prepared.interior (innerIndex inner) :=
    fun same => Nat.not_le_of_gt startShared
      ((innerLabel inner).trans_eq
        (congrArg Fin.val ((congrArg labels same).symm.trans (congrArg Stokes.OrientedEdge.start edgeRead).symm)))
  have noFinish (inner : Fin collar.count) :
      (source.edge side).finish ≠ retainVertex prepared.interior (innerIndex inner) :=
    fun same => Nat.not_le_of_gt finishShared
      ((innerLabel inner).trans_eq
        (congrArg Fin.val ((congrArg labels same).symm.trans (congrArg Stokes.OrientedEdge.finish edgeRead).symm)))
  have decoded := prepared.sourceFace_decode face
  cases position : prepared.decodeFace face with
  | inl selected =>
    rw [position] at decoded
    let rows := filling.rows
    let row := rows.row selected.1
    let triangle := row.patch.1 (Fin.cast row.faceCount.symm selected.2)
    have nativeRead : source = triangle := decoded
    have start (inner : Fin collar.count) :
        (triangle.edge side).start ≠ retainVertex prepared.interior (innerIndex inner) :=
      fun same => noStart inner ((congrArg (fun face => (face.edge side).start) nativeRead).trans same)
    have finish (inner : Fin collar.count) :
        (triangle.edge side).finish ≠ retainVertex prepared.interior (innerIndex inner) :=
      fun same => noFinish inner ((congrArg (fun face => (face.edge side).finish) nativeRead).trans same)
    obtain ⟨fan, fanRead, sideRead⟩ := CyclicOuterRefinement.row_outer_side row selected.2 side start finish
    let occurrence (localFace : Fin (prepared.interior + 2)) :
        Fin.Family.Coordinate collar.count (fun _ => prepared.interior + 2) := ⟨selected.1, localFace⟩
    have same : selected = occurrence fan.castSucc := congrArg occurrence fanRead
    exact ⟨selected.1, fan, congrArg Sum.inl same, sideRead⟩
  | inr selected =>
    rw [position] at decoded
    let lift := fun vertex => retainVertex prepared.interior (innerIndex (Fin.cast collar.count_eq.symm vertex))
    let filled := filling.inner.2.val.1.val.faces selected
    have nativeRead : source = VertexSewing.OrientedTriangle.map lift filled := decoded
    have point := (congrArg (fun face => (face.edge side).start) nativeRead).trans
      (congrArg Stokes.OrientedEdge.start (edge_map lift filled side))
    exact (noStart (Fin.cast collar.count_eq.symm (filled.edge side).start) point).elim

/-- Read the original collar row and outer fan of a cap side with two shared labels.

This selects both bounded indices from the saved face decoder. It retains
the original decoded occurrence and the orientation of its outer side.
-/
def sharedEdgePosition
    (prepared : PreparedCapAt path polygon collar common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    (face : Fin prepared.triangles.length) (side : Fin 3)
    (startShared : ((prepared.indexed.triangulation.faces face).edge side).start.val < fineVertices.count)
    (finishShared : ((prepared.indexed.triangulation.faces face).edge side).finish.val < fineVertices.count) :
    {location : Fin.Family.Coordinate collar.count (fun _ => prepared.interior + 1) //
      prepared.decodeFace face = Sum.inl ⟨location.1, location.2.castSucc⟩ ∧ side = 0} := by
  have location := prepared.shared_edge_location face side startShared finishShared
  cases decoded : prepared.decodeFace face with
  | inl selected =>
    have native : selected.2.val < prepared.interior + 1 ∧ side = 0 := by
      obtain ⟨row, fan, reading, sideRead⟩ := location
      have same := Sum.inl.inj (decoded.symm.trans reading)
      have value := congrArg
        (fun occurrence : Fin.Family.Coordinate collar.count (fun _ => prepared.interior + 2) =>
          occurrence.2.val) same
      exact ⟨value.symm ▸ fan.isLt, sideRead⟩
    let fan : Fin (prepared.interior + 1) := ⟨selected.2.val, native.1⟩
    have same : selected.2 = fan.castSucc := Fin.ext rfl
    let occurrence (localFace : Fin (prepared.interior + 2)) :
        Fin.Family.Coordinate collar.count (fun _ => prepared.interior + 2) := ⟨selected.1, localFace⟩
    exact ⟨⟨selected.1, fan⟩, congrArg Sum.inl (congrArg occurrence same), native.2⟩
  | inr selected =>
    have impossible : False := by
      obtain ⟨row, fan, reading, _⟩ := location
      have clash := decoded.symm.trans reading
      cases clash
    exact impossible.elim

/-- A mapped cap side with two shared endpoints lies on that same cap's outer boundary.

The saved cap face decoder retains the native annular row or inner
filling. Any unchanged inner endpoint has an appended label, so the
side lies in the original outer fan. The saved boundary comparison maps
the same directed edge under the retained common label vector.
-/
theorem shared_edge_mem
    (prepared : PreparedCapAt path polygon collar common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    (face : Fin prepared.triangles.length) (side : Fin 3)
    (startShared : ((prepared.indexed.triangulation.faces face).edge side).start.val < fineVertices.count)
    (finishShared : ((prepared.indexed.triangulation.faces face).edge side).finish.val < fineVertices.count) :
    (prepared.indexed.triangulation.faces face).edge side ∈ prepared.indexed.triangulation.boundary := by
  let rows := prepared.subdivisionTail.fillingTail.rows
  let labels := prepared.labels
  let source := prepared.sourceFace face
  let positive := polygon.joinedReadings_pos.trans_eq collar.count_eq.symm
  have faceRead := (prepared.indexed.triangulation_faces face).trans (prepared.indexed_face face)
  have edgeRead := (congrArg (fun triangle => triangle.edge side) faceRead).trans (edge_map labels source side)
  obtain ⟨row, fan, location, sideRead⟩ := prepared.shared_edge_location face side startShared finishShared
  have nativeRead := prepared.sourceFace_decode face
  rw [location] at nativeRead
  have occurrence := (congrArg (fun triangle => triangle.edge side) nativeRead).trans
    (congrArg (fun selected =>
      ((rows.row row).patch.1 (Fin.cast (rows.row row).faceCount.symm fan.castSucc)).edge selected) sideRead)
  have rawMember : source.edge side ∈ refinedOuterBoundary positive prepared.interior :=
    Eq.mpr (congrArg (fun edge => edge ∈ refinedOuterBoundary positive prepared.interior) occurrence)
      (CyclicOuterRefinement.row_fan_edge_mem rows row fan)
  have mapped := prepared.native_boundary_reordering
  have mappedMember : VertexSewing.OrientedEdge.map labels (source.edge side) ∈
      prepared.indexed.triangulation.boundary :=
    (Stokes.EdgeReordering.mem_iff mapped _).mpr (Map.mem_map_of_mem rawMember)
  exact Eq.mpr (congrArg (fun edge => edge ∈ prepared.indexed.triangulation.boundary) edgeRead) mappedMember

end ParameterPath.Polygon.Collar.SeparatedBalancedPreparation.PreparedCapAt

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

end
