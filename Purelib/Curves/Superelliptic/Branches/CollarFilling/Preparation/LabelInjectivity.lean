module

public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Preparation.Images
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Preparation
public import Purelib.Topology.Mesh.IndexedQuadrilaterals.CyclicRefinement
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Refinement
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Preparation.NativeBoundary
import Purelib.Curves.Superelliptic.Branches.MeshBoundary.Partition.Targets
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates.Labels
import Purelib.Topology.Mesh.IndexedQuadrilaterals.CyclicRefinement.Edges.OuterVertices
import Purelib.Data.Fin.Family.Prefix
import Purelib.Data.List.Map
import Purelib.Data.List.Nodup
import Purelib.Data.List.Permutation
import Purelib.Data.List.Reverse
import Purelib.Topology.Surface.Sewing.VertexSewing

open Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.PuncturedFaces

/-! # Injectivity of the same saved refined cap labels -/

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

/-- Reversing the mapped inward word gives the same original target vertices in reversed order. -/
private theorem reverse_starts {shared total : Nat} (word : List (Stokes.OrientedEdge shared)) :
    (((word.map (VertexSewing.OrientedEdge.map (Fin.castAdd total))).reverse.map
      Stokes.OrientedEdge.reverse).map Stokes.OrientedEdge.start) =
      ((word.map Stokes.OrientedEdge.finish).map (Fin.castAdd total)).reverse := by
  rw [Map.map_map, Reverse.map_reverse, Map.map_map, Map.map_map]
  rfl

/-- The ordered list of mapped native outer sources reads exactly the shared target vertices up to reordering. -/
private theorem outer_source_order {source shared total : Nat}
    (native : List (Stokes.OrientedEdge source)) (labels : Fin source → Fin (shared + total))
    (ambient : List (Stokes.OrientedEdge shared)) (mapped : List (Stokes.OrientedEdge (shared + total)))
    (nativeRead : Stokes.EdgeReordering mapped (native.map (VertexSewing.OrientedEdge.map labels)))
    (ambientRead : Stokes.EdgeReordering mapped
      ((ambient.map (VertexSewing.OrientedEdge.map (Fin.castAdd total))).reverse.map Stokes.OrientedEdge.reverse)) :
    List.Perm ((native.map Stokes.OrientedEdge.start).map labels)
      ((ambient.map Stokes.OrientedEdge.finish).map (Fin.castAdd total)).reverse := by
  have starts : ((native.map Stokes.OrientedEdge.start).map labels) =
      ((native.map (VertexSewing.OrientedEdge.map labels)).map Stokes.OrientedEdge.start) := by
    rw [Map.map_map, Map.map_map]
    rfl
  exact (List.Perm.of_eq starts).trans
    ((Permutation.map Stokes.OrientedEdge.start (nativeRead.symm.trans ambientRead).toPerm).trans
      (List.Perm.of_eq (reverse_starts ambient)))

/-- The absence of label repetitions across the saved inner prefix and outer word identifies all native vertices. -/
private theorem injective_from_rows {count interior shared total : Nat} {positive : 0 < count}
    (rows : CyclicOuterRefinement positive interior)
    (labels : Fin (refinedVertexCount count interior) → Fin (shared + total))
    (unique : ((refinedOuterBoundary positive interior).map Stokes.OrientedEdge.start |>.map labels).Nodup)
    (outer : ∀ vertex ∈ (refinedOuterBoundary positive interior).map Stokes.OrientedEdge.start,
      (labels vertex).val < shared)
    (inner : ∀ index : Fin count, shared ≤ (labels (retainVertex interior (innerIndex index))).val)
    (inner_injective :
      Function.Injective (fun index : Fin count => labels (retainVertex interior (innerIndex index)))) :
    Function.Injective labels := by
  intro first last same
  rcases rows.inner_or_outer_source first with ⟨i, firstRead⟩ | firstMember
  · rcases rows.inner_or_outer_source last with ⟨j, lastRead⟩ | lastMember
    · have images := (congrArg labels firstRead).symm.trans (same.trans (congrArg labels lastRead))
      exact firstRead.trans ((congrArg (fun index => retainVertex interior (innerIndex index))
        (inner_injective images)).trans lastRead.symm)
    · have values := (congrArg labels firstRead).symm.trans same
      exact (Nat.not_le_of_gt (outer last lastMember) ((inner i).trans_eq (congrArg Fin.val values))).elim
  · rcases rows.inner_or_outer_source last with ⟨j, lastRead⟩ | lastMember
    · have values := (congrArg labels lastRead).symm.trans same.symm
      exact (Nat.not_le_of_gt (outer first firstMember) ((inner j).trans_eq (congrArg Fin.val values))).elim
    · exact Nodup.eq_of_map_eq_of_mem labels unique firstMember lastMember same

/-- The actual common labels of one saved cap distinguish every original native vertex.

Its mapped outer starts read exactly the distinct original inward
targets in reverse. The unchanged inner vertices map through their same
bounded appended block, disjoint from the shared outer word.
-/
theorem labels_injective
    (cap : PreparedCapAt path polygon collar common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    (boundary : fineExteriors.HoleBoundary neighbors hole) : Function.Injective (fun vertex => cap.labels vertex) := by
  let rows := cap.subdivisionTail.fillingTail.rows
  let positive := polygon.joinedReadings_pos.trans_eq collar.count_eq.symm
  let labels := cap.labels
  let shared := fineVertices.count
  let embed : Fin shared → Fin (shared + blockTotal) := Fin.castAdd blockTotal
  let inward := boundary.indexedEdges fineIdentified
  let native := refinedOuterBoundary positive cap.interior
  let mapped := cap.indexed.triangulation.boundary
  have nativeRead := cap.native_boundary_reordering
  have ambientRead := cap.boundary_reordering boundary
  have ordering := outer_source_order (total := blockTotal) native (fun vertex => labels vertex)
    inward mapped nativeRead ambientRead
  have embedding : Function.Injective embed := fun _ _ same =>
    Fin.ext (congrArg (fun vertex : Fin (shared + blockTotal) => vertex.val) same)
  have ambientUnique := boundary.indexedEdges_targets_nodup fineIdentified
  have unique := Permutation.nodup (Permutation.symm ordering)
    (Nodup.reverse (Nodup.nodup_map_of_injective embedding ambientUnique))
  have outerShared (vertex : Fin (refinedVertexCount collar.count cap.interior))
      (member : vertex ∈ native.map Stokes.OrientedEdge.start) : (labels vertex).val < shared := by
    have image := (Permutation.mem_iff ordering (labels vertex)).mp (Map.mem_map_of_mem member)
    obtain ⟨ambient, _, reading⟩ := Map.mem_map.mp ((Reverse.mem_reverse _).mp image)
    have value : ambient.val = (labels vertex).val :=
      congrArg (fun vertex : Fin (shared + blockTotal) => vertex.val) reading
    exact Eq.mp (congrArg (fun position => position < shared) value) ambient.isLt
  let castLocal := Fin.cast (congrArg (Nat.add shared) blockSize_eq)
  let propagate := Fin.cast (congrArg (Nat.add shared) blockTotal_eq.symm)
  let labelRow := cap.subdivisionTail.fillingTail.closureTail.labelledResult.2.1
  let innerIndexOf (index : Fin collar.count) := Fin.cast blockSize_eq index
  let readInner (index : Fin collar.count) :=
    propagate (Fin.natAdd shared (Fin.Family.encode blockCount blockSizes
      ⟨block, innerIndexOf index⟩))
  have innerRead (index : Fin collar.count) : labels (retainVertex cap.interior (innerIndex index)) =
      readInner index := by
    have localRead : castLocal (Fin.natAdd shared index) = Fin.natAdd shared (innerIndexOf index) := Fin.ext rfl
    have original := cap.inner_label index
    exact original.trans ((labelRow.1.property _).trans
      (congrArg propagate ((congrArg (Fin.Family.lift shared blockCount blockSizes block) localRead).trans
        (Fin.Family.lift_inner shared blockCount blockSizes block (innerIndexOf index)))))
  have innerAbove (index : Fin collar.count) :
      shared ≤ (labels (retainVertex cap.interior (innerIndex index))).val :=
    (Nat.le_add_right shared _).trans_eq (congrArg Fin.val (innerRead index)).symm
  have oneToOne : Function.Injective (fun index : Fin collar.count =>
      labels (retainVertex cap.interior (innerIndex index))) := by
    intro first last same
    have values := congrArg (fun item : Fin (shared + blockTotal) => item.val)
      ((innerRead first).symm.trans (same.trans (innerRead last)))
    have encoded : Fin.Family.encode blockCount blockSizes ⟨block, innerIndexOf first⟩ =
        Fin.Family.encode blockCount blockSizes ⟨block, innerIndexOf last⟩ :=
      Fin.ext (Nat.add_left_cancel values)
    have coordinates := (Fin.Family.decode_encode blockCount blockSizes
      ⟨block, innerIndexOf first⟩).symm.trans
        ((congrArg (Fin.Family.decode blockCount blockSizes) encoded).trans
          (Fin.Family.decode_encode blockCount blockSizes ⟨block, innerIndexOf last⟩))
    exact Fin.ext (congrArg (fun code : Fin.Family.Coordinate blockCount blockSizes =>
      code.2.val) coordinates)
  exact injective_from_rows rows (fun vertex => labels vertex) unique outerShared innerAbove oneToOne

end ParameterPath.Polygon.Collar.SeparatedBalancedPreparation.PreparedCapAt

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

end
