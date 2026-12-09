module

public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Refinement
import Purelib.Topology.Mesh.IndexedQuadrilaterals.CyclicRefinement.Edges
import Purelib.Topology.Polygon.Stokes.Append.Occurrences
import Purelib.Topology.Polygon.Stokes.Occurrences
import Purelib.Topology.Mesh.EdgeCancellation.Boundary
import Purelib.Topology.Mesh.EdgeCancellation.PairedBoundary
import Purelib.Topology.Surface.Sewing.VertexSewing
import Purelib.Geometry.Rational.Triangulation.Edges
import Purelib.Data.List.Map
import Purelib.Data.List.Reverse
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Membership

/-! Directed occurrence uniqueness for the same saved refined annulus and
its original mapped inner filling. The opposite retained inner boundary
excludes every cross-bank directed duplicate before attachment. -/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Fin.Cyclic
open Purelib.Polynomial
open Purelib.RootIsolation
open Purelib.Geometry
open Purelib.Topology.Polygon
open Purelib.Topology.Mesh
open Purelib.Topology.Surface.Sewing
open Framed (ChartDomains)

variable {sheets : Nat}
  {DegreeShape : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original} {faces : PuncturedFaces domains.val.bank}
  {frames : Power.Grid.FrameBank domains.val.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : PuncturedFaces.CellMeshes.Refinement cells}
  {exteriors : PuncturedFaces.CellMeshes.Refinement.Exteriors refined}
  {neighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}
  {sewing : exteriors.Sewing} {vertices : PuncturedFaces.CellMeshes.Refinement.VertexBank refined}
  {identified : sewing.Vertices vertices} {boundary : exteriors.HoleBoundary neighbors hole}
  {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {base : Fin sheets}

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

namespace ParameterPath.Polygon

variable {cycle : lifted.Cycle base} {start : Nat} {requested : Fraction.Rational}
  {square : Rational.Box} {overlaps : BranchOverlaps cycle start square} {path : ParameterPath overlaps requested}

namespace Collar

open Purelib.Data.List
open Purelib.Geometry.Rational.Affine

namespace InnerFilling

open IndexedQuadrilaterals
open Purelib.Topology.Surface.Sewing.SewingTree
open Purelib.Topology.Surface.Sewing.PolygonSewing.PolygonStokes (BoundarySplit)

/-- The original inner-label embedding preserves its exact bounded raw coordinate. -/
theorem inner_labels_injective (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) (interior : Nat) :
    Function.Injective (fun vertex : Fin polygon.joinedReadings.length =>
      retainVertex interior (innerIndex (Fin.cast collar.count_eq.symm vertex))) := by
  intro first last same
  have retained := retainVertex_injective interior same
  have values := congrArg Fin.val retained
  change collar.count + first.val = collar.count + last.val at values
  exact Fin.ext (Nat.add_left_cancel values)

/-- Each supplied mapped face-side reads the same original raw side through the old-label embedding. -/
private theorem inward_edge_read (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions)
    {values : Data.Vector (Fin polygon.joinedReadings.length) (collar.count - 3 + 3)}
    (filled : InnerFilling polygon collar values) (interior : Nat)
    (inward : Stokes.Triangulation (refinedVertexCount collar.count interior) (collar.count - 3 + 1))
    (inward_eq : inward = inRefinement polygon collar filled interior)
    (face : Fin (collar.count - 3 + 1)) (side : Fin 3) :
    (inward.faces face).edge side = VertexSewing.OrientedEdge.map
      (fun vertex => retainVertex interior (innerIndex (Fin.cast collar.count_eq.symm vertex)))
        ((filled.val.1.val.faces face).edge side) := by
  have triangleRead := (congrArg (fun mesh => mesh.faces face) inward_eq).trans
    (inRefinement_faces polygon collar filled interior face)
  apply (congrArg (fun triangle => triangle.edge side) triangleRead).trans
  dsimp only [Stokes.OrientedTriangle.edge, VertexSewing.OrientedTriangle.map,
    VertexSewing.OrientedEdge.map]
  split
  · rfl
  · split <;> rfl

/-- The same original positive indexed filling distinguishes every directed face-side occurrence after mapping. -/
private theorem inward_face_edge_injective (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions)
    {values : Data.Vector (Fin polygon.joinedReadings.length) (collar.count - 3 + 3)}
    (filled : InnerFilling polygon collar values) (interior : Nat)
    (inward : Stokes.Triangulation (refinedVertexCount collar.count interior) (collar.count - 3 + 1))
    (inward_eq : inward = inRefinement polygon collar filled interior)
    (first : Fin (collar.count - 3 + 1)) (firstSide : Fin 3)
    (last : Fin (collar.count - 3 + 1)) (lastSide : Fin 3)
    (same : (inward.faces first).edge firstSide = (inward.faces last).edge lastSide) :
    first = last ∧ firstSide = lastSide := by
  have mapped := (inward_edge_read polygon collar filled interior inward inward_eq first firstSide).symm.trans
    (same.trans (inward_edge_read polygon collar filled interior inward inward_eq last lastSide))
  have original := VertexSewing.OrientedEdge.map_injective
    (fun vertex => retainVertex interior (innerIndex (Fin.cast collar.count_eq.symm vertex)))
    (inner_labels_injective polygon collar interior) mapped
  exact Rational.Triangulation.face_edge_injective (fun index => collar.inner index)
    filled.val.1.val filled.val.1.property.2 filled.property first firstSide last lastSide original

/-- The same mapped original filling has no repeated directed face-side occurrence. -/
private theorem inward_unique (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions)
    {values : Data.Vector (Fin polygon.joinedReadings.length) (collar.count - 3 + 3)}
    (filled : InnerFilling polygon collar values) (interior : Nat)
    (inward : Stokes.Triangulation (refinedVertexCount collar.count interior) (collar.count - 3 + 1))
    (inward_eq : inward = inRefinement polygon collar filled interior) :
    (Stokes.triangleEdgeOccurrences inward.faces).Nodup :=
  Stokes.triangleEdgeOccurrences_nodup inward.faces
    (inward_face_edge_injective polygon collar filled interior inward inward_eq)

/-- Positivity of the original retained filling excludes loops in each mapped original side. -/
private theorem inward_nonloop (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions)
    {values : Data.Vector (Fin polygon.joinedReadings.length) (collar.count - 3 + 3)}
    (filled : InnerFilling polygon collar values) (interior : Nat)
    (inward : Stokes.Triangulation (refinedVertexCount collar.count interior) (collar.count - 3 + 1))
    (inward_eq : inward = inRefinement polygon collar filled interior)
    (edge : Stokes.OrientedEdge (refinedVertexCount collar.count interior))
    (member : edge ∈ Stokes.triangleEdgeOccurrences inward.faces) : edge.start ≠ edge.finish := by
  rcases (Stokes.triangleEdgeOccurrences_mem_iff _ _).mp member with ⟨face, side, same⟩
  let original := (filled.val.1.val.faces face).edge side
  have edgeRead := (inward_edge_read polygon collar filled interior inward inward_eq face side).symm.trans same
  have originalMember : original ∈ (filled.val.1.val.faces face).boundary :=
    (Stokes.OrientedTriangle.boundary_mem_iff _ _).mpr ⟨side, rfl⟩
  have apart := Rational.Triangulation.boundary_edge_coordinates_ne (fun index => collar.inner index)
    (filled.val.1.val.faces face) (filled.val.1.property.2 face) original originalMember
  intro loop
  have mapped := (congrArg Stokes.OrientedEdge.start edgeRead).trans
    (loop.trans (congrArg Stokes.OrientedEdge.finish edgeRead).symm)
  have originalEqual := inner_labels_injective polygon collar interior mapped
  exact apart (congrArg (fun index => collar.inner index) originalEqual)

/-- The supplied same mapped filling retains its opposite inner boundary without an opposite pair. -/
private theorem inward_reduced (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions)
    (values : Data.Vector (Fin polygon.joinedReadings.length) (collar.count - 3 + 3))
    (word_eq : values = innerWord polygon collar) (filled : InnerFilling polygon collar values) (interior : Nat)
    (inward : Stokes.Triangulation (refinedVertexCount collar.count interior) (collar.count - 3 + 1))
    (inward_eq : inward = inRefinement polygon collar filled interior) :
    inward.boundary.Pairwise (fun first last => first ≠ last.reverse) := by
  let positive := polygon.joinedReadings_pos.trans_eq collar.count_eq.symm
  have large : 3 ≤ collar.count :=
    (Nat.le_trans (by decide : 3 ≤ 4) polygon.joinedReadings_length_ge_four).trans_eq collar.count_eq.symm
  have boundaryRead := (congrArg Stokes.Triangulation.boundary inward_eq).trans
    (inRefinement_boundary_eq polygon collar values word_eq filled interior)
  have forward : ∀ edge ∈ inward.boundary, edge.reverse ∈ retainedInnerBoundary positive interior := by
    intro edge member
    have mapped := Eq.mp (congrArg (fun edges => edge ∈ edges) boundaryRead) member
    rcases Map.mem_map.mp mapped with ⟨original, originalMember, selected⟩
    have retained := (Reverse.mem_reverse _).mp originalMember
    have reading : original = edge.reverse :=
      (Stokes.OrientedEdge.reverse_reverse original).symm.trans
        (congrArg Stokes.OrientedEdge.reverse selected)
    exact Eq.mp (congrArg (fun current => current ∈ retainedInnerBoundary positive interior) reading) retained
  apply EdgeCancellation.reduced_of_reverse_absent
  intro edge member reversed
  exact CyclicOuterRefinement.physical_reverse_absent large edge.reverse
    (Membership.mem_append.mpr (Or.inr (forward edge member)))
    (Membership.mem_append.mpr (Or.inr (forward edge.reverse reversed)))

/-- The saved refined annulus and same mapped filling have disjoint directed occurrence banks.

Every filling side has two retained inner labels. The only such row side
is the original forward inner boundary. Its opposite survives in the
filling boundary, so reduced duplicate-free filling incidence excludes it.
-/
private theorem rows_inward_disjoint (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions)
    (values : Data.Vector (Fin polygon.joinedReadings.length) (collar.count - 3 + 3))
    (word_eq : values = innerWord polygon collar) (filled : InnerFilling polygon collar values) (interior : Nat)
    (rows : CyclicOuterRefinement (polygon.joinedReadings_pos.trans_eq collar.count_eq.symm) interior)
    (inward : Stokes.Triangulation (refinedVertexCount collar.count interior) (collar.count - 3 + 1))
    (inward_eq : inward = inRefinement polygon collar filled interior)
    (rowFace : Fin (Fin.Family.total collar.count (fun _ => interior + 2))) (rowSide : Fin 3)
    (innerFace : Fin (collar.count - 3 + 1)) (innerSide : Fin 3) :
    (rows.mesh.faces rowFace).edge rowSide ≠ (inward.faces innerFace).edge innerSide := by
  intro same
  let positive := polygon.joinedReadings_pos.trans_eq collar.count_eq.symm
  let edge := (inward.faces innerFace).edge innerSide
  let original := (filled.val.1.val.faces innerFace).edge innerSide
  let first := Fin.cast collar.count_eq.symm original.start
  let last := Fin.cast collar.count_eq.symm original.finish
  have edgeRead : edge = (⟨retainVertex interior (innerIndex first),
      retainVertex interior (innerIndex last)⟩ : Stokes.OrientedEdge _) :=
    inward_edge_read polygon collar filled interior inward inward_eq innerFace innerSide
  have rowMember : edge ∈ Stokes.triangleEdgeOccurrences rows.mesh.faces :=
    (Stokes.triangleEdgeOccurrences_mem_iff _ _).mpr ⟨rowFace, rowSide, same⟩
  have innerMember : edge ∈ Stokes.triangleEdgeOccurrences inward.faces :=
    (Stokes.triangleEdgeOccurrences_mem_iff _ _).mpr ⟨innerFace, innerSide, rfl⟩
  have next := rows.inner_edge_of_occurrence first last
    (Eq.mp (congrArg (fun current => current ∈ Stokes.triangleEdgeOccurrences rows.mesh.faces) edgeRead) rowMember)
  have forwardMember : edge ∈ retainedInnerBoundary positive interior := by
    apply OfFn.Basic.mem_ofFn.mpr
    refine ⟨first, ?_⟩
    exact (congrArg (fun vertex => (⟨retainVertex interior (innerIndex first),
      retainVertex interior (innerIndex vertex)⟩ : Stokes.OrientedEdge _)) next.symm).trans edgeRead.symm
  have oppositeMember : edge.reverse ∈
      (retainedInnerBoundary positive interior).reverse.map Stokes.OrientedEdge.reverse :=
    Map.mem_map.mpr ⟨edge, (Reverse.mem_reverse _).mpr forwardMember, rfl⟩
  have boundaryRead := (congrArg Stokes.Triangulation.boundary inward_eq).trans
    (inRefinement_boundary_eq polygon collar values word_eq filled interior)
  have boundaryMember : edge.reverse ∈ inward.boundary :=
    Eq.mpr (congrArg (fun edges => edge.reverse ∈ edges) boundaryRead) oppositeMember
  have absent := ((inward.boundary_mem_iff
    (inward_unique polygon collar filled interior inward inward_eq)
    (inward_nonloop polygon collar filled interior inward inward_eq)
    (inward_reduced polygon collar values word_eq filled interior inward inward_eq) edge.reverse).mp
      boundaryMember).2
  exact absent (Eq.mpr (congrArg (fun current => current ∈ Stokes.triangleEdgeOccurrences inward.faces)
    (Stokes.OrientedEdge.reverse_reverse edge)) innerMember)

/-- The same actual closed refined filling has no repeated directed original face-side occurrence.

The retained row and mapped filling banks are individually injective.
Their only possible common labels lie on the original inner boundary,
whose two opposite retained orientations exclude a directed duplicate.
-/
theorem refined_edgeOccurrences_nodup (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions)
    (values : Data.Vector (Fin polygon.joinedReadings.length) (collar.count - 3 + 3))
    (word_eq : values = innerWord polygon collar) (filled : InnerFilling polygon collar values) (interior : Nat)
    (rows : CyclicOuterRefinement (polygon.joinedReadings_pos.trans_eq collar.count_eq.symm) interior)
    (cut : SewnPatch rows.mesh.faces) (same : cut = rows.sewRows.val)
    (pair : (first : {split : BoundarySplit cut.boundary // split.edge =
      CyclicOuterRefinement.sourceRadial interior ⟨0, (polygon.joinedReadings_pos.trans_eq collar.count_eq.symm)⟩}) ×
        {second : BoundarySplit first.val.rest // second.edge =
          (CyclicOuterRefinement.sourceRadial interior ⟨0, (polygon.joinedReadings_pos.trans_eq
              collar.count_eq.symm)⟩).reverse})
    (pair_eq : pair = rows.closingPair cut same) (cancelled : EdgeCancellation cut.boundary)
    (cancelled_eq : cancelled = rows.closingCancellation ((Nat.le_trans (by decide : 3 ≤ 4)
        polygon.joinedReadings_length_ge_four).trans_eq collar.count_eq.symm) cut same pair pair_eq)
    (inward : Stokes.Triangulation (refinedVertexCount collar.count interior) (collar.count - 3 + 1))
    (inward_eq : inward = inRefinement polygon collar filled interior)
    (outerEdges innerEdges : List (Stokes.OrientedEdge (refinedVertexCount collar.count interior)))
    (outer_eq : outerEdges = refinedOuterBoundary (polygon.joinedReadings_pos.trans_eq collar.count_eq.symm) interior)
    (inner_eq : innerEdges = retainedInnerBoundary (polygon.joinedReadings_pos.trans_eq collar.count_eq.symm) interior)
    (closed : Stokes.Triangulation (refinedVertexCount collar.count interior)
      ((Fin.Family.total collar.count (fun _ => interior + 2)) + (collar.count - 3 + 1)))
    (closed_eq : closed = closeRefinedBoundary polygon collar values word_eq filled interior rows cut same pair pair_eq
        cancelled cancelled_eq inward inward_eq outerEdges innerEdges outer_eq inner_eq) :
    (Stokes.triangleEdgeOccurrences closed.faces).Nodup := by
  have large : 3 ≤ collar.count :=
    (Nat.le_trans (by decide : 3 ≤ 4) polygon.joinedReadings_length_ge_four).trans_eq collar.count_eq.symm
  have facesRead : ∀ face, closed.faces face =
      (Stokes.Triangulation.append (Fin.Family.total collar.count (fun _ => interior + 2))
        (collar.count - 3 + 1) rows.mesh inward).faces face := by
    intro face
    exact (congrArg (fun mesh => mesh.faces face) closed_eq).trans
      (closeRefinedBoundary_faces polygon collar values word_eq filled interior rows cut same pair pair_eq cancelled
        cancelled_eq inward inward_eq outerEdges innerEdges outer_eq inner_eq face)
  have original := Stokes.Triangulation.append_edgeOccurrences_nodup rows.mesh inward
    (rows.face_edge_injective large)
    (inward_face_edge_injective polygon collar filled interior inward inward_eq)
    (rows_inward_disjoint polygon collar values word_eq filled interior rows inward inward_eq)
  exact Eq.mpr (congrArg (fun edges => edges.Nodup)
    (Stokes.triangleEdgeOccurrences_congr facesRead)) original

/-- Every actual directed face-side occurrence of the same closed refined filling has distinct endpoint labels. -/
theorem refined_edgeOccurrences_nonloop (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions)
    (values : Data.Vector (Fin polygon.joinedReadings.length) (collar.count - 3 + 3))
    (word_eq : values = innerWord polygon collar) (filled : InnerFilling polygon collar values) (interior : Nat)
    (rows : CyclicOuterRefinement (polygon.joinedReadings_pos.trans_eq collar.count_eq.symm) interior)
    (cut : SewnPatch rows.mesh.faces) (same : cut = rows.sewRows.val)
    (pair : (first : {split : BoundarySplit cut.boundary // split.edge =
      CyclicOuterRefinement.sourceRadial interior ⟨0, (polygon.joinedReadings_pos.trans_eq collar.count_eq.symm)⟩}) ×
        {second : BoundarySplit first.val.rest // second.edge =
          (CyclicOuterRefinement.sourceRadial interior ⟨0, (polygon.joinedReadings_pos.trans_eq
              collar.count_eq.symm)⟩).reverse})
    (pair_eq : pair = rows.closingPair cut same) (cancelled : EdgeCancellation cut.boundary)
    (cancelled_eq : cancelled = rows.closingCancellation ((Nat.le_trans (by decide : 3 ≤ 4)
        polygon.joinedReadings_length_ge_four).trans_eq collar.count_eq.symm) cut same pair pair_eq)
    (inward : Stokes.Triangulation (refinedVertexCount collar.count interior) (collar.count - 3 + 1))
    (inward_eq : inward = inRefinement polygon collar filled interior)
    (outerEdges innerEdges : List (Stokes.OrientedEdge (refinedVertexCount collar.count interior)))
    (outer_eq : outerEdges = refinedOuterBoundary (polygon.joinedReadings_pos.trans_eq collar.count_eq.symm) interior)
    (inner_eq : innerEdges = retainedInnerBoundary (polygon.joinedReadings_pos.trans_eq collar.count_eq.symm) interior)
    (closed : Stokes.Triangulation (refinedVertexCount collar.count interior)
      ((Fin.Family.total collar.count (fun _ => interior + 2)) + (collar.count - 3 + 1)))
    (closed_eq : closed = closeRefinedBoundary polygon collar values word_eq filled interior rows cut same pair pair_eq
        cancelled cancelled_eq inward inward_eq outerEdges innerEdges outer_eq inner_eq)
    (edge : Stokes.OrientedEdge (refinedVertexCount collar.count interior))
    (member : edge ∈ Stokes.triangleEdgeOccurrences closed.faces) : edge.start ≠ edge.finish := by
  have large : 3 ≤ collar.count :=
    (Nat.le_trans (by decide : 3 ≤ 4) polygon.joinedReadings_length_ge_four).trans_eq collar.count_eq.symm
  have facesRead : ∀ face, closed.faces face =
      (Stokes.Triangulation.append (Fin.Family.total collar.count (fun _ => interior + 2))
        (collar.count - 3 + 1) rows.mesh inward).faces face := by
    intro face
    exact (congrArg (fun mesh => mesh.faces face) closed_eq).trans
      (closeRefinedBoundary_faces polygon collar values word_eq filled interior rows cut same pair pair_eq cancelled
        cancelled_eq inward inward_eq outerEdges innerEdges outer_eq inner_eq face)
  exact Stokes.Triangulation.append_edgeOccurrences_nonloop rows.mesh inward
    (rows.edgeOccurrences_nonloop large)
    (inward_nonloop polygon collar filled interior inward inward_eq) edge
    (Eq.mp (congrArg (fun edges => edge ∈ edges) (Stokes.triangleEdgeOccurrences_congr facesRead)) member)

end InnerFilling

end Collar

end ParameterPath.Polygon

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

end
