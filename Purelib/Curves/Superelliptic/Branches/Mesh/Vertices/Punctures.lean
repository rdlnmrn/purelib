module

public import Purelib.Curves.Superelliptic.Branches.Mesh.Incidence.Fibres
public import Purelib.Curves.Superelliptic.Branches.Holes
public import Purelib.Polynomial.Geometry.Grid.DyadicVertices
import Purelib.Curves.Superelliptic.Branches.Punctures.Location
import Purelib.Curves.Superelliptic.Branches.Mesh.Sewing
import Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions.Vertices
import Purelib.Geometry.Rectangle.Partition.PreparedBoxBoundary.Corners
import Purelib.Geometry.Rectangle.Partition.PreparedBoxBoundary.Walk
import Purelib.Geometry.Rational.Box.Separation
import Purelib.Polynomial.Geometry.Grid.CellBoundary.Sides
import Purelib.Polynomial.Geometry.Grid.CellSeparation
import Purelib.RootIsolation.Power.Frame.Preparation.Region.Vertices
import Purelib.RootIsolation.Power.Mesh
import Purelib.RootIsolation.Power.Mesh.Transport
import Purelib.Data.List.Append
import Purelib.Data.List.Deduplicate
import Purelib.Data.List.Flatten
import Purelib.Data.List.Membership
import Purelib.Data.List.Nodup
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.OfFn.Nodup
import Purelib.Data.List.Pairwise
import Purelib.Data.List.Permutation

/-!
# Exact coordinate deletion by the original branch holes

A removed cell omits only its strict interior dyadic coordinates. Every
boundary coordinate survives in an actual ordinary neighbor, as read from
the same signed reversed hole perimeter. Distinct hole interiors are disjoint.
-/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rectangle.Partition
open Purelib.Polynomial
open Purelib.Polynomial.Geometry.Grid
open Purelib.RootIsolation
open Purelib.Riemann.Meshes.GridLiftedDualSteps (GridSide)

variable {chosenDepth sheets : Nat}
  {DegreeShape : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}

namespace PuncturedFaces

/-- Read the original bounded branch-hole occurrence in the same materialized cache. -/
private def holeAt (faces : PuncturedFaces bank) (index : Fin faces.holes.length) : BranchHole bank :=
  faces.holes[index.val]'index.isLt

/-- Enumerate the strict interior dyadic vertices of the original removed cells in hole order. -/
def holeInteriorVertices (faces : PuncturedFaces bank) (depth : Nat) : List Canonical :=
  (List.ofFn fun hole : Fin faces.holes.length => hole).flatMap fun hole =>
    PreparedBoxPartitions.interiorVertices depth (faces.holeAt hole).cell.box

/-- A removed interior vertex comes from an original bounded hole and is an actual strict fine corner there. -/
theorem mem_holeInteriorVertices_iff (faces : PuncturedFaces bank) (depth : Nat) (point : Canonical) :
    point ∈ faces.holeInteriorVertices depth ↔ ∃ hole : Fin faces.holes.length,
      point ∈ PreparedBoxPartitions.cornerPoints depth (faces.holes[hole.val]'hole.isLt).cell.box ∧
        (faces.holes[hole.val]'hole.isLt).cell.box.StrictContains point := by
  constructor
  · intro member
    obtain ⟨hole, _, inside⟩ := Flatten.mem_flatMap.mp member
    let original := faces.holeAt hole
    exact ⟨hole, (PreparedBoxPartitions.mem_interiorVertices_iff depth _
      original.cell.box_proper point).mp inside⟩
  · rintro ⟨hole, actual⟩
    let original := faces.holeAt hole
    exact Flatten.mem_flatMap.mpr ⟨hole, OfFn.Basic.mem_ofFn.mpr ⟨hole, rfl⟩,
      (PreparedBoxPartitions.mem_interiorVertices_iff depth _ original.cell.box_proper point).mpr actual⟩

/-- Strict fine points of different original holes never repeat in the omitted coordinate list. -/
theorem holeInteriorVertices_nodup (faces : PuncturedFaces bank) (depth : Nat) :
    (faces.holeInteriorVertices depth).Nodup := by
  let vertices := fun hole : Fin faces.holes.length =>
    PreparedBoxPartitions.interiorVertices depth (faces.holeAt hole).cell.box
  apply Nodup.flatMap vertices (OfFn.Nodup.nodup_ofFn_of_injective fun _ _ same => same)
  · intro hole _
    exact PreparedBoxPartitions.interiorVertices_nodup depth _ (faces.holeAt hole).cell.box_proper
  · intro first _ last _ different point inFirst inLast
    let left := faces.holeAt first
    let right := faces.holeAt last
    have separated : left.cell.box.InteriorSeparated right.cell.box := by
      rcases Nat.lt_trichotomy first.val last.val with before | same | after
      · exact Pairwise.pairwise_getElem faces.holes_separated _ _ first.isLt last.isLt before
      · exact (different (Fin.ext same)).elim
      · exact Box.interiorSeparated_symm
          (Pairwise.pairwise_getElem faces.holes_separated _ _ last.isLt first.isLt after)
    have strictLeft := ((PreparedBoxPartitions.mem_interiorVertices_iff depth _
      left.cell.box_proper point).mp inFirst).2
    have strictRight := ((PreparedBoxPartitions.mem_interiorVertices_iff depth _
      right.cell.box_proper point).mp inLast).2
    have same := CellSeparation.cells_eq_of_common_point bank.grid left.member right.member
      strictLeft strictRight.contains
    exact separated.ne left.cell.box_proper (congrArg ClearGrid.Cell.box same)

/-- Each original removed cell omits exactly its independently retained strict interior fine coordinates. -/
theorem holeInteriorVertices_length (faces : PuncturedFaces bank) (depth : Nat) :
    (faces.holeInteriorVertices depth).length =
      faces.holes.length * ((2 ^ depth - 1) * (2 ^ depth - 1)) :=
  (Flatten.flatMap_length_of_constant _ _ _ (fun _ _ => PreparedBoxPartitions.interiorVertices_length depth _)).trans
    (congrArg (· * ((2 ^ depth - 1) * (2 ^ depth - 1))) OfFn.Basic.length_ofFn)

namespace CellMeshes.Refinement

variable {faces : PuncturedFaces bank} {degree : Nat.Positive.RootDegree}
  {frames : Power.Grid.FrameBank bank.grid degree} {edges : Power.Grid.EdgeBank frames}
  {cells : faces.CellMeshes edges}

/-- Membership in one retained ordinary-cell coordinate bank is exactly its original dyadic corner support. -/
theorem mem_cellCoordinates_iff (refined : Refinement cells chosenDepth) (face : Fin faces.regulars.length)
    (point : Canonical) :
    point ∈ (refined.mesh face).vertices.coordinates ↔
      point ∈ PreparedBoxPartitions.cornerPoints chosenDepth (faces.regularAt face).cell.box := by
  let original := (refined.mesh face).vertices
  let budget := (cells.get face).budget.withDepthFloor (cells.get face).comparison.floor
    |>.withDepthFloor chosenDepth
  have fromCache : point ∈ original.coordinates ↔
      point ∈ PreparedBoxPartitions.cornerPoints budget.depth (faces.regularAt face).cell.box :=
    ⟨fun member => (Deduplicate.mem_deduplicateCandidates point _).mp (original.coordinates_eq ▸ member),
      fun member => original.member member⟩
  have exactDepth : budget.depth = chosenDepth := refined.depth_eq face
  exact fromCache.trans ⟨fun member => Eq.ndrec (motive := fun depth =>
    point ∈ PreparedBoxPartitions.cornerPoints depth (faces.regularAt face).cell.box) member exactDepth,
    fun member => Eq.ndrec (motive := fun depth =>
      point ∈ PreparedBoxPartitions.cornerPoints depth (faces.regularAt face).cell.box) member exactDepth.symm⟩

/-- An actual dyadic corner is either strict interior or a literal endpoint in the original signed rectangle word. -/
private theorem corner_edge_or_interior (depth : Nat) (box : Box) (proper : box.Proper) (point : Canonical)
    (corner : point ∈ PreparedBoxPartitions.cornerPoints depth box) :
    point ∈ PreparedBoxPartitions.interiorVertices depth box ∨
      ∃ edge ∈ PreparedBoxBoundary.boundaryEdges depth box, edge.1 = point ∨ edge.2 = point := by
  have axes := (PreparedBoxPartitions.mem_cornerPoints_iff depth box point).mp corner
  have horizontal := (PreparedBoxPartitions.mem_closedAxis_iff depth _ _ _).mp axes.1
  have vertical := (PreparedBoxPartitions.mem_closedAxis_iff depth _ _ _).mp axes.2
  have endpoints := PreparedBoxBoundary.cornerPoint_endpoints depth box point corner
  have horizontalAt (height : Rational) (same : point.im = height) :
      ∃ edge ∈ PreparedBoxBoundary.horizontalEdges depth box.xLower box.xUpper height,
        edge.1 = point ∨ edge.2 = point :=
    Eq.ndrec (motive := fun y => ∃ edge ∈ PreparedBoxBoundary.horizontalEdges depth box.xLower box.xUpper y,
      edge.1 = point ∨ edge.2 = point) endpoints.1 same
  have verticalAt (column : Rational) (same : point.re = column) :
      ∃ edge ∈ PreparedBoxBoundary.verticalEdges depth column box.yLower box.yUpper,
        edge.1 = point ∨ edge.2 = point :=
    Eq.ndrec (motive := fun x => ∃ edge ∈ PreparedBoxBoundary.verticalEdges depth x box.yLower box.yUpper,
      edge.1 = point ∨ edge.2 = point) endpoints.2 same
  rcases horizontal with left | insideX | right
  · obtain ⟨edge, member, atPoint⟩ := verticalAt _ left
    have reversed := (PreparedBoxBoundary.mem_reverseEdges _ edge).mpr member
    exact .inr ⟨edge.swap, GridSide.left.edges_mem_boundary depth box reversed, atPoint.elim Or.inr Or.inl⟩
  · rcases vertical with bottom | insideY | top
    · obtain ⟨edge, member, atPoint⟩ := horizontalAt _ bottom
      exact .inr ⟨edge, GridSide.bottom.edges_mem_boundary depth box member, atPoint⟩
    · have x := PreparedBoxPartitions.interiorAxis_strict depth proper.1 insideX
      have y := PreparedBoxPartitions.interiorAxis_strict depth proper.2 insideY
      exact .inl ((PreparedBoxPartitions.mem_interiorVertices_iff depth box proper point).mpr
        ⟨corner, x.1, x.2, y.1, y.2⟩)
    · obtain ⟨edge, member, atPoint⟩ := horizontalAt _ top
      have reversed := (PreparedBoxBoundary.mem_reverseEdges _ edge).mpr member
      exact .inr ⟨edge.swap, GridSide.top.edges_mem_boundary depth box reversed, atPoint.elim Or.inr Or.inl⟩
  · obtain ⟨edge, member, atPoint⟩ := verticalAt _ right
    exact .inr ⟨edge, GridSide.right.edges_mem_boundary depth box member, atPoint⟩

variable {refined : Refinement cells chosenDepth} {exteriors : Exteriors refined}
  {neighbors : faces.HoleNeighborBank}

/-- The endpoints of every exact original signed hole side are retained by its actual ordinary neighbor. -/
theorem holeBoundary_coordinate_mem (boundaries : exteriors.HoleBoundaries neighbors) (hole : Fin faces.holes.length)
    (edge : PreparedBoxBoundary.Edge)
    (member : edge ∈ PreparedBoxBoundary.boundaryEdges chosenDepth (faces.holes[hole.val]'hole.isLt).cell.box)
    (point : Canonical) (endpoint : edge.1 = point ∨ edge.2 = point) : point ∈ refined.baseCoordinates := by
  let boundary := boundaries.get hole
  have inward : edge.swap ∈ boundary.keys := boundary.keys_eq.symm ▸ (PreparedBoxBoundary.mem_reverseEdges _ edge).mpr
    member
  obtain ⟨index, bound, read⟩ := Membership.getElem_of_mem inward
  let occurrence := boundary.occurrence ⟨index, bound⟩
  have key : occurrence.key = edge.swap := (boundary.key_eq ⟨index, bound⟩).trans read
  apply (refined.mem_baseCoordinates_iff point).mpr
  refine ⟨occurrence.face, ?_⟩
  rcases endpoint with atSource | atTarget
  · have equal := (congrArg Prod.snd key).trans atSource
    exact equal ▸ occurrence.entry.1.signedLastMember occurrence.entry.2
  · have equal := (congrArg Prod.fst key).trans atTarget
    exact equal ▸ occurrence.entry.1.signedFirstMember occurrence.entry.2

/-- An omitted strict hole vertex cannot belong to the retained ordinary coordinate support. -/
theorem holeInterior_disjoint (refined : Refinement cells chosenDepth) (point : Canonical)
    (ordinary : point ∈ refined.baseCoordinates) (omitted : point ∈ faces.holeInteriorVertices chosenDepth) :
    False := by
  obtain ⟨face, regularMember⟩ := (refined.mem_baseCoordinates_iff point).mp ordinary
  obtain ⟨hole, _, inside⟩ := (faces.mem_holeInteriorVertices_iff chosenDepth point).mp omitted
  let regular := faces.regularAt face
  let removed := faces.holeAt hole
  have regularInside := ((refined.mesh face).vertices.cachedAt point regularMember).1
  have same := CellSeparation.cells_eq_of_common_point bank.grid removed.member regular.member inside regularInside
  have separated := faces.regular_hole_separated regular (List.getElem_mem face.isLt) removed
    (List.getElem_mem hole.isLt)
  exact separated.ne regular.cell.box_proper (congrArg ClearGrid.Cell.box same.symm)

/-- The full original dyadic support partitions into the used ordinary vertices and the discarded hole interiors.

Every original regular cell retains its exact corner bank. For a removed
cell, strict fine corners are omitted, and the unchanged signed boundary
occurrence brings each remaining fine corner into an ordinary neighbor.
-/
theorem mem_fullVertices_iff (boundaries : exteriors.HoleBoundaries neighbors) (point : Canonical) :
    point ∈ bank.grid.dyadicVertices chosenDepth ↔
      point ∈ refined.baseCoordinates ∨ point ∈ faces.holeInteriorVertices chosenDepth := by
  constructor
  · intro member
    obtain ⟨cell, encoded, corner⟩ := (bank.grid.mem_dyadicVertices_iff chosenDepth point).mp member
    cases faces.locate cell encoded with
    | regular position equal =>
        have localCorner : point ∈ PreparedBoxPartitions.cornerPoints chosenDepth
            (faces.regularAt position).cell.box := equal.symm ▸ corner
        exact .inl ((refined.mem_baseCoordinates_iff point).mpr
          ⟨position, (refined.mem_cellCoordinates_iff position point).mpr localCorner⟩)
    | hole position equal =>
        let removed := faces.holeAt position
        have localCorner : point ∈ PreparedBoxPartitions.cornerPoints chosenDepth removed.cell.box :=
          equal.symm ▸ corner
        rcases corner_edge_or_interior chosenDepth removed.cell.box removed.cell.box_proper point localCorner with
          inside | boundary
        · have strict := ((PreparedBoxPartitions.mem_interiorVertices_iff chosenDepth _
            removed.cell.box_proper point).mp inside).2
          exact .inr ((faces.mem_holeInteriorVertices_iff chosenDepth point).mpr ⟨position, localCorner, strict⟩)
        · obtain ⟨edge, entry, endpoint⟩ := boundary
          exact .inl (holeBoundary_coordinate_mem boundaries position edge entry point endpoint)
  · rintro (ordinary | omitted)
    · obtain ⟨face, retained⟩ := (refined.mem_baseCoordinates_iff point).mp ordinary
      let regular := faces.regularAt face
      exact (bank.grid.mem_dyadicVertices_iff chosenDepth point).mpr
        ⟨regular.cell, regular.member, (refined.mem_cellCoordinates_iff face point).mp retained⟩
    · obtain ⟨hole, retained, _⟩ := (faces.mem_holeInteriorVertices_iff chosenDepth point).mp omitted
      let removed := faces.holeAt hole
      exact (bank.grid.mem_dyadicVertices_iff chosenDepth point).mpr ⟨removed.cell, removed.member, retained⟩

/-- Restoring exactly the original deleted strict fine coordinates recovers the full-grid vertex count. -/
theorem baseCoordinates_add_removed (boundaries : exteriors.HoleBoundaries neighbors) :
    refined.baseCoordinates.length + faces.holes.length * ((2 ^ chosenDepth - 1) * (2 ^ chosenDepth - 1)) =
      (bank.grid.dyadicVertices chosenDepth).length := by
  have disjoint : (refined.baseCoordinates ++ faces.holeInteriorVertices chosenDepth).Nodup :=
    Nodup.nodup_append refined.baseCoordinates_nodup (faces.holeInteriorVertices_nodup chosenDepth)
      (fun first ordinary last omitted same => holeInterior_disjoint refined first ordinary (same.symm ▸ omitted))
  have partition := Permutation.of_nodup_mem_iff disjoint (bank.grid.dyadicVertices_nodup chosenDepth)
    (fun point => Membership.mem_append.trans (mem_fullVertices_iff boundaries point).symm)
  exact (congrArg (refined.baseCoordinates.length + ·) (faces.holeInteriorVertices_length chosenDepth).symm).trans
    ((Append.length_append _ _).symm.trans (Permutation.length_eq partition))

end CellMeshes.Refinement
end PuncturedFaces

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
