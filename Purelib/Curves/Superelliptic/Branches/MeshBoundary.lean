module

public import Purelib.Curves.Superelliptic.Branches.Mesh.Incidence
import Purelib.Curves.Superelliptic.Branches.Mesh.Sides
import Purelib.Curves.Superelliptic.Branches.Mesh.Sewing
import Purelib.RootIsolation.Power.Mesh.Exterior
import Purelib.Topology.Surface.Sewing.VertexSewing
import Purelib.Topology.Polygon.Stokes.Family
import Purelib.Data.List.Search
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Flatten
import Purelib.Data.List.Map
import Purelib.Data.Vector.Dependent
import Purelib.Polynomial.Geometry.Grid.CellBoundary.Sides
import Purelib.Geometry.Rational.Box.Separation

/-! Remaining ordinary-cell boundary occurrences retain their original
source positions, sheet labels and cached side classifications. Their
attachment certificates identify the same bounded branch hole or ambient
frame, without preparing another root owner or seam comparison.
-/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.List
open Purelib.Data.Vector (DependentVector)
open Purelib.Polynomial
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Sewing
open Purelib.Riemann.Meshes.GridLiftedDualSteps (GridSide)
open Purelib.Geometry.Rectangle.Partition
open Purelib.Geometry.Rational (Box)

variable {chosenDepth : Nat}

variable {sheets : Nat}
  {DegreeShape : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Vertices.Meshes.Incidence

variable {faces : PuncturedFaces bank} {degree : Nat.Positive.RootDegree}
  {frames : RootIsolation.Power.Grid.FrameBank bank.grid degree}
  {edges : RootIsolation.Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : Refinement cells chosenDepth} {exteriors : Exteriors refined}
  {sewing : exteriors.Sewing} {vertices : VertexBank refined} {identified : sewing.Vertices vertices}
  {meshes : identified.Meshes}

/-- Every combined edge belongs to one of the same retained bounded cell-boundary caches. -/
theorem combined_boundary_face (assembly : Incidence meshes) (edge : Stokes.OrientedEdge vertices.count)
    (member : edge ∈ assembly.combined.boundary) :
    ∃ face, edge ∈ (assembly.cells.get face).boundary := by
  have combined := congrArg Stokes.Triangulation.boundary assembly.combined_eq
  have original := Stokes.Triangulation.assemble_boundary faces.regulars.length
    (sizeAt assembly.sizes) assembly.count assembly.count_eq assembly.cells.get
  have retained := combined.trans original ▸ member
  rcases Flatten.mem_flatMap.mp (Flatten.flatten_eq_flatMap _ ▸ retained) with ⟨block, blockMember, edgeMember⟩
  rcases OfFn.Basic.mem_ofFn.mp blockMember with ⟨face, same⟩
  exact ⟨face, same.symm ▸ edgeMember⟩

/-- An original source occurrence's actual bounded lift realizing an edge of the same combined spine.

The retained all-sheet exterior position and original source-sheet label
reproduce the same signed entry's full indexed edge. The common map reads
the supplied combined edge; its original incidence parent is retained too.
-/
@[expose] def Lift (assembly : Incidence meshes) (occurrence : exteriors.Occurrence)
    (edge : Stokes.OrientedEdge vertices.count) : Type :=
  (position : Fin (exteriors.get occurrence.face).edges.length) ×
    {sheet : Fin degree.value // occurrence.entry.1.indexedEdge occurrence.entry.2 sheet =
      (exteriors.get occurrence.face).edges[position.val]'position.isLt ∧
      VertexSewing.OrientedEdge.map (identified.cellMap occurrence.face)
        ((exteriors.get occurrence.face).edges[position.val]'position.isLt) = edge ∧
      edge ∈ assembly.combined.boundary}

/-- A combined edge's same original occurrence-cache position and exact original lifted-edge realization. -/
@[expose] def Origin (assembly : Incidence meshes) (edge : Stokes.OrientedEdge vertices.count) : Type :=
  (index : Fin sewing.occurrences.length) ×
    assembly.Lift (sewing.occurrences[index.val]'index.isLt) edge

/-- Recover an actual original occurrence and lift by searching only the existing cell, edge and occurrence caches.

The retained cell boundaries locate the original face. Its same exterior
spine locates the original indexed edge, whose entry and source sheet are
read back internally. Exact occurrence lookup then retains the identical
signed payload at its original complete-cache position.
-/
def origin (assembly : Incidence meshes) (edge : Stokes.OrientedEdge vertices.count)
    (member : edge ∈ assembly.combined.boundary) : assembly.Origin edge :=
  let indices := List.ofFn fun face : Fin faces.regulars.length => face
  have covered : ∃ face ∈ indices, edge ∈ (assembly.cells.get face).boundary := by
    obtain ⟨face, faceMember⟩ := assembly.combined_boundary_face edge member
    exact ⟨face, OfFn.Basic.mem_ofFn.mpr ⟨face, rfl⟩, faceMember⟩
  let selectedFace := Search.selectIndex (fun face => edge ∈ (assembly.cells.get face).boundary) indices covered
  let face := indices[selectedFace.val.val]'selectedFace.val.isLt
  have boundary := (congrArg Stokes.Triangulation.boundary (assembly.cells_eq face)).trans
    (meshes.cellAt_boundary assembly.sizes assembly.sizes_eq face)
  have localMember := boundary ▸ selectedFace.property
  let selectedEdge := Search.selectIndex (fun current =>
    VertexSewing.OrientedEdge.map (identified.cellMap face) current = edge)
    (exteriors.get face).edges (Map.mem_map.mp localMember)
  let original := (exteriors.get face).edges[selectedEdge.val.val]'selectedEdge.val.isLt
  let source := (exteriors.get face).origin original (List.getElem_mem selectedEdge.val.isLt)
  let occurrence := Occurrence.ofIndex exteriors face source.1
  let lift : assembly.Lift occurrence edge :=
    ⟨selectedEdge.val, source.2.val, source.2.property, selectedEdge.property, member⟩
  let retained := sewing.locateOccurrence occurrence
  ⟨retained.val, Eq.ndrec (motive := fun selected => assembly.Lift selected edge) lift retained.property.symm⟩

namespace Origin

variable {assembly : Incidence meshes} {edge : Stokes.OrientedEdge vertices.count}

/-- Read the same original bounded occurrence-cache position. -/
@[expose] def occurrenceIndex (origin : assembly.Origin edge) : Fin sewing.occurrences.length := origin.1

/-- Read the actual retained original signed occurrence at its same cached position. -/
@[expose] def occurrence (origin : assembly.Origin edge) : exteriors.Occurrence :=
  sewing.occurrences[origin.occurrenceIndex.val]'origin.occurrenceIndex.isLt

/-- Read the retained all-sheet exterior's same bounded original edge position. -/
@[expose] def edgePosition (origin : assembly.Origin edge) :
    Fin (exteriors.get origin.occurrence.face).edges.length := origin.2.1

/-- Read the same original source-sheet label of this cached edge occurrence. -/
@[expose] def sheet (origin : assembly.Origin edge) : Fin degree.value := origin.2.2.val

/-- The original signed entry at its retained sheet is exactly the same stored all-sheet exterior edge. -/
theorem root_eq (origin : assembly.Origin edge) :
    origin.occurrence.entry.1.indexedEdge origin.occurrence.entry.2 origin.sheet =
      (exteriors.get origin.occurrence.face).edges[origin.edgePosition.val]'origin.edgePosition.isLt :=
  origin.2.2.property.1

/-- The original signed occurrence and source sheet read back to the identical combined edge under the common map. -/
theorem edge_eq (origin : assembly.Origin edge) :
    VertexSewing.OrientedEdge.map (identified.cellMap origin.occurrence.face)
      (origin.occurrence.entry.1.indexedEdge origin.occurrence.entry.2 origin.sheet) = edge :=
  (congrArg (VertexSewing.OrientedEdge.map (identified.cellMap origin.occurrence.face)) origin.root_eq).trans
    origin.2.2.property.2.1

/-- The retained signed source key is the same directed coordinate pair as its actual combined edge. -/
theorem key_eq (origin : assembly.Origin edge) : origin.occurrence.key =
    (vertices.coordinate edge.start, vertices.coordinate edge.finish) :=
  (identified.occurrenceEdge_coordinates origin.occurrence origin.sheet).symm.trans
    (congrArg (fun current : Stokes.OrientedEdge vertices.count =>
      (vertices.coordinate current.start, vertices.coordinate current.finish)) origin.edge_eq)

/-- The retained origin keeps membership in its actual original combined incidence spine. -/
theorem combined_member (origin : assembly.Origin edge) : edge ∈ assembly.combined.boundary :=
  origin.2.2.property.2.2

/-- A surviving edge's exact cached source classification cannot have a regular target.

The same regular-target connection removes every sheet lift of its original
entry. The origin's exact common-edge readback would therefore contradict
the supplied retained boundary occurrence.
-/
theorem not_regular {neighbors : faces.NeighborBank} (origin : assembly.Origin edge)
    (sides : sewing.Sides neighbors) (connections : sides.RegularSeams)
    (member : edge ∈ assembly.triangulation.boundary) : (sides.get origin.occurrenceIndex).NotRegular := by
  have excluded := assembly.regular_excluded (sides.get origin.occurrenceIndex)
    (connections.get origin.occurrenceIndex)
  unfold ExcludesRegular at excluded
  unfold Occurrence.Classification.NotRegular
  generalize neighborEqual : (sides.get origin.occurrenceIndex).neighbor = neighbor at excluded ⊢
  clear neighborEqual
  cases neighbor with
  | mk geometry location =>
      cases geometry with
      | adjacent other actual matching =>
          cases location with
          | regular position equal => exact excluded origin.sheet (origin.edge_eq.symm ▸ member)
          | hole position equal => exact True.intro
      | exterior equal => exact True.intro

/-- Read the original hole or frame attachment of this same surviving edge from its actual cached classification. -/
def attachment {neighbors : faces.NeighborBank} (origin : assembly.Origin edge)
    (sides : sewing.Sides neighbors) (connections : sides.RegularSeams)
    (member : edge ∈ assembly.triangulation.boundary) : (sides.get origin.occurrenceIndex).Attachment :=
  (sides.get origin.occurrenceIndex).attachment (origin.not_regular sides connections member)

end Origin

/-- A hole- or frame-facing original occurrence has no opposite indexed edge in the combined ordinary-cell spine.

An opposite edge retains an original ordinary-cell source. A hole target
would give the same directed coordinate subedge in two interior-separated
boxes. A frame target would force that proper source beyond the ambient
frame. Both contradictions use the actual retained side classification.
-/
theorem nonregular_reverse_absent (assembly : Incidence meshes) {neighbors : faces.NeighborBank}
    {occurrence : exteriors.Occurrence} (classified : occurrence.Classification neighbors)
    (notRegular : classified.NotRegular) (sheet : Fin degree.value) :
    (identified.occurrenceEdge occurrence sheet).reverse ∉ assembly.combined.boundary := by
  intro reversed
  let other := assembly.origin (identified.occurrenceEdge occurrence sheet).reverse reversed
  have sameKey : other.occurrence.key = occurrence.key.swap :=
    other.key_eq.trans (congrArg Prod.swap (identified.occurrenceEdge_coordinates occurrence sheet))
  have otherMember : occurrence.key.swap ∈ PreparedBoxBoundary.boundaryEdges
      chosenDepth (faces.regularAt other.occurrence.face).cell.box := sameKey ▸ other.occurrence.boundary_member
  have target := classified.target_boundary
  unfold Occurrence.Classification.NotRegular at notRegular
  unfold Occurrence.Classification.TargetBoundary at target
  generalize neighborEqual : classified.neighbor = neighbor at notRegular target
  clear neighborEqual
  cases neighbor with
  | mk geometry location =>
      cases geometry with
      | adjacent cell member matching =>
          cases location with
          | regular position equal => exact notRegular.elim
          | hole position equal =>
              have separated := faces.regular_hole_separated (faces.regularAt other.occurrence.face)
                (List.getElem_mem other.occurrence.face.isLt)
                (faces.holes[position.val]'position.isLt) (List.getElem_mem position.isLt)
              exact GridSide.boundaryEdges_disjoint chosenDepth chosenDepth
                (faces.holes[position.val]'position.isLt).cell.box_proper
                (faces.regularAt other.occurrence.face).cell.box_proper
                (Box.interiorSeparated_symm separated) target otherMember
      | exterior equal =>
          exact classified.side.frame_reverse_absent chosenDepth chosenDepth
            (faces.regularAt occurrence.face).cell.box_proper
            (faces.regularAt other.occurrence.face).cell.box_proper
            (faces.regularAt other.occurrence.face).cell.box_refines classified.side_member target otherMember

/-- Every original occurrence survives exactly when its retained side classification targets a hole or the frame.

The source label and signed entry are unchanged. Regular targets use their
existing seam comparison, and hole or frame targets have no possible
opposite ordinary-cell occurrence. The same exact cancellation therefore
decides survival for the whole original sheet family without extra evidence.
-/
theorem occurrence_boundary_iff (assembly : Incidence meshes) {neighbors : faces.NeighborBank}
    {occurrence : exteriors.Occurrence} (classified : occurrence.Classification neighbors) (sheet : Fin degree.value) :
    identified.occurrenceEdge occurrence sheet ∈ assembly.triangulation.boundary ↔ classified.NotRegular := by
  constructor
  · intro member
    have excluded := assembly.regular_excluded classified (classified.regularSeam sewing)
    unfold ExcludesRegular at excluded
    unfold Occurrence.Classification.NotRegular
    generalize neighborEqual : classified.neighbor = neighbor at excluded ⊢
    clear neighborEqual
    cases neighbor with
    | mk geometry location =>
        cases geometry with
        | adjacent cell actual matching =>
            cases location with
            | regular position equal => exact excluded sheet member
            | hole position equal => exact True.intro
        | exterior equal => exact True.intro
  · intro notRegular
    exact (assembly.boundary_mem_iff (identified.occurrenceEdge occurrence sheet)).mpr
      ⟨assembly.combined_boundary_member occurrence.face
          (occurrence.entry.1.indexedEdge occurrence.entry.2 sheet) (occurrence.indexedEdge_mem sheet),
        assembly.nonregular_reverse_absent classified notRegular sheet⟩

/-- One cached exact original occurrence and lifted-edge origin for every bounded remaining boundary position. -/
@[expose] def BoundaryOrigins (assembly : Incidence meshes) : Type 1 :=
  DependentVector fun index => assembly.Origin (assembly.triangulation.boundary[index.val]'index.isLt)

/-- Materialize every remaining edge's original provenance once, using the same completed cancellation. -/
def boundaryOrigins (assembly : Incidence meshes) : assembly.BoundaryOrigins :=
  DependentVector.ofFn fun index =>
    let edge := assembly.triangulation.boundary[index.val]'index.isLt
    assembly.origin edge ((assembly.boundary_mem_iff edge).mp (List.getElem_mem index.isLt)).1

/-- Read the same stored provenance certificate at its original bounded remaining-boundary position. -/
@[expose] def BoundaryOrigins.get {assembly : Incidence meshes} (origins : assembly.BoundaryOrigins)
    (index : Fin assembly.triangulation.boundary.length) :
    assembly.Origin (assembly.triangulation.boundary[index.val]'index.isLt) := DependentVector.get origins index

/-- The same remaining boundary positions' original hole or frame attachments, indexed by their exact stored origins. -/
@[expose] def BoundaryAttachments (assembly : Incidence meshes) {neighbors : faces.NeighborBank}
    (sides : sewing.Sides neighbors) (origins : assembly.BoundaryOrigins) : Type 1 :=
  DependentVector fun index => (sides.get (origins.get index).occurrenceIndex).Attachment

/-- Materialize the original target certificates using the same stored source origins and regular-seam connections. -/
def boundaryAttachments (assembly : Incidence meshes) {neighbors : faces.NeighborBank}
    (sides : sewing.Sides neighbors) (connections : sides.RegularSeams) (origins : assembly.BoundaryOrigins) :
    assembly.BoundaryAttachments sides origins :=
  DependentVector.ofFn fun index => (origins.get index).attachment sides connections (List.getElem_mem index.isLt)

/-- Read one same retained target certificate without repeating provenance lookup or classification. -/
@[expose] def BoundaryAttachments.get {assembly : Incidence meshes} {neighbors : faces.NeighborBank}
    {sides : sewing.Sides neighbors} {origins : assembly.BoundaryOrigins}
    (attachments : assembly.BoundaryAttachments sides origins) (index : Fin assembly.triangulation.boundary.length) :
    (sides.get (origins.get index).occurrenceIndex).Attachment := DependentVector.get attachments index

/-- The retained seam connections, remaining-boundary origins and their same original hole or frame target certificates.

Every bounded remaining edge keeps its actual occurrence-cache index,
original all-sheet exterior position, source label and mapped-edge identity.
Its attachment refers to that identical stored side classification and
retains the original hole position or actual frame endpoint equalities.
-/
@[expose] def BoundaryPreparation (assembly : Incidence meshes) {neighbors : faces.NeighborBank}
    (sides : sewing.Sides neighbors) : Type 2 :=
  (_connections : sides.RegularSeams) ×
  (origins : assembly.BoundaryOrigins) × assembly.BoundaryAttachments sides origins

namespace BoundaryPreparation

variable {assembly : Incidence meshes} {neighbors : faces.NeighborBank} {sides : sewing.Sides neighbors}

/-- Prepare exact boundary origins and attachments while retaining the supplied already computed seam connections. -/
def ofConnections (assembly : Incidence meshes) (sides : sewing.Sides neighbors) (connections : sides.RegularSeams) :
    assembly.BoundaryPreparation sides :=
  let origins := assembly.boundaryOrigins
  let attachments := assembly.boundaryAttachments sides connections origins
  ⟨connections, origins, attachments⟩

/-- Read the same original retained regular-seam connections. -/
@[expose] def connections (prepared : assembly.BoundaryPreparation sides) : sides.RegularSeams := prepared.1

/-- Read the same materialized origins of the remaining boundary positions. -/
@[expose] def origins (prepared : assembly.BoundaryPreparation sides) : assembly.BoundaryOrigins := prepared.2.1

/-- Read the same target certificates referring to those identical stored origins and side classifications. -/
@[expose] def attachments (prepared : assembly.BoundaryPreparation sides) :
    assembly.BoundaryAttachments sides prepared.origins := prepared.2.2

end BoundaryPreparation

/-- Construct seam connections and every surviving edge's exact original source and target certificates internally.

The side bank and completed incidence supply all original data. Each cache
is materialized once, and attachment reads use the same stored origins;
no root frame, move selection or endpoint comparison is prepared again.
-/
def prepareBoundary (assembly : Incidence meshes) {neighbors : faces.NeighborBank} (sides : sewing.Sides neighbors) :
    assembly.BoundaryPreparation sides :=
  let connections := sides.regularSeams
  BoundaryPreparation.ofConnections assembly sides connections

end PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Vertices.Meshes.Incidence

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
