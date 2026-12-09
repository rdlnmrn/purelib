module

import Purelib.Curves.Superelliptic.Branches.Mesh.Vertices
public import Purelib.Curves.Superelliptic.Branches.Mesh.Sides
public import Purelib.Topology.Polygon.Stokes.Family
import Purelib.RootIsolation.Power.Mesh.Exterior
import Purelib.Topology.Surface.Sewing.VertexSewing
import Purelib.Topology.Polygon.Stokes.EdgeReordering
import Purelib.Data.Vector.Basic
import Purelib.Data.Vector.Dependent
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.OfFn.Nodup
import Purelib.Data.List.Nodup
import Purelib.Data.List.Map
import Purelib.Data.List.Flatten
import Purelib.Polynomial.Geometry.Grid.CellBoundary.Sides
import Purelib.Topology.Mesh.EdgeCancellation.Boundary
meta import Purelib.Elab.ConstructiveInjectivity

/-! The same mapped ordinary-cell faces assemble into one retained finite
incidence certificate. Only their original exterior words are cancelled;
all original internal pairs and bounded face identities remain available.
-/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Vector (DependentVector)
open Purelib.Polynomial
open Purelib.RootIsolation.Power.Frame.Preparation
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Sewing
open Purelib.Data.List
open Purelib.Riemann.Meshes.GridLiftedDualSteps (GridSide)

variable {chosenDepth : Nat}

variable {sheets : Nat}
  {DegreeShape : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Vertices.Meshes

variable {faces : PuncturedFaces bank} {degree : Nat.Positive.RootDegree}
  {frames : RootIsolation.Power.Grid.FrameBank bank.grid degree}
  {edges : RootIsolation.Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : Refinement cells chosenDepth} {exteriors : Exteriors refined}
  {sewing : exteriors.Sewing} {vertices : VertexBank refined} {identified : sewing.Vertices vertices}

/-- Reuse a stored mapped cell's faces and internal pairs with its exact same cached exterior occurrences.

The original exterior incidence is transported through the common vertex
map. Its occurrence reordering changes only the displayed boundary word;
no face vector or cell preparation is reconstructed.
-/
def exteriorCell (meshes : identified.Meshes) (face : Fin faces.regulars.length) :
    Stokes.Triangulation vertices.count (refined.mesh face).triangles.length :=
  let boundary := (exteriors.get face).edges.map (VertexSewing.OrientedEdge.map (identified.cellMap face))
  have original := VertexSewing.EdgeReordering.map (identified.cellMap face)
    (exteriors.get face).edges_reordering.symm
  have same := (congrArg Stokes.Triangulation.boundary (meshes.get_eq face)).trans
    ((refined.mesh face).triangulation.map_boundary (identified.cellMap face))
  let ordering := Eq.ndrec (motive := fun source => Stokes.EdgeReordering source boundary)
    original same.symm
  (meshes.get face).withBoundaryReordering boundary ordering

/-- The exterior-incidence adapter reads exactly the same original stored mapped face. -/
theorem exteriorCell_faces (meshes : identified.Meshes) (face : Fin faces.regulars.length)
    (index : Fin (refined.mesh face).triangles.length) :
    (meshes.exteriorCell face).faces index = (meshes.get face).faces index := by
  unfold exteriorCell
  exact Stokes.Triangulation.withBoundaryReordering_faces _ _ _ index

/-- The displayed cell boundary is exactly its same original retained exterior under the one common vertex map. -/
theorem exteriorCell_boundary (meshes : identified.Meshes) (face : Fin faces.regulars.length) :
    (meshes.exteriorCell face).boundary =
      (exteriors.get face).edges.map (VertexSewing.OrientedEdge.map (identified.cellMap face)) := by
  unfold exteriorCell
  exact Stokes.Triangulation.withBoundaryReordering_boundary _ _ _

/-- Each retained mapped cell exterior has no repeated actual directed edge occurrence. -/
theorem exteriorCell_nodup (meshes : identified.Meshes) (face : Fin faces.regulars.length) :
    (meshes.exteriorCell face).boundary.Nodup := by
  rewrite [meshes.exteriorCell_boundary face]
  exact Nodup.nodup_map_of_injective
    (VertexSewing.OrientedEdge.map_injective (identified.cellMap face) (identified.cell_injective face))
    (exteriors.get face).edges_nodup

/-- Distinct original ordinary-cell exteriors share no directed edge under the same common vertex map.

The common map preserves actual coordinate endpoints. Equal directed
subedges would lie in both original exterior words; their retained side
directions and interval bounds contradict the original cells' separation.
-/
theorem exteriorCell_disjoint (meshes : identified.Meshes) (first last : Fin faces.regulars.length)
    (different : first ≠ last) (edge : Stokes.OrientedEdge vertices.count)
    (firstMember : edge ∈ (meshes.exteriorCell first).boundary)
    (lastMember : edge ∈ (meshes.exteriorCell last).boundary) : False := by
  rewrite [meshes.exteriorCell_boundary first] at firstMember
  rewrite [meshes.exteriorCell_boundary last] at lastMember
  rcases Map.mem_map.mp firstMember with ⟨firstEdge, firstOriginal, firstEqual⟩
  rcases Map.mem_map.mp lastMember with ⟨lastEdge, lastOriginal, lastEqual⟩
  let coordinates := fun current : Stokes.OrientedEdge vertices.count =>
    (vertices.coordinate current.start, vertices.coordinate current.finish)
  have firstReadback : coordinates (VertexSewing.OrientedEdge.map (identified.cellMap first) firstEdge) =
      ((refined.mesh first).vertices.coordinate firstEdge.start,
        (refined.mesh first).vertices.coordinate firstEdge.finish) :=
    Prod.ext (identified.cellMap_coordinate first firstEdge.start).symm
      (identified.cellMap_coordinate first firstEdge.finish).symm
  have lastReadback : coordinates (VertexSewing.OrientedEdge.map (identified.cellMap last) lastEdge) =
      ((refined.mesh last).vertices.coordinate lastEdge.start,
        (refined.mesh last).vertices.coordinate lastEdge.finish) :=
    Prod.ext (identified.cellMap_coordinate last lastEdge.start).symm
      (identified.cellMap_coordinate last lastEdge.finish).symm
  have same := firstReadback.symm.trans
    ((congrArg coordinates (firstEqual.trans lastEqual.symm)).trans lastReadback)
  exact GridSide.boundaryEdges_disjoint _ _ (faces.regularAt first).cell.box_proper
    (faces.regularAt last).cell.box_proper (faces.regularAt_separated first last different)
    ((exteriors.get first).edges_coordinates_mem firstEdge firstOriginal)
    (same.symm ▸ (exteriors.get last).edges_coordinates_mem lastEdge lastOriginal)

/-- Read a retained finite size table on natural indices, using zero outside its original bounded range. -/
@[expose] def sizeAt (sizes : Data.Vector Nat faces.regulars.length) (index : Nat) : Nat :=
  if below : index < faces.regulars.length then sizes ⟨index, below⟩ else 0

/-- A bounded natural size-table read returns the same stored original entry. -/
theorem sizeAt_eq (sizes : Data.Vector Nat faces.regulars.length) (face : Fin faces.regulars.length) :
    sizeAt sizes face.val = sizes face := by
  unfold sizeAt
  rewrite [dite_eq_left face.isLt]
  rfl

/-- View the same original mapped cell with its identical retained face-count bound. -/
def cellAt (meshes : identified.Meshes)
    (sizes : Data.Vector Nat faces.regulars.length)
    (same : ∀ face, sizeAt sizes face.val = (refined.mesh face).triangles.length)
    (face : Fin faces.regulars.length) : Stokes.Triangulation vertices.count (sizeAt sizes face.val) :=
  Eq.ndrec (motive := fun count => Stokes.Triangulation vertices.count count)
    (meshes.exteriorCell face) (same face).symm

/-- The exact cell-size view reads the same original stored mapped triangle at its retained bound. -/
theorem cellAt_faces (meshes : identified.Meshes)
    (sizes : Data.Vector Nat faces.regulars.length)
    (same : ∀ face, sizeAt sizes face.val = (refined.mesh face).triangles.length)
    (face : Fin faces.regulars.length) (index : Fin (sizeAt sizes face.val)) :
    (meshes.cellAt sizes same face).faces index =
      (meshes.get face).faces (Fin.cast (same face) index) :=
  (Stokes.Triangulation.cast_faces (same face).symm (meshes.exteriorCell face) index).trans
    (meshes.exteriorCell_faces face _)

/-- The exact cell-size view preserves the same original mapped exterior word. -/
theorem cellAt_boundary (meshes : identified.Meshes)
    (sizes : Data.Vector Nat faces.regulars.length)
    (same : ∀ face, sizeAt sizes face.val = (refined.mesh face).triangles.length)
    (face : Fin faces.regulars.length) :
    (meshes.cellAt sizes same face).boundary =
      (exteriors.get face).edges.map (VertexSewing.OrientedEdge.map (identified.cellMap face)) :=
  (Stokes.Triangulation.cast_boundary (same face).symm (meshes.exteriorCell face)).trans
    (meshes.exteriorCell_boundary face)

set_option genInjectivity false in
/-- Size, cell-view, assembly and cancellation laws for the ordinary-cell incidence triangulation. -/
structure IncidenceLaws (meshes : identified.Meshes)
    (sizes : Data.Vector Nat faces.regulars.length)
    (count : Nat)
    (cells : DependentVector fun face => Stokes.Triangulation vertices.count (sizeAt sizes face.val))
    (combined : Stokes.Triangulation vertices.count count)
    (cancellation : Topology.Mesh.EdgeCancellation combined.boundary)
    (triangulation : Stokes.Triangulation vertices.count count) : Prop where
  /-- Each stored count is exactly the original cell's retained triangle count. -/
  sizes_eq : ∀ face, sizeAt sizes face.val = (refined.mesh face).triangles.length
  /-- The complete count is the consecutive total of the same stored size table. -/
  count_eq : count = Fin.Family.total faces.regulars.length (sizeAt sizes)
  /-- Every stored cell is the same original exterior-incidence adapter. -/
  cells_eq : ∀ face, cells.get face = meshes.cellAt sizes sizes_eq face
  /-- The combined table is precisely the same consecutive original family assembly. -/
  combined_eq : combined =
    Stokes.Triangulation.assemble faces.regulars.length (sizeAt sizes) count count_eq cells.get
  /-- The final triangulation uses this same stored cancellation without rerunning it. -/
  triangulation_eq : triangulation = combined.withBoundaryCancellation cancellation

set_option genInjectivity false in
/-- Retained ordinary-cell assembly, exact original face counts and one certified cancellation of their exterior words.

The original mapped cell family remains the parent. Every count and cell
view has its defining equality, the combined face table retains consecutive
original indices, and the final triangulation consumes the same stored
cancellation while preserving all original internal pairs.
-/
structure Incidence (meshes : identified.Meshes) : Type 1 where
  /-- The materialized original face count of every same bounded cell. -/
  sizes : Data.Vector Nat faces.regulars.length
  /-- The retained total number of original triangle occurrences. -/
  count : Nat
  /-- Each original mapped cell with the same cached exterior and exact size view. -/
  cells : DependentVector fun face => Stokes.Triangulation vertices.count (sizeAt sizes face.val)
  /-- The complete combined triangle table with all original cell incidences. -/
  combined : Stokes.Triangulation vertices.count count
  /-- The single actual cancellation of the same combined cached exterior words. -/
  cancellation : Topology.Mesh.EdgeCancellation combined.boundary
  /-- The final triangulation retaining the original faces and both old and newly cancelled internal pairs. -/
  triangulation : Stokes.Triangulation vertices.count count
  /-- Size, cell-view, assembly and cancellation laws for the retained incidence triangulation. -/
  laws : IncidenceLaws meshes sizes count cells combined cancellation triangulation

constructive_injectivity Incidence

namespace Incidence

variable {meshes : identified.Meshes}

/-- Each stored count is exactly the original cell's retained triangle count. -/
theorem sizes_eq (assembly : Incidence meshes) :
    ∀ face, sizeAt assembly.sizes face.val = (refined.mesh face).triangles.length :=
  assembly.laws.sizes_eq

/-- The complete count is the consecutive total of the same stored size table. -/
theorem count_eq (assembly : Incidence meshes) :
    assembly.count = Fin.Family.total faces.regulars.length (sizeAt assembly.sizes) :=
  assembly.laws.count_eq

/-- Every stored cell is the same original exterior-incidence adapter. -/
theorem cells_eq (assembly : Incidence meshes) :
    ∀ face, assembly.cells.get face = meshes.cellAt assembly.sizes assembly.sizes_eq face :=
  assembly.laws.cells_eq

/-- The combined table is precisely the same consecutive original family assembly. -/
theorem combined_eq (assembly : Incidence meshes) :
    assembly.combined = Stokes.Triangulation.assemble faces.regulars.length (sizeAt assembly.sizes)
      assembly.count assembly.count_eq assembly.cells.get :=
  assembly.laws.combined_eq

/-- The final triangulation uses this same stored cancellation without rerunning it. -/
theorem triangulation_eq (assembly : Incidence meshes) :
    assembly.triangulation = assembly.combined.withBoundaryCancellation assembly.cancellation :=
  assembly.laws.triangulation_eq

/-- Assemble the same mapped cells and cancel their original exterior words once, retaining all completed work. -/
def ofMeshes (meshes : identified.Meshes) : Incidence meshes :=
  let sizes := Vector.Basic.vectorOfFn fun face => (refined.mesh face).triangles.length
  have sizes_eq : ∀ face, sizeAt sizes face.val = (refined.mesh face).triangles.length :=
    fun face => (sizeAt_eq sizes face).trans (Vector.Basic.vectorOfFn_apply _ face)
  let count := Fin.Family.total faces.regulars.length (sizeAt sizes)
  let cells := DependentVector.ofFn (meshes.cellAt sizes sizes_eq)
  let combined := Stokes.Triangulation.assemble faces.regulars.length (sizeAt sizes) count rfl cells.get
  let cancellation := Topology.Mesh.EdgeCancellation.cancelEdges combined.boundary
  let triangulation := combined.withBoundaryCancellation cancellation
  ⟨sizes, count, cells, combined, cancellation, triangulation,
    ⟨sizes_eq, rfl, DependentVector.ofFn_get _, rfl, rfl⟩⟩

/-- A consecutive global face decodes to its same original bounded cell and local face. -/
@[expose] def decode (assembly : Incidence meshes) (index : Fin assembly.count) :
    Fin.Family.Coordinate faces.regulars.length (sizeAt assembly.sizes) :=
  Fin.Family.decode faces.regulars.length (sizeAt assembly.sizes) (Fin.cast assembly.count_eq index)

/-- Recover the original retained local triangle bound of the decoded global face. -/
@[expose] def localIndex (assembly : Incidence meshes) (index : Fin assembly.count) :
    Fin (refined.mesh (assembly.decode index).1).triangles.length :=
  Fin.cast (assembly.sizes_eq (assembly.decode index).1) (assembly.decode index).2

/-- Embed an original bounded triangle occurrence into the same complete assembled face bank. -/
@[expose] def encode (assembly : Incidence meshes) (face : Fin faces.regulars.length)
    (index : Fin (refined.mesh face).triangles.length) : Fin assembly.count :=
  Fin.cast assembly.count_eq.symm (Fin.Family.encode faces.regulars.length (sizeAt assembly.sizes)
    ⟨face, Fin.cast (assembly.sizes_eq face).symm index⟩)

/-- Every original triangle embedding decodes to its identical original cell and exact local size view. -/
theorem decode_encode (assembly : Incidence meshes) (face : Fin faces.regulars.length)
    (index : Fin (refined.mesh face).triangles.length) :
    assembly.decode (assembly.encode face index) = ⟨face, Fin.cast (assembly.sizes_eq face).symm index⟩ := by
  have restored : Fin.cast assembly.count_eq (assembly.encode face index) =
      Fin.Family.encode faces.regulars.length (sizeAt assembly.sizes)
        ⟨face, Fin.cast (assembly.sizes_eq face).symm index⟩ := Fin.ext rfl
  exact (congrArg (Fin.Family.decode faces.regulars.length (sizeAt assembly.sizes)) restored).trans
    (Fin.Family.decode_encode _ _ _)

/-- The final assembled face is exactly its decoded original stored mapped cell triangle. -/
theorem faces_eq (assembly : Incidence meshes) (index : Fin assembly.count) :
    assembly.triangulation.faces index = (meshes.get (assembly.decode index).1).faces (assembly.localIndex index) := by
  have final := (congrArg (fun triangulation : Stokes.Triangulation vertices.count assembly.count =>
    triangulation.faces index) assembly.triangulation_eq).trans
      (assembly.combined.withBoundaryCancellation_faces assembly.cancellation index)
  have combined := congrArg (fun triangulation : Stokes.Triangulation vertices.count assembly.count =>
    triangulation.faces index) assembly.combined_eq
  have original := Stokes.Triangulation.assemble_faces faces.regulars.length (sizeAt assembly.sizes)
    assembly.count assembly.count_eq assembly.cells.get index
  have cell := (congrArg (fun triangulation : Stokes.Triangulation vertices.count
      (sizeAt assembly.sizes (assembly.decode index).1.val) => triangulation.faces (assembly.decode index).2)
    (assembly.cells_eq (assembly.decode index).1)).trans
      (meshes.cellAt_faces assembly.sizes assembly.sizes_eq (assembly.decode index).1 (assembly.decode index).2)
  exact final.trans (combined.trans (original.trans cell))

/-- Every original bounded triangle is retained literally at its exact consecutive global index. -/
theorem faces_encode (assembly : Incidence meshes) (face : Fin faces.regulars.length)
    (index : Fin (refined.mesh face).triangles.length) :
    assembly.triangulation.faces (assembly.encode face index) = (meshes.get face).faces index :=
  (assembly.faces_eq _).trans
    (congrArg (fun original : Fin.Family.Coordinate faces.regulars.length (sizeAt assembly.sizes) =>
      (meshes.get original.1).faces (Fin.cast (assembly.sizes_eq original.1) original.2))
      (assembly.decode_encode face index))

/-- Every assembled face has exactly the original stored mapped triangle's strictly positive coordinate area. -/
theorem triangle_positive (assembly : Incidence meshes) (index : Fin assembly.count) :
    0 < vertices.triangleArea (assembly.triangulation.faces index) :=
  Eq.ndrec (motive := fun triangle => 0 < vertices.triangleArea triangle)
    (meshes.triangle_positive (assembly.decode index).1 (assembly.localIndex index)) (assembly.faces_eq index).symm

/-- The combined boundary consists of precisely the same original cached cell exteriors under the common vertex map. -/
theorem combined_boundary (assembly : Incidence meshes) :
    assembly.combined.boundary = (List.ofFn fun face : Fin faces.regulars.length =>
      (exteriors.get face).edges.map (VertexSewing.OrientedEdge.map (identified.cellMap face))).flatten := by
  have combined := congrArg Stokes.Triangulation.boundary assembly.combined_eq
  have original := Stokes.Triangulation.assemble_boundary faces.regulars.length
    (sizeAt assembly.sizes) assembly.count assembly.count_eq assembly.cells.get
  have cells := OfFn.Basic.ofFn_congr fun face =>
    (congrArg Stokes.Triangulation.boundary (assembly.cells_eq face)).trans
      (meshes.cellAt_boundary assembly.sizes assembly.sizes_eq face)
  exact combined.trans (original.trans (congrArg List.flatten cells))

/-- Every actual stored original cell-exterior occurrence belongs to the combined spine at its same mapped edge. -/
theorem combined_boundary_member (assembly : Incidence meshes) (face : Fin faces.regulars.length)
    (edge : Stokes.OrientedEdge (refined.mesh face).vertices.count) (member : edge ∈ (exteriors.get face).edges) :
    VertexSewing.OrientedEdge.map (identified.cellMap face) edge ∈ assembly.combined.boundary :=
  assembly.combined_boundary.symm ▸
    mem_flatten_of_mem (OfFn.Basic.mem_ofFn.mpr ⟨face, rfl⟩) (Map.mem_map_of_mem member)

/-- Every same original occurrence in the combined mapped exterior spine is distinct. -/
theorem combined_boundary_nodup (assembly : Incidence meshes) : assembly.combined.boundary.Nodup := by
  rewrite [assembly.combined_boundary]
  apply OfFn.Nodup.nodup_flatten_ofFn
  · intro face
    exact meshes.exteriorCell_boundary face ▸ meshes.exteriorCell_nodup face
  · intro first last different edge firstMember other lastMember same
    exact meshes.exteriorCell_disjoint first last different edge
      ((meshes.exteriorCell_boundary first).symm ▸ firstMember)
      ((meshes.exteriorCell_boundary last).symm ▸ (same.symm ▸ lastMember))

/-- Every combined original exterior occurrence retains distinct endpoints in the common vertex bank. -/
theorem combined_boundary_nonloop (assembly : Incidence meshes) (edge : Stokes.OrientedEdge vertices.count)
    (member : edge ∈ assembly.combined.boundary) : edge.start ≠ edge.finish := by
  have original := assembly.combined_boundary ▸ member
  rcases Flatten.mem_flatMap.mp (Flatten.flatten_eq_flatMap _ ▸ original) with ⟨block, blockMember, edgeMember⟩
  rcases OfFn.Basic.mem_ofFn.mp blockMember with ⟨face, blockEqual⟩
  cases blockEqual
  rcases Map.mem_map.mp edgeMember with ⟨originalEdge, originalMember, same⟩
  cases same
  intro equal
  exact (exteriors.get face).edges_nonloop originalEdge originalMember (identified.cell_injective face equal)

/-- The final retained ordinary-cell boundary has no repeated directed occurrence. -/
theorem boundary_nodup (assembly : Incidence meshes) : assembly.triangulation.boundary.Nodup := by
  have unique := assembly.cancellation.boundary_nodup assembly.combined_boundary_nodup
  exact (congrArg Stokes.Triangulation.boundary assembly.triangulation_eq).symm ▸ unique

/-- A directed edge survives precisely when its reverse is absent from the same combined original exterior spine.

Both membership tests concern the actual retained common vertex bank.
Distinct original occurrences and nonloop endpoints are constructed from
the same cell caches, so no uniqueness or successful-pairing premise is supplied.
-/
theorem boundary_mem_iff (assembly : Incidence meshes) (edge : Stokes.OrientedEdge vertices.count) :
    edge ∈ assembly.triangulation.boundary ↔
      edge ∈ assembly.combined.boundary ∧ edge.reverse ∉ assembly.combined.boundary := by
  have final := congrArg Stokes.Triangulation.boundary assembly.triangulation_eq
  rewrite [final]
  by_cases member : edge ∈ assembly.combined.boundary
  · exact assembly.cancellation.boundary_mem_iff assembly.combined_boundary_nodup edge
      (assembly.combined_boundary_nonloop edge member)
  · constructor
    · intro retained
      exact (member (assembly.cancellation.boundary_subset edge retained)).elim
    · intro retained
      exact (member retained.1).elim

/-- Every original exterior edge with an actual opposite original occurrence is absent from the final boundary. -/
theorem boundary_excludes_pair (assembly : Incidence meshes) (edge : Stokes.OrientedEdge vertices.count)
    (opposite : edge.reverse ∈ assembly.combined.boundary) : edge ∉ assembly.triangulation.boundary :=
  fun retained => ((assembly.boundary_mem_iff edge).mp retained).2 opposite

/-- Every source-sheet edge of an original stored seam is absent from the final ordinary-cell boundary. -/
theorem seam_first_not_boundary (assembly : Incidence meshes) (index : Fin sewing.candidates.length)
    (sheet : Fin degree.value) :
    VertexSewing.OrientedEdge.map (identified.cellMap (sewing.candidateAt index).first.face)
      ((sewing.get index).first.1.indexedEdge (sewing.get index).first.2.val sheet) ∉
        assembly.triangulation.boundary := by
  apply assembly.boundary_excludes_pair
  have target := assembly.combined_boundary_member (sewing.candidateAt index).last.face
    ((sewing.get index).last.1.indexedEdge (sewing.get index).last.2.val ((sewing.get index).lastSheet sheet))
    (sewing.last_indexed_mem index _)
  exact identified.indexed_opposite index sheet ▸ target

/-- Every second-bank sheet edge of an original stored seam is absent from the final ordinary-cell boundary.

Surjectivity of the same retained endpoint classification supplies its
original first-bank sheet. The common map makes those actual lifted edges
opposite, and the exact cancellation characterization removes both.
-/
theorem seam_last_not_boundary (assembly : Incidence meshes) (index : Fin sewing.candidates.length)
    (sheet : Fin degree.value) :
    VertexSewing.OrientedEdge.map (identified.cellMap (sewing.candidateAt index).last.face)
      ((sewing.get index).last.1.indexedEdge (sewing.get index).last.2.val sheet) ∉
        assembly.triangulation.boundary := by
  obtain ⟨source, same⟩ := (sewing.get index).lastSheet_surjective sheet
  apply assembly.boundary_excludes_pair
  have first := assembly.combined_boundary_member (sewing.candidateAt index).first.face
    ((sewing.get index).first.1.indexedEdge (sewing.get index).first.2.val source)
    (sewing.first_indexed_mem index source)
  have opposite := identified.indexed_opposite index source
  dsimp only at opposite
  rewrite [same] at opposite
  exact ((congrArg Stokes.OrientedEdge.reverse opposite).trans (Stokes.OrientedEdge.reverse_reverse _)).symm ▸ first

/-- Both original occurrence families of a geometric seam candidate are absent from the remaining boundary. -/
@[expose] def ExcludesCandidate (assembly : Incidence meshes) (candidate : exteriors.Candidate) : Prop :=
  (∀ sheet, VertexSewing.OrientedEdge.map (identified.cellMap candidate.first.face)
    (candidate.first.entry.1.indexedEdge candidate.first.entry.2 sheet) ∉ assembly.triangulation.boundary) ∧
  (∀ sheet, VertexSewing.OrientedEdge.map (identified.cellMap candidate.last.face)
    (candidate.last.entry.1.indexedEdge candidate.last.entry.2 sheet) ∉ assembly.triangulation.boundary)

/-- Every same original candidate's two complete sheet families are removed using its already stored comparison. -/
theorem candidate_excluded (assembly : Incidence meshes) (index : Fin sewing.candidates.length) :
    assembly.ExcludesCandidate (sewing.candidateAt index) := by
  constructor
  · intro sheet
    exact Eq.ndrec (motive := fun selected =>
      VertexSewing.OrientedEdge.map (identified.cellMap (sewing.candidateAt index).first.face)
        (selected.1.indexedEdge selected.2 sheet) ∉ assembly.triangulation.boundary)
      (assembly.seam_first_not_boundary index sheet) (sewing.get_retainsEntries index).1
  · intro sheet
    exact Eq.ndrec (motive := fun selected =>
      VertexSewing.OrientedEdge.map (identified.cellMap (sewing.candidateAt index).last.face)
        (selected.1.indexedEdge selected.2 sheet) ∉ assembly.triangulation.boundary)
      (assembly.seam_last_not_boundary index sheet) (sewing.get_retainsEntries index).2

/-- An actual regular-target connection removes every sheet lift of its same original source occurrence.

Its stored inventory position identifies the exact original candidate.
The retained orientation certificate identifies the source with that
candidate's first or last occurrence, whose whole sheet family is removed.
-/
theorem sharedSeam_not_boundary (assembly : Incidence meshes) (first : exteriors.Occurrence)
    (lastFace : Fin faces.regulars.length) (connection : sewing.SharedSeam first lastFace) (sheet : Fin degree.value) :
    VertexSewing.OrientedEdge.map (identified.cellMap first.face)
      (first.entry.1.indexedEdge first.entry.2 sheet) ∉ assembly.triangulation.boundary := by
  have cleared : assembly.ExcludesCandidate connection.pairing.val :=
    connection.location.property ▸ assembly.candidate_excluded connection.location.val
  rcases connection.pairing.property with ⟨same, _⟩ | ⟨_, same⟩
  · exact Eq.ndrec (motive := fun occurrence : exteriors.Occurrence =>
      VertexSewing.OrientedEdge.map (identified.cellMap occurrence.face)
        (occurrence.entry.1.indexedEdge occurrence.entry.2 sheet) ∉ assembly.triangulation.boundary)
      (cleared.1 sheet) same
  · exact Eq.ndrec (motive := fun occurrence : exteriors.Occurrence =>
      VertexSewing.OrientedEdge.map (identified.cellMap occurrence.face)
        (occurrence.entry.1.indexedEdge occurrence.entry.2 sheet) ∉ assembly.triangulation.boundary)
      (cleared.2 sheet) same

/-- Every sheet lift is absent when the same retained side classification has a regular target. -/
@[expose] def ExcludesRegular (assembly : Incidence meshes) {neighbors : faces.NeighborBank}
    {occurrence : exteriors.Occurrence} (classified : occurrence.Classification neighbors) : Prop :=
  match classified.neighbor with
  | ⟨.adjacent _ _ _, .regular _ _⟩ => ∀ sheet,
      VertexSewing.OrientedEdge.map (identified.cellMap occurrence.face)
        (occurrence.entry.1.indexedEdge occurrence.entry.2 sheet) ∉ assembly.triangulation.boundary
  | ⟨.adjacent _ _ _, .hole _ _⟩ => True
  | ⟨.exterior _, _⟩ => True

/-- Every actual regular-target connection proves removal of the same original occurrence's complete sheet family. -/
theorem regular_excluded (assembly : Incidence meshes) {neighbors : faces.NeighborBank}
    {occurrence : exteriors.Occurrence} (classified : occurrence.Classification neighbors)
    (connection : classified.RegularSeam sewing) : assembly.ExcludesRegular classified := by
  unfold ExcludesRegular
  unfold Occurrence.Classification.RegularSeam at connection
  generalize neighborEqual : classified.neighbor = neighbor at connection ⊢
  clear neighborEqual
  cases neighbor with
  | mk geometry location =>
      cases geometry with
      | adjacent other member matching =>
          cases location with
          | regular position equal =>
              intro sheet
              exact assembly.sharedSeam_not_boundary occurrence position connection sheet
          | hole position equal => exact True.intro
      | exterior equal => exact True.intro

/-- The final remaining boundary has no reversed pair at distinct positions. -/
theorem boundary_noReversePair (assembly : Incidence meshes) :
    assembly.triangulation.boundary.Pairwise (fun first last => first ≠ last.reverse) :=
  Eq.ndrec (motive := fun triangulation : Stokes.Triangulation vertices.count assembly.count =>
    triangulation.boundary.Pairwise (fun first last => first ≠ last.reverse))
    assembly.cancellation.noReversePair assembly.triangulation_eq.symm

/-- Every final boundary occurrence comes from the same original mapped exterior words. -/
theorem boundary_subset (assembly : Incidence meshes) (edge : Stokes.OrientedEdge vertices.count)
    (member : edge ∈ assembly.triangulation.boundary) :
    edge ∈ (List.ofFn fun face : Fin faces.regulars.length =>
      (exteriors.get face).edges.map (VertexSewing.OrientedEdge.map (identified.cellMap face))).flatten := by
  have final := congrArg Stokes.Triangulation.boundary assembly.triangulation_eq
  have retained : edge ∈ assembly.cancellation.boundary :=
    Eq.ndrec (motive := fun boundary => edge ∈ boundary) member final
  exact Eq.ndrec (motive := fun boundary => edge ∈ boundary)
    (assembly.cancellation.boundary_subset edge retained) assembly.combined_boundary

end Incidence

end PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Vertices.Meshes

namespace LiftedMeshes.VertexPreparation

open PuncturedFaces.CellMeshes (Refinement)

variable {degree : Nat.Positive.RootDegree} {prepared : LiftedMeshes bank degree}
  {refinement : (depth : Nat) × Refinement prepared.cells depth}

/-- Assemble the retained common mapped cells and construct their exterior cancellation certificates internally. -/
def incidence (realized : prepared.VertexPreparation refinement) :=
  PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Vertices.Meshes.Incidence.ofMeshes realized.meshes

end LiftedMeshes.VertexPreparation

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
