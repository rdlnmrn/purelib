module

import Purelib.Curves.Superelliptic.Branches.Mesh.Incidence.Hosts
public import Purelib.Curves.Superelliptic.Branches.Mesh.Incidence
public import Purelib.Topology.Polygon.Stokes.ActiveVertices
public import Purelib.Curves.Superelliptic.Branches.Mesh.Vertices.Fibres
import Purelib.Curves.Superelliptic.Branches.Mesh.Vertices.Fibres.Contacts
import Purelib.RootIsolation.Power.Mesh.Vertices
import Purelib.RootIsolation.Power.Frame.Preparation.Region.Vertices
import Purelib.Data.List.Deduplicate
import Purelib.Data.List.Filter
import Purelib.Data.List.Flatten
import Purelib.Data.List.Nodup
import Purelib.Data.List.OfFn.Basic

/-!
# Complete fibres of the actual fine ordinary mesh

Each retained base coordinate represents exactly the original degree many
vertices among the active labels of the same assembled triangulation. Any
retained regular cell witnessing the coordinate gives its complete fibre.
-/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.List
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial
open Purelib.RootIsolation

variable {chosenDepth sheets : Nat}
  {DegreeShape : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}

variable {faces : PuncturedFaces bank} {degree : Nat.Positive.RootDegree}
  {frames : Power.Grid.FrameBank bank.grid degree}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}

namespace PuncturedFaces.CellMeshes.Refinement

/-- Enumerate the distinct original base coordinates in the union of the retained regular-cell banks.

The existing canonical-coordinate deduplication keeps the last occurrence
of every actual coordinate in the concatenated original bounded cell order.
-/
def baseCoordinates (refined : Refinement cells chosenDepth) : List Canonical :=
  Deduplicate.deduplicateCandidates
    ((List.ofFn (fun face : Fin faces.regulars.length => face)).flatMap fun face =>
      (refined.mesh face).vertices.coordinates)

/-- A coordinate in the original base list is retained by at least one bounded original regular cell. -/
theorem mem_baseCoordinates_iff (refined : Refinement cells chosenDepth) (point : Canonical) :
    point ∈ refined.baseCoordinates ↔
      ∃ face : Fin faces.regulars.length, point ∈ (refined.mesh face).vertices.coordinates := by
  refine (Deduplicate.mem_deduplicateCandidates point _).trans ⟨?_, ?_⟩
  · intro member
    obtain ⟨face, _, retained⟩ := Flatten.mem_flatMap.mp member
    exact ⟨face, retained⟩
  · rintro ⟨face, retained⟩
    exact Flatten.mem_flatMap.mpr ⟨face, OfFn.Basic.mem_ofFn.mpr ⟨face, rfl⟩, retained⟩

/-- The retained base coordinates have no duplicate entries. -/
theorem baseCoordinates_nodup (refined : Refinement cells chosenDepth) : refined.baseCoordinates.Nodup :=
  Deduplicate.deduplicateCandidates_nodup _

end PuncturedFaces.CellMeshes.Refinement

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Vertices.Meshes.Incidence

variable {refined : Refinement cells chosenDepth} {exteriors : Exteriors refined}
  {sewing : exteriors.Sewing} {vertices : VertexBank refined} {identified : sewing.Vertices vertices}
  {meshes : identified.Meshes}

/-- Read an active fine label at its original local triangle corner and bounded ordinary cell. -/
private theorem activeCellVertex (assembly : Incidence meshes) (active : assembly.triangulation.ActiveVertices)
    (vertex : Fin vertices.count) (member : vertex ∈ active.labels) :
    ∃ (face : Fin faces.regulars.length) (index : Fin (refined.mesh face).vertices.count),
      identified.cellMap face index = vertex := by
  obtain ⟨face, index, side, same⟩ := (assembly.activeVertex_mem_iff active vertex).mp member
  exact ⟨face, ((refined.mesh face).triangulation.faces index).edge side |>.start, same⟩

/-- The exact common sheet fibre over a retained coordinate is the active fibre of the assembled mesh.

All original sheet readbacks occur in actual retained local triangles.
For completeness, a bounded assembled face gives its actual cell corner;
the stored side or corner identification transfers the whole fibre to
the displayed incident regular cell.
-/
theorem pointFibre_active_iff (assembly : Incidence meshes) (active : assembly.triangulation.ActiveVertices)
    (face : Fin faces.regulars.length) (point : Canonical)
    (member : point ∈ (refined.mesh face).vertices.coordinates) (vertex : Fin vertices.count) :
    vertex ∈ identified.pointFibre face point member ↔ vertex ∈ active.labels ∧ vertices.coordinate vertex = point := by
  constructor
  · intro inFibre
    obtain ⟨sheet, same⟩ := (identified.mem_pointFibre_iff face point member vertex).mp inFibre
    obtain ⟨native, side, edgeStart⟩ := (refined.mesh face).point_occurs point member sheet
    have mapped := congrArg (identified.cellMap face) edgeStart
    have activeMember := (assembly.activeVertex_mem_iff active vertex).mpr ⟨face, native, side, mapped.trans same⟩
    exact ⟨activeMember, ((identified.mem_pointFibre_iff_cellMap face point member vertex).mp inFibre).1⟩
  · rintro ⟨activeMember, coordinate⟩
    obtain ⟨source, index, same⟩ := assembly.activeCellVertex active vertex activeMember
    let original := (refined.mesh source).vertices
    have pointRead := (identified.cellMap_coordinate source index).trans
      ((congrArg vertices.coordinate same).trans coordinate)
    have originalMember : point ∈ original.coordinates := pointRead ▸ original.coordinate_mem index
    have inSource := (identified.mem_pointFibre_iff_cellMap source point originalMember vertex).mpr
      ⟨coordinate, index, same⟩
    exact (identified.pointFibre_contact_iff source face point originalMember member vertex).mp inSource

/-- The physically used base coordinates are exactly those retained by an original fine regular cell.

The witnesses come from actual signed triangle corners of the same
assembled mesh. Each retained coordinate has a vertex because its original
finite sheet count is positive.
-/
theorem exists_activeCoordinate_iff (assembly : Incidence meshes) (active : assembly.triangulation.ActiveVertices)
    (point : Canonical) :
    (∃ vertex ∈ active.labels, vertices.coordinate vertex = point) ↔
      ∃ face : Fin faces.regulars.length, point ∈ (refined.mesh face).vertices.coordinates := by
  constructor
  · rintro ⟨vertex, activeMember, coordinate⟩
    obtain ⟨source, index, same⟩ := assembly.activeCellVertex active vertex activeMember
    have pointRead := (identified.cellMap_coordinate source index).trans
      ((congrArg vertices.coordinate same).trans coordinate)
    exact ⟨source, pointRead ▸ (refined.mesh source).vertices.coordinate_mem index⟩
  · rintro ⟨face, member⟩
    let sheet : Fin degree.value := ⟨0, degree.positive⟩
    let vertex := identified.pointMap face point member sheet
    have inFibre := (identified.mem_pointFibre_iff face point member vertex).mpr ⟨sheet, rfl⟩
    exact ⟨vertex, (assembly.pointFibre_active_iff active face point member vertex).mp inFibre⟩

/-- The distinct original coordinate list enumerates precisely the base points of the actual active fine vertices. -/
theorem mem_baseCoordinates_iff_active (assembly : Incidence meshes)
    (active : assembly.triangulation.ActiveVertices) (point : Canonical) :
    point ∈ refined.baseCoordinates ↔ ∃ vertex ∈ active.labels, vertices.coordinate vertex = point :=
  (refined.mem_baseCoordinates_iff point).trans (assembly.exists_activeCoordinate_iff active point).symm

/-- The actual active fine mesh has one original degree's worth of vertices per distinct used base coordinate.

The retained active labels partition by their exact coordinate readings.
Each part has the same members as the complete sheet fibre of an original
incident cell. Distinct base coordinates have disjoint parts, and the
partition contains exactly the same original active labels.
-/
theorem activeVertexCount_eq (assembly : Incidence meshes) (active : assembly.triangulation.ActiveVertices) :
    active.labels.length = degree.value * refined.baseCoordinates.length := by
  let select (point : Canonical) (vertex : Fin vertices.count) := decide (vertices.coordinate vertex = point)
  let group (point : Canonical) := active.labels.filter (select point)
  have groupMember (point : Canonical) (vertex : Fin vertices.count) :
      vertex ∈ group point ↔ vertex ∈ active.labels ∧ vertices.coordinate vertex = point :=
    ⟨fun member =>
      let found := Filter.mem_filter.mp member
      ⟨found.1, of_decide_eq_true found.2⟩,
      fun member => Filter.mem_filter.mpr ⟨member.1, decide_eq_true member.2⟩⟩
  have groupUnique (point : Canonical) : (group point).Nodup :=
    Nodup.filter (select point) active.distinct
  have groupLength (point : Canonical) (used : point ∈ refined.baseCoordinates) :
      (group point).length = degree.value := by
    obtain ⟨face, member⟩ := (refined.mem_baseCoordinates_iff point).mp used
    have equivalent (vertex : Fin vertices.count) :
        vertex ∈ group point ↔ vertex ∈ identified.pointFibre face point member :=
      (groupMember point vertex).trans (assembly.pointFibre_active_iff active face point member vertex).symm
    have fibreUnique := identified.pointFibre_nodup face point member
    have sameLength := Nat.le_antisymm
      (Nodup.nodup_length_le_of_mem (groupUnique point) fibreUnique
        (fun vertex present => (equivalent vertex).mp present))
      (Nodup.nodup_length_le_of_mem fibreUnique (groupUnique point)
        (fun vertex present => (equivalent vertex).mpr present))
    exact sameLength.trans (identified.pointFibre_length face point member)
  let partition := refined.baseCoordinates.flatMap group
  have partitionUnique : partition.Nodup := by
    apply Nodup.flatMap group refined.baseCoordinates_nodup (fun point _ => groupUnique point)
    intro first _ last _ different vertex inFirst inLast
    exact different (((groupMember first vertex).mp inFirst).2.symm.trans ((groupMember last vertex).mp inLast).2)
  have coverage (vertex : Fin vertices.count) : vertex ∈ active.labels ↔ vertex ∈ partition := by
    constructor
    · intro member
      let point := vertices.coordinate vertex
      have used := (assembly.mem_baseCoordinates_iff_active active point).mpr ⟨vertex, member, rfl⟩
      exact Flatten.mem_flatMap.mpr ⟨point, used, (groupMember point vertex).mpr ⟨member, rfl⟩⟩
    · intro member
      obtain ⟨point, _, inGroup⟩ := Flatten.mem_flatMap.mp member
      exact ((groupMember point vertex).mp inGroup).1
  have length := Nat.le_antisymm
    (Nodup.nodup_length_le_of_mem active.distinct partitionUnique
      (fun vertex member => (coverage vertex).mp member))
    (Nodup.nodup_length_le_of_mem partitionUnique active.distinct
      (fun vertex member => (coverage vertex).mpr member))
  exact length.trans
    ((Flatten.flatMap_length_of_constant refined.baseCoordinates group degree.value groupLength).trans
      (Nat.mul_comm _ _))

end PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Vertices.Meshes.Incidence

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
