module

public import Purelib.Curves.Superelliptic.Branches.Mesh.Vertices
import Purelib.Curves.Superelliptic.Branches.Mesh
import Purelib.Curves.Superelliptic.Branches.Mesh.Sewing
import Purelib.RootIsolation.Power.Mesh.Exterior
import Purelib.Polynomial.Geometry.Grid.CellBoundary.Sides
import Purelib.Geometry.Rectangle.Partition.PreparedBoxBoundary.Walk
import Purelib.Data.List.Map
import Purelib.Data.List.Nodup

/-! Directed coordinate keys identify the original ordinary-cell exterior
occurrences. Their same mapped lifts additionally retain the original
source-sheet label; no occurrence lookup or transport is reconstructed. -/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.List
open Purelib.Polynomial
open Purelib.Geometry.Rectangle.Partition
open Purelib.Riemann.Meshes.GridLiftedDualSteps (GridSide)
open Purelib.Topology.Polygon
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh (EdgeBank)

variable {chosenDepth : Nat} {sheets : Nat}
  {DegreeShape : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors

variable {faces : PuncturedFaces bank} {degree : Nat.Positive.RootDegree}
  {frames : RootIsolation.Power.Grid.FrameBank bank.grid degree}
  {edges : RootIsolation.Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : Refinement cells chosenDepth} {exteriors : Exteriors refined}

namespace Occurrence

/-- Equal directed coordinate keys recover the same original ordinary-face position.

Distinct retained cells have interior-separated proper boxes, so their
complete positive boundary words cannot share a directed occurrence.
-/
theorem face_eq_of_key (first last : exteriors.Occurrence) (same : first.key = last.key) :
    first.face = last.face := by
  by_cases equal : first.face = last.face
  · exact equal
  · exact (GridSide.boundaryEdges_disjoint chosenDepth chosenDepth
      (faces.regularAt first.face).cell.box_proper (faces.regularAt last.face).cell.box_proper
      (faces.regularAt_separated first.face last.face equal) first.boundary_member
      (same.symm ▸ last.boundary_member)).elim

/-- Equal directed coordinate keys recover the identical retained signed exterior occurrence.

After identifying the original face, the same exterior's exact geometric
key word has no duplicate positions. Its two bounded positions and stored
signed-entry readbacks therefore identify the complete original payload.
-/
theorem eq_of_key (first last : exteriors.Occurrence) (same : first.key = last.key) : first = last := by
  have faceEqual := first.face_eq_of_key last same
  rcases first with ⟨firstFace, firstPosition, firstSelected, firstRead⟩
  rcases last with ⟨lastFace, lastPosition, lastSelected, lastRead⟩
  change firstFace = lastFace at faceEqual
  cases faceEqual
  let key := fun selected : EdgeBank.Entry (refined.mesh firstFace).vertices × Bool =>
    EdgeBank.signedKey selected.1 selected.2
  have unique : ((exteriors.get firstFace).entries.map key).Nodup :=
    (exteriors.get firstFace).entries_keys.symm ▸
      PreparedBoxBoundary.boundaryEdges_nodup _ _ (faces.regularAt firstFace).cell.box_proper
  change key firstSelected = key lastSelected at same
  have cached : key ((exteriors.get firstFace).entries[firstPosition.val]'firstPosition.isLt) =
      key ((exteriors.get firstFace).entries[lastPosition.val]'lastPosition.isLt) :=
    (congrArg key firstRead).symm.trans (same.trans (congrArg key lastRead))
  have firstBound : firstPosition.val < ((exteriors.get firstFace).entries.map key).length :=
    (Map.length_map key _).symm ▸ firstPosition.isLt
  have lastBound : lastPosition.val < ((exteriors.get firstFace).entries.map key).length :=
    (Map.length_map key _).symm ▸ lastPosition.isLt
  have readings := (Map.getElem_map key _ firstPosition.val firstPosition.isLt firstBound).trans
    (cached.trans (Map.getElem_map key _ lastPosition.val lastPosition.isLt lastBound).symm)
  have positions : firstPosition = lastPosition :=
    Fin.ext (Nodup.getElem_index_injective unique firstBound lastBound readings)
  cases positions
  cases firstRead
  cases lastRead
  rfl

end Occurrence

namespace Sewing.Vertices

variable {sewing : exteriors.Sewing} {vertices : VertexBank refined}

/-- Equal mapped original directed lifts identify both their exact occurrence and original source sheet.

The common vertex map preserves both original coordinate endpoints and is
injective on each retained cell. Once the same signed occurrence is fixed,
its source-sheet readback identifies the original sheet without a search.
-/
theorem occurrenceEdge_eq_iff (identified : sewing.Vertices vertices)
    (first last : exteriors.Occurrence) (firstSheet lastSheet : Fin degree.value) :
    identified.occurrenceEdge first firstSheet = identified.occurrenceEdge last lastSheet ↔
      first = last ∧ firstSheet = lastSheet := by
  constructor
  · intro same
    have keys : first.key = last.key :=
      (identified.occurrenceEdge_coordinates first firstSheet).symm.trans
        ((congrArg (fun edge : Stokes.OrientedEdge vertices.count =>
          (vertices.coordinate edge.start, vertices.coordinate edge.finish)) same).trans
            (identified.occurrenceEdge_coordinates last lastSheet))
    have occurrences := first.eq_of_key last keys
    cases occurrences
    exact ⟨rfl, identified.occurrenceEdge_start_injective first (congrArg Stokes.OrientedEdge.start same)⟩
  · rintro ⟨rfl, rfl⟩
    rfl

end Sewing.Vertices

end PuncturedFaces.CellMeshes.Refinement.Exteriors

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

end
