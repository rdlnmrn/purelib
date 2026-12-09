module

public import Purelib.Curves.Superelliptic.Branches.MeshCoords.Faces
public import Purelib.Topology.Mesh.DualWalks
import Purelib.Topology.Mesh.DualWalks.Map
import Purelib.Topology.Mesh.QuadrilateralDual
import Purelib.Topology.Surface.Sewing.VertexSewing

/-! # Diagonal dual walks through an original ordinary leaf and sheet -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Vertices.Meshes.Incidence

open Purelib.Data
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation
open Power.Frame.Preparation.Region.Budget
open Purelib.Topology.Mesh.DualWalks
open Purelib.Topology.Mesh.QuadrilateralDual (QuadOccurrence)
open Purelib.Topology.Polygon.Stokes
open Purelib.Topology.Surface.Sewing

variable {chosenDepth sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}
  {faces : PuncturedFaces bank} {degree : Nat.Positive.RootDegree}
  {frames : Power.Grid.FrameBank bank.grid degree}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : Refinement cells chosenDepth} {exteriors : Exteriors refined}
  {sewing : exteriors.Sewing} {vertices : VertexBank refined} {identified : sewing.Vertices vertices}
  {meshes : identified.Meshes}

/-- Connect the actual triangle halves of one original saved ordinary leaf and sheet.

The stored quadrilateral identifies the exact two original local faces.
The original cell vertex map and assembly index then carry the same
diagonal walk to the retained ordinary incidence.
-/
public def leafDual (assembly : Incidence meshes) (coordinate : Refinement.Coordinates refined)
    (cell : Fin faces.regulars.length) (row : Fin (coordinate.get cell).count) (sheet : Fin degree.value)
    (first last : Fin 2) :
    let index (half : Fin 2) := Mesh.Coordinates.encode (refined.mesh cell) (coordinate.get cell) ⟨row, sheet, half⟩
    DualWalk assembly.triangulation.faces (assembly.encode cell (index first)) (assembly.encode cell (index last)) := by
  let mesh := refined.mesh cell
  let coordinates := coordinate.get cell
  let quad := (coordinates.leaf mesh row).2.quadrilateralAt sheet
  let index (half : Fin 2) := Mesh.Coordinates.encode mesh coordinates ⟨row, sheet, half⟩
  let located : QuadOccurrence mesh.triangulation.faces quad :=
    ⟨index 0, index 1, Mesh.Coordinates.face_encode mesh coordinates ⟨row, sheet, 0⟩,
      Mesh.Coordinates.face_encode mesh coordinates ⟨row, sheet, 1⟩⟩
  have read (half : Fin 2) :
      located.triangle (decide (half.val = 1)) = index half := by
    exact Fin.cases rfl (Fin.cases rfl (fun impossible => nomatch impossible)) half
  let original : DualWalk mesh.triangulation.faces (index first) (index last) :=
    Eq.mp (congrArg₂ (DualWalk mesh.triangulation.faces) (read first) (read last))
      (located.connect (decide (first.val = 1)) (decide (last.val = 1)))
  have mapped (localIndex : Fin mesh.triangles.length) :
      assembly.triangulation.faces (assembly.encode cell localIndex) =
        VertexSewing.OrientedTriangle.map (identified.cellMap cell) (mesh.triangulation.faces localIndex) :=
    (assembly.faces_encode cell localIndex).trans
      ((congrArg (fun value : Triangulation vertices.count mesh.triangles.length =>
        value.faces localIndex) (meshes.get_eq cell)).trans
        (mesh.triangulation.map_faces (identified.cellMap cell) localIndex))
  exact original.map assembly.triangulation.faces (identified.cellMap cell) (assembly.encode cell) mapped

end PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Vertices.Meshes.Incidence
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
