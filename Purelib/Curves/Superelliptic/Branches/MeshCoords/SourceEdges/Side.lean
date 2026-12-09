module

public import Purelib.Curves.Superelliptic.Branches.MeshCoords.SourceEdges
import Purelib.Curves.Superelliptic.Branches.Mesh.Vertices
import Purelib.RootIsolation.Power.MeshCoords.Sides
import Purelib.Topology.Polygon.Stokes.Map
import Purelib.Topology.Surface.Sewing.SewnPrimitiveFaces
import Purelib.Topology.Surface.Sewing.VertexSewing

/-! # Original signed leaf sides in the assembled ordinary face bank -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Polynomial
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation.Power.Frame.Preparation
open Region.Budget
open Mesh.EdgeBank (Entry)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Sewing
open SewnPrimitiveContacts (SourceEdge)
open SewnPrimitiveFaces (corner corner_map)

variable {chosenDepth sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}
  {faces : PuncturedFaces bank} {degree : Nat.Positive.RootDegree}
  {frames : RootIsolation.Power.Grid.FrameBank bank.grid degree}
  {edges : RootIsolation.Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}

namespace PuncturedFaces.CellMeshes.Refinement.Coordinates

open Exteriors.Sewing.Vertices.Meshes (Incidence)

variable {refined : Refinement cells chosenDepth} {exteriors : Exteriors refined}
  {sewing : exteriors.Sewing} {vertices : VertexBank refined} {identified : sewing.Vertices vertices}
  {meshes : identified.Meshes}

/-- Embed a signed leaf side at its exact original occurrence with its ordered corners. -/
@[expose] public def sourceOfSide (coordinates : Coordinates refined)
    (assembly : Incidence meshes) (cell : Fin faces.regulars.length)
    {entry : Entry (refined.mesh cell).vertices}
    (location : Mesh.Coordinates.EntryLocation (coordinates.get cell) entry)
    (reversed : Bool) (sheet : Fin degree.value) : SourceEdge assembly.count :=
  let saved := coordinates.get cell
  let side := location.2.val
  let position := Mesh.Coordinates.sidePosition (refined.moves cell) saved location.1 side entry reversed sheet
  let triangle := Mesh.Coordinates.encode (refined.mesh cell) saved position
  let corners := Mesh.Coordinates.sideCorners side reversed
  ⟨assembly.encode cell triangle, corners.1, corners.2⟩

/-- Decoding the embedded signed side recovers its original bounded cell. -/
public theorem sourceOfSide_cell (coordinates : Coordinates refined)
    (assembly : Incidence meshes) (cell : Fin faces.regulars.length)
    {entry : Entry (refined.mesh cell).vertices}
    (location : Mesh.Coordinates.EntryLocation (coordinates.get cell) entry)
    (reversed : Bool) (sheet : Fin degree.value) :
    (assembly.decode (sourceOfSide coordinates assembly cell location reversed sheet).source).1 = cell :=
  let saved := coordinates.get cell
  let position := Mesh.Coordinates.sidePosition (refined.moves cell) saved location.1 location.2.val
    entry reversed sheet
  let triangle := Mesh.Coordinates.encode (refined.mesh cell) saved position
  congrArg Sigma.fst (assembly.decode_encode cell triangle)

/-- The signed corner pair reads the same native side or its exact reversal. -/
private theorem sideCorners_edge {count : Nat} (triangle : Stokes.OrientedTriangle count)
    (side : Fin 4) (reversed : Bool) :
    let corners := Mesh.Coordinates.sideCorners side reversed
    let native := triangle.edge (Mesh.Coordinates.sideCorners side false).1
    (⟨corner triangle corners.1, corner triangle corners.2⟩ : Stokes.OrientedEdge count) =
      if reversed then native.reverse else native := by
  match side with
  | ⟨0, _⟩ => cases reversed <;> rfl
  | ⟨1, _⟩ => cases reversed <;> rfl
  | ⟨2, _⟩ => cases reversed <;> rfl
  | ⟨3, _⟩ => cases reversed <;> rfl
  | ⟨value + 4, bound⟩ => exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 4 value) bound)

/-- A forward signed leaf source is the positive side of its own assembled triangle. -/
public theorem sourceOfSide_native (coordinates : Coordinates refined)
    (assembly : Incidence meshes) (cell : Fin faces.regulars.length)
    {entry : Entry (refined.mesh cell).vertices}
    (location : Mesh.Coordinates.EntryLocation (coordinates.get cell) entry)
    (reversed : Bool) (sheet : Fin degree.value) (forward : reversed = false) :
    let source := sourceOfSide coordinates assembly cell location reversed sheet
    source.project assembly.triangulation.faces =
      (assembly.triangulation.faces source.source).edge (Mesh.Coordinates.sideCorners location.2.val false).1 := by
  let source := sourceOfSide coordinates assembly cell location reversed sheet
  let triangle := assembly.triangulation.faces source.source
  let side := location.2.val
  let native := triangle.edge (Mesh.Coordinates.sideCorners side false).1
  have read : (if reversed then native.reverse else native) = native :=
    congrArg (fun sign : Bool => if sign then native.reverse else native) forward
  exact (sideCorners_edge triangle side reversed).trans read

/-- The embedded source projects to the retained entry's original signed edge under the same cell map.

The original location and incoming sheet recover the same leaf, sheet
and half used by the point query on this side.
-/
public theorem sourceOfSide_project (coordinates : Coordinates refined)
    (assembly : Incidence meshes) (cell : Fin faces.regulars.length)
    {entry : Entry (refined.mesh cell).vertices}
    (location : Mesh.Coordinates.EntryLocation (coordinates.get cell) entry)
    (reversed : Bool) (sheet : Fin degree.value) :
    (sourceOfSide coordinates assembly cell location reversed sheet).project assembly.triangulation.faces =
      VertexSewing.OrientedEdge.map (identified.cellMap cell) (entry.indexedEdge reversed sheet) := by
  let mesh := refined.mesh cell
  let moves := refined.moves cell
  let saved := coordinates.get cell
  let side := location.2.val
  let label := identified.cellMap cell
  let position := Mesh.Coordinates.sidePosition moves saved location.1 side entry reversed sheet
  let index := Mesh.Coordinates.encode mesh saved position
  let corners := Mesh.Coordinates.sideCorners side reversed
  let triangle := ((saved.leaf mesh position.1).2.quadrilateralAt position.2.1).face position.2.2
  have mapped : assembly.triangulation.faces (assembly.encode cell index) =
      VertexSewing.OrientedTriangle.map label triangle :=
    (assembly.faces_encode cell index).trans
      ((congrArg (fun value => value.faces index) (meshes.get_eq cell)).trans
        ((mesh.triangulation.map_faces label index).trans
          (congrArg (VertexSewing.OrientedTriangle.map label) (Mesh.Coordinates.face_encode mesh saved position))))
  let original : Stokes.OrientedEdge mesh.vertices.count :=
    ⟨corner triangle corners.1, corner triangle corners.2⟩
  have localRead : original = entry.indexedEdge reversed sheet :=
    (sideCorners_edge triangle side reversed).trans
      (Mesh.Coordinates.side_indexedEdge moves saved location.1 side entry
        location.2.property.symm reversed sheet).symm
  have signed := congrArg (fun value : Stokes.OrientedTriangle vertices.count =>
    (⟨corner value corners.1, corner value corners.2⟩ : Stokes.OrientedEdge vertices.count)) mapped
  have projected : (⟨corner (VertexSewing.OrientedTriangle.map label triangle) corners.1,
      corner (VertexSewing.OrientedTriangle.map label triangle) corners.2⟩ : Stokes.OrientedEdge vertices.count) =
        VertexSewing.OrientedEdge.map label original :=
    congrArg₂ Stokes.OrientedEdge.mk (corner_map label triangle corners.1) (corner_map label triangle corners.2)
  exact signed.trans (projected.trans (congrArg (VertexSewing.OrientedEdge.map label) localRead))

end PuncturedFaces.CellMeshes.Refinement.Coordinates

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
