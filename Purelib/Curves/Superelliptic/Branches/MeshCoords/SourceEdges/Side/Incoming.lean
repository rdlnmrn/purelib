module

public import Purelib.Curves.Superelliptic.Branches.MeshCoords.SourceEdges.Side
public import Purelib.RootIsolation.Power.MeshCoords.Sides.Incoming
import Purelib.Data.Fin.Cyclic.Successor

/-! # Original assembled face and corners from a saved leaf sheet -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Fin.Cyclic.Successor (cyclicSuccessor)
open Purelib.Polynomial
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation.Power.Frame.Preparation
open Region.Budget
open Mesh.EdgeBank (Entry)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Sewing
open SewnPrimitiveContacts (SourceEdge)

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

/-- Reading a signed side at its original leaf sheet recovers the exact assembled source.

The retained edge-bank matchings produce the original signed incoming
label. Its exact inverse retains both native triangle corner positions.
-/
public theorem sourceOfSide_at_leaf_sheet (coordinates : Coordinates refined)
    (assembly : Incidence meshes) (cell : Fin faces.regulars.length)
    {entry : Entry (refined.mesh cell).vertices}
    (location : Mesh.Coordinates.EntryLocation (coordinates.get cell) entry)
    (reversed : Bool) (sheet : Fin degree.value) :
    let saved := coordinates.get cell
    let side := location.2.val
    let incoming := Mesh.Coordinates.sideIncoming (refined.moves cell) saved location.1 side entry reversed sheet
    let corners := Mesh.Coordinates.sideCorners side reversed
    sourceOfSide coordinates assembly cell location reversed incoming =
      ⟨assembly.encode cell (Mesh.Coordinates.encode (refined.mesh cell) saved
        ⟨location.1, sheet, Mesh.Coordinates.sideHalf side⟩), corners.1, corners.2⟩ := by
  let native := coordinates.get cell
  let moves := refined.moves cell
  let side := location.2.val
  let incoming := Mesh.Coordinates.sideIncoming moves native location.1 side entry reversed sheet
  let corners := Mesh.Coordinates.sideCorners side reversed
  let read (label : Fin degree.value) : SourceEdge assembly.count :=
    ⟨assembly.encode cell (Mesh.Coordinates.encode (refined.mesh cell) native
      ⟨location.1, label, Mesh.Coordinates.sideHalf side⟩), corners.1, corners.2⟩
  have label := Mesh.Coordinates.sideSheet_sideIncoming moves native location.1 side entry reversed sheet
  change read (Mesh.Coordinates.sideSheet moves native location.1 side entry reversed incoming) = read sheet
  exact congrArg read label

/-- A native positive side retains the original next corner of its own triangle. -/
public theorem sourceOfSide_cyclic (coordinates : Coordinates refined)
    (assembly : Incidence meshes) (cell : Fin faces.regulars.length)
    {entry : Entry (refined.mesh cell).vertices}
    (location : Mesh.Coordinates.EntryLocation (coordinates.get cell) entry)
    (reversed : Bool) (sheet : Fin degree.value) (positive : reversed = false) :
    let source := sourceOfSide coordinates assembly cell location reversed sheet
    source.last = cyclicSuccessor (by decide) source.first := by
  let side := location.2.val
  change (Mesh.Coordinates.sideCorners side reversed).2 =
    cyclicSuccessor (by decide) (Mesh.Coordinates.sideCorners side reversed).1
  rewrite [positive]
  match side with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => rfl
  | ⟨3, _⟩ => rfl
  | ⟨value + 4, bound⟩ => exact (Nat.not_lt_of_ge (Nat.le_add_left 4 value) bound).elim

end PuncturedFaces.CellMeshes.Refinement.Coordinates

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
