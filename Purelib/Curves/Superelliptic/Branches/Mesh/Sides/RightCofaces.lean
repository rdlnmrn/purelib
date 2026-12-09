module

public import Purelib.Curves.Superelliptic.Branches.Mesh.Sides.Words
public import Purelib.Curves.Superelliptic.Branches.Punctures.Location
public import Purelib.RootIsolation.Power.Mesh.Exterior.Hosts
public import Purelib.Topology.Chain.PathBoundary
import Purelib.Curves.Superelliptic.Branches.Mesh

/-! # The ordinary right-side lift and its original native triangle hosts -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data.Nat.Positive (RootDegree)
open Purelib.Geometry.Rectangle.Partition
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Geometry.Grid (ClearGrid)
open Purelib.Riemann.Meshes.GridLiftedDualSteps (GridSide)
open Purelib.RootIsolation.Power.Grid (EdgeBank FrameBank)
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh.EdgeBank.Exterior
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)
open Purelib.Topology.Polygon.Stokes (OrientedEdge)

namespace PuncturedFaces.CellMeshes.Refinement.Side

variable {chosenDepth sheets : Nat} {DegreeShape : CoefficientPolynomial → Type} {curve : Curve sheets DegreeShape}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
  {bank : BranchGrid neighborhoods higher} {faces : PuncturedFaces bank} {degree : RootDegree}
  {frames : FrameBank bank.grid degree} {edges : EdgeBank frames} {cells : faces.CellMeshes edges}

/-- The original ordinary right-side lift with its full native coface word.

The incoming grid sheet is numbered in the original start frame. The
saved corner classification selects its local sheet. Each original
signed fine edge then retains its bounded triangle and ordered corners.
-/
@[expose] public def RightCofaces (refined : Refinement cells chosenDepth) (exteriors : Exteriors refined)
    (face : Fin faces.regulars.length) (sheet : Fin degree.value) : Type 1 :=
  (word : LiftedWord (exteriors.get face) (GridSide.right.edges chosenDepth (faces.regularAt face).cell.box)
      ((startCorner refined face .right).label sheet)) ×
    LiftedWord.HostPreparation (refined.mesh face) word

/-- Lift the actual right side of the selected retained ordinary cell and read all its original triangle hosts. -/
public def prepareRightCofaces (refined : Refinement cells chosenDepth) (exteriors : Exteriors refined)
    (face : Fin faces.regulars.length) (sheet : Fin degree.value) : RightCofaces refined exteriors face sheet := by
  let box := (faces.regularAt face).cell.box
  let mesh := refined.mesh face
  let exterior := exteriors.get face
  let keys := GridSide.right.edges chosenDepth box
  have available (key : PreparedBoxBoundary.Edge) (member : key ∈ keys) :=
    Eq.mpr (congrArg (fun depth => key ∈ PreparedBoxBoundary.boundaryEdges depth box)
      (refined.depth_eq face)) (GridSide.right.edges_mem_boundary chosenDepth box member)
  let lift := exterior.liftWord keys available ((startCorner refined face .right).label sheet)
  let hosts := lift.prepareHosts mesh mesh.vertices.count rfl lift.edges.length rfl
  exact ⟨lift, hosts⟩

/-- The retained coface word uses the same two ordinary corners and actual coarse right-side sheet action. -/
public theorem RightCofaces.endpoints {refined : Refinement cells chosenDepth} {exteriors : Exteriors refined}
    {face : Fin faces.regulars.length} {sheet : Fin degree.value}
    (native : RightCofaces refined exteriors face sheet) :
    PathEndpoints OrientedEdge.start OrientedEdge.finish native.1.edges
      ((startCorner refined face .right).index sheet)
      ((finishCorner refined face .right).index ((matching refined face .right).forward sheet)) :=
  Side.endpoints refined face .right sheet native.1

/-- The materialized right side at the original ordinary or removed-cell address.

The nominal location owns the same cell. An ordinary address carries its
right-side lift; a removed address retains its original hole index.
-/
@[expose] public def RightCell (refined : Refinement cells chosenDepth) (exteriors : Exteriors refined)
    (cell : ClearGrid.Cell curve.polynomial bank.ambient)
    (sheet : Fin degree.value) : Type 1 :=
  (location : faces.Location cell) × (match location with
    | .regular face _ => RightCofaces refined exteriors face sheet
    | .hole _ _ => PUnit.{2})

/-- Use the actual retained cell classification to prepare its positive right-side cofaces.

The original location retains either the bounded ordinary face or the
bounded removed branch cell. Only an ordinary location has an ordinary
right-side lift. A removed cell keeps its exact original hole position
for the separate cap-side continuation.
-/
public def prepareRightCell (refined : Refinement cells chosenDepth) (exteriors : Exteriors refined)
    (cell : ClearGrid.Cell curve.polynomial bank.ambient)
    (member : cell ∈ bank.grid.cells) (sheet : Fin degree.value) : RightCell refined exteriors cell sheet := by
  let location := faces.locate cell member
  cases location with
  | regular face exactCell => exact ⟨.regular face exactCell, prepareRightCofaces refined exteriors face sheet⟩
  | hole hole exactCell => exact ⟨.hole hole exactCell, PUnit.unit⟩

end PuncturedFaces.CellMeshes.Refinement.Side

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
