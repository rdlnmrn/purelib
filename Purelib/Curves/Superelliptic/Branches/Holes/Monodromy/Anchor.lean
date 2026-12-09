module

public import Purelib.Curves.Superelliptic.Branches.Holes.Lift
import Purelib.Curves.Superelliptic.Branches.Holes.Segments
import Purelib.Geometry.Rational.Box.Sample

/-! # The original inward return starts on the anchor of its own branch cell -/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Polynomial
open Purelib.Geometry.Rectangle.Partition
open Purelib.Riemann.Meshes.GridLiftedDualSteps (GridSide)
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh (EdgeBank)

variable {sheets : Nat}
  {DegreeShape : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary

variable {faces : PuncturedFaces bank} {degree : Nat.Positive.RootDegree}
  {frames : RootIsolation.Power.Grid.FrameBank bank.grid degree}
  {edges : RootIsolation.Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : Refinement cells} {exteriors : Exteriors refined}
  {neighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}
  {boundary : exteriors.HoleBoundary neighbors hole}

variable {sewing : exteriors.Sewing} {vertices : VertexBank refined} {identified : sewing.Vertices vertices}
  {continuations : boundary.Continuations identified}

namespace Continuations.Lift

/-- The first native corner of the inward return is the original branch cell's lower-left anchor.

The original signed first side and the neighboring bottom line select
the stored ordinary corner at that same coordinate. The original hole
cell identity retains the corresponding bounded polynomial branch.
-/
theorem initialTurn_anchor (lifted : continuations.Lift) :
    (boundary.turnCorner ⟨0, boundary.positive⟩ .bottom).point =
      (bank.cell (faces.holes[hole.val]'hole.isLt).index).box.anchor := by
  obtain ⟨left, top, right, bottom, upperLeft, upperRight, lowerRight, whole,
    leftKeys, topKeys, rightKeys, bottomKeys, firstSide, upperLeftSide, upperRightSide, lowerRightSide,
    leftPath, topPath, rightPath, bottomPath⟩ := lifted.side_segments
  let first : Fin boundary.keys.length := ⟨0, boundary.positive⟩
  let original := faces.holes[hole.val]'hole.isLt
  have leftLine : GridSide.left.OnLine original.cell.box original.cell.box.anchor := rfl
  have bottomLine : GridSide.bottom.OnLine original.cell.box original.cell.box.anchor := rfl
  have firstLine : (boundary.side first).OnLine original.cell.box original.cell.box.anchor :=
    Eq.mpr (congrArg (fun side => side.OnLine original.cell.box original.cell.box.anchor) firstSide) leftLine
  have different : boundary.side first ≠ .bottom :=
    fun same => (by decide : GridSide.left ≠ .bottom) (firstSide.symm.trans same)
  exact (boundary.turnCorner_point first .bottom different firstLine bottomLine).trans
    (congrArg (fun cell => cell.box.anchor) original.cell_eq)

end Continuations.Lift

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

end
