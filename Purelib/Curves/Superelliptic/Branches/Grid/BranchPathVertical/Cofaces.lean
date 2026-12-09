module

public import Purelib.Curves.Superelliptic.Branches.Grid.BranchPathVertical
public import Purelib.Curves.Superelliptic.Branches.Mesh.Sides.RightCofaces
public import Purelib.Topology.Chain.PathBoundary.BijectionWords
public import Purelib.Data.Vector.Dependent

/-! # The real vertical branch column paid from the original lower-right sheet -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.Framed

open Purelib.Data.Fin (Bijection)
open Purelib.Data.Vector (DependentVector)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Geometry.Grid (ClearGrid)
open Purelib.RootIsolation.Power.Grid (FrameBank EdgeBank)
open PuncturedFaces.CellMeshes.Refinement

variable {sheets depth : Nat} {DegreeShape : CoefficientPolynomial → Type} {curve : Curve sheets DegreeShape}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
  {original : BranchGrid neighborhoods higher} {framed : Framed original}
  {frames : FrameBank framed.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
  {edges : EdgeBank frames} {faces : PuncturedFaces framed.bank} {cells : faces.CellMeshes edges}

/-- The original vertical column with its retained grid prefix maps and bounded native cell ownership.

The anchor sheet at the start of the vertical column comes from the
actual horizontal approach. Each ascending side reads its strict prefix
from the same original cell list. A regular cell retains its native
triangles. A hole remains at its bounded position in the original cache.
-/
public def prepareVerticalColumnCofaces (refined : PuncturedFaces.CellMeshes.Refinement cells depth)
    (exteriors : Exteriors refined)
    (branch : Fin curve.polynomial.natDegree) (path : framed.BranchFramePath branch)
    (path_eq : path = framed.prepareBranchFramePath branch) (bottomRight : Fin sheets) :
    let column := framed.prepareVerticalSideColumn branch path path_eq depth
    let rows := column.val.attachWith (fun cell => cell ∈ framed.bank.grid.cells) column.property.1
    let step := fun (row : {cell : ClearGrid.Cell curve.polynomial framed.bank.ambient //
      cell ∈ framed.bank.grid.cells}) => edges.sideMatching row.val row.property .right
    let start := (edges.along path.1).forward bottomRight
    (prefixes : Bijection.Prefixes step (Bijection.identity sheets) rows) ×
      DependentVector (fun index : Fin rows.length =>
        let cell := rows[index.val]'index.isLt
        let incoming := (prefixes.values index).forward start
        Side.RightCell refined exteriors cell.val incoming) := by
  let column := framed.prepareVerticalSideColumn branch path path_eq depth
  let rows := column.val.attachWith (fun cell => cell ∈ framed.bank.grid.cells) column.property.1
  let step := fun (row : {cell : ClearGrid.Cell curve.polynomial framed.bank.ambient //
    cell ∈ framed.bank.grid.cells}) => edges.sideMatching row.val row.property .right
  let start := (edges.along path.1).forward bottomRight
  let prefixes := Bijection.prefixes step (Bijection.identity sheets) rows
  refine ⟨prefixes, DependentVector.ofFn (size := rows.length) ?_⟩
  intro index
  let cell := rows[index.val]'index.isLt
  let incoming := (prefixes.values index).forward start
  exact Side.prepareRightCell refined exteriors cell.val cell.property incoming

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.Framed
