module

import Purelib.Curves.Superelliptic.Branches.Grid.BranchPathVertical.Start
public import Purelib.Curves.Superelliptic.Branches.Grid.BranchPathVertical
public import Purelib.Curves.Superelliptic.Branches.Mesh.Sides.RightCorners
import Purelib.Curves.Superelliptic.Branches.Mesh.Vertices
import Purelib.Topology.Chain.PathBoundary.Cyclic

/-! # Original adjacent vertical column corners after ordinary and cap-side location -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data.Nat.Positive (RootDegree)
open Purelib.RootIsolation.Power.Grid (EdgeBank FrameBank)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open PuncturedFaces.CellMeshes
open PuncturedFaces.CellMeshes.Refinement

namespace Framed

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {framed : Framed original} {faces : PuncturedFaces framed.bank} {degree : RootDegree}
  {frames : FrameBank framed.bank.grid degree} {edges : EdgeBank frames} {cells : faces.CellMeshes edges}
  {depth : Nat} {refined : Refinement cells depth} {exteriors : Exteriors refined}
  {sewing : exteriors.Sewing} {vertices : VertexBank refined}

/-- The actual next column cell starts at the preceding native cell's finished corner at its paid grid sheet.

Each original column cell is looked up in the same retained punctured
faces. A removed cell reads the ordinary corner of its original east side,
which is where its cap-side lift has the same glued endpoints. The
original coarse prefix pays the common sheet at that exact junction.
-/
public theorem verticalColumn_cornerJoin
    (identified : sewing.Vertices vertices) (neighbors : faces.HoleNeighborBank)
    (branch : Fin curve.polynomial.natDegree) (path : framed.BranchFramePath branch)
    (path_eq : path = framed.prepareBranchFramePath branch) (initial : Fin degree.value) (index : Nat)
    (next : index + 1 < (framed.prepareVerticalSideColumn branch path path_eq
      depth).val.length) :
    let column := framed.prepareVerticalSideColumn branch path path_eq depth
    let before : index < column.val.length := Nat.lt_trans (Nat.lt_succ_self index) next
    let earlier := column.val[index]'before
    let following := column.val[index + 1]'next
    let earlierLocation := faces.locate earlier (column.property.1 earlier (List.getElem_mem before))
    let followingLocation := faces.locate following (column.property.1 following (List.getElem_mem next))
    let first := Side.rightCorner (refined := refined) neighbors earlierLocation true
    let last := Side.rightCorner (refined := refined) neighbors followingLocation false
    let traversed := column.val.take (index + 1)
    let paid := (rightColumnMatching edges traversed
      (fun row included => column.property.1 row (List.mem_of_mem_take included))).forward initial
    identified.cellMap first.face (first.index paid) =
      identified.cellMap last.face (last.index paid) := by
  let column := framed.prepareVerticalSideColumn branch path path_eq depth
  let before : index < column.val.length := Nat.lt_trans (Nat.lt_succ_self index) next
  let earlier := column.val[index]'before
  let following := column.val[index + 1]'next
  let earlierLocation := faces.locate earlier (column.property.1 earlier (List.getElem_mem before))
  let followingLocation := faces.locate following (column.property.1 following (List.getElem_mem next))
  let traversed := column.val.take (index + 1)
  let paid := (rightColumnMatching edges traversed
    (fun row included => column.property.1 row (List.mem_of_mem_take included))).forward initial
  have shared := (framed.prepareVerticalSideColumn_endpoints branch path path_eq depth).get_adjacent index next
  exact Side.rightCorner_join (refined := refined) identified neighbors
    earlierLocation followingLocation shared paid

end Framed

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
