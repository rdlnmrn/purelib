module

public import Purelib.Curves.Superelliptic.Branches.Grid.Frame.BranchPath.Monodromy
public import Purelib.Curves.Superelliptic.Infinity.SourcePerimeter

/-! # The original paid perimeter return in the transported finite branch phase -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid.SourcePayments

open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open Purelib.Data.Fin.Bijection (iterateForward)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.RootIsolation.Power.Grid
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Vertices.Meshes.Incidence
open BoundaryPreparation.FrameSources

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  {saved : BoundaryGrid retained neighborhoods higher movementStart} {initial requested : Nat}
  {branch : Fin curve.polynomial.natDegree}

/-- The bottom walk carries the original paid return into the degree power of the actual finite branch action.

The saved return acts on the lower-left initial label of the complete
perimeter payment. The same retained edge bank transports its input and
output to the lower-right frame where the signed branch connector starts.
-/
public theorem returned_branchPhase (payments : SourcePayments saved initial requested)
    (path : saved.framed.BranchFramePath branch) (source : Fin sheets) :
    let frame := saved.framed.frame
    let edges := saved.meshes.edges
    let bottom := frame.axes.horizontal saved.framed.bank.ambient.yLower frame.yLower
    (edges.along bottom).forward (payments.coarse.returned.forward source) =
      iterateForward (edges.along path.basedBoundary) curve.polynomial.natDegree
        ((edges.along bottom).forward source) := by
  let framed := saved.framed
  let frame := framed.frame
  let edges := saved.meshes.edges
  let bottom := frame.axes.horizontal framed.bank.ambient.yLower frame.yLower
  let matching := edges.along bottom
  have exterior : payments.coarse.returned.forward source = (edges.along framed.exterior).forward source :=
    Prefixes.returned_same payments.coarse source
  exact (congrArg matching.forward exterior).trans
    ((framed.exteriorAtBottomRight_along edges source).symm.trans
      (path.exteriorAtBottomRight_forward edges (matching.forward source)))

end BoundaryGrid.SourcePayments
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
