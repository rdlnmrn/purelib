module

public import Purelib.Curves.Superelliptic.Infinity.SuffixTraversal.FirstChordTerminal
public import Purelib.Curves.Superelliptic.Infinity.Radial.BottomQuarter.HeldStripMovingStart.Reference
import Purelib.Curves.Superelliptic.Infinity.Radial.BottomQuarter.HeldStripMovingStartParameter.Following

/-! # The retained chart parameter at the beginning of the first reverse chord -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid
namespace SourcePayments.Radial.OrbitFrameAnchor.ClockedSelection

open Purelib.Approximation.Gaussian
open Purelib.Data
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Vertices.Meshes.Incidence
open BoundaryPreparation.FrameSources
open SourceOccurrences.ReciprocalChordSampling.HomotopyPayment
open BoundaryGrid.SourcePayments.Radial.HeldSuffixReference (followingConnectorIndex followingConnectorIndex_val)

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat} {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  {saved : BoundaryGrid retained neighborhoods higher movementStart} {initial requested : Nat}
  {payments : SourcePayments saved initial requested} {sheet : Fin sheets} {index : Fin curve.rootDegree.value}
  {samplerStart bankStart comparisonStart : Nat}

/-- At the first original chord's initial clock, read the exact held handoff parameter. -/
public theorem firstChordInitialParameter_eq
    (clocked : ClockedSelection payments sheet index samplerStart bankStart comparisonStart)
    (reference : clocked.radial.HeldSuffixReference clocked.lower clocked.cache)
    (mix : Subdivision.Endpoint) :
    let row := clocked.selection.row.val
    reference.suffixParameterAt row clocked.firstChordOrdinal Subdivision.Endpoint.first mix =
      reference.movingParameterAt row Subdivision.Endpoint.first mix := by
  let row := clocked.selection.row.val
  let second := followingConnectorIndex clocked.lower clocked.cache
  have next : clocked.firstChordOrdinal.val = second.val + 1 :=
    clocked.firstChordOrdinal_val.trans
      (congrArg (· + 1) (followingConnectorIndex_val clocked.lower clocked.cache)).symm
  have unchanged :
      reference.suffixParameterAt row second Subdivision.Endpoint.last mix =
        reference.movingParameterAt row Subdivision.Endpoint.first mix :=
    reference.followingConnector_parameter_eq row Subdivision.Endpoint.last mix
  exact (reference.suffixParameter_adjacent row second clocked.firstChordOrdinal next mix).symm.trans unchanged

end SourcePayments.Radial.OrbitFrameAnchor.ClockedSelection
end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
