module

public import Purelib.Curves.Superelliptic.Infinity.SuffixTraversal.FirstChordTerminal
public import Purelib.Curves.Superelliptic.Infinity.Radial.BottomQuarter.HeldStripMovingStart.Reference
public import Purelib.Curves.Superelliptic.Infinity.SuffixTraversal.FirstChordMove.InitialColumn.Parameter

/-! # The original held column at the beginning of the first reverse chord -/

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

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat} {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  {saved : BoundaryGrid retained neighborhoods higher movementStart} {initial requested : Nat}
  {payments : SourcePayments saved initial requested} {sheet : Fin sheets} {index : Fin curve.rootDegree.value}
  {samplerStart bankStart comparisonStart : Nat}

/-- Carry the same complete held column to the initial clock of the actual first reverse chord.

The previous rebase connector retains the held value, and its finishing
clock is the actual succeeding chord's initial clock. The column keeps
every original mixing clock and its paid fibre.
-/
@[expose] public def firstChordInitialColumn
    (clocked : ClockedSelection payments sheet index samplerStart bankStart comparisonStart)
    (reference : clocked.radial.HeldSuffixReference clocked.lower clocked.cache) {searchStart : Nat}
    (strip : reference.Strip clocked.selection.row.val searchStart) :
    Column clocked.radial.budget strip.depth.val
      (reference.suffixParameterAt clocked.selection.row.val clocked.firstChordOrdinal
        Subdivision.Endpoint.first) :=
  Column.atParameters strip.movingColumn _ (fun mix => (firstChordInitialParameter_eq clocked reference mix).symm)

end SourcePayments.Radial.OrbitFrameAnchor.ClockedSelection
end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
