module

public import Purelib.Curves.Superelliptic.Infinity.SuffixTraversal.FirstChordMove.InitialColumn
import Purelib.Curves.Superelliptic.Infinity.SuffixTraversal.FirstChordMove.InitialColumn.Parameter

/-! # The original held fibre retained by the first reverse chord’s initial column -/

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
open SourceOccurrences (ReciprocalReflection)
open SourceOccurrences.ReciprocalChordSampling.HomotopyPayment

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat} {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  {saved : BoundaryGrid retained neighborhoods higher movementStart} {initial requested : Nat}
  {payments : SourcePayments saved initial requested} {sheet : Fin sheets} {index : Fin curve.rootDegree.value}
  {samplerStart bankStart comparisonStart : Nat}

/-- The first reversed chord reads the held strip's original complete upper starting fibre. -/
public theorem firstChordInitialColumn_data
    (clocked : ClockedSelection payments sheet index samplerStart bankStart comparisonStart)
    (reference : clocked.radial.HeldSuffixReference clocked.lower clocked.cache) {searchStart : Nat}
    (strip : reference.Strip clocked.selection.row.val searchStart) :
    ((clocked.firstChordInitialColumn reference strip) strip.word strip.word.last).data =
      strip.movingReferenceData := by
  let word := strip.word
  let mix := word.last
  let original := strip.movingColumn word mix
  let initial := clocked.firstChordInitialColumn reference strip word mix
  let scalar (time : Subdivision.Endpoint) := (firstChordInitialParameter_eq clocked reference time).symm
  have same : HEq initial original := Column.atParameters_data strip.movingColumn _ scalar word mix
  exact ReciprocalReflection.pointData_of_heq (scalar (word.get mix)).symm initial original same

end SourcePayments.Radial.OrbitFrameAnchor.ClockedSelection
end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
