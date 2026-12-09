module

import Purelib.Curves.Superelliptic.Infinity.SuffixTraversal.FirstChordMove.InitialColumn.Data
public import Purelib.Curves.Superelliptic.Infinity.SuffixTraversal.FirstChordMove.InitialColumn.PreparedName

/-! # The prepared cache of the original retained strip at the first reverse chord -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid
namespace SourcePayments.Radial.OrbitFrameAnchor.ClockedSelection

open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.RootIsolation.Power.Frame.Preparation renaming Budget -> ParameterBudget
open Purelib.Approximation.Gaussian.Name.Basic (Named)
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

/-- The corresponding label is the same retained prepared name in the starting strip. -/
public theorem firstChordInitialColumnName_eq
    (clocked : ClockedSelection payments sheet index samplerStart bankStart comparisonStart)
    (reference : clocked.radial.HeldSuffixReference clocked.lower clocked.cache) {searchStart : Nat}
    (strip : reference.Strip clocked.selection.row.val searchStart)
    (label : Fin payments.bank.degree.val.value) :
    clocked.firstChordInitialColumnName reference strip label = strip.movingReferenceName label := by
  let preparedName (data : (point : Canonical) × PSigma fun paid : clocked.radial.reflection.floor ≤ normSq point =>
      ParameterBudget.FibreAt clocked.radial.budget point paid) :=
    (data.2.2.preparedCache label).approximation.val.toNamed
  exact (clocked.firstChordInitialColumnName_eq_data reference strip label).trans
    (congrArg preparedName (clocked.firstChordInitialColumn_data reference strip))

end SourcePayments.Radial.OrbitFrameAnchor.ClockedSelection
end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
