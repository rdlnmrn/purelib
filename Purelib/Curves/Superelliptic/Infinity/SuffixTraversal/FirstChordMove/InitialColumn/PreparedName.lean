module

public import Purelib.Approximation.Gaussian.Name.Basic
public import Purelib.Curves.Superelliptic.Infinity.SuffixTraversal.FirstChordMove.InitialColumn

/-! # Prepared names in the first reverse chord’s complete initial fibre -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid
namespace SourcePayments.Radial.OrbitFrameAnchor.ClockedSelection

open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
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

/-- Read a prepared name directly from a supplied complete point fibre. -/
private def pointPreparedName {lower ceiling : Rational} {degree : Nat.Positive.RootDegree}
    {budget : ParameterBudget lower ceiling degree} {parameter : Canonical}
    (point : PointFibre budget parameter) (label : Fin degree.value) : Named :=
  (point.fibre.preparedCache label).approximation.val.toNamed

/-- Read the prepared name at the original upper fibre of the carried initial column. -/
public def firstChordInitialColumnName
    (clocked : ClockedSelection payments sheet index samplerStart bankStart comparisonStart)
    (reference : clocked.radial.HeldSuffixReference clocked.lower clocked.cache) {searchStart : Nat}
    (strip : reference.Strip clocked.selection.row.val searchStart)
    (label : Fin payments.bank.degree.val.value) : Named :=
  let word := strip.word
  pointPreparedName (clocked.firstChordInitialColumn reference strip word word.last) label

/-- Readback identity for `firstChordInitialColumnName` in terms of the carried upper fibre data. -/
public theorem firstChordInitialColumnName_eq_data
    (clocked : ClockedSelection payments sheet index samplerStart bankStart comparisonStart)
    (reference : clocked.radial.HeldSuffixReference clocked.lower clocked.cache) {searchStart : Nat}
    (strip : reference.Strip clocked.selection.row.val searchStart)
    (label : Fin payments.bank.degree.val.value) :
    clocked.firstChordInitialColumnName reference strip label =
      (((clocked.firstChordInitialColumn reference strip strip.word strip.word.last).data.2.2.preparedCache
        label).approximation.val.toNamed) := by
  rfl

end SourcePayments.Radial.OrbitFrameAnchor.ClockedSelection
end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
