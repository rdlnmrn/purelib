module

public import Purelib.Curves.Superelliptic.Infinity.Radial.BottomQuarter.HeldStripMovingStartReference.Data
public import Purelib.Approximation.Gaussian.Name.Basic

/-! # The original prepared reference name at the moving grid’s retained first column -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid.SourcePayments.Radial.HeldSuffixReference

open Purelib
open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.RootIsolation.Power.Frame.Preparation renaming Budget -> ParameterBudget
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Gaussian.UnitCircle
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.RootIsolation.Progressive.Power.Unit.Circuit
open Purelib.RootIsolation.Progressive.Power.Unit.Circuit.Loop
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Vertices.Meshes.Incidence
open BoundaryPreparation.FrameSources
open SourceOccurrences (ReciprocalReflection)
open SourceOccurrences.ReciprocalChordSampling.HomotopyPayment

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  {saved : BoundaryGrid retained neighborhoods higher movementStart} {initial requested : Nat}
  {payments : SourcePayments saved initial requested} {radial : Radial payments}
  {lower : Prepared.SourceOutputs prepared.components.loop (Quarter.unitCircuitMultiplier .fourth)}
  {suffix : Prepared.SourceOutputs.ToEnd lower}

namespace Strip

variable {reference : radial.HeldSuffixReference lower suffix}
  {row : saved.sources.BottomRightRow} {searchStart : Nat}

/-- Read the prepared root of the complete original moving reference fibre at its saved label. -/
@[expose] public def movingReferenceName (strip : reference.Strip row searchStart)
    (label : Fin payments.bank.degree.val.value) : Named :=
  (strip.movingReferenceData.2.2.preparedCache label).approximation.val.toNamed

/-- The first moving reference reads the original radial seed’s prepared root at the same label. -/
public theorem movingReferenceName_eq (strip : reference.Strip row searchStart)
    (label : Fin payments.bank.degree.val.value) :
    let zero : Fin saved.sources.keys.length := ⟨0, saved.sources.keys_positive⟩
    strip.movingReferenceName label =
      ((radial.first.get zero).fibre.preparedCache label).approximation.val.toNamed := by
  let preparedName (data : (point : Canonical) × PSigma fun paid : radial.reflection.floor ≤ normSq point =>
      ParameterBudget.FibreAt radial.budget point paid) : Named :=
    (data.2.2.preparedCache label).approximation.val.toNamed
  exact congrArg preparedName strip.movingReferenceData_eq

end Strip

end BoundaryGrid.SourcePayments.Radial.HeldSuffixReference
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
