module

public import Purelib.Curves.Superelliptic.Infinity.Radial.BottomQuarter.HeldStrip

/-! # Read the complete held-strip boundary actions -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid.SourcePayments.Radial.HeldSuffixReference

open Purelib
open Purelib.Data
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

/-- The forward and backward actions of the saved directed left column. -/
@[expose] public def StartBoundary.matching {reference : radial.HeldSuffixReference lower suffix}
    {index : Fin saved.sources.keys.length} {depth : Nat} {word : ClockWord depth}
    {parts : FibreGrid.ClockEdges depth} (boundary : reference.StartBoundary index word parts) :
    Fin.Bijection payments.bank.degree.val.value payments.bank.degree.val.value :=
  FibreGrid.ColumnMoves.matching word parts boundary.2

/-- The forward and backward actions of the saved directed right column. -/
@[expose] public def FinishBoundary.matching {reference : radial.HeldSuffixReference lower suffix}
    {index : Fin saved.sources.keys.length} {depth : Nat} {word : ClockWord depth}
    {parts : FibreGrid.ClockEdges depth} (boundary : reference.FinishBoundary index word parts) :
    Fin.Bijection payments.bank.degree.val.value payments.bank.degree.val.value :=
  FibreGrid.ColumnMoves.matching word parts boundary.2

end BoundaryGrid.SourcePayments.Radial.HeldSuffixReference
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
