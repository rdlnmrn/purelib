module

public import Purelib.Curves.Superelliptic.Infinity.Radial.BottomQuarter.HeldStrip.MovingStart
import Purelib.Curves.Superelliptic.Branches.MeshBoundary.FibreGrid.Moves.Rows

/-! # The ordered matching at the first moving reference clock -/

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

namespace Strip

variable {reference : radial.HeldSuffixReference lower suffix}
  {row : saved.sources.BottomRightRow} {searchStart : Nat}

/-- The moving handoff retains the same complete ordered final boundary action. -/
public theorem movingMoves_matching (strip : reference.Strip row searchStart)
    (label : Fin payments.bank.degree.val.value) :
    (FibreGrid.ColumnMoves.matching strip.word strip.parts strip.movingMoves.val).forward label =
      strip.bottomRightBoundary.matching.forward label := by
  have same := FibreGrid.ColumnMoves.matching_congr strip.word strip.parts
    strip.movingMoves.val strip.bottomRightBoundary.2 (fun position => (strip.movingMoves.property position).1)
  exact congrArg (fun action : Fin.Bijection payments.bank.degree.val.value payments.bank.degree.val.value =>
    action.forward label) same

end Strip

end BoundaryGrid.SourcePayments.Radial.HeldSuffixReference
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
