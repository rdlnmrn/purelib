module

public import Purelib.Curves.Superelliptic.Infinity.Radial.BottomQuarter.HeldStripMovingStart.Column

/-! # The saved directed move words at the first moving reference clock -/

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

/-- Retag the same original two directed move words at the first moving reference column. -/
public def movingMoves (strip : reference.Strip row searchStart) :
    {moves : FibreGrid.ColumnMoves strip.word strip.parts
        (reference.movingParameterAt row Subdivision.Endpoint.first) strip.movingColumn //
      ∀ index, (moves.get index).1.matching = (strip.bottomRightBoundary.2.get index).1.matching ∧
        (moves.get index).2.matching = (strip.bottomRightBoundary.2.get index).2.matching} :=
  FibreGrid.ColumnMoves.atParameters strip.word strip.parts _ _ strip.bottomRightBoundary.1.val
    (reference.finish_eq_movingStart row) strip.bottomRightBoundary.2

end Strip

end BoundaryGrid.SourcePayments.Radial.HeldSuffixReference
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
