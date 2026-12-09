module

public import Purelib.Curves.Superelliptic.Infinity.Radial.BottomQuarter.HeldStripBoundaries.Matching
public import Purelib.Curves.Superelliptic.Infinity.Radial.BottomQuarter.HeldStripMovingStart.Parameter

/-! # The original bottom-right column at the first moving reference clock -/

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

/-- Read the complete original right boundary at the last bounded native row. -/
@[expose] public def bottomRightBoundary (strip : reference.Strip row searchStart) :
    reference.FinishBoundary (bottomRightIndex row) strip.word strip.parts :=
  strip.finishes.get (Fin.last (bottomRightIndex row).val)

/-- Retag the actual final column at the start of the original moving reference edge. -/
@[expose] public def movingColumn (strip : reference.Strip row searchStart) :
    Column radial.budget strip.depth.val (reference.movingParameterAt row Subdivision.Endpoint.first) :=
  Column.atParameters strip.bottomRightBoundary.1.val _ (reference.finish_eq_movingStart row)

/-- The first moving column retains every complete original final held fibre. -/
public theorem movingColumn_data (strip : reference.Strip row searchStart) (mix : Fin strip.word.val.length) :
    HEq (strip.movingColumn strip.word mix) (strip.bottomRightBoundary.1.val strip.word mix) :=
  Column.atParameters_data strip.bottomRightBoundary.1.val _ (reference.finish_eq_movingStart row)
    strip.word mix

end Strip

end BoundaryGrid.SourcePayments.Radial.HeldSuffixReference
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
