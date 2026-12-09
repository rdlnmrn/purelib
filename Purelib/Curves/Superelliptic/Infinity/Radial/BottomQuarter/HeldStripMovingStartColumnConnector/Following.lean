module

public import Purelib.Curves.Superelliptic.Infinity.Radial.BottomQuarter.HeldStripMovingStart.Column
public import Purelib.Curves.Superelliptic.Infinity.Radial.BottomQuarter.HeldStripMovingStartParameter.Following

/-! # The same paid column across the original stationary rebase connector -/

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

/-- Retag the complete first moving column at an original clock of the following rebase connector. -/
@[expose] public def followingConnectorColumn (strip : reference.Strip row searchStart)
    (clock : Subdivision.Endpoint) :
    Column radial.budget strip.depth.val (reference.followingConnectorParameter row clock) :=
  Column.atParameters strip.movingColumn _ (fun mix => (reference.followingConnector_parameter_eq row clock mix).symm)

/-- The original rebase connector retains the complete same handoff fibre at every mixing clock. -/
public theorem followingConnectorColumn_data (strip : reference.Strip row searchStart) (clock : Subdivision.Endpoint)
    (mix : Fin strip.word.val.length) :
    HEq (strip.followingConnectorColumn clock strip.word mix) (strip.movingColumn strip.word mix) :=
  Column.atParameters_data strip.movingColumn _
    (fun time => (reference.followingConnector_parameter_eq row clock time).symm) strip.word mix

end Strip

end BoundaryGrid.SourcePayments.Radial.HeldSuffixReference
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
