module

public import Purelib.Curves.Superelliptic.Infinity.Radial.BottomQuarter.HeldStrip.Boundaries

/-! # Prepare the complete original held-reference bottom strip -/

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

/-- Prepare all original bottom rows on one shared word with the reference clock held at one. -/
public def prepareStrip (reference : radial.HeldSuffixReference lower suffix) (row : saved.sources.BottomRightRow)
    (searchStart : Nat) : reference.Strip row searchStart := by
  let count := (bottomRightIndex row).val + 1
  let clocks := reference.prepareRowClocks row searchStart
  let depth := reference.commonDepth row clocks
  let word : ClockWord depth.val := Subdivision.EndpointWord.build depth.val
    Subdivision.Endpoint.first Subdivision.Endpoint.last
  let parts : FibreGrid.ClockEdges depth.val :=
    ⟨Subdivision.dyadicEdges depth.val Subdivision.Endpoint.first Subdivision.Endpoint.last, rfl⟩
  let finishes := reference.prepareFinishBoundaries row clocks depth.property.2 word parts
  let starts := reference.prepareStartBoundaries row (clocks.get 0) (depth.property.2 0) word parts finishes
  let prepared := DependentVector.ofFn (size := count) fun index =>
    let native := bottomIndex row index
    let left := starts.get index
    let right := finishes.get index
    reference.prepareRow native (bottomIndex_lt row index) (clocks.get index) (depth.property.2 index)
      word parts left.1 right.1 left.2 right.2
  exact ⟨clocks, depth, word, parts, finishes, starts, prepared⟩

/-- Read the prepared left-boundary table through the original right-boundary cache. -/
public theorem prepareStrip_starts (reference : radial.HeldSuffixReference lower suffix)
    (row : saved.sources.BottomRightRow) (searchStart : Nat) :
    let strip := reference.prepareStrip row searchStart
    strip.starts = reference.prepareStartBoundaries row (strip.clocks.get 0) (strip.depth.property.2 0)
      strip.word strip.parts strip.finishes :=
  (rfl)

end BoundaryGrid.SourcePayments.Radial.HeldSuffixReference
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
