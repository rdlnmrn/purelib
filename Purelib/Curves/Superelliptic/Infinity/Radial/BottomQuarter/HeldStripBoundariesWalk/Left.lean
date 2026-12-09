module

public import Purelib.Curves.Superelliptic.Infinity.Radial.BottomQuarter.HeldStripBoundaries.Walk
import Purelib.Curves.Superelliptic.Infinity.Radial.BottomQuarter.HeldStripBoundaries.Coherence

/-! # Coherence of original left columns along the prepared held strip -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid.SourcePayments.Radial.HeldSuffixReference

open Purelib
open Purelib.Data
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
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

/-- Each original row reads the same matching from the shared strip boundary and its retained left column. -/
public theorem prepareStrip_boundary_left (reference : radial.HeldSuffixReference lower suffix)
    (row : saved.sources.BottomRightRow) (searchStart : Nat) (index : Fin ((bottomRightIndex row).val + 1))
    (entry : Fin payments.bank.degree.val.value) :
    let strip := reference.prepareStrip row searchStart
    (strip.boundaryMatching index.castSucc).forward entry = (strip.starts.get index).matching.forward entry := by
  let strip := reference.prepareStrip row searchStart
  let finishes := strip.finishes
  have startsRead := reference.prepareStrip_starts row searchStart
  refine Fin.cases ?_ (fun previous => ?_) index
  · rfl
  have previousRead := reference.prepareStartBoundaries_following row (strip.clocks.get 0)
    (strip.depth.property.2 0) strip.word strip.parts finishes previous entry
  exact ((congrArg (fun startTable => (startTable.get previous.succ).matching.forward entry)
    startsRead).trans previousRead).symm

end BoundaryGrid.SourcePayments.Radial.HeldSuffixReference
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
