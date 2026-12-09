module

public import Purelib.Curves.Superelliptic.Infinity.Radial.BottomQuarter.HeldStrip.Preparation
public import Purelib.Curves.Superelliptic.Infinity.Radial.BottomQuarter.HeldStripBoundaries.Matching
import Purelib.Curves.Superelliptic.Infinity.Radial.BottomQuarter.HeldStripBoundaries.Coherence

/-! # The same left and right matching at the shared held-strip boundaries -/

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

namespace Strip

variable {reference : radial.HeldSuffixReference lower suffix}
  {row : saved.sources.BottomRightRow} {searchStart : Nat}

/-- The original bottom rows’ shared column actions in native boundary order. -/
@[expose] public def boundaryMatching (strip : reference.Strip row searchStart)
    (index : Fin ((bottomRightIndex row).val + 1 + 1)) :
    Fin.Bijection payments.bank.degree.val.value payments.bank.degree.val.value :=
  Fin.cases (strip.starts.get 0).matching
    (fun previous => (strip.finishes.get previous).matching) index

end Strip

/-- The first actual prepared strip boundary fixes the original anchor’s label. -/
public theorem prepareStrip_boundary_first (reference : radial.HeldSuffixReference lower suffix)
    (row : saved.sources.BottomRightRow) (searchStart : Nat) (label : Fin payments.bank.degree.val.value) :
    let strip := reference.prepareStrip row searchStart
    (strip.boundaryMatching 0).forward label = label := by
  let strip := reference.prepareStrip row searchStart
  let finishes := strip.finishes
  have startsRead := reference.prepareStrip_starts row searchStart
  exact (congrArg (fun startTable => (startTable.get 0).matching.forward label) startsRead).trans
    (reference.prepareStartBoundaries_first row (strip.clocks.get 0) (strip.depth.property.2 0)
      strip.word strip.parts finishes label)

end BoundaryGrid.SourcePayments.Radial.HeldSuffixReference
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
