module

public import Purelib.Curves.Superelliptic.Infinity.SourcePerimeter.Incoming
public import Purelib.Curves.Superelliptic.Infinity.SourcePerimeter.QMatching.IndexSpine
import Purelib.Curves.Superelliptic.Infinity.Radial.BottomQuarter.HeldStrip.Cancellation
public import Purelib.Curves.Superelliptic.Infinity.Radial.BottomQuarter.HeldStrip.MovingStart
public import Purelib.Curves.Superelliptic.Infinity.Radial.BottomQuarter.HeldStrip.Preparation
import Purelib.Curves.Superelliptic.Infinity.Radial.BottomQuarter.HeldStrip.Target
import Purelib.Curves.Superelliptic.Infinity.Radial.BottomQuarter.HeldStripMovingStart.Matching

/-! # The original physical sheet at the held-to-moving handoff -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid.SourcePayments.Radial.HeldSuffixReference

open Purelib
open Purelib.Data
open Purelib.Data.Fin.Cyclic.Successor (cyclicSuccessor)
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

/-- The first moving reference column carries the actual reflected bottom-right sheet to its original anchor.

The input is the retained signed bottom-right occurrence's incoming
sheet read through the original radial target frame. The output is
the initial physical sheet in the saved reflected start frame.
-/
public theorem movingStart_matching_bottomRight (reference : radial.HeldSuffixReference lower suffix)
    (row : saved.sources.BottomRightRow) (searchStart : Nat) (sheet : Fin sheets) :
    let strip := reference.prepareStrip row searchStart
    let source := row.source (2 ^ saved.meshes.refined.depth) rfl
    let terminal := (atIncoming payments payments.incoming sheet source).qTargetIndex
    let reflected := (radial.perimeter.boundaryMatching
      (cyclicSuccessor saved.sources.keys_positive (bottomRightIndex row))).forward terminal
    (FibreGrid.ColumnMoves.matching strip.word strip.parts strip.movingMoves.val).forward reflected =
      anchorIndex payments sheet := by
  let strip := reference.prepareStrip row searchStart
  let action := (FibreGrid.ColumnMoves.matching strip.word strip.parts strip.movingMoves.val).forward
  let label := anchorIndex payments sheet
  exact (congrArg action (strip.matching_bottomRight sheet).symm).trans
    ((strip.movingMoves_matching (strip.matching.forward label)).trans
      (reference.prepareStrip_boundary_cancels row searchStart label))

end BoundaryGrid.SourcePayments.Radial.HeldSuffixReference
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
