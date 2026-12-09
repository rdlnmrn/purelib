module

public import Purelib.Curves.Superelliptic.Infinity.Radial.BottomQuarter.HeldStrip.MovingStart
import Purelib.Curves.Superelliptic.Infinity.Radial.BottomQuarter.HeldStripBoundaries.Walk
public import Purelib.Curves.Superelliptic.Infinity.Radial.BottomQuarter.HeldStrip.Preparation
import Purelib.Curves.Superelliptic.Infinity.Radial.BottomQuarter.HeldStripBoundariesWalk.Left
public import Purelib.Curves.Superelliptic.Infinity.Radial.BottomQuarter.HeldStrip.Action
import Purelib.Curves.Superelliptic.Infinity.Radial.BottomQuarter.HeldStrip.Reference
import Purelib.Geometry.Rectangle.Partition.Transport.Rows
import Purelib.Data.Fin.Bijection.Path

/-! # Cancellation at the retained moving-reference handoff -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid.SourcePayments.Radial.HeldSuffixReference

open Purelib
open Purelib.Data
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open Purelib.Geometry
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

/-- The final prepared column of the held-reference strip inverts the full retained lower action.

Every left column after the first uses the preceding original right move
word. The top actions and the first column fix their labels in the same
retained reference fibre, so the final column brings the lower path back
to its original anchor label.
-/
public theorem prepareStrip_boundary_cancels (reference : radial.HeldSuffixReference lower suffix)
    (row : saved.sources.BottomRightRow) (searchStart : Nat)
    (label : Fin payments.bank.degree.val.value) :
    let strip := reference.prepareStrip row searchStart
    strip.bottomRightBoundary.matching.forward (strip.matching.forward label) = label := by
  let strip := reference.prepareStrip row searchStart
  let count := (bottomRightIndex row).val + 1
  let rows := strip.rows
  let bottom (index : Fin count) := (rows.get index).2.val.row (rows.get index).2.val.original.word.first
  let top (index : Fin count) := (rows.get index).2.val.row (rows.get index).2.val.original.word.last
  let column := strip.boundaryMatching
  have initialFixed := reference.prepareStrip_boundary_first row searchStart label
  have cells (index : Fin count) (entry : Fin payments.bank.degree.val.value) :
      (column index.succ).forward ((bottom index).forward entry) =
        (top index).forward ((column index.castSucc).forward entry) := by
    let current := rows.get index
    let bottomOutput := (bottom index).forward entry
    have readsRight := current.2.property.2 bottomOutput
    have left := reference.prepareStrip_boundary_left row searchStart index entry
    have readsLeft := (current.2.property.1 entry).trans left.symm
    exact readsRight.symm.trans ((current.2.val.rows_commute entry).trans
      (congrArg (top index).forward readsLeft))
  have topFixed (index : Fin count) (entry : Fin payments.bank.degree.val.value) :
      (top index).forward entry = entry :=
    row_reference_fixed (bottomIndex row index) (strip.clocks.get index) (strip.depth.property.2 index)
      (rows.get index) entry
  have commute := Rectangle.Partition.Transport.indexed_strip_commute count bottom top column cells label
  have fixed := Fin.Bijection.along_ofFn_forward top (fun _ => label) (fun index => topFixed index label)
  exact commute.trans ((congrArg (Fin.Bijection.along id (List.ofFn top)).forward initialFixed).trans fixed)

end BoundaryGrid.SourcePayments.Radial.HeldSuffixReference
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
