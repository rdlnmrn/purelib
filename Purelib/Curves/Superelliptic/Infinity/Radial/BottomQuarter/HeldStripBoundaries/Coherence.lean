module

public import Purelib.Curves.Superelliptic.Infinity.Radial.BottomQuarter.HeldStrip.Boundaries
public import Purelib.Curves.Superelliptic.Infinity.Radial.BottomQuarter.HeldStripBoundaries.Matching

/-! # Exact matching of the held strip’s shared left and right boundary words -/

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

/-- Transport of a start boundary through its native index keeps its complete folded matching. -/
private theorem start_matching_cast (reference : radial.HeldSuffixReference lower suffix)
    {first last : Fin saved.sources.keys.length} (same : first = last) {depth : Nat} (word : ClockWord depth)
    (parts : FibreGrid.ClockEdges depth) (boundary : reference.StartBoundary first word parts)
    (label : Fin payments.bank.degree.val.value) :
    (Eq.mp (congrArg (fun index => reference.StartBoundary index word parts) same) boundary).matching.forward label =
      boundary.matching.forward label := by
  cases same
  rfl

/-- The next row's left folded matching retains its predecessor's exact original directed right moves. -/
private theorem startOfPrevious_matching (reference : radial.HeldSuffixReference lower suffix)
    (row : saved.sources.BottomRightRow) (previous : Fin (bottomRightIndex row).val)
    {depth : Nat} (word : ClockWord depth) (parts : FibreGrid.ClockEdges depth)
    (finish : reference.FinishBoundary (bottomIndex row previous.castSucc) word parts)
    (label : Fin payments.bank.degree.val.value) :
    (reference.startOfPrevious row previous word parts finish).matching.forward label =
      finish.matching.forward label := by
  let index := bottomIndex row previous.castSucc
  let moved := reference.adjacentMoves index word parts finish.1 finish.2
  let next : reference.StartBoundary
      (Fin.Cyclic.Successor.cyclicSuccessor saved.sources.keys_positive index) word parts :=
    ⟨reference.adjacentColumn index word finish.1, moved.val⟩
  have retag := start_matching_cast reference (bottomIndex_successor row previous.castSucc previous.succ rfl)
    word parts next label
  have reads : (StartBoundary.matching next).forward label = finish.matching.forward label := by
    change (FibreGrid.ColumnMoves.matching word parts moved.val).forward label =
      (FibreGrid.ColumnMoves.matching word parts finish.2).forward label
    have same := FibreGrid.ColumnMoves.matching_congr word parts moved.val finish.2
      (fun position => (moved.property position).1)
    exact congrArg (fun action : Fin.Bijection payments.bank.degree.val.value payments.bank.degree.val.value =>
      action.forward label) same
  exact retag.trans reads

/-- The first prepared left boundary fixes the original anchor label. -/
public theorem prepareStartBoundaries_first (reference : radial.HeldSuffixReference lower suffix)
    (row : saved.sources.BottomRightRow) {searchStart depth : Nat}
    (clocks : reference.RowClocks ⟨0, saved.sources.keys_positive⟩ searchStart)
    (later : clocks.stage ≤ depth) (word : ClockWord depth) (parts : FibreGrid.ClockEdges depth)
    (finishes : DependentVector (fun index : Fin ((bottomRightIndex row).val + 1) =>
      reference.FinishBoundary (bottomIndex row index) word parts))
    (label : Fin payments.bank.degree.val.value) :
    ((reference.prepareStartBoundaries row clocks later word parts finishes).get 0).matching.forward label = label := by
  unfold prepareStartBoundaries
  rw [DependentVector.ofFn_get]
  exact FibreGrid.ColumnMoves.stationary word parts _ _
    (reference.prepareInitialMoves clocks later word parts) _ _ reference.parameterAt_origin
    (reference.firstColumn_data word) label

/-- The prepared left table retains the previous complete right action in original bottom-prefix order. -/
public theorem prepareStartBoundaries_following (reference : radial.HeldSuffixReference lower suffix)
    (row : saved.sources.BottomRightRow) {searchStart depth : Nat}
    (clocks : reference.RowClocks ⟨0, saved.sources.keys_positive⟩ searchStart)
    (later : clocks.stage ≤ depth) (word : ClockWord depth) (parts : FibreGrid.ClockEdges depth)
    (finishes : DependentVector (fun index : Fin ((bottomRightIndex row).val + 1) =>
      reference.FinishBoundary (bottomIndex row index) word parts)) (previous : Fin (bottomRightIndex row).val)
    (label : Fin payments.bank.degree.val.value) :
    ((reference.prepareStartBoundaries row clocks later word parts finishes).get previous.succ).matching.forward label =
      (finishes.get previous.castSucc).matching.forward label := by
  unfold prepareStartBoundaries
  rw [DependentVector.ofFn_get]
  exact startOfPrevious_matching reference row previous word parts (finishes.get previous.castSucc) label

end BoundaryGrid.SourcePayments.Radial.HeldSuffixReference
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
