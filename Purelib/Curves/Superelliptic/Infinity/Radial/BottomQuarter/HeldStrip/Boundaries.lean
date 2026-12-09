module

public import Purelib.Curves.Superelliptic.Infinity.Radial.BottomQuarter.HeldStrip

/-! # Prepare the shared boundary column values of the original native bottom strip -/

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

/-- A new row consumes the previous original right column and both its already prepared move words. -/
@[expose] public def startOfPrevious (reference : radial.HeldSuffixReference lower suffix)
    (row : saved.sources.BottomRightRow) (previous : Fin (bottomRightIndex row).val)
    {depth : Nat} (word : ClockWord depth)
    (parts : FibreGrid.ClockEdges depth) (finish : reference.FinishBoundary (bottomIndex row previous.castSucc)
      word parts) : reference.StartBoundary (bottomIndex row previous.succ) word parts :=
  let index := bottomIndex row previous.castSucc
  let moved := reference.adjacentMoves index word parts finish.1 finish.2
  let next := (⟨reference.adjacentColumn index word finish.1, moved.val⟩ :
    reference.StartBoundary (Fin.Cyclic.Successor.cyclicSuccessor saved.sources.keys_positive index) word parts)
  Eq.mp (congrArg (fun current => reference.StartBoundary current word parts)
    (bottomIndex_successor row previous.castSucc previous.succ rfl)) next

/-- Prepare each actual right column and its two directed move words once over the retained prefix. -/
public def prepareFinishBoundaries (reference : radial.HeldSuffixReference lower suffix)
    (row : saved.sources.BottomRightRow) {searchStart depth : Nat}
    (clocks : DependentVector (fun index : Fin ((bottomRightIndex row).val + 1) =>
      reference.RowClocks (bottomIndex row index) searchStart))
    (later : ∀ index, (clocks.get index).stage ≤ depth) (word : ClockWord depth) (parts : FibreGrid.ClockEdges depth) :
    DependentVector (fun index : Fin ((bottomRightIndex row).val + 1) =>
      reference.FinishBoundary (bottomIndex row index) word parts) :=
  let finished := reference.prepareFinishColumns row word
  DependentVector.ofFn (fun index =>
    let native := bottomIndex row index
    let column := finished.get index
    let moves := reference.prepareFinishMoves native (clocks.get index) (later index) word parts column
    ⟨column, moves⟩)

/-- Reuse the complete predecessor boundary at every later actual native row, with the original anchor first. -/
@[expose] public def prepareStartBoundaries (reference : radial.HeldSuffixReference lower suffix)
    (row : saved.sources.BottomRightRow) {searchStart depth : Nat}
    (clocks : reference.RowClocks ⟨0, saved.sources.keys_positive⟩ searchStart)
    (later : clocks.stage ≤ depth) (word : ClockWord depth) (parts : FibreGrid.ClockEdges depth)
    (finishes : DependentVector (fun index : Fin ((bottomRightIndex row).val + 1) =>
      reference.FinishBoundary (bottomIndex row index) word parts)) :
    DependentVector (fun index : Fin ((bottomRightIndex row).val + 1) =>
      reference.StartBoundary (bottomIndex row index) word parts) :=
  let count := (bottomRightIndex row).val + 1
  let initial : reference.StartBoundary ⟨0, saved.sources.keys_positive⟩ word parts :=
    ⟨reference.initialColumn word, reference.prepareInitialMoves clocks later word parts⟩
  DependentVector.ofFn (size := count)
    (Fin.cases (motive := fun index : Fin count => reference.StartBoundary (bottomIndex row index) word parts)
      initial (fun previous => startOfPrevious reference row previous word parts (finishes.get previous.castSucc)))

end BoundaryGrid.SourcePayments.Radial.HeldSuffixReference
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
