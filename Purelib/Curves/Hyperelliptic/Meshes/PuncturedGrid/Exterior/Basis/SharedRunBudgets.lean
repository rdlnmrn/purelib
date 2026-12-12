module

import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Differentials.Basic
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.RegularBounds
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalExteriorCollar
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalInnerInverse
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.FragmentGrouping
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.FragmentQueries
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.OwnerRequest
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.ParentBank
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.ParentIndices
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.PeriodPrograms
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SurfaceOccurrences
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks
import Purelib.Integration.Path.NoisyPathArea
import Purelib.Curves.Hyperelliptic.Meshes.FramedPuncturedGrid
import Purelib.Curves.Hyperelliptic.Meshes.LiftedPuncturedGrid
import Purelib.Geometry.Rectangle.Partition.RectangularObservationMesh
import Purelib.Approximation.InverseRootPolynomial
import Purelib.Integration.InverseModel.RectangularInverseModels
import Purelib.Curves.Hyperelliptic.Paths.RectangularDyadicPairedTrace
import Purelib.Integration.Rectangular.RectangularSegmentSplitting
import Purelib.Integration.Readings.RectangularMatchedObservationSides
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.HorizontalChains
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.ReverseHorizontalChains
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.VerticalChains
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.ReverseVerticalChains
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.GroupedBudgets
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.PhysicalBudgetReadback
import Purelib.Curves.Hyperelliptic.Branches.Cuts
import Purelib.Curves.Hyperelliptic.Branches.FramedBranchCellBank
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonParentPlans
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.NumericalSelection
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Cut.PrimitiveBanks
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.IndexedFragments
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.OwnedFragments
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.ParentBlocks
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.ParentInputs
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.PairedPreparation
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.EnteredPaths
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.Entries
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.InverseModels
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.Periods
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.PrimitiveData
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.MeshEdgeContainment
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Vector.Basic
import Purelib.Geometry.Rational.Box.Sample
import Purelib.Geometry.Rectangle.Partition.PreparedAxisPartitions
import Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions
import Purelib.Geometry.Rectangle.Partition.PreparedRectangleCuts
import Purelib.Integration.Path.JoinedTrace
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Geometry.ClearPath
import Purelib.Polynomial.Geometry.Grid.ClearGrid
import Purelib.Integration.Rectangular.RectangularSheetGauge
import Purelib.Integration.Rectangular.RectangularRefinementSigns
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces
import Purelib.Curves.Hyperelliptic.Meshes.RectangularFaceModels
import Purelib.Roots.OwnerTraceReadings
import Purelib.Curves.Hyperelliptic.Paths.PreparedPathDecomposition
import Purelib.Curves.Hyperelliptic.Paths.RectangularMatchedSideTrace
import Purelib.Curves.Hyperelliptic.Paths.RectangularMatchedVerticalSideTrace
import Purelib.Integration.Periods.CenteredBilinearPath
import Purelib.Curves.Hyperelliptic.Periods.PeriodMatrix
import Purelib.Curves.Hyperelliptic.Readings.PreparedPrimitiveSamples
import Purelib.Curves.Hyperelliptic.Readings.RectangularPointReadings
import Purelib.Roots.Continuation.RootOwnerFrames
import Purelib.Roots.SquareRoot.Continuation.SquareRootContinuationChain
import Purelib.Data.List.Reverse
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.SharedSideBanks
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.RegularDomainMeshes
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.SharedHorizontalRuns
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.SharedVerticalRuns
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.SourceOrderedRuns
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SideRemainders
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SourceGeometry
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.SegmentSideSources

open Purelib.Integration.InverseModel
open Purelib.Integration.Readings

open Purelib.Integration.Rectangular

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian

open Purelib.Geometry.Rectangle.Partition

section

open Purelib.Integration.Path

public section

/-! The actual side groups inherit the selected piece and junction budgets. -/
namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.SideBudgets

open Purelib.Curves.Hyperelliptic.Normalization

variable {genus : Nat} {curve : Basic.HyperellipticCurve genus} {branches :
  Branches.BranchIsolation.Data curve}
  {higher : 1 < curve.polynomial.natDegree} {base : Curves.Hyperelliptic.Meshes.FramedPuncturedGrid curve branches
    higher}
  {lifted : Curves.Hyperelliptic.Meshes.LiftedPuncturedGrid base} {differential :
    Differentials.Basic.Differential genus}
  {collar : Charts.Reciprocal.ReciprocalExteriorCollar.Data curve} {cap :
    Charts.Reciprocal.ReciprocalInnerInverse.Data curve collar}
  {regular : Charts.Reciprocal.Disk.RegularBounds.Data cap} {domains :
    Face.DomainBanks.FaceDomainBank lifted.frames base.faces.regulars}
  {program : PeriodPrograms.ExteriorProgram lifted
    differential} {prepared :
    SurfaceOccurrences.LiftedPuncturedGrid.ExteriorProgram.SurfacePreparation
    regular domains program}

open Purelib.Integration.InverseModel.RectangularInverseModels

variable (retained : Preparation.CommonBasisPreparation
  prepared) {index : Nat} (inputs : retained.Inputs index)
  (outer : Fin prepared.occurrences.length)
  {lc lr rc rr depth faceIndex : Nat} {lg : RectangularInverseModels.Geometry lc lr} {rg :
    RectangularInverseModels.Geometry rc rr}
  {leftCuts : RectangularSegmentSplitting.GridCuts lg} {rightCuts :
    RectangularSegmentSplitting.GridCuts rg} {leftBox rightBox :
    Geometry.Rational.Box}
  {left : RectangularObservationMesh.ObservationMesh leftCuts leftBox} {right :
    RectangularObservationMesh.ObservationMesh rightCuts rightBox}
  {data : FragmentQueries.RowData
    (ParentIndices.occurrenceAt prepared.occurrences
    outer) faceIndex}
  {coefficients : LinearAlgebra.Gaussian.Energy.GaussianVector genus}

section Horizontal
variable {leftRow : Fin left.partition.y.intervals.length} {rightRow : Fin right.partition.y.intervals.length} {height :
  InverseRootPolynomial.Coordinate}
  {side : RectangularMatchedObservationSides.ObservationMesh.MatchedHorizontalSide left right
    leftRow rightRow height}
  (trace : side.Trace depth)
  (blocks : ParentBank.ParentBlockBank
    (ParentIndices.occurrenceAt prepared.occurrences
    outer) left false true)
  (sourceFirst : (ParentIndices.occurrenceAt
    prepared.occurrences outer).start.im = height)
  (sourceLast : (ParentIndices.occurrenceAt
    prepared.occurrences outer).finish.im = height)

variable {allowance : InverseRootPolynomial.Coordinate} (budget :
  NoisyPathArea.LengthErrorBudget
  (Curves.Hyperelliptic.Paths.RectangularDyadicPairedTrace.dyadicCount depth) allowance)
    (owners : OwnerRequest
      (ParentIndices.occurrenceAt prepared.occurrences
      outer) budget.tolerance)
    (later : owners.index ≤ faceIndex)
    (original : OwnerRequest.OwnedReadings data (fun
      vertex => trace.point (trace.vertices.indexed vertex)))
    (values : Fin genus → side.Vertex depth → InverseRootPolynomial.Gaussian)
    (readback : ∀ basisRow vertex, (original basisRow).values vertex = values basisRow (trace.vertices.indexed vertex))

variable {junctionAllowance : InverseRootPolynomial.Coordinate} (junctionBudget :
  NoisyPathArea.LengthErrorBudget 1 junctionAllowance)
  (junctionOwners : OwnerRequest
    (ParentIndices.occurrenceAt prepared.occurrences
    outer) junctionBudget.tolerance)
  (junctionLater : junctionOwners.index ≤ faceIndex)

local notation "items" =>
  Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.HorizontalChains.horizontalItems retained
  (coefficients := coefficients) inputs outer trace blocks
  sourceFirst sourceLast budget owners later original values readback junctionBudget junctionOwners junctionLater

variable {allowanceBound toleranceBound : InverseRootPolynomial.Coordinate}
  (pieceAllowance : allowance ≤ allowanceBound) (junctionAllowanceBound : junctionAllowance ≤ allowanceBound)
  (pieceTolerance : budget.tolerance ≤ toleranceBound) (junctionTolerance : junctionBudget.tolerance ≤ toleranceBound)

include pieceAllowance junctionAllowanceBound pieceTolerance junctionTolerance

/-- Every piece and stationary junction in the forward horizontal word retains the supplied allowance and tolerance
bounds. -/
theorem horizontal_items_budget : ∀ item ∈ items,
    item.fragment.allowance ≤ allowanceBound ∧ item.fragment.budget.tolerance ≤ toleranceBound := by
  apply GroupedBudgets.indexedSideFragments_budget
  · intro position
    exact ⟨(PhysicalBudgetReadback.horizontalPieces_allowance retained
      inputs outer trace blocks sourceFirst sourceLast
        budget owners later original values readback position).trans_le pieceAllowance,
      (PhysicalBudgetReadback.horizontalPieces_tolerance retained
        inputs outer trace blocks sourceFirst sourceLast
        budget owners later original values readback position).trans_le pieceTolerance⟩
  · intro position
    exact ⟨(PhysicalBudgetReadback.horizontalJunctions_allowance
      retained inputs outer trace blocks sourceFirst sourceLast
        junctionBudget junctionOwners junctionLater original values readback position).trans_le junctionAllowanceBound,
      (PhysicalBudgetReadback.horizontalJunctions_tolerance retained
        inputs outer trace blocks sourceFirst sourceLast
        junctionBudget junctionOwners junctionLater original values readback position).trans_le junctionTolerance⟩

open Purelib.Curves in
open Purelib.Geometry in
open Purelib.Integration in
open Purelib in
open Purelib.Curves.Hyperelliptic in
/-- Grouping the forward horizontal word by its original parents preserves both budget bounds for every retained
fragment. -/
theorem horizontal_grouped_budget : ∀ run ∈
  (FragmentGrouping.IndexedGrouping.build items).runs,
    ∀ fragment ∈ run.fragments,
      fragment.allowance ≤ allowanceBound ∧ fragment.budget.tolerance ≤ toleranceBound :=
  GroupedBudgets.IndexedGrouping.run_budget
    (FragmentGrouping.IndexedGrouping.build items)
    (SideBudgets.horizontal_items_budget retained inputs outer trace
      blocks sourceFirst sourceLast
      budget owners later original values readback junctionBudget junctionOwners junctionLater
      pieceAllowance junctionAllowanceBound pieceTolerance junctionTolerance)

end Horizontal
section Horizontal
variable {leftRow : Fin left.partition.y.intervals.length} {rightRow : Fin right.partition.y.intervals.length} {height :
  InverseRootPolynomial.Coordinate}
  {side : RectangularMatchedObservationSides.ObservationMesh.MatchedHorizontalSide left right
    leftRow rightRow height}
  (trace : side.Trace depth)
  (blocks : ParentBank.ParentBlockBank
    (ParentIndices.occurrenceAt prepared.occurrences
    outer) left false false)
  (sourceFirst : (ParentIndices.occurrenceAt
    prepared.occurrences outer).start.im = height)
  (sourceLast : (ParentIndices.occurrenceAt
    prepared.occurrences outer).finish.im = height)

variable {allowance : InverseRootPolynomial.Coordinate} (budget :
  NoisyPathArea.LengthErrorBudget
  (Curves.Hyperelliptic.Paths.RectangularDyadicPairedTrace.dyadicCount depth) allowance)
    (owners : OwnerRequest
      (ParentIndices.occurrenceAt prepared.occurrences
      outer) budget.tolerance)
    (later : owners.index ≤ faceIndex)
    (original : OwnerRequest.OwnedReadings data (fun
      vertex => trace.point (trace.vertices.indexed vertex)))
    (values : Fin genus → side.Vertex depth → InverseRootPolynomial.Gaussian)
    (readback : ∀ basisRow vertex, (original basisRow).values vertex = values basisRow (trace.vertices.indexed vertex))

variable {junctionAllowance : InverseRootPolynomial.Coordinate} (junctionBudget :
  NoisyPathArea.LengthErrorBudget 1 junctionAllowance)
  (junctionOwners : OwnerRequest
    (ParentIndices.occurrenceAt prepared.occurrences
    outer) junctionBudget.tolerance)
  (junctionLater : junctionOwners.index ≤ faceIndex)

local notation "items" =>
  Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.ReverseHorizontalChains.horizontalReverseItems
  retained (coefficients := coefficients) inputs outer trace blocks
  sourceFirst sourceLast budget owners later original values readback junctionBudget junctionOwners junctionLater

variable {allowanceBound toleranceBound : InverseRootPolynomial.Coordinate}
  (pieceAllowance : allowance ≤ allowanceBound) (junctionAllowanceBound : junctionAllowance ≤ allowanceBound)
  (pieceTolerance : budget.tolerance ≤ toleranceBound) (junctionTolerance : junctionBudget.tolerance ≤ toleranceBound)

include pieceAllowance junctionAllowanceBound pieceTolerance junctionTolerance

/-- Every piece and stationary junction in the reversed horizontal word retains the supplied allowance and tolerance
bounds. -/
theorem horizontal_reverse_items_budget : ∀ item ∈ items,
    item.fragment.allowance ≤ allowanceBound ∧ item.fragment.budget.tolerance ≤ toleranceBound := by
  apply GroupedBudgets.indexedSideFragments_budget
  · intro position
    exact ⟨(PhysicalBudgetReadback.horizontalPieces_allowance retained
      inputs outer trace blocks sourceFirst sourceLast
        budget owners later original values readback position).trans_le pieceAllowance,
      (PhysicalBudgetReadback.horizontalPieces_tolerance retained
        inputs outer trace blocks sourceFirst sourceLast
        budget owners later original values readback position).trans_le pieceTolerance⟩
  · intro position
    exact ⟨(PhysicalBudgetReadback.horizontalJunctions_allowance
      retained inputs outer trace blocks sourceFirst sourceLast
        junctionBudget junctionOwners junctionLater original values readback position).trans_le junctionAllowanceBound,
      (PhysicalBudgetReadback.horizontalJunctions_tolerance retained
        inputs outer trace blocks sourceFirst sourceLast
        junctionBudget junctionOwners junctionLater original values readback position).trans_le junctionTolerance⟩

open Purelib.Curves in
open Purelib.Geometry in
open Purelib.Integration in
open Purelib in
open Purelib.Curves.Hyperelliptic in
/-- Grouping the reversed horizontal word by its original parents preserves both budget bounds for every retained
fragment. -/
theorem horizontal_reverse_grouped_budget : ∀ run ∈
  (FragmentGrouping.IndexedGrouping.build items).runs,
    ∀ fragment ∈ run.fragments,
      fragment.allowance ≤ allowanceBound ∧ fragment.budget.tolerance ≤ toleranceBound :=
  GroupedBudgets.IndexedGrouping.run_budget
    (FragmentGrouping.IndexedGrouping.build items)
    (SideBudgets.horizontal_reverse_items_budget retained inputs outer
      trace blocks sourceFirst sourceLast
      budget owners later original values readback junctionBudget junctionOwners junctionLater
      pieceAllowance junctionAllowanceBound pieceTolerance junctionTolerance)

end Horizontal
section Vertical
variable {leftColumn : Fin left.partition.x.intervals.length} {rightColumn : Fin right.partition.x.intervals.length}
  {width : InverseRootPolynomial.Coordinate}
  {side : RectangularMatchedObservationSides.ObservationMesh.MatchedVerticalSide left right
    leftColumn rightColumn width}
  (trace : side.Trace depth)
  (blocks : ParentBank.ParentBlockBank
    (ParentIndices.occurrenceAt prepared.occurrences
    outer) left true true)
  (sourceFirst : (ParentIndices.occurrenceAt
    prepared.occurrences outer).start.re = width)
  (sourceLast : (ParentIndices.occurrenceAt
    prepared.occurrences outer).finish.re = width)

variable {allowance : InverseRootPolynomial.Coordinate} (budget :
  NoisyPathArea.LengthErrorBudget
  (Curves.Hyperelliptic.Paths.RectangularDyadicPairedTrace.dyadicCount depth) allowance)
    (owners : OwnerRequest
      (ParentIndices.occurrenceAt prepared.occurrences
      outer) budget.tolerance)
    (later : owners.index ≤ faceIndex)
    (original : OwnerRequest.OwnedReadings data (fun
      vertex => trace.point (trace.vertices.indexed vertex)))
    (values : Fin genus → side.Vertex depth → InverseRootPolynomial.Gaussian)
    (readback : ∀ basisRow vertex, (original basisRow).values vertex = values basisRow (trace.vertices.indexed vertex))

variable {junctionAllowance : InverseRootPolynomial.Coordinate} (junctionBudget :
  NoisyPathArea.LengthErrorBudget 1 junctionAllowance)
  (junctionOwners : OwnerRequest
    (ParentIndices.occurrenceAt prepared.occurrences
    outer) junctionBudget.tolerance)
  (junctionLater : junctionOwners.index ≤ faceIndex)

local notation "items" => Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.VerticalChains.verticalItems
  retained (coefficients := coefficients) inputs outer trace blocks
  sourceFirst sourceLast budget owners later original values readback junctionBudget junctionOwners junctionLater

variable {allowanceBound toleranceBound : InverseRootPolynomial.Coordinate}
  (pieceAllowance : allowance ≤ allowanceBound) (junctionAllowanceBound : junctionAllowance ≤ allowanceBound)
  (pieceTolerance : budget.tolerance ≤ toleranceBound) (junctionTolerance : junctionBudget.tolerance ≤ toleranceBound)

include pieceAllowance junctionAllowanceBound pieceTolerance junctionTolerance

/-- Every piece and stationary junction in the forward vertical word retains the supplied allowance and tolerance
bounds. -/
theorem vertical_items_budget : ∀ item ∈ items,
    item.fragment.allowance ≤ allowanceBound ∧ item.fragment.budget.tolerance ≤ toleranceBound := by
  apply GroupedBudgets.indexedSideFragments_budget
  · intro position
    exact ⟨(PhysicalBudgetReadback.verticalPieces_allowance retained
      inputs outer trace blocks sourceFirst sourceLast
        budget owners later original values readback position).trans_le pieceAllowance,
      (PhysicalBudgetReadback.verticalPieces_tolerance retained inputs
        outer trace blocks sourceFirst sourceLast
        budget owners later original values readback position).trans_le pieceTolerance⟩
  · intro position
    exact ⟨(PhysicalBudgetReadback.verticalJunctions_allowance
      retained inputs outer trace blocks sourceFirst sourceLast
        junctionBudget junctionOwners junctionLater original values readback position).trans_le junctionAllowanceBound,
      (PhysicalBudgetReadback.verticalJunctions_tolerance retained
        inputs outer trace blocks sourceFirst sourceLast
        junctionBudget junctionOwners junctionLater original values readback position).trans_le junctionTolerance⟩

open Purelib.Curves in
open Purelib.Geometry in
open Purelib.Integration in
open Purelib in
open Purelib.Curves.Hyperelliptic in
/-- Grouping the forward vertical word by its original parents preserves both budget bounds for every retained fragment.
-/
theorem vertical_grouped_budget : ∀ run ∈
  (FragmentGrouping.IndexedGrouping.build items).runs,
    ∀ fragment ∈ run.fragments,
      fragment.allowance ≤ allowanceBound ∧ fragment.budget.tolerance ≤ toleranceBound :=
  GroupedBudgets.IndexedGrouping.run_budget
    (FragmentGrouping.IndexedGrouping.build items)
    (SideBudgets.vertical_items_budget retained inputs outer trace
      blocks sourceFirst sourceLast
      budget owners later original values readback junctionBudget junctionOwners junctionLater
      pieceAllowance junctionAllowanceBound pieceTolerance junctionTolerance)

end Vertical
section Vertical
variable {leftColumn : Fin left.partition.x.intervals.length} {rightColumn : Fin right.partition.x.intervals.length}
  {width : InverseRootPolynomial.Coordinate}
  {side : RectangularMatchedObservationSides.ObservationMesh.MatchedVerticalSide left right
    leftColumn rightColumn width}
  (trace : side.Trace depth)
  (blocks : ParentBank.ParentBlockBank
    (ParentIndices.occurrenceAt prepared.occurrences
    outer) left true false)
  (sourceFirst : (ParentIndices.occurrenceAt
    prepared.occurrences outer).start.re = width)
  (sourceLast : (ParentIndices.occurrenceAt
    prepared.occurrences outer).finish.re = width)

variable {allowance : InverseRootPolynomial.Coordinate} (budget :
  NoisyPathArea.LengthErrorBudget
  (Curves.Hyperelliptic.Paths.RectangularDyadicPairedTrace.dyadicCount depth) allowance)
    (owners : OwnerRequest
      (ParentIndices.occurrenceAt prepared.occurrences
      outer) budget.tolerance)
    (later : owners.index ≤ faceIndex)
    (original : OwnerRequest.OwnedReadings data (fun
      vertex => trace.point (trace.vertices.indexed vertex)))
    (values : Fin genus → side.Vertex depth → InverseRootPolynomial.Gaussian)
    (readback : ∀ basisRow vertex, (original basisRow).values vertex = values basisRow (trace.vertices.indexed vertex))

variable {junctionAllowance : InverseRootPolynomial.Coordinate} (junctionBudget :
  NoisyPathArea.LengthErrorBudget 1 junctionAllowance)
  (junctionOwners : OwnerRequest
    (ParentIndices.occurrenceAt prepared.occurrences
    outer) junctionBudget.tolerance)
  (junctionLater : junctionOwners.index ≤ faceIndex)

local notation "items" =>
  Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.ReverseVerticalChains.verticalReverseItems retained
  (coefficients := coefficients) inputs outer trace blocks
  sourceFirst sourceLast budget owners later original values readback junctionBudget junctionOwners junctionLater

variable {allowanceBound toleranceBound : InverseRootPolynomial.Coordinate}
  (pieceAllowance : allowance ≤ allowanceBound) (junctionAllowanceBound : junctionAllowance ≤ allowanceBound)
  (pieceTolerance : budget.tolerance ≤ toleranceBound) (junctionTolerance : junctionBudget.tolerance ≤ toleranceBound)

include pieceAllowance junctionAllowanceBound pieceTolerance junctionTolerance

/-- Every piece and stationary junction in the reversed vertical word retains the supplied allowance and tolerance
bounds. -/
theorem vertical_reverse_items_budget : ∀ item ∈ items,
    item.fragment.allowance ≤ allowanceBound ∧ item.fragment.budget.tolerance ≤ toleranceBound := by
  apply GroupedBudgets.indexedSideFragments_budget
  · intro position
    exact ⟨(PhysicalBudgetReadback.verticalPieces_allowance retained
      inputs outer trace blocks sourceFirst sourceLast
        budget owners later original values readback position).trans_le pieceAllowance,
      (PhysicalBudgetReadback.verticalPieces_tolerance retained inputs
        outer trace blocks sourceFirst sourceLast
        budget owners later original values readback position).trans_le pieceTolerance⟩
  · intro position
    exact ⟨(PhysicalBudgetReadback.verticalJunctions_allowance
      retained inputs outer trace blocks sourceFirst sourceLast
        junctionBudget junctionOwners junctionLater original values readback position).trans_le junctionAllowanceBound,
      (PhysicalBudgetReadback.verticalJunctions_tolerance retained
        inputs outer trace blocks sourceFirst sourceLast
        junctionBudget junctionOwners junctionLater original values readback position).trans_le junctionTolerance⟩

open Purelib.Curves in
open Purelib.Geometry in
open Purelib.Integration in
open Purelib in
open Purelib.Curves.Hyperelliptic in
/-- Grouping the reversed vertical word by its original parents preserves both budget bounds for every retained
fragment. -/
theorem vertical_reverse_grouped_budget : ∀ run ∈
  (FragmentGrouping.IndexedGrouping.build items).runs,
    ∀ fragment ∈ run.fragments,
      fragment.allowance ≤ allowanceBound ∧ fragment.budget.tolerance ≤ toleranceBound :=
  GroupedBudgets.IndexedGrouping.run_budget
    (FragmentGrouping.IndexedGrouping.build items)
    (SideBudgets.vertical_reverse_items_budget retained inputs outer
      trace blocks sourceFirst sourceLast
      budget owners later original values readback junctionBudget junctionOwners junctionLater
      pieceAllowance junctionAllowanceBound pieceTolerance junctionTolerance)

end Vertical
end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.SideBudgets

end

section

public section

/-! Paid fragment budgets on the shared Newton side banks in both orientations. -/
namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.SharedRunBudgets

open Purelib.Curves
open Purelib.Geometry
open Purelib.Integration
open Purelib
open Purelib.Curves.Hyperelliptic

open Purelib.Curves.Hyperelliptic.Normalization

variable {genus : Nat} {curve : Basic.HyperellipticCurve genus} {branches :
  Branches.BranchIsolation.Data curve}
  {higher : 1 < curve.polynomial.natDegree} {base : Meshes.FramedPuncturedGrid curve branches higher}
  {lifted : Meshes.LiftedPuncturedGrid base} {differential : Differentials.Basic.Differential genus}
  {collar : Charts.Reciprocal.ReciprocalExteriorCollar.Data curve} {cap :
    Charts.Reciprocal.ReciprocalInnerInverse.Data curve collar}
  {regular : Charts.Reciprocal.Disk.RegularBounds.Data cap} {domains :
    Face.DomainBanks.FaceDomainBank lifted.frames base.faces.regulars}
  {program : PeriodPrograms.ExteriorProgram lifted differential} {prepared :
    SurfaceOccurrences.LiftedPuncturedGrid.ExteriorProgram.SurfacePreparation
    regular domains program}

open Purelib.Integration.InverseModel.RectangularInverseModels

namespace SharedHorizontalRuns
open _root_.Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.SharedHorizontalRuns
  (forwardOrdered reverseOrdered)
variable (retained : Preparation.CommonBasisPreparation prepared)
  {index : Nat} (inputs : retained.Inputs index)
  (outer : Fin prepared.occurrences.length) {stage depth : Nat}

variable {cuts : RectangularSegmentSplitting.GridCuts ((domains.get
  (ParentIndices.occurrenceAt prepared.occurrences
  outer).sideOccurrence.position).domain (ParentIndices.occurrenceAt
  prepared.occurrences outer).sideOccurrence.sheet).geometry}
  {meshBox : Rational.Box} {mesh : RectangularObservationMesh.ObservationMesh cuts meshBox}
  {firstRow secondRow : Fin mesh.partition.y.intervals.length} {height : InverseRootPolynomial.Coordinate}
  {side : RectangularMatchedObservationSides.ObservationMesh.MatchedHorizontalSide mesh mesh firstRow secondRow
    height}
  (trace : side.Trace depth) (cache : RegularDomainMeshes.RegularMeshes.Numerics
    domains stage)
  (bank : SharedSideBanks.SharedHorizontalBank.Data (occurrence :=
    ParentIndices.occurrenceAt prepared.occurrences outer) trace
    cache)
  (coefficients : LinearAlgebra.Gaussian.Energy.GaussianVector genus)
  (sourceFirst : (ParentIndices.occurrenceAt prepared.occurrences
    outer).start.im = height)
  (sourceLast : (ParentIndices.occurrenceAt prepared.occurrences
    outer).finish.im = height)
  {allowance : InverseRootPolynomial.Coordinate} (budget : Path.NoisyPathArea.LengthErrorBudget
    (Paths.RectangularDyadicPairedTrace.dyadicCount depth) allowance)
  (owners : OwnerRequest
    (ParentIndices.occurrenceAt prepared.occurrences outer)
    budget.tolerance) (later : owners.index ≤ stage)
  {junctionAllowance : InverseRootPolynomial.Coordinate} (junctionBudget :
    Path.NoisyPathArea.LengthErrorBudget 1 junctionAllowance)
  (junctionOwners : OwnerRequest
    (ParentIndices.occurrenceAt prepared.occurrences outer)
    junctionBudget.tolerance) (junctionLater : junctionOwners.index ≤ stage)

variable {allowanceBound toleranceBound : InverseRootPolynomial.Coordinate}
  (pieceAllowance : allowance ≤ allowanceBound) (junctionAllowanceBound : junctionAllowance ≤ allowanceBound)
  (pieceTolerance : budget.tolerance ≤ toleranceBound) (junctionTolerance : junctionBudget.tolerance ≤ toleranceBound)

include pieceAllowance junctionAllowanceBound pieceTolerance junctionTolerance
section Forward
variable (blocks : ParentBank.ParentBlockBank
  (ParentIndices.occurrenceAt prepared.occurrences outer) mesh false
  true)

variable (axis : (ParentIndices.occurrenceAt prepared.occurrences
  outer).sourceVertical = false)
  (orientation : (ParentIndices.occurrenceAt prepared.occurrences
    outer).sourceForward = true)
  (boxEq : meshBox = (base.faces.regulars[(ParentIndices.occurrenceAt prepared.occurrences
    outer).sideOccurrence.position.val]'(ParentIndices.occurrenceAt prepared.occurrences
      outer).sideOccurrence.position.isLt).cell.box)

include axis orientation boxEq

/-- The source-ordered shared horizontal runs retain every supplied fragment allowance and tolerance bound. -/
theorem forward_budget : ∀ run ∈ (forwardOrdered retained inputs outer trace cache bank coefficients sourceFirst
  sourceLast
    budget owners later junctionBudget junctionOwners junctionLater blocks axis orientation boxEq).runs,
    ∀ fragment ∈ run.fragments,
      fragment.allowance ≤ allowanceBound ∧ fragment.budget.tolerance ≤ toleranceBound := by
  intro run member
  exact SideBudgets.horizontal_grouped_budget retained (data :=
    bank.data) (coefficients := coefficients) inputs outer trace blocks sourceFirst sourceLast
    budget owners later bank.readings
      (SharedSideBanks.SharedHorizontalBank.values trace cache)
      bank.readback
    junctionBudget junctionOwners junctionLater pieceAllowance junctionAllowanceBound pieceTolerance junctionTolerance
      run member

end Forward
section Reverse
variable (blocks : ParentBank.ParentBlockBank
  (ParentIndices.occurrenceAt prepared.occurrences outer) mesh false
  false)

variable (axis : (ParentIndices.occurrenceAt prepared.occurrences
  outer).sourceVertical = false)
  (orientation : (ParentIndices.occurrenceAt prepared.occurrences
    outer).sourceForward = false)
  (boxEq : meshBox = (base.faces.regulars[(ParentIndices.occurrenceAt prepared.occurrences
    outer).sideOccurrence.position.val]'(ParentIndices.occurrenceAt prepared.occurrences
      outer).sideOccurrence.position.isLt).cell.box)

include axis orientation boxEq

/-- The reversed source-ordered shared horizontal runs retain every supplied fragment allowance and tolerance bound. -/
theorem reverse_budget : ∀ run ∈ (reverseOrdered retained inputs outer trace cache bank coefficients sourceFirst
  sourceLast
    budget owners later junctionBudget junctionOwners junctionLater blocks axis orientation boxEq).runs,
    ∀ fragment ∈ run.fragments,
      fragment.allowance ≤ allowanceBound ∧ fragment.budget.tolerance ≤ toleranceBound := by
  intro run member
  exact SideBudgets.horizontal_reverse_grouped_budget retained (data
    := bank.data) (coefficients := coefficients) inputs outer trace blocks sourceFirst sourceLast
    budget owners later bank.readings
      (SharedSideBanks.SharedHorizontalBank.values trace cache)
      bank.readback
    junctionBudget junctionOwners junctionLater pieceAllowance junctionAllowanceBound pieceTolerance junctionTolerance
      run ((Data.List.Reverse.mem_reverse _).mp member)

end Reverse
end SharedHorizontalRuns
namespace SharedVerticalRuns
open _root_.Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.SharedVerticalRuns
  (forwardOrdered reverseOrdered)
variable (retained : Preparation.CommonBasisPreparation prepared)
  {index : Nat} (inputs : retained.Inputs index)
  (outer : Fin prepared.occurrences.length) {stage depth : Nat}

variable {cuts : RectangularSegmentSplitting.GridCuts ((domains.get
  (ParentIndices.occurrenceAt prepared.occurrences
  outer).sideOccurrence.position).domain (ParentIndices.occurrenceAt
  prepared.occurrences outer).sideOccurrence.sheet).geometry}
  {meshBox : Rational.Box} {mesh : RectangularObservationMesh.ObservationMesh cuts meshBox}
  {firstColumn secondColumn : Fin mesh.partition.x.intervals.length} {width :
    InverseRootPolynomial.Coordinate}
  {side : RectangularMatchedObservationSides.ObservationMesh.MatchedVerticalSide mesh mesh firstColumn
    secondColumn width}
  (trace : side.Trace depth) (cache : RegularDomainMeshes.RegularMeshes.Numerics
    domains stage)
  (bank : SharedSideBanks.SharedVerticalBank.Data (occurrence :=
    ParentIndices.occurrenceAt prepared.occurrences outer) trace
    cache)
  (coefficients : LinearAlgebra.Gaussian.Energy.GaussianVector genus)
  (sourceFirst : (ParentIndices.occurrenceAt prepared.occurrences
    outer).start.re = width)
  (sourceLast : (ParentIndices.occurrenceAt prepared.occurrences
    outer).finish.re = width)
  {allowance : InverseRootPolynomial.Coordinate} (budget : Path.NoisyPathArea.LengthErrorBudget
    (Paths.RectangularDyadicPairedTrace.dyadicCount depth) allowance)
  (owners : OwnerRequest
    (ParentIndices.occurrenceAt prepared.occurrences outer)
    budget.tolerance) (later : owners.index ≤ stage)
  {junctionAllowance : InverseRootPolynomial.Coordinate} (junctionBudget :
    Path.NoisyPathArea.LengthErrorBudget 1 junctionAllowance)
  (junctionOwners : OwnerRequest
    (ParentIndices.occurrenceAt prepared.occurrences outer)
    junctionBudget.tolerance) (junctionLater : junctionOwners.index ≤ stage)

variable {allowanceBound toleranceBound : InverseRootPolynomial.Coordinate}
  (pieceAllowance : allowance ≤ allowanceBound) (junctionAllowanceBound : junctionAllowance ≤ allowanceBound)
  (pieceTolerance : budget.tolerance ≤ toleranceBound) (junctionTolerance : junctionBudget.tolerance ≤ toleranceBound)

include pieceAllowance junctionAllowanceBound pieceTolerance junctionTolerance
section Forward
variable (blocks : ParentBank.ParentBlockBank
  (ParentIndices.occurrenceAt prepared.occurrences outer) mesh true
  true)

variable (axis : (ParentIndices.occurrenceAt prepared.occurrences
  outer).sourceVertical = true)
  (orientation : (ParentIndices.occurrenceAt prepared.occurrences
    outer).sourceForward = true)
  (boxEq : meshBox = (base.faces.regulars[(ParentIndices.occurrenceAt prepared.occurrences
    outer).sideOccurrence.position.val]'(ParentIndices.occurrenceAt prepared.occurrences
      outer).sideOccurrence.position.isLt).cell.box)

include axis orientation boxEq

/-- The source-ordered shared vertical runs retain every supplied fragment allowance and tolerance bound. -/
theorem forward_budget : ∀ run ∈ (forwardOrdered retained inputs outer trace cache bank coefficients sourceFirst
  sourceLast
    budget owners later junctionBudget junctionOwners junctionLater blocks axis orientation boxEq).runs,
    ∀ fragment ∈ run.fragments,
      fragment.allowance ≤ allowanceBound ∧ fragment.budget.tolerance ≤ toleranceBound := by
  intro run member
  exact SideBudgets.vertical_grouped_budget retained (data :=
    bank.data) (coefficients := coefficients) inputs outer trace blocks sourceFirst sourceLast
    budget owners later bank.readings
      (SharedSideBanks.SharedVerticalBank.values trace cache)
      bank.readback
    junctionBudget junctionOwners junctionLater pieceAllowance junctionAllowanceBound pieceTolerance junctionTolerance
      run member

end Forward
section Reverse
variable (blocks : ParentBank.ParentBlockBank
  (ParentIndices.occurrenceAt prepared.occurrences outer) mesh true
  false)

variable (axis : (ParentIndices.occurrenceAt prepared.occurrences
  outer).sourceVertical = true)
  (orientation : (ParentIndices.occurrenceAt prepared.occurrences
    outer).sourceForward = false)
  (boxEq : meshBox = (base.faces.regulars[(ParentIndices.occurrenceAt prepared.occurrences
    outer).sideOccurrence.position.val]'(ParentIndices.occurrenceAt prepared.occurrences
      outer).sideOccurrence.position.isLt).cell.box)

include axis orientation boxEq

/-- The reversed source-ordered shared vertical runs retain every supplied fragment allowance and tolerance bound. -/
theorem reverse_budget : ∀ run ∈ (reverseOrdered retained inputs outer trace cache bank coefficients sourceFirst
  sourceLast
    budget owners later junctionBudget junctionOwners junctionLater blocks axis orientation boxEq).runs,
    ∀ fragment ∈ run.fragments,
      fragment.allowance ≤ allowanceBound ∧ fragment.budget.tolerance ≤ toleranceBound := by
  intro run member
  exact SideBudgets.vertical_reverse_grouped_budget retained (data :=
    bank.data) (coefficients := coefficients) inputs outer trace blocks sourceFirst sourceLast
    budget owners later bank.readings
      (SharedSideBanks.SharedVerticalBank.values trace cache)
      bank.readback
    junctionBudget junctionOwners junctionLater pieceAllowance junctionAllowanceBound pieceTolerance junctionTolerance
      run ((Data.List.Reverse.mem_reverse _).mp member)

end Reverse
end SharedVerticalRuns
end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.SharedRunBudgets

end
