module
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Differentials.Basic
import Purelib.Geometry.Rational.Box.Basic

import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.RegularBounds
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalExteriorCollar
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalInnerInverse
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.FragmentQueries
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.IndexedFragments
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.JunctionParameterReadback
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.OwnerRequest
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.ParentBank
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.ParentBlocks
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.ParentIndices
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.PhysicalBanks
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.PhysicalParameterReadback
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.CommonPreparation
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.PeriodPrograms
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SurfaceOccurrences
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks
import Purelib.Data.Vector.Dependent
import Purelib.Geometry.Rectangle.Partition.PreparedAxisPartitions
import Purelib.Integration.Path.NoisyPathArea
import Purelib.Curves.Hyperelliptic.Meshes.FramedPuncturedGrid
import Purelib.Curves.Hyperelliptic.Meshes.LiftedPuncturedGrid
import Purelib.Geometry.Rectangle.Partition.RectangularObservationMesh
import Purelib.Approximation.InverseRootPolynomial
import Purelib.Integration.InverseModel.RectangularInverseModels
import Purelib.Curves.Hyperelliptic.Paths.RectangularDyadicPairedTrace
import Purelib.Integration.Rectangular.RectangularSegmentSplitting
import Purelib.Integration.Readings.RectangularMatchedObservationSides
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.ParentHandoffs
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Curves.Hyperelliptic.Branches.Cuts
import Purelib.Curves.Hyperelliptic.Branches.FramedBranchCellBank
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Cut.PrimitiveBanks
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.GroupedReverseChains
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.PairedPreparation
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SourceGeometry
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.EnteredPaths
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.Entries
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.InverseModels
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.Periods
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.PrimitiveData
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.MeshEdgeContainment
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.Vector.Basic
import Purelib.Geometry.Rational.Box.Sample
import Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions
import Purelib.Geometry.Rectangle.Partition.PreparedRectangleCuts
import Purelib.Geometry.Rectangle.SourceIntervals
import Purelib.Integration.Path.ConjugateIncrementComparison
import Purelib.Integration.Path.JoinedTrace
import Purelib.Integration.Polynomial.Rectangle.JoinedSampleBlocks
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Geometry.ClearPath
import Purelib.Polynomial.Geometry.Grid.ClearGrid
import Purelib.Integration.Rectangular.RectangularSheetGauge
import Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore
import Purelib.Integration.Rectangular.RectangularRefinementSigns
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces
import Purelib.Curves.Hyperelliptic.Meshes.RectangularFaceModels
import Purelib.Roots.OwnerTraceReadings
import Purelib.Curves.Hyperelliptic.Paths.PreparedPathDecomposition
import Purelib.Curves.Hyperelliptic.Paths.PreparedPathParentCaches
import Purelib.Curves.Hyperelliptic.Paths.RectangularMatchedSideTrace
import Purelib.Curves.Hyperelliptic.Paths.RectangularMatchedVerticalSideTrace
import Purelib.Curves.Hyperelliptic.Periods.PeriodMatrix
import Purelib.Curves.Hyperelliptic.Readings.PreparedPrimitiveSamples
import Purelib.Integration.Readings.RectangularObservationAssembly
import Purelib.Curves.Hyperelliptic.Readings.RectangularPointReadings
import Purelib.Roots.Continuation.RootOwnerFrames
import Purelib.Roots.SquareRoot.Continuation.SquareRootContinuationChain
import Purelib.Topology.Polygon.Stokes

open Purelib.Integration.InverseModel
open Purelib.Integration.Readings

open Purelib.Integration.Rectangular

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian

open Purelib.Geometry.Rectangle.Partition

open Purelib.Data.Vector (DependentVector)

public section

/-! Join cached owner junctions to the next canonical physical piece. -/
namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.ReverseNextPieceJoins

open Purelib.Curves.Hyperelliptic.Normalization

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.ParentBlocks.ParentBlock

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

open Purelib.Curves in
open Purelib.Geometry in
open Purelib.Integration in
open Purelib in
open Purelib.Curves.Hyperelliptic in
/-- Consecutive reversed physical intervals either remain on the same source parent or cross to its immediate
predecessor with exact endpoint parameters. -/
private theorem reverse_axis_handoff
    {occurrence :
      SurfaceOccurrences.LiftedPuncturedGrid.ExteriorProgram.SurfaceOccurrence
      regular domains differential} {vertical : Bool}
    {beforePhysical afterPhysical : Rectangle.Partition.PreparedAxisPartitions.Interval}
    (before : ParentBlocks.ParentBlock occurrence vertical false
      beforePhysical)
    (after : ParentBlocks.ParentBlock occurrence vertical false
      afterPhysical)
    (axis : vertical = occurrence.sourceVertical) (orientation : occurrence.sourceForward = false)
    (consecutive : afterPhysical.lower = beforePhysical.upper) :
    (after.index = before.index ∧ after.firstParameter = before.lastParameter) ∨
      (before.index.val = after.index.val + 1 ∧ before.lastParameter = 0 ∧ after.firstParameter = 1) := by
  cases axis
  exact ParentHandoffs.ParentBlock.reverse_occurrence_parent_handoff
    before after orientation consecutive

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
  Integration.Path.NoisyPathArea.LengthErrorBudget
  (Curves.Hyperelliptic.Paths.RectangularDyadicPairedTrace.dyadicCount depth) allowance)
    (owners : OwnerRequest
      (ParentIndices.occurrenceAt prepared.occurrences
      outer) budget.tolerance)
    (later : owners.index ≤ faceIndex)
    (original : OwnerRequest.OwnedReadings data (fun
      vertex => trace.point (trace.vertices.indexed vertex)))
    (values : Fin genus → side.Vertex depth → InverseRootPolynomial.Gaussian)
    (readback : ∀ basisRow vertex, (original basisRow).values vertex = values basisRow (trace.vertices.indexed vertex))
    (column : Fin left.boundaryColumns)

variable {junctionAllowance : InverseRootPolynomial.Coordinate} (junctionBudget :
  Integration.Path.NoisyPathArea.LengthErrorBudget 1 junctionAllowance)
  (junctionOwners : OwnerRequest
    (ParentIndices.occurrenceAt prepared.occurrences
    outer) junctionBudget.tolerance)
  (junctionLater : junctionOwners.index ≤ faceIndex)

local notation "nextPiece" =>
  Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.IndexedFragments.IndexedFragment.ofBlockSample
  (Purelib.Data.Vector.DependentVector.get blocks (Fin.cast left.boundaryColumns_eq column.succ))
  (Purelib.Data.Vector.DependentVector.get
    (Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.PhysicalBanks.horizontalPieces retained
    (coefficients := coefficients) inputs outer trace blocks
    sourceFirst sourceLast budget owners later original values readback) column.succ)

local notation "junction" =>
  Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.IndexedFragments.IndexedFragment.ofBlockSample
  (Purelib.Data.Vector.DependentVector.get blocks (Fin.cast left.boundaryColumns_eq column.castSucc))
  (Purelib.Data.Vector.DependentVector.get
    (Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.PhysicalBanks.horizontalJunctions retained
    (coefficients := coefficients) inputs outer trace blocks
    sourceFirst sourceLast junctionBudget junctionOwners junctionLater original values readback) column)

open Purelib.Curves in
open Purelib.Geometry in
open Purelib.Integration in
open Purelib in
open Purelib.Curves.Hyperelliptic in
/-- Actual interval adjacency supplies both the parent-index step and the
source-parameter handoff, including transitions between different parents. -/
theorem horizontalJunctions_reverse_handoff
    (axis : (ParentIndices.occurrenceAt prepared.occurrences
      outer).sourceVertical = false)
    (orientation : (ParentIndices.occurrenceAt prepared.occurrences
      outer).sourceForward = false) :
    ((nextPiece).parent.val = (junction).parent.val ∨
      (junction).parent.val = (nextPiece).parent.val + 1) ∧ (junction).ReverseJoined (nextPiece) := by
  let before := blocks.get (Fin.cast left.boundaryColumns_eq column.castSucc)
  let after := blocks.get (Fin.cast left.boundaryColumns_eq column.succ)
  have consecutive :
      (left.partition.x.intervals[(Fin.cast left.boundaryColumns_eq column.succ).val]'(Fin.cast left.boundaryColumns_eq
        column.succ).isLt).lower =
      (left.partition.x.intervals[(Fin.cast left.boundaryColumns_eq column.castSucc).val]'(Fin.cast
        left.boundaryColumns_eq column.castSucc).isLt).upper :=
    (left.partition.x.consecutive column.val (Fin.cast left.boundaryColumns_eq column.succ).isLt).symm
  have transition := ReverseNextPieceJoins.reverse_axis_handoff before
    after axis.symm orientation consecutive
  have lastRead : (junction).lastParameter = before.lastParameter :=
    JunctionParameterReadback.horizontalJunctions_last retained inputs
      outer trace blocks sourceFirst sourceLast
      junctionBudget junctionOwners junctionLater original values readback column
  have firstRead : (nextPiece).firstParameter = after.firstParameter :=
    PhysicalParameterReadback.horizontalPieces_first retained inputs
      outer trace blocks sourceFirst sourceLast
      budget owners later original values readback column.succ
  constructor
  · rcases transition with same | next
    · exact Or.inl (congrArg Fin.val same.1)
    · exact Or.inr next.1
  constructor
  · intro same
    have joined := before.same_parent_parameters after same.symm consecutive
    exact lastRead.trans (joined.symm.trans firstRead.symm)
  · intro different
    rcases transition with same | next
    · exact (different same.1.symm).elim
    · exact ⟨lastRead.trans next.2.1, firstRead.trans next.2.2⟩

end Horizontal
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
  Integration.Path.NoisyPathArea.LengthErrorBudget
  (Curves.Hyperelliptic.Paths.RectangularDyadicPairedTrace.dyadicCount depth) allowance)
    (owners : OwnerRequest
      (ParentIndices.occurrenceAt prepared.occurrences
      outer) budget.tolerance)
    (later : owners.index ≤ faceIndex)
    (original : OwnerRequest.OwnedReadings data (fun
      vertex => trace.point (trace.vertices.indexed vertex)))
    (values : Fin genus → side.Vertex depth → InverseRootPolynomial.Gaussian)
    (readback : ∀ basisRow vertex, (original basisRow).values vertex = values basisRow (trace.vertices.indexed vertex))
    (row : Fin left.boundaryRows)

variable {junctionAllowance : InverseRootPolynomial.Coordinate} (junctionBudget :
  Integration.Path.NoisyPathArea.LengthErrorBudget 1 junctionAllowance)
  (junctionOwners : OwnerRequest
    (ParentIndices.occurrenceAt prepared.occurrences
    outer) junctionBudget.tolerance)
  (junctionLater : junctionOwners.index ≤ faceIndex)

local notation "nextPiece" =>
  Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.IndexedFragments.IndexedFragment.ofBlockSample
  (Purelib.Data.Vector.DependentVector.get blocks (Fin.cast left.boundaryRows_eq row.succ))
  (Purelib.Data.Vector.DependentVector.get
    (Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.PhysicalBanks.verticalPieces retained
    (coefficients := coefficients) inputs outer trace blocks
    sourceFirst sourceLast budget owners later original values readback) row.succ)

local notation "junction" =>
  Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.IndexedFragments.IndexedFragment.ofBlockSample
  (Purelib.Data.Vector.DependentVector.get blocks (Fin.cast left.boundaryRows_eq row.castSucc))
  (Purelib.Data.Vector.DependentVector.get
    (Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.PhysicalBanks.verticalJunctions retained
    (coefficients := coefficients) inputs outer trace blocks
    sourceFirst sourceLast junctionBudget junctionOwners junctionLater original values readback) row)

open Purelib.Curves in
open Purelib.Geometry in
open Purelib.Integration in
open Purelib in
open Purelib.Curves.Hyperelliptic in
/-- Actual interval adjacency supplies both the parent-index step and the
source-parameter handoff, including transitions between different parents. -/
theorem verticalJunctions_reverse_handoff
    (axis : (ParentIndices.occurrenceAt prepared.occurrences
      outer).sourceVertical = true)
    (orientation : (ParentIndices.occurrenceAt prepared.occurrences
      outer).sourceForward = false) :
    ((nextPiece).parent.val = (junction).parent.val ∨
      (junction).parent.val = (nextPiece).parent.val + 1) ∧ (junction).ReverseJoined (nextPiece) := by
  let before := blocks.get (Fin.cast left.boundaryRows_eq row.castSucc)
  let after := blocks.get (Fin.cast left.boundaryRows_eq row.succ)
  have consecutive :
      (left.partition.y.intervals[(Fin.cast left.boundaryRows_eq row.succ).val]'(Fin.cast left.boundaryRows_eq
        row.succ).isLt).lower =
      (left.partition.y.intervals[(Fin.cast left.boundaryRows_eq row.castSucc).val]'(Fin.cast left.boundaryRows_eq
        row.castSucc).isLt).upper :=
    (left.partition.y.consecutive row.val (Fin.cast left.boundaryRows_eq row.succ).isLt).symm
  have transition := ReverseNextPieceJoins.reverse_axis_handoff before
    after axis.symm orientation consecutive
  have lastRead : (junction).lastParameter = before.lastParameter :=
    JunctionParameterReadback.verticalJunctions_last retained inputs
      outer trace blocks sourceFirst sourceLast
      junctionBudget junctionOwners junctionLater original values readback row
  have firstRead : (nextPiece).firstParameter = after.firstParameter :=
    PhysicalParameterReadback.verticalPieces_first retained inputs
      outer trace blocks sourceFirst sourceLast
      budget owners later original values readback row.succ
  constructor
  · rcases transition with same | next
    · exact Or.inl (congrArg Fin.val same.1)
    · exact Or.inr next.1
  constructor
  · intro same
    have joined := before.same_parent_parameters after same.symm consecutive
    exact lastRead.trans (joined.symm.trans firstRead.symm)
  · intro different
    rcases transition with same | next
    · exact (different same.1.symm).elim
    · exact ⟨lastRead.trans next.2.1, firstRead.trans next.2.2⟩

end Vertical
end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.ReverseNextPieceJoins
