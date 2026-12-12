module
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Differentials.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Geometry.Rational.Box.Basic

import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.RegularBounds
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalExteriorCollar
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalInnerInverse
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.FragmentGrouping
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.FragmentQueries
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.GroupedReverseChains
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.GroupedReverseOrder
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.GroupedSideReadback
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.IndexedFragments
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.OwnedFragments
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.OwnerRequest
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.ParentBank
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.ParentBlocks
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.ParentIndices
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.PhysicalBanks
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.PhysicalParameterReadback
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.PhysicalPathReadback
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.ReverseParameters
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.ReverseSideJoins
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.ReverseSourceChains
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.SideCertificates
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.PairedFragmentBlocks
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.PeriodPrograms
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SurfaceOccurrences
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks
import Purelib.Integration.Path.ConjugateIncrementComparison
import Purelib.Integration.Path.NoisyPathArea
import Purelib.Geometry.Path.Gaussian.PairedIncrementArea
import Purelib.Curves.Hyperelliptic.Meshes.FramedPuncturedGrid
import Purelib.Curves.Hyperelliptic.Meshes.LiftedPuncturedGrid
import Purelib.Geometry.Rectangle.Partition.RectangularObservationMesh
import Purelib.Approximation.InverseRootPolynomial
import Purelib.Integration.InverseModel.RectangularInverseModels
import Purelib.Curves.Hyperelliptic.Paths.RectangularDyadicPairedTrace
import Purelib.Integration.Rectangular.RectangularSegmentSplitting
import Purelib.Integration.Periods.CenteredBilinearPath
import Purelib.Integration.Readings.RectangularMatchedObservationSides
import Purelib.Topology.Polygon.Stokes
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.GroupedCapacity
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.ReverseBankWidths
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.GroupedReverseWidths
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.ReverseNextPieceJoins
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.ReverseMeshEndpoints
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.ReverseSideCertificates
import Mathlib.Algebra.Ring.Defs
import Purelib.Curves.Hyperelliptic.Branches.Cuts
import Purelib.Curves.Hyperelliptic.Branches.FramedBranchCellBank
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonParentPlans
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.NumericalSelection
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Cut.PrimitiveBanks
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.ParentInputs
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.PairedPreparation
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SideRemainders
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SourceGeometry
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.EnteredPaths
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.Entries
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.InverseModels
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.Periods
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.PrimitiveData
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.MeshEdgeContainment
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.SegmentSideSources
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Vector.Basic
import Purelib.Data.Vector.Dependent
import Purelib.Geometry.Rational.Box.Sample
import Purelib.Geometry.Rectangle.Partition.PreparedAxisPartitions
import Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions
import Purelib.Geometry.Rectangle.Partition.PreparedRectangleCuts
import Purelib.Geometry.Rectangle.SourceIntervals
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
import Purelib.Curves.Hyperelliptic.Periods.PeriodMatrix
import Purelib.Curves.Hyperelliptic.Readings.PreparedPrimitiveSamples
import Purelib.Integration.Readings.RectangularObservationAssembly
import Purelib.Curves.Hyperelliptic.Readings.RectangularPointReadings
import Purelib.Roots.Continuation.RootOwnerFrames
import Purelib.Roots.SquareRoot.Continuation.SquareRootContinuationChain

open Purelib.Integration.InverseModel
open Purelib.Integration.Periods
open Purelib.Integration.Readings

open Purelib.Integration.Rectangular

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian

open Purelib.Geometry.Rectangle.Partition

public section

/-! Complete descending horizontal source chains on the retained canonical side banks. -/
namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.ReverseHorizontalChains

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

open Purelib.Algebra.FiniteSum.Fin (sumFin)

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

variable {junctionAllowance : InverseRootPolynomial.Coordinate} (junctionBudget :
  Integration.Path.NoisyPathArea.LengthErrorBudget 1 junctionAllowance)
  (junctionOwners : OwnerRequest
    (ParentIndices.occurrenceAt prepared.occurrences
    outer) junctionBudget.tolerance)
  (junctionLater : junctionOwners.index ≤ faceIndex)

open Purelib.Algebra in
open Purelib.Curves in
open Purelib.Geometry in
open Purelib.Integration in
open Purelib in
open Purelib.Curves.Hyperelliptic in
/-- Keep the physical pieces and owner junctions on their selected originals. -/
@[expose] def horizontalReverseItems :=
  GroupedSideReadback.indexedSideFragments
  (fun position => IndexedFragments.IndexedFragment.ofBlockSample
    (blocks.get (Fin.cast left.boundaryColumns_eq position))
    ((PhysicalBanks.horizontalPieces retained (coefficients :=
      coefficients) inputs outer trace blocks sourceFirst sourceLast
      budget owners later original values readback).get position))
  (fun position => IndexedFragments.IndexedFragment.ofBlockSample
    (blocks.get (Fin.cast left.boundaryColumns_eq position.castSucc))
    ((PhysicalBanks.horizontalJunctions retained (coefficients :=
      coefficients) inputs outer trace blocks sourceFirst sourceLast
      junctionBudget junctionOwners junctionLater original values readback).get position))

local notation "items" =>
  Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.ReverseHorizontalChains.horizontalReverseItems
  retained (coefficients := coefficients) inputs outer trace blocks
  sourceFirst sourceLast budget owners later original values readback junctionBudget junctionOwners junctionLater

variable (axis : (ParentIndices.occurrenceAt
  prepared.occurrences outer).sourceVertical = false)
  (orientation : (ParentIndices.occurrenceAt
    prepared.occurrences outer).sourceForward = false)
  (boxEq : leftBox =
    (base.faces.regulars[(ParentIndices.occurrenceAt prepared.occurrences
      outer).sideOccurrence.position.val]'(ParentIndices.occurrenceAt prepared.occurrences
        outer).sideOccurrence.position.isLt).cell.box)

include axis orientation boxEq

section
open Purelib.Algebra
open Purelib.Curves
open Purelib.Geometry
open Purelib.Integration
open Purelib
open Purelib.Curves.Hyperelliptic
/-- The retained horizontal pieces and junctions form a complete descending source word and the corresponding reverse
parent word. -/
theorem horizontal_reverse_words :
  IndexedFragments.IndexedFragment.ReverseWord items ∧
  GroupedReverseOrder.IndexedFragment.ReverseParentWord items := by
  have endpoints :=
    ReverseMeshEndpoints.ParentBlockBank.horizontal_reverse_endpoints
    blocks axis orientation boxEq
  constructor
  · apply ReverseSideCertificates.indexedSideFragments_reverse_word
    · exact (PhysicalParameterReadback.horizontalPieces_first retained
        inputs outer trace blocks sourceFirst sourceLast
        budget owners later original values readback 0).trans endpoints.2.1
    · intro position
      exact ReverseSideJoins.horizontalPieces_reverse_join_junction
        retained inputs outer trace blocks sourceFirst sourceLast
        budget owners later original values readback position junctionBudget junctionOwners junctionLater
    · intro position
      exact (ReverseNextPieceJoins.horizontalJunctions_reverse_handoff
        retained inputs outer trace blocks sourceFirst sourceLast
        budget owners later original values readback position junctionBudget junctionOwners junctionLater axis
          orientation).2
    · exact (PhysicalParameterReadback.horizontalPieces_last retained
        inputs outer trace blocks sourceFirst sourceLast
        budget owners later original values readback (Fin.last left.boundaryColumns)).trans endpoints.2.2.2
  · apply SideCertificates.indexedSideFragments_reverseParentWord
    · intro position; rfl
    · exact endpoints.1
    · intro position
      exact (ReverseNextPieceJoins.horizontalJunctions_reverse_handoff
        retained inputs outer trace blocks sourceFirst sourceLast
        budget owners later original values readback position junctionBudget junctionOwners junctionLater axis
          orientation).1
    · exact endpoints.2.2.1

/-- Every maximal parent group has its complete descending source chain;
endpoint and junction certificates are derived from the physical bank. -/
theorem horizontal_reverse_source_chains :
    ∀ run ∈ (FragmentGrouping.IndexedGrouping.build items).runs,
      ReverseSourceChains.ReverseSourceChain run.fragments 1 0 := by
  apply IndexedFragments.IndexedGrouping.reverse_source_chains
    (FragmentGrouping.IndexedGrouping.build items)
    (ReverseHorizontalChains.horizontal_reverse_words retained inputs
      outer trace blocks sourceFirst sourceLast budget owners later original values readback
      junctionBudget junctionOwners junctionLater axis orientation boxEq).1
  apply ReverseSideCertificates.indexedSideFragments_decreasing
  · intro position
    exact ReverseSideJoins.horizontalPieces_decreasing retained inputs
      outer trace blocks sourceFirst sourceLast
      budget owners later original values readback position rfl
  · intro position
    exact ReverseSideJoins.horizontalJunctions_decreasing retained
      inputs outer trace blocks sourceFirst sourceLast
      original values readback position junctionBudget junctionOwners junctionLater

end

open Purelib.Algebra in
open Purelib.Curves in
open Purelib.Geometry in
open Purelib.Integration in
open Purelib in
open Purelib.Curves.Hyperelliptic in
/-- The groups exhaust the exact original parent list, in reverse physical order and with
its original multiplicity; no equality test on numerical payloads is used. -/
theorem horizontal_reverse_parent_entries :
    ((FragmentGrouping.IndexedGrouping.build items).runs.reverse.map
      (fun run =>
      ParentBlocks.cacheParent
        (ParentIndices.occurrenceAt prepared.occurrences outer)
        run.parent)) =
      (ParentIndices.occurrenceAt prepared.occurrences
        outer).compared.entered.cache.parents :=
  GroupedReverseOrder.IndexedGrouping.reverse_parent_entries
    (FragmentGrouping.IndexedGrouping.build items)
    (ReverseHorizontalChains.horizontal_reverse_words retained inputs
      outer trace blocks sourceFirst sourceLast budget owners later original values readback
      junctionBudget junctionOwners junctionLater axis orientation boxEq).2

omit axis orientation boxEq in
open Purelib.Algebra in
open Purelib.Curves in
open Purelib.Geometry in
open Purelib.Integration in
open Purelib in
open Purelib.Curves.Hyperelliptic in
/-- The same certified groups retain the entire physical side area,
including owner junctions and the cross-parent joining polygon. -/
theorem horizontal_reverse_grouped_area
    (sample : CenteredBilinearPath.Sample (fun vertex => Path.ConjugateIncrementComparison.conjugateFirst
      (⟨sumFin (fun row => coefficients row * values row (trace.vertices.indexed vertex)),
        FiniteSum.Fin.sumFin (fun row => coefficients row * values row (trace.vertices.indexed vertex))⟩ :
          Topology.Polygon.Stokes.PrimitivePoint))) :
    Path.PairedIncrementArea.area
      ((((FragmentGrouping.IndexedGrouping.build items).runs.map (fun
        run => run.fragments.map
        OwnedFragments.OwnedFragment.pair)).flatten).map
        Prod.fst).flatten =
      sample.centeredArea := by
  rw [(FragmentGrouping.IndexedGrouping.build items).pairs_eq]
  unfold ReverseHorizontalChains.horizontalReverseItems
  rw [GroupedSideReadback.indexedSideFragments_pairs]
  exact PhysicalPathReadback.pairedSideBlocks_area
    (fun vertex => Path.ConjugateIncrementComparison.conjugateFirst (⟨sumFin (fun row => coefficients row * values row
      vertex),
      FiniteSum.Fin.sumFin (fun row => coefficients row * values row vertex)⟩ : Topology.Polygon.Stokes.PrimitivePoint))
    (fun position => left.partition.x.intervals[(Fin.cast left.boundaryColumns_eq position).val]'
      (Fin.cast left.boundaryColumns_eq position).isLt)
    (fun position => blocks.get (Fin.cast left.boundaryColumns_eq position))
    (side.pieceVertices depth)
    (fun position => (PhysicalBanks.horizontalPieces retained inputs
      outer trace blocks sourceFirst sourceLast
      budget owners later original values readback).get position)
    (fun position => (PhysicalBanks.horizontalJunctions retained
      inputs outer trace blocks sourceFirst sourceLast
      junctionBudget junctionOwners junctionLater original values readback).get position)
    sample trace.vertices_eq

omit axis orientation boxEq in
open Purelib.Algebra in
open Purelib.Curves in
open Purelib.Geometry in
open Purelib.Integration in
open Purelib in
open Purelib.Curves.Hyperelliptic in
/-- The retained physical dyadic depth bounds every grouped reversed run,
including its stationary owner junctions, without reacquiring samples. -/
theorem horizontal_reverse_widths :
    ∀ run ∈ (FragmentGrouping.IndexedGrouping.build items).runs,
      PairedFragmentBlocks.maximum
        OwnedFragments.OwnedFragment.reverseSourceWidth run.fragments
        ≤ (1 / 2 : InverseRootPolynomial.Coordinate)^depth := open Data.Rat in by
  apply GroupedReverseWidths.IndexedGrouping.reverse_width_bound
    (FragmentGrouping.IndexedGrouping.build items)
    (Fraction.Order.Arithmetic.pow_nonneg_direct (by decide) depth)
  apply GroupedReverseWidths.indexedSideFragments_reverse_width
  · intro position
    exact ReverseBankWidths.horizontalPieces_reverseSourceWidth
      retained inputs outer trace blocks sourceFirst sourceLast
      budget owners later original values readback position
  · intro position
    exact (ReverseBankWidths.horizontalJunctions_reverseSourceWidth
      retained inputs outer trace blocks sourceFirst sourceLast
      junctionBudget junctionOwners junctionLater original values readback position).trans
      (Fraction.Order.Arithmetic.pow_nonneg_direct (by decide) depth)

omit axis orientation boxEq in
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.ParentBlocks.ParentBlock in
open Purelib.Algebra in
open Purelib.Curves in
open Purelib.Geometry in
open Purelib.Integration in
open Purelib in
open Purelib.Curves.Hyperelliptic in
/-- A geometric capacity may be fixed before any physical readings are acquired. -/
theorem horizontal_reverse_capacity :
    ∀ run ∈ (FragmentGrouping.IndexedGrouping.build items).runs,
      run.fragments.length ≤ 2 * left.boundaryColumns + 1 := by
  intro run member
  exact (GroupedCapacity.IndexedGrouping.run_length_bound
    (FragmentGrouping.IndexedGrouping.build items) run
    member).trans_eq
    (GroupedCapacity.indexedSideFragments_length _ _)

end Horizontal
end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.ReverseHorizontalChains
