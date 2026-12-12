module
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Differentials.Basic
import Purelib.Geometry.Rational.Box.Basic

import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.Primitives
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.RegularBounds
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalExteriorCollar
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalInnerInverse
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.IndexedSourceSplits
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.MatchedSourceFragments
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.MatchedSourceJunctions
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.PairedFragmentValues
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.PairedOwnerRequest
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.PairedSourceReferences
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SourceBlockParameters
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SurfaceOccurrences
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks
import Purelib.Integration.Path.NoisyPathArea
import Purelib.Integration.Polynomial.Rectangle.JoinedSampleBlocks
import Purelib.Curves.Hyperelliptic.Meshes.FramedPuncturedGrid
import Purelib.Curves.Hyperelliptic.Meshes.LiftedPuncturedGrid
import Purelib.Geometry.Rectangle.Partition.RectangularObservationMesh
import Purelib.Approximation.InverseRootPolynomial
import Purelib.Integration.InverseModel.RectangularInverseModels
import Purelib.Curves.Hyperelliptic.Paths.RectangularDyadicPairedTrace
import Purelib.Geometry.Rectangle.Partition.RectangularSegmentRefinement
import Purelib.Integration.Rectangular.RectangularSegmentSplitting
import Purelib.Integration.Readings.RectangularMatchedObservationSides
import Purelib.Curves.Hyperelliptic.Readings.RectangularPointReadings
import Purelib.Topology.Polygon.Stokes
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.JoinedFragmentComparison
import Mathlib.Algebra.Ring.Defs
import Purelib.Curves.Hyperelliptic.Branches.Cuts
import Purelib.Curves.Hyperelliptic.Branches.FramedBranchCellBank
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.PairedParentRequest
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Cut.PrimitiveBanks
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.PairedFragmentBlocks
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.PairedOwnedFragments
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.PairedPreparation
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.EnteredPaths
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.Entries
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.InverseModels
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.Periods
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.PrimitiveData
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.MeshEdgeContainment
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Field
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
import Purelib.Curves.Hyperelliptic.Integration.PreparedConstantModels
import Purelib.Curves.Hyperelliptic.Integration.PreparedParentSplitSelection
import Purelib.Curves.Hyperelliptic.Integration.PreparedParentSplitting
import Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore
import Purelib.Integration.Rectangular.RectangularAxisParameterRange
import Purelib.Integration.Rectangular.RectangularRefinementSigns
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces
import Purelib.Curves.Hyperelliptic.Meshes.RectangularFaceModels
import Purelib.Roots.OwnerTraceReadings
import Purelib.Curves.Hyperelliptic.Paths.PreparedPathDecomposition
import Purelib.Curves.Hyperelliptic.Paths.PreparedPathParentCaches
import Purelib.Curves.Hyperelliptic.Paths.RectangularMatchedSideTrace
import Purelib.Curves.Hyperelliptic.Paths.RectangularMatchedVerticalSideTrace
import Purelib.Curves.Hyperelliptic.Readings.PreparedPrimitiveSamples
import Purelib.Integration.Readings.RectangularObservationAssembly
import Purelib.Roots.Continuation.RootOwnerFrames
import Purelib.Roots.SquareRoot.Continuation.SquareRootContinuationChain

open Purelib.Integration.InverseModel
open Purelib.Integration.Readings

open Purelib.Integration.Rectangular

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian

open Purelib.Integration.Polynomial.Rectangle

public section

open Purelib.Curves
open Purelib.Geometry
open Purelib.Integration
open Purelib.Curves.Hyperelliptic
open Purelib

/-! Matched side constructors produce the value-certified cached samples
consumed by the joined comparison. Certification never rebuilds a sample. -/
namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.CertifiedSideFragments
open Purelib.Geometry.Rectangle.Partition

open Purelib.Curves.Hyperelliptic.Normalization

variable {genus : Nat} {curve : Basic.HyperellipticCurve genus} {branches :
  Branches.BranchIsolation.Data curve}
  {higher : 1 < curve.polynomial.natDegree} {base : Meshes.FramedPuncturedGrid curve branches higher}
  {lifted : Meshes.LiftedPuncturedGrid base} {differential other : Differentials.Basic.Differential genus}
  {collar : Charts.Reciprocal.ReciprocalExteriorCollar.Data curve} {cap :
    Charts.Reciprocal.ReciprocalInnerInverse.Data curve collar}
  {regular : Charts.Reciprocal.Disk.RegularBounds.Data cap} {domains :
    Face.DomainBanks.FaceDomainBank lifted.frames base.faces.regulars}
  {occurrence :
    SurfaceOccurrences.LiftedPuncturedGrid.ExteriorProgram.SurfaceOccurrence
    regular domains differential} {target : InverseRootPolynomial.Coordinate} {minimum stage fine index :
    Nat}
  {box otherBox : Rational.Box}
  {sample : Charts.Reciprocal.Cap.Primitives.Sample cap differential stage box}
  {otherSample : Charts.Reciprocal.Cap.Primitives.Sample cap other stage otherBox}
  {plan : PairedSourceReferences.PairedSourcePlan occurrence other target
    minimum}
  {evaluated : PairedSourceReferences.PairedSourcePlan.ParentEvaluation plan
    sample otherSample fine}
  {data : PairedFragmentValues.FirstData occurrence index} {otherData :
    PairedFragmentValues.SecondData occurrence other index}
  {lc lr rc rr depth : Nat} {lg : RectangularInverseModels.Geometry lc lr} {rg :
    RectangularInverseModels.Geometry rc rr}
  {leftCuts : RectangularSegmentSplitting.GridCuts lg} {rightCuts : RectangularSegmentSplitting.GridCuts rg}
    {leftBox rightBox : Rational.Box}
  {left : RectangularObservationMesh.ObservationMesh leftCuts leftBox} {right :
    RectangularObservationMesh.ObservationMesh rightCuts rightBox} {forward : Bool}

namespace SourceBlockParameters
section Horizontal
variable {leftRow : Fin left.partition.y.intervals.length} {rightRow : Fin right.partition.y.intervals.length}
  {height : InverseRootPolynomial.Coordinate} {side :
    RectangularMatchedObservationSides.ObservationMesh.MatchedHorizontalSide left right leftRow rightRow
    height}

/-- Certify the original horizontal piece sample against its supplied matched-side vertex values.

The retained source location, owner readings and cached sample pass through exact indexed readback. -/
@[expose] def certifiedHorizontalPiece (trace : side.Trace depth) (column : Fin (left.boundaryColumns + 1))
    (block : SourceBlockParameters evaluated false
      forward
      (left.partition.x.intervals[(Fin.cast left.boundaryColumns_eq column).val]'(Fin.cast left.boundaryColumns_eq
        column).isLt))
    (located : RectangularSegmentRefinement.Subinterval
      (IndexedSourceSplits.sourceSplit evaluated block.index).split
      block.parameters.range)
    (sourceFirst : occurrence.start.im = height) (sourceLast : occurrence.finish.im = height)
    {allowance : InverseRootPolynomial.Coordinate} (budget : Path.NoisyPathArea.LengthErrorBudget
      (Paths.RectangularDyadicPairedTrace.dyadicCount depth) allowance)
    (owners : PairedOwnerRequest.OwnerRequest occurrence other
      budget.tolerance) (later : owners.index ≤ index)
    (first : Readings.RectangularPointReadings.PointReadings data.anchors data.offsets (fun vertex => trace.point
      (trace.vertices.indexed vertex)))
    (second : Readings.RectangularPointReadings.PointReadings otherData.anchors otherData.offsets (fun vertex =>
      trace.point (trace.vertices.indexed vertex)))
    (leftValues rightValues : side.Vertex depth → InverseRootPolynomial.Gaussian)
    (leftEq : ∀ vertex, first.values vertex = leftValues (trace.vertices.indexed vertex))
    (rightEq : ∀ vertex, second.values vertex = rightValues (trace.vertices.indexed vertex)) :
    JoinedFragmentComparison.SampledFragment (evaluated := evaluated) (data
      := data) (otherData := otherData)
      (fun vertex => (⟨leftValues ((side.pieceVertices depth column).indexed vertex),
        rightValues ((side.pieceVertices depth column).indexed vertex)⟩ : Topology.Polygon.Stokes.PrimitivePoint)) :=
  let fragment :=
    MatchedSourceFragments.SourceBlockParameters.horizontalFragment trace
    (Fin.cast left.boundaryColumns_eq column) block located sourceFirst sourceLast budget owners later first second
  JoinedFragmentComparison.SampledFragment.ofIndexed (fun vertex =>
    (Fin.cast left.boundaryColumns_eq column, vertex))
    (fun vertex => (⟨leftValues vertex, rightValues vertex⟩ : Topology.Polygon.Stokes.PrimitivePoint))
    (JoinedFragmentComparison.SampledFragment.ofReadback fragment rfl _

        (MatchedSourceFragments.SourceBlockParameters.horizontalFragment_values
        trace (Fin.cast left.boundaryColumns_eq column) block located sourceFirst sourceLast budget owners later
        first second leftValues rightValues leftEq rightEq))

/-- Certify both original horizontal junction readings against the adjacent piece endpoint values.

The original cached junction sample is retained through exact readback. -/
@[expose] def certifiedHorizontalJunction (trace : side.Trace depth) (column : Fin left.boundaryColumns)
    (block : SourceBlockParameters evaluated false
      forward
      (left.partition.x.intervals[(Fin.cast
        left.boundaryColumns_eq column.castSucc).val]'(Fin.cast left.boundaryColumns_eq column.castSucc).isLt))
    (located : RectangularSegmentRefinement.Subinterval
      (IndexedSourceSplits.sourceSplit evaluated block.index).split
      block.parameters.range)
    (sourceFirst : occurrence.start.im = height) (sourceLast : occurrence.finish.im = height)
    {allowance : InverseRootPolynomial.Coordinate} (budget : Path.NoisyPathArea.LengthErrorBudget 1
      allowance)
    (owners : PairedOwnerRequest.OwnerRequest occurrence other
      budget.tolerance) (later : owners.index ≤ index)
    (first : Readings.RectangularPointReadings.PointReadings data.anchors data.offsets (fun vertex => trace.point
      (trace.vertices.indexed vertex)))
    (second : Readings.RectangularPointReadings.PointReadings otherData.anchors otherData.offsets (fun vertex =>
      trace.point (trace.vertices.indexed vertex)))
    (leftValues rightValues : side.Vertex depth → InverseRootPolynomial.Gaussian)
    (leftEq : ∀ vertex, first.values vertex = leftValues (trace.vertices.indexed vertex))
    (rightEq : ∀ vertex, second.values vertex = rightValues (trace.vertices.indexed vertex)) :
    JoinedFragmentComparison.SampledFragment (evaluated := evaluated) (data
      := data) (otherData := otherData)
      (JoinedSampleBlocks.JunctionValues (fun vertex => (⟨leftValues vertex, rightValues vertex⟩ :
        Topology.Polygon.Stokes.PrimitivePoint))
        (side.pieceVertices depth column.castSucc) (side.pieceVertices depth column.succ)) :=
  let fragment :=
    MatchedSourceJunctions.SourceBlockParameters.horizontalJunction trace
    column block located sourceFirst sourceLast budget owners later first second
  JoinedFragmentComparison.SampledFragment.ofReadback fragment rfl _ (by
    intro vertex
    have equal :=
      MatchedSourceJunctions.SourceBlockParameters.horizontalJunction_values
      trace column block located sourceFirst sourceLast budget owners later
      first second leftValues rightValues leftEq rightEq vertex
    refine equal.trans ?_
    by_cases zero : vertex.val = 0
    · dsimp only [JoinedSampleBlocks.JunctionValues]
      rewrite [ite_eq_left zero, ite_eq_left zero]
      rfl
    · dsimp only [JoinedSampleBlocks.JunctionValues]
      rewrite [ite_eq_right zero, ite_eq_right zero]
      rfl)

end Horizontal
section Vertical
variable {leftColumn : Fin left.partition.x.intervals.length} {rightColumn : Fin right.partition.x.intervals.length}
  {horizontal : InverseRootPolynomial.Coordinate} {side :
    RectangularMatchedObservationSides.ObservationMesh.MatchedVerticalSide left right leftColumn rightColumn
    horizontal}

/-- Certify the original vertical piece sample against its supplied matched-side vertex values.

The retained source location, owner readings and cached sample pass through exact indexed readback. -/
@[expose] def certifiedVerticalPiece (trace : side.Trace depth) (row : Fin (left.boundaryRows + 1))
    (block : SourceBlockParameters evaluated true
      forward
      (left.partition.y.intervals[(Fin.cast left.boundaryRows_eq row).val]'(Fin.cast left.boundaryRows_eq row).isLt))
    (located : RectangularSegmentRefinement.Subinterval
      (IndexedSourceSplits.sourceSplit evaluated block.index).split
      block.parameters.range)
    (sourceFirst : occurrence.start.re = horizontal) (sourceLast : occurrence.finish.re = horizontal)
    {allowance : InverseRootPolynomial.Coordinate} (budget : Path.NoisyPathArea.LengthErrorBudget
      (Paths.RectangularDyadicPairedTrace.dyadicCount depth) allowance)
    (owners : PairedOwnerRequest.OwnerRequest occurrence other
      budget.tolerance) (later : owners.index ≤ index)
    (first : Readings.RectangularPointReadings.PointReadings data.anchors data.offsets (fun vertex => trace.point
      (trace.vertices.indexed vertex)))
    (second : Readings.RectangularPointReadings.PointReadings otherData.anchors otherData.offsets (fun vertex =>
      trace.point (trace.vertices.indexed vertex)))
    (leftValues rightValues : side.Vertex depth → InverseRootPolynomial.Gaussian)
    (leftEq : ∀ vertex, first.values vertex = leftValues (trace.vertices.indexed vertex))
    (rightEq : ∀ vertex, second.values vertex = rightValues (trace.vertices.indexed vertex)) :
    JoinedFragmentComparison.SampledFragment (evaluated := evaluated) (data
      := data) (otherData := otherData)
      (fun vertex => (⟨leftValues ((side.pieceVertices depth row).indexed vertex),
        rightValues ((side.pieceVertices depth row).indexed vertex)⟩ : Topology.Polygon.Stokes.PrimitivePoint)) :=
  let fragment :=
    MatchedSourceFragments.SourceBlockParameters.verticalFragment trace
    (Fin.cast left.boundaryRows_eq row) block located sourceFirst sourceLast budget owners later first second
  JoinedFragmentComparison.SampledFragment.ofIndexed (fun vertex =>
    (Fin.cast left.boundaryRows_eq row, vertex))
    (fun vertex => (⟨leftValues vertex, rightValues vertex⟩ : Topology.Polygon.Stokes.PrimitivePoint))
    (JoinedFragmentComparison.SampledFragment.ofReadback fragment rfl _
      (MatchedSourceFragments.SourceBlockParameters.verticalFragment_values
        trace (Fin.cast left.boundaryRows_eq row) block located sourceFirst sourceLast budget owners later
        first second leftValues rightValues leftEq rightEq))

/-- Certify both original vertical junction readings against the adjacent piece endpoint values.

The original cached junction sample is retained through exact readback. -/
@[expose] def certifiedVerticalJunction (trace : side.Trace depth) (row : Fin left.boundaryRows)
    (block : SourceBlockParameters evaluated true
      forward
      (left.partition.y.intervals[(Fin.cast
        left.boundaryRows_eq row.castSucc).val]'(Fin.cast left.boundaryRows_eq row.castSucc).isLt))
    (located : RectangularSegmentRefinement.Subinterval
      (IndexedSourceSplits.sourceSplit evaluated block.index).split
      block.parameters.range)
    (sourceFirst : occurrence.start.re = horizontal) (sourceLast : occurrence.finish.re = horizontal)
    {allowance : InverseRootPolynomial.Coordinate} (budget : Path.NoisyPathArea.LengthErrorBudget 1
      allowance)
    (owners : PairedOwnerRequest.OwnerRequest occurrence other
      budget.tolerance) (later : owners.index ≤ index)
    (first : Readings.RectangularPointReadings.PointReadings data.anchors data.offsets (fun vertex => trace.point
      (trace.vertices.indexed vertex)))
    (second : Readings.RectangularPointReadings.PointReadings otherData.anchors otherData.offsets (fun vertex =>
      trace.point (trace.vertices.indexed vertex)))
    (leftValues rightValues : side.Vertex depth → InverseRootPolynomial.Gaussian)
    (leftEq : ∀ vertex, first.values vertex = leftValues (trace.vertices.indexed vertex))
    (rightEq : ∀ vertex, second.values vertex = rightValues (trace.vertices.indexed vertex)) :
    JoinedFragmentComparison.SampledFragment (evaluated := evaluated) (data
      := data) (otherData := otherData)
      (JoinedSampleBlocks.JunctionValues (fun vertex => (⟨leftValues vertex, rightValues vertex⟩ :
        Topology.Polygon.Stokes.PrimitivePoint))
        (side.pieceVertices depth row.castSucc) (side.pieceVertices depth row.succ)) :=
  let fragment :=
    MatchedSourceJunctions.SourceBlockParameters.verticalJunction trace row
    block located sourceFirst sourceLast budget owners later first second
  JoinedFragmentComparison.SampledFragment.ofReadback fragment rfl _ (by
    intro vertex
    have equal :=
      MatchedSourceJunctions.SourceBlockParameters.verticalJunction_values
      trace row block located sourceFirst sourceLast budget owners later
      first second leftValues rightValues leftEq rightEq vertex
    refine equal.trans ?_
    by_cases zero : vertex.val = 0
    · dsimp only [JoinedSampleBlocks.JunctionValues]
      rewrite [ite_eq_left zero, ite_eq_left zero]
      rfl
    · dsimp only [JoinedSampleBlocks.JunctionValues]
      rewrite [ite_eq_right zero, ite_eq_right zero]
      rfl)

end Vertical
end SourceBlockParameters
end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.CertifiedSideFragments
