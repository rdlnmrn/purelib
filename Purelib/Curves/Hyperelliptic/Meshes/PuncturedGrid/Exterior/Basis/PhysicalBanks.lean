module

import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Differentials.Basic
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonPrimitiveSamples
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.SourceLocations
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.RegularBounds
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalExteriorCollar
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalInnerInverse
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.FragmentQueries
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.OwnerRequest
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.ParentBlocks
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SurfaceOccurrences
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks
import Purelib.Integration.Path.ConjugateIncrementComparison
import Purelib.Integration.Path.NoisyPathArea
import Purelib.Integration.Polynomial.Rectangle.JoinedSampleBlocks
import Purelib.Curves.Hyperelliptic.Meshes.FramedPuncturedGrid
import Purelib.Curves.Hyperelliptic.Meshes.LiftedPuncturedGrid
import Purelib.Geometry.Rectangle.Partition.RectangularObservationMesh
import Purelib.Approximation.InverseRootPolynomial
import Purelib.Integration.InverseModel.RectangularInverseModels
import Purelib.Curves.Hyperelliptic.Paths.RectangularDyadicPairedTrace
import Purelib.Integration.Rectangular.RectangularSegmentSplitting
import Purelib.Integration.Readings.RectangularMatchedObservationSides
import Purelib.Topology.Polygon.Stokes
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.MatchedJunctions
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.JoinedFragments
import Batteries.Logic
import Init.Data.Fin.Basic
import Init.Prelude
import Purelib.Curves.Hyperelliptic.Branches.Cuts
import Purelib.Curves.Hyperelliptic.Branches.FramedBranchCellBank
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Cut.PrimitiveBanks
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.MatchedFragments
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.OwnedFragments
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.PairedPreparation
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
import Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore
import Purelib.Integration.Rectangular.RectangularRefinementSigns
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces
import Purelib.Curves.Hyperelliptic.Meshes.RectangularFaceModels
import Purelib.Roots.OwnerTraceReadings
import Purelib.Curves.Hyperelliptic.Paths.PreparedPathDecomposition
import Purelib.Curves.Hyperelliptic.Paths.RectangularMatchedSideTrace
import Purelib.Curves.Hyperelliptic.Paths.RectangularMatchedVerticalSideTrace
import Purelib.Curves.Hyperelliptic.Periods.PeriodMatrix
import Purelib.Curves.Hyperelliptic.Readings.PreparedPrimitiveSamples
import Purelib.Integration.Readings.RectangularObservationAssembly
import Purelib.Curves.Hyperelliptic.Readings.RectangularPointReadings
import Purelib.Roots.Continuation.RootOwnerFrames
import Purelib.Roots.SquareRoot.Continuation.SquareRootContinuationChain
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.CertifiedSideFragments
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.ParentIndices
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.PeriodPrograms
import Purelib.Data.Vector.Dependent
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.BlockInputs
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.ParentBank
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonParentPlans
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.NumericalSelection
import Purelib.Geometry.Rectangle.SourceIntervals

open Purelib.Integration.InverseModel

section

public section

/-! Certified cached piece and junction samples at their physical trace positions. -/
namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.ParentBlocks

open Purelib.Algebra
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonPrimitiveSamples
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.JoinedFragments
open Purelib.Integration.Path
open Purelib.Integration.Polynomial.Rectangle
open Purelib.LinearAlgebra.Gaussian.Energy
open Purelib.Curves.Hyperelliptic.Paths
open Purelib.Topology.Polygon
open Purelib.Topology.Polygon.Stokes

open Purelib.Integration.Readings.RectangularMatchedObservationSides.ObservationMesh (MatchedHorizontalSide)
open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Curves.Hyperelliptic.Differentials.Basic (Differential)
open Purelib.Approximation.InverseRootPolynomial (Coordinate Gaussian)
open Purelib.Curves.Hyperelliptic.Meshes (FramedPuncturedGrid LiftedPuncturedGrid)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks (FaceDomainBank)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SurfaceOccurrences.LiftedPuncturedGrid.ExteriorProgram
  (SurfaceOccurrence)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.PeriodPrograms (ExteriorProgram)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.ParentBlocks (ParentBlock cacheParent)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.OwnedFragments (OwnedFragment)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.OwnerRequest (OwnedReadings
  ownedValue)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.FragmentQueries (RowData)
open Purelib.Curves.Hyperelliptic.Normalization
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.SourceLocations (BasisSourceCovers)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonPrimitiveSamples.BasisSourceLocations
  (PrimitiveBank)
open Purelib.Integration.Path.ConjugateIncrementComparison (conjugateFirst)
open Purelib.Integration.Rectangular.RectangularAxisParameterRange (AxisParameterRange)
open Purelib.Geometry.Rectangle.SourceIntervals (axisCoordinate)
open Purelib.Integration.InverseModel.RectangularInverseModels (Geometry)
open Purelib.Integration.Rectangular.RectangularSegmentSplitting (GridCuts)
open Purelib.Geometry.Rectangle.Partition.RectangularObservationMesh (ObservationMesh)
open Purelib.Integration.Readings.RectangularMatchedObservationSides.ObservationMesh (MatchedHorizontalSide
  MatchedVerticalSide)
open Purelib.Geometry.Rectangle.Partition.RectangularPairedSegments (PairedSegmentPiece)
open Purelib.Integration.Rectangular.RectangularAxisParameterRange (AxisParameterRange)
open Purelib.Data.Rat.Fraction.Compatibility
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.JoinedFragments (SampledFragment)
variable {genus : Nat} {curve : HyperellipticCurve genus} {branches :
  Branches.BranchIsolation.Data curve}
  {higher : 1 < curve.polynomial.natDegree} {base : FramedPuncturedGrid curve branches higher}
  {lifted : LiftedPuncturedGrid base} {differential other :
    Differential genus}
  {collar : Charts.Reciprocal.ReciprocalExteriorCollar.Data curve} {cap :
    Charts.Reciprocal.ReciprocalInnerInverse.Data curve collar}
  {regular : Charts.Reciprocal.Disk.RegularBounds.Data cap} {domains :
    FaceDomainBank lifted.frames base.faces.regulars}
  {occurrence :
    SurfaceOccurrence
    regular domains differential}

open Purelib.Integration.Periods.CenteredBilinearPath (Sample)
open Purelib.Integration.Path.NoisyPathArea (LengthErrorBudget)
open Purelib.Curves.Hyperelliptic.Paths.RectangularDyadicPairedTrace (dyadicCount)
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr)
variable {lc lr rc rr depth : Nat} {lg : RectangularInverseModels.Geometry lc lr} {rg :
  RectangularInverseModels.Geometry rc rr}
  {leftCuts : GridCuts lg} {rightCuts :
    GridCuts rg} {leftBox rightBox :
    Geometry.Rational.Box}
  {left : ObservationMesh leftCuts leftBox} {right :
    ObservationMesh rightCuts rightBox}

attribute [local congr] FiniteSum.Fin.sumFin_congr
namespace ParentBlock
section Horizontal
variable {leftRow : Fin left.partition.y.intervals.length} {rightRow : Fin right.partition.y.intervals.length} {height :
  Coordinate}
  {side : MatchedHorizontalSide left right
    leftRow rightRow height}

/-- Attach the retained piece sample to its exact whole-side vertex positions. -/
@[expose] def certifiedHorizontalPiece (trace : side.Trace depth) (column : Fin (left.boundaryColumns + 1)) {forward :
  Bool}
    (block : ParentBlock occurrence false forward
      (left.partition.x.intervals[(Fin.cast left.boundaryColumns_eq column).val]'(Fin.cast left.boundaryColumns_eq
        column).isLt))
    {covers : BasisSourceCovers (ParentBlocks.cacheParent occurrence block.index)}
    {sourceIndex faceIndex : Nat}
    {originals : PrimitiveBank covers sourceIndex}
    {coefficients : GaussianVector genus} {data : RowData occurrence
      faceIndex}
    (sourceFirst : occurrence.start.im = height) (sourceLast : occurrence.finish.im = height)
    {allowance : Coordinate} (budget : LengthErrorBudget
      (RectangularDyadicPairedTrace.dyadicCount depth) allowance)
    (owners : OwnerRequest occurrence budget.tolerance) (later : owners.index ≤ faceIndex)
    (original : OwnedReadings data (fun vertex => trace.point (trace.vertices.indexed vertex)))
    (values : Fin genus → side.Vertex depth → Gaussian)
    (readback : ∀ basisRow vertex, (original basisRow).values vertex = values basisRow (trace.vertices.indexed vertex))
      :
    SampledFragment (originals := originals) (coefficients := coefficients) (data := data)
      (fun vertex => ((fun vertex => ConjugateIncrementComparison.conjugateFirst (⟨sumFin (fun basisRow => coefficients
        basisRow * values basisRow vertex),
        FiniteSum.Fin.sumFin (fun basisRow => coefficients basisRow * values basisRow vertex)⟩ :
          PrimitivePoint))) ((side.pieceVertices depth column).indexed vertex)) := by
  let fragment := block.horizontalFragment (originals := originals) (coefficients := coefficients)
    trace (Fin.cast left.boundaryColumns_eq column) sourceFirst sourceLast budget owners later original
  apply SampledFragment.ofIndexed (fun vertex => (Fin.cast left.boundaryColumns_eq column, vertex)) (fun vertex =>
    ConjugateIncrementComparison.conjugateFirst (⟨sumFin (fun basisRow => coefficients basisRow * values basisRow
    vertex),
        FiniteSum.Fin.sumFin (fun basisRow => coefficients basisRow * values basisRow vertex)⟩ : PrimitivePoint))
  apply SampledFragment.ofReadback fragment rfl
  intro vertex
  have equal := block.horizontalFragment_values (originals := originals) (coefficients := coefficients)
    trace (Fin.cast left.boundaryColumns_eq column) sourceFirst sourceLast budget owners later original values readback
      vertex
  exact congrArg ConjugateIncrementComparison.conjugateFirst (congrArg₂ PrimitivePoint.mk equal equal)

/-- Attach the retained junction sample to its exact whole-side vertex positions. -/
@[expose] def certifiedHorizontalJunction (trace : side.Trace depth) (column : Fin left.boundaryColumns) {forward :
  Bool}
    (block : ParentBlock occurrence false forward
      (left.partition.x.intervals[(Fin.cast left.boundaryColumns_eq column.castSucc).val]'(Fin.cast
        left.boundaryColumns_eq column.castSucc).isLt))
    {covers : BasisSourceCovers (ParentBlocks.cacheParent occurrence block.index)}
    {sourceIndex faceIndex : Nat}
    {originals : PrimitiveBank covers sourceIndex}
    {coefficients : GaussianVector genus} {data : RowData occurrence
      faceIndex}
    (sourceFirst : occurrence.start.im = height) (sourceLast : occurrence.finish.im = height)
    {allowance : Coordinate} (budget : LengthErrorBudget (1) allowance)
    (owners : OwnerRequest occurrence budget.tolerance) (later : owners.index ≤ faceIndex)
    (original : OwnedReadings data (fun vertex => trace.point (trace.vertices.indexed vertex)))
    (values : Fin genus → side.Vertex depth → Gaussian)
    (readback : ∀ basisRow vertex, (original basisRow).values vertex = values basisRow (trace.vertices.indexed vertex))
      :
    SampledFragment (originals := originals) (coefficients := coefficients) (data := data)
      (JoinedSampleBlocks.JunctionValues (fun vertex => ConjugateIncrementComparison.conjugateFirst (⟨sumFin (fun
        basisRow => coefficients basisRow * values basisRow vertex),
        FiniteSum.Fin.sumFin (fun basisRow => coefficients basisRow * values basisRow vertex)⟩ : PrimitivePoint))
      (side.pieceVertices depth column.castSucc) (side.pieceVertices depth column.succ)) := by
  let fragment := block.horizontalJunction (originals := originals) (coefficients := coefficients)
    trace column sourceFirst sourceLast budget owners later original
  apply SampledFragment.ofReadback fragment rfl
  intro vertex
  have equal := block.horizontalJunction_values (originals := originals) (coefficients := coefficients)
    trace column sourceFirst sourceLast budget owners later original values readback vertex
  have point := congrArg ConjugateIncrementComparison.conjugateFirst (congrArg₂ PrimitivePoint.mk equal equal)
  refine point.trans ?_
  by_cases zero : vertex.val = 0
  · simp only [JoinedSampleBlocks.JunctionValues, ite_eq_left zero, -eq_self, -iff_self]
    rfl
  · simp only [JoinedSampleBlocks.JunctionValues, ite_eq_right zero, -eq_self, -iff_self]
    rfl

end Horizontal
section Vertical
variable {leftColumn : Fin left.partition.x.intervals.length} {rightColumn : Fin right.partition.x.intervals.length}
  {width : Coordinate}
  {side : MatchedVerticalSide left right
    leftColumn rightColumn width}

/-- Attach the retained piece sample to its exact whole-side vertex positions. -/
@[expose] def certifiedVerticalPiece (trace : side.Trace depth) (row : Fin (left.boundaryRows + 1)) {forward : Bool}
    (block : ParentBlock occurrence true forward
      (left.partition.y.intervals[(Fin.cast left.boundaryRows_eq row).val]'(Fin.cast left.boundaryRows_eq row).isLt))
    {covers : BasisSourceCovers (ParentBlocks.cacheParent occurrence block.index)}
    {sourceIndex faceIndex : Nat}
    {originals : PrimitiveBank covers sourceIndex}
    {coefficients : GaussianVector genus} {data : RowData occurrence
      faceIndex}
    (sourceFirst : occurrence.start.re = width) (sourceLast : occurrence.finish.re = width)
    {allowance : Coordinate} (budget : LengthErrorBudget
      (RectangularDyadicPairedTrace.dyadicCount depth) allowance)
    (owners : OwnerRequest occurrence budget.tolerance) (later : owners.index ≤ faceIndex)
    (original : OwnedReadings data (fun vertex => trace.point (trace.vertices.indexed vertex)))
    (values : Fin genus → side.Vertex depth → Gaussian)
    (readback : ∀ basisRow vertex, (original basisRow).values vertex = values basisRow (trace.vertices.indexed vertex))
      :
    SampledFragment (originals := originals) (coefficients := coefficients) (data := data)
      (fun vertex => ((fun vertex => ConjugateIncrementComparison.conjugateFirst (⟨sumFin (fun basisRow => coefficients
        basisRow * values basisRow vertex),
        FiniteSum.Fin.sumFin (fun basisRow => coefficients basisRow * values basisRow vertex)⟩ :
          PrimitivePoint))) ((side.pieceVertices depth row).indexed vertex)) := by
  let fragment := block.verticalFragment (originals := originals) (coefficients := coefficients)
    trace (Fin.cast left.boundaryRows_eq row) sourceFirst sourceLast budget owners later original
  apply SampledFragment.ofIndexed (fun vertex => (Fin.cast left.boundaryRows_eq row, vertex)) (fun vertex =>
    ConjugateIncrementComparison.conjugateFirst (⟨sumFin (fun basisRow => coefficients basisRow * values basisRow
    vertex),
        FiniteSum.Fin.sumFin (fun basisRow => coefficients basisRow * values basisRow vertex)⟩ : PrimitivePoint))
  apply SampledFragment.ofReadback fragment rfl
  intro vertex
  have equal := block.verticalFragment_values (originals := originals) (coefficients := coefficients)
    trace (Fin.cast left.boundaryRows_eq row) sourceFirst sourceLast budget owners later original values readback vertex
  exact congrArg ConjugateIncrementComparison.conjugateFirst (congrArg₂ PrimitivePoint.mk equal equal)

/-- Attach the retained junction sample to its exact whole-side vertex positions. -/
@[expose] def certifiedVerticalJunction (trace : side.Trace depth) (row : Fin left.boundaryRows) {forward : Bool}
    (block : ParentBlock occurrence true forward
      (left.partition.y.intervals[(Fin.cast left.boundaryRows_eq row.castSucc).val]'(Fin.cast left.boundaryRows_eq
        row.castSucc).isLt))
    {covers : BasisSourceCovers (ParentBlocks.cacheParent occurrence block.index)}
    {sourceIndex faceIndex : Nat}
    {originals : PrimitiveBank covers sourceIndex}
    {coefficients : GaussianVector genus} {data : RowData occurrence
      faceIndex}
    (sourceFirst : occurrence.start.re = width) (sourceLast : occurrence.finish.re = width)
    {allowance : Coordinate} (budget : LengthErrorBudget (1) allowance)
    (owners : OwnerRequest occurrence budget.tolerance) (later : owners.index ≤ faceIndex)
    (original : OwnedReadings data (fun vertex => trace.point (trace.vertices.indexed vertex)))
    (values : Fin genus → side.Vertex depth → Gaussian)
    (readback : ∀ basisRow vertex, (original basisRow).values vertex = values basisRow (trace.vertices.indexed vertex))
      :
    SampledFragment (originals := originals) (coefficients := coefficients) (data := data)
      (JoinedSampleBlocks.JunctionValues (fun vertex => ConjugateIncrementComparison.conjugateFirst (⟨sumFin (fun
        basisRow => coefficients basisRow * values basisRow vertex),
        FiniteSum.Fin.sumFin (fun basisRow => coefficients basisRow * values basisRow vertex)⟩ : PrimitivePoint))
      (side.pieceVertices depth row.castSucc) (side.pieceVertices depth row.succ)) := by
  let fragment := block.verticalJunction (originals := originals) (coefficients := coefficients)
    trace row sourceFirst sourceLast budget owners later original
  apply SampledFragment.ofReadback fragment rfl
  intro vertex
  have equal := block.verticalJunction_values (originals := originals) (coefficients := coefficients)
    trace row sourceFirst sourceLast budget owners later original values readback vertex
  have point := congrArg ConjugateIncrementComparison.conjugateFirst (congrArg₂ PrimitivePoint.mk equal equal)
  refine point.trans ?_
  by_cases zero : vertex.val = 0
  · simp only [JoinedSampleBlocks.JunctionValues, ite_eq_left zero, -eq_self, -iff_self]
    rfl
  · simp only [JoinedSampleBlocks.JunctionValues, ite_eq_right zero, -eq_self, -iff_self]
    rfl

end Vertical
end ParentBlock
end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.ParentBlocks

end

section

public section

/-! Assemble side sample banks on the retained component numerical owners. -/
namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.PhysicalBanks

open Purelib
open Purelib.Algebra
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis
open Purelib.Data.Vector
open Purelib.Geometry.Rectangle.Partition
open Purelib.Integration.Path
open Purelib.Integration.Polynomial.Rectangle
open Purelib.LinearAlgebra.Gaussian.Energy
open Purelib.Curves.Hyperelliptic.Paths
open Purelib.Topology.Polygon

open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Curves.Hyperelliptic.Differentials.Basic (Differential)
open Purelib.Curves.Hyperelliptic.Meshes (FramedPuncturedGrid LiftedPuncturedGrid)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks (FaceDomainBank)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SurfaceOccurrences.LiftedPuncturedGrid.ExteriorProgram
  (SurfacePreparation SurfaceOccurrence)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.PeriodPrograms (ExteriorProgram)
open Purelib.Curves.Hyperelliptic.Normalization
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.Preparation (CommonBasisPreparation)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.ParentIndices (blockIndex blockIndex_read
  occurrenceAt)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.ParentBlocks (ParentBlock cacheParent)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.NumericalSelection (SelectedInput)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonParentPlans (NumericalBank)
open Purelib.Approximation.InverseRootPolynomial (Coordinate Gaussian)
open Purelib.Integration.Readings.RectangularMatchedObservationSides.ObservationMesh (MatchedHorizontalSide
  MatchedVerticalSide)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.BlockInputs (blockInput)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.ParentBank (ParentBlockBank)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.JoinedFragments (SampledFragment)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.FragmentQueries (RowData)
open _root_.Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.OwnerRequest (OwnedReadings)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.ParentBlocks.ParentBlock
open Purelib.Integration.InverseModel.RectangularInverseModels (Geometry)
open Purelib.Integration.Rectangular.RectangularSegmentSplitting (GridCuts)
open Purelib.Geometry.Rectangle.Partition.RectangularObservationMesh (ObservationMesh)
variable {genus : Nat} {curve : HyperellipticCurve genus} {branches :
  Branches.BranchIsolation.Data curve}
  {higher : 1 < curve.polynomial.natDegree} {base : FramedPuncturedGrid curve branches higher}
  {lifted : LiftedPuncturedGrid base} {differential :
    Differential genus}
  {collar : Charts.Reciprocal.ReciprocalExteriorCollar.Data curve} {cap :
    Charts.Reciprocal.ReciprocalInnerInverse.Data curve collar}
  {regular : Charts.Reciprocal.Disk.RegularBounds.Data cap} {domains :
    FaceDomainBank lifted.frames base.faces.regulars}
  {program : ExteriorProgram lifted
    differential} {prepared :
    SurfacePreparation
    regular domains program}

open Purelib.Approximation.InverseRootPolynomial (Coordinate Gaussian)
open Purelib.Topology.Polygon.Stokes (PrimitivePoint)

open Purelib.Integration.Path.NoisyPathArea (LengthErrorBudget)
open Purelib.Integration.Path.ConjugateIncrementComparison (conjugateFirst)
open Purelib.Algebra.FiniteSum.Fin (sumFin)

open Purelib.Curves.Hyperelliptic.Paths.RectangularDyadicPairedTrace (dyadicCount)

/-- A physical sample retains the numerical original selected from the component's common bank at its exact geometric
parent index. -/
@[expose] def BlockSample (retained : CommonBasisPreparation prepared) {index : Nat} (inputs :
  retained.Inputs index)
    (outer : Fin prepared.occurrences.length) {vertical forward : Bool} {physical : PreparedAxisPartitions.Interval}
    (block : ParentBlock (ParentIndices.occurrenceAt prepared.occurrences outer) vertical forward physical)
    {faceIndex : Nat} (data : RowData (ParentIndices.occurrenceAt prepared.occurrences outer) faceIndex)
    (coefficients : GaussianVector genus) {vertices : Nat}
    (values : Fin (vertices + 1) → PrimitivePoint) :=
  SampledFragment (originals := (BlockInputs.blockInput retained inputs outer
    block).numerical.originals)
    (coefficients := coefficients) (data := data) values

variable (retained : CommonBasisPreparation
  prepared) {index : Nat} (inputs : retained.Inputs index)
  (outer : Fin prepared.occurrences.length)
  {lc lr rc rr depth faceIndex : Nat} {lg : Geometry lc lr} {rg :
    Geometry rc rr}
  {leftCuts : GridCuts lg} {rightCuts :
    GridCuts rg} {leftBox rightBox :
    Geometry.Rational.Box}
  {left : ObservationMesh leftCuts leftBox} {right :
    ObservationMesh rightCuts rightBox}
  {data : RowData
    (ParentIndices.occurrenceAt prepared.occurrences
    outer) faceIndex}
  {coefficients : GaussianVector genus}

section Horizontal
variable {leftRow : Fin left.partition.y.intervals.length} {rightRow : Fin right.partition.y.intervals.length} {height :
  Coordinate}
  {side : MatchedHorizontalSide left right
    leftRow rightRow height}
  (trace : side.Trace depth) {forward : Bool}
  (blocks : ParentBlockBank
    (ParentIndices.occurrenceAt prepared.occurrences
    outer) left false forward)
  (sourceFirst : (ParentIndices.occurrenceAt
    prepared.occurrences outer).start.im = height)
  (sourceLast : (ParentIndices.occurrenceAt
    prepared.occurrences outer).finish.im = height)

/-- Build all horizontal piece samples using the retained component inputs. -/
@[expose] def horizontalPieces {allowance : Coordinate} (budget : LengthErrorBudget
  (RectangularDyadicPairedTrace.dyadicCount depth) allowance)
    (owners : OwnerRequest (ParentIndices.occurrenceAt prepared.occurrences outer) budget.tolerance)
    (later : owners.index ≤ faceIndex)
    (original : OwnedReadings data (fun vertex => trace.point (trace.vertices.indexed vertex)))
    (values : Fin genus → side.Vertex depth → Gaussian)
    (readback : ∀ basisRow vertex, (original basisRow).values vertex = values basisRow (trace.vertices.indexed vertex))
      :
    DependentVector (fun column : Fin (left.boundaryColumns + 1) =>
      BlockSample retained inputs outer
        (blocks.get (Fin.cast left.boundaryColumns_eq column)) data coefficients
        (fun vertex => ((fun vertex => ConjugateIncrementComparison.conjugateFirst (⟨sumFin (fun basisRow =>
          coefficients basisRow * values basisRow vertex),
        FiniteSum.Fin.sumFin (fun basisRow => coefficients basisRow * values basisRow vertex)⟩ :
          PrimitivePoint))) ((side.pieceVertices depth column).indexed vertex))) :=
  DependentVector.ofFn (fun column =>
    (blocks.get (Fin.cast left.boundaryColumns_eq column)).certifiedHorizontalPiece
      (originals := (BlockInputs.blockInput retained inputs outer (blocks.get (Fin.cast left.boundaryColumns_eq
        column))).numerical.originals)
      (coefficients := coefficients) trace column sourceFirst sourceLast budget owners later original values readback)

/-- Build all horizontal junction samples using the retained component inputs. -/
@[expose] def horizontalJunctions {allowance : Coordinate} (budget :
  LengthErrorBudget (1) allowance)
    (owners : OwnerRequest (ParentIndices.occurrenceAt prepared.occurrences outer) budget.tolerance)
    (later : owners.index ≤ faceIndex)
    (original : OwnedReadings data (fun vertex => trace.point (trace.vertices.indexed vertex)))
    (values : Fin genus → side.Vertex depth → Gaussian)
    (readback : ∀ basisRow vertex, (original basisRow).values vertex = values basisRow (trace.vertices.indexed vertex))
      :
    DependentVector (fun column : Fin left.boundaryColumns =>
      BlockSample retained inputs outer
        (blocks.get (Fin.cast left.boundaryColumns_eq column.castSucc)) data coefficients
        (JoinedSampleBlocks.JunctionValues (fun vertex => ConjugateIncrementComparison.conjugateFirst (⟨sumFin (fun
          basisRow => coefficients basisRow * values basisRow vertex),
        FiniteSum.Fin.sumFin (fun basisRow => coefficients basisRow * values basisRow vertex)⟩ : PrimitivePoint))
      (side.pieceVertices depth column.castSucc) (side.pieceVertices depth column.succ))) :=
  DependentVector.ofFn (fun column =>
    (blocks.get (Fin.cast left.boundaryColumns_eq column.castSucc)).certifiedHorizontalJunction
      (originals := (BlockInputs.blockInput retained inputs outer (blocks.get (Fin.cast left.boundaryColumns_eq
        column.castSucc))).numerical.originals)
      (coefficients := coefficients) trace column sourceFirst sourceLast budget owners later original values readback)

end Horizontal
section Vertical
variable {leftColumn : Fin left.partition.x.intervals.length} {rightColumn : Fin right.partition.x.intervals.length}
  {width : Coordinate}
  {side : MatchedVerticalSide left right
    leftColumn rightColumn width}
  (trace : side.Trace depth) {forward : Bool}
  (blocks : ParentBlockBank
    (ParentIndices.occurrenceAt prepared.occurrences
    outer) left true forward)
  (sourceFirst : (ParentIndices.occurrenceAt
    prepared.occurrences outer).start.re = width)
  (sourceLast : (ParentIndices.occurrenceAt
    prepared.occurrences outer).finish.re = width)

/-- Build all vertical piece samples using the retained component inputs. -/
@[expose] def verticalPieces {allowance : Coordinate} (budget : LengthErrorBudget
  (RectangularDyadicPairedTrace.dyadicCount depth) allowance)
    (owners : OwnerRequest (ParentIndices.occurrenceAt prepared.occurrences outer) budget.tolerance)
    (later : owners.index ≤ faceIndex)
    (original : OwnedReadings data (fun vertex => trace.point (trace.vertices.indexed vertex)))
    (values : Fin genus → side.Vertex depth → Gaussian)
    (readback : ∀ basisRow vertex, (original basisRow).values vertex = values basisRow (trace.vertices.indexed vertex))
      :
    DependentVector (fun row : Fin (left.boundaryRows + 1) =>
      BlockSample retained inputs outer
        (blocks.get (Fin.cast left.boundaryRows_eq row)) data coefficients
        (fun vertex => ((fun vertex => ConjugateIncrementComparison.conjugateFirst (⟨sumFin (fun basisRow =>
          coefficients basisRow * values basisRow vertex),
        FiniteSum.Fin.sumFin (fun basisRow => coefficients basisRow * values basisRow vertex)⟩ :
          PrimitivePoint))) ((side.pieceVertices depth row).indexed vertex))) :=
  DependentVector.ofFn (fun row =>
    (blocks.get (Fin.cast left.boundaryRows_eq row)).certifiedVerticalPiece
      (originals := (BlockInputs.blockInput retained inputs outer (blocks.get (Fin.cast left.boundaryRows_eq
        row))).numerical.originals)
      (coefficients := coefficients) trace row sourceFirst sourceLast budget owners later original values readback)

/-- Build all vertical junction samples using the retained component inputs. -/
@[expose] def verticalJunctions {allowance : Coordinate} (budget : LengthErrorBudget
  (1) allowance)
    (owners : OwnerRequest (ParentIndices.occurrenceAt prepared.occurrences outer) budget.tolerance)
    (later : owners.index ≤ faceIndex)
    (original : OwnedReadings data (fun vertex => trace.point (trace.vertices.indexed vertex)))
    (values : Fin genus → side.Vertex depth → Gaussian)
    (readback : ∀ basisRow vertex, (original basisRow).values vertex = values basisRow (trace.vertices.indexed vertex))
      :
    DependentVector (fun row : Fin left.boundaryRows =>
      BlockSample retained inputs outer
        (blocks.get (Fin.cast left.boundaryRows_eq row.castSucc)) data coefficients
        (JoinedSampleBlocks.JunctionValues (fun vertex => ConjugateIncrementComparison.conjugateFirst (⟨sumFin (fun
          basisRow => coefficients basisRow * values basisRow vertex),
        FiniteSum.Fin.sumFin (fun basisRow => coefficients basisRow * values basisRow vertex)⟩ : PrimitivePoint))
      (side.pieceVertices depth row.castSucc) (side.pieceVertices depth row.succ))) :=
  DependentVector.ofFn (fun row =>
    (blocks.get (Fin.cast left.boundaryRows_eq row.castSucc)).certifiedVerticalJunction
      (originals := (BlockInputs.blockInput retained inputs outer (blocks.get (Fin.cast left.boundaryRows_eq
        row.castSucc))).numerical.originals)
      (coefficients := coefficients) trace row sourceFirst sourceLast budget owners later original values readback)

end Vertical
end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.PhysicalBanks

end
