module
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Differentials.Basic
import Purelib.Data.Vector.Basic
import Purelib.Geometry.Rational.Box.Basic

import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonPrimitiveReadback
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonPrimitiveSamples
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.SourceLocations
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.RegularBounds
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalExteriorCollar
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalInnerInverse
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.FragmentQueries
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.OwnedFragments
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.OwnerRequest
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.ParentBlocks
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.PhysicalFragments
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SurfaceOccurrences
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks
import Purelib.Integration.Path.ConjugateIncrementComparison
import Purelib.Integration.Path.Dyadic.DyadicTrace
import Purelib.Integration.Path.NoisyPathArea
import Purelib.Integration.Path.TraceLengths
import Purelib.Curves.Hyperelliptic.Integration.RectangularPairedPointBanks
import Purelib.Curves.Hyperelliptic.Meshes.FramedPuncturedGrid
import Purelib.Curves.Hyperelliptic.Meshes.LiftedPuncturedGrid
import Purelib.Geometry.Rectangle.Partition.RectangularObservationMesh
import Purelib.Approximation.InverseRootPolynomial
import Purelib.Integration.InverseModel.RectangularInverseModels
import Purelib.Curves.Hyperelliptic.Paths.RectangularDyadicPairedTrace
import Purelib.Geometry.Rectangle.Partition.RectangularPairedSegments
import Purelib.Integration.Rectangular.RectangularSegmentSplitting
import Purelib.Curves.Hyperelliptic.Paths.RectangularTraceParameterReadings
import Purelib.Integration.Periods.CenteredBilinearPath
import Purelib.Integration.Readings.RectangularMatchedObservationSides
import Purelib.Topology.Polygon.Stokes
public import Purelib.Curves.Hyperelliptic.Paths.RectangularTraceIncrementBlocks
import Purelib.Curves.Hyperelliptic.Readings.RectangularSideReadingReadback
import Init.Data.Fin.Basic
import Purelib.Curves.Hyperelliptic.Branches.Cuts
import Purelib.Curves.Hyperelliptic.Branches.FramedBranchCellBank
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Cut.PrimitiveBanks
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.ParentJunctions
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.PairedPreparation
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SourceBlockParameters
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.EnteredPaths
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.Entries
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.InverseModels
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.Periods
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.PrimitiveData
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.MeshEdgeContainment
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Vector.Dependent
import Purelib.Geometry.Rational.Box.Sample
import Purelib.Geometry.Rectangle.Partition.PreparedAxisPartitions
import Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions
import Purelib.Geometry.Rectangle.Partition.PreparedRectangleCuts
import Purelib.Geometry.Rectangle.SourceIntervals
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
import Purelib.Curves.Hyperelliptic.Periods.PeriodMatrix
import Purelib.Curves.Hyperelliptic.Readings.PreparedPrimitiveSamples
import Purelib.Integration.Readings.RectangularObservationAssembly
import Purelib.Curves.Hyperelliptic.Readings.RectangularPointReadings
import Purelib.Roots.Continuation.RootOwnerFrames
import Purelib.Roots.SquareRoot.Continuation.SquareRootContinuationChain

open Purelib.Integration.InverseModel

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian

open Purelib

open Purelib.Algebra

open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonPrimitiveReadback.BasisSourceLocations

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.OwnedFragments

open Purelib.Integration.Path

open Purelib.Integration.Path.Dyadic

open Purelib.Integration.Path.TraceLengths

open Purelib.Curves.Hyperelliptic.Integration

open Purelib.Curves.Hyperelliptic.Paths

open Purelib.Curves.Hyperelliptic.Paths.RectangularTraceIncrementBlocks.MatchedHorizontalSide

open Purelib.Curves.Hyperelliptic.Paths.RectangularTraceIncrementBlocks.MatchedVerticalSide

open Purelib.Curves.Hyperelliptic.Periods

open Purelib.Integration.Readings.RectangularMatchedObservationSides.ObservationMesh.MatchedHorizontalSide

open Purelib.Integration.Readings.RectangularMatchedObservationSides.ObservationMesh.MatchedVerticalSide

@[expose] public section

/-! Build common-basis fragments from retained matched-side pieces and readings. -/
namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.ParentBlocks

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

open Purelib.Topology.Polygon.Stokes (PrimitivePoint)
open Purelib.Integration.Periods.CenteredBilinearPath (Sample)
open Purelib.Integration.Path.NoisyPathArea (LengthErrorBudget)
open Purelib.Integration.Path.ConjugateIncrementComparison (conjugateFirst)
open Purelib.Curves.Hyperelliptic.Paths.RectangularDyadicPairedTrace (dyadicCount)
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr)
variable {lc lr rc rr depth : Nat} {lg : RectangularInverseModels.Geometry lc lr} {rg :
  RectangularInverseModels.Geometry rc rr}
  {leftCuts : GridCuts lg} {rightCuts :
    GridCuts rg} {leftBox rightBox :
    Geometry.Rational.Box}
  {left : ObservationMesh leftCuts leftBox} {right :
    ObservationMesh rightCuts rightBox}

/-- Every original dyadic trace step is nondecreasing in its retained parameter. -/
private theorem dyadic_ordered (piece : PairedSegmentPiece lg rg) (depth : Nat)
    (edge : Fin (RectangularDyadicPairedTrace.dyadicCount depth)) :
    (RectangularDyadicPairedTrace.dyadic piece depth).parameters edge.castSucc ≤
      (RectangularDyadicPairedTrace.dyadic piece depth).parameters edge.succ := by
  dsimp only [RectangularDyadicPairedTrace.dyadic, RectangularPairedPointBanks.Trace.build]
  rw [Data.Vector.Basic.vectorOfFn_apply, Data.Vector.Basic.vectorOfFn_apply]
  exact Dyadic.forward_indexed id 0
    (DyadicTrace.tail depth 0 1)
    (Dyadic.tail_forward depth (by decide)) edge

namespace ParentBlock
section Horizontal
variable {leftRow : Fin left.partition.y.intervals.length} {rightRow : Fin right.partition.y.intervals.length} {height :
  InverseRootPolynomial.Coordinate}
  {side : MatchedHorizontalSide left right
    leftRow rightRow height}
  (trace : side.Trace depth) (column : Fin left.partition.x.intervals.length) {forward : Bool}
  (block : ParentBlock occurrence false
    forward (left.partition.x.intervals[column.val]'column.isLt))

/-- Transport the original cached horizontal piece trace to its selected retained source parent and endpoint parameters.
-/
def horizontalParameters (sourceFirst : occurrence.start.im = height) (sourceLast : occurrence.finish.im = height) :
    RectangularTraceParameterReadings.ParentParameters (trace.segments.get column) (ParentBlocks.cacheParent occurrence
      block.index)
      block.firstParameter block.lastParameter :=
  block.traceParameters height sourceFirst sourceLast (trace.segments.get column)
    (by rw [side.first_eq]; rfl) (by rw [side.last_eq]; rfl)
    (by rw [side.first_eq]; rfl) (by rw [side.last_eq]; rfl)

variable {covers : BasisSourceCovers
  (ParentBlocks.cacheParent occurrence block.index)}
  {sourceIndex faceIndex : Nat}
  {originals :
    Charts.Reciprocal.Disk.Basis.CommonPrimitiveSamples.BasisSourceLocations.PrimitiveBank
    covers sourceIndex}
  {coefficients : LinearAlgebra.Gaussian.Energy.GaussianVector genus} {data :
    RowData occurrence faceIndex}
  (sourceFirst : occurrence.start.im = height) (sourceLast : occurrence.finish.im = height)
  {allowance : InverseRootPolynomial.Coordinate} (budget :
    LengthErrorBudget
    (RectangularDyadicPairedTrace.dyadicCount depth) allowance)
  (owners : OwnerRequest occurrence
    budget.tolerance) (later : owners.index ≤ faceIndex)
  (original : OwnedReadings data (fun
    vertex => trace.point (trace.vertices.indexed vertex)))

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.OwnerRequest
  Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.ParentBlocks in
/-- Extract the cached rows for this physical piece and retain its selected parent. -/
def horizontalFragment : OwnedFragment (originals := originals) (coefficients := coefficients) data :=
  let readings := fun basisRow => Trace.pieceReadings trace (Fin.cast left.boundaryColumns_eq.symm column) (original
    basisRow)
  let transport := block.horizontalParameters trace column sourceFirst sourceLast
  let owned := Sample.build (fun vertex => ConjugateIncrementComparison.conjugateFirst
    (⟨ownedValue readings coefficients vertex, ownedValue readings coefficients vertex⟩ :
      PrimitivePoint))
  let source := Sample.build (fun vertex => ConjugateIncrementComparison.conjugateFirst
    (⟨PrimitiveBank.value originals coefficients (transport.parameters vertex), PrimitiveBank.value originals
      coefficients (transport.parameters vertex)⟩ : PrimitivePoint))
  OwnedFragment.ofTrace block.member block.located forward transport
    (by intro edge; rw [trace.segments_eq]; exact dyadic_ordered _ depth edge)
    budget owners later readings owned source

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.OwnerRequest in
/-- The retained horizontal fragment's coefficient reading is the exact combination of the original physical piece
values. -/
theorem horizontalFragment_values (values : Fin genus → side.Vertex depth → Gaussian)
    (readback : ∀ basisRow vertex, (original basisRow).values vertex = values basisRow (trace.vertices.indexed vertex))
    (vertex : Fin (RectangularDyadicPairedTrace.dyadicCount depth + 1)) :
    ownedValue (block.horizontalFragment (originals := originals) (coefficients := coefficients) trace column
      sourceFirst sourceLast budget owners later original).readings coefficients vertex =
      FiniteSum.Fin.sumFin (fun basisRow => coefficients basisRow * values basisRow (column, vertex)) := by
  apply FiniteSum.Fin.sumFin_congr
  intro basisRow
  exact congrArg (fun value => coefficients basisRow * value)
    (Trace.pieceReadings_spec trace (Fin.cast left.boundaryColumns_eq.symm column) (original basisRow)
      (values basisRow) (readback basisRow) vertex)

end Horizontal
section Vertical
variable {leftColumn : Fin left.partition.x.intervals.length} {rightColumn : Fin right.partition.x.intervals.length}
  {width : InverseRootPolynomial.Coordinate}
  {side : MatchedVerticalSide left right
    leftColumn rightColumn width}
  (trace : side.Trace depth) (row : Fin left.partition.y.intervals.length) {forward : Bool}
  (block : ParentBlock occurrence true
    forward (left.partition.y.intervals[row.val]'row.isLt))

/-- Transport the original cached vertical piece trace to its selected retained source parent and endpoint parameters.
-/
def verticalParameters (sourceFirst : occurrence.start.re = width) (sourceLast : occurrence.finish.re = width) :
    RectangularTraceParameterReadings.ParentParameters (trace.segments.get row) (ParentBlocks.cacheParent occurrence
      block.index)
      block.firstParameter block.lastParameter :=
  block.traceParameters width sourceFirst sourceLast (trace.segments.get row)
    (by rw [side.first_eq]; rfl) (by rw [side.last_eq]; rfl)
    (by rw [side.first_eq]; rfl) (by rw [side.last_eq]; rfl)

variable {covers : BasisSourceCovers
  (ParentBlocks.cacheParent occurrence block.index)}
  {sourceIndex faceIndex : Nat}
  {originals :
    Charts.Reciprocal.Disk.Basis.CommonPrimitiveSamples.BasisSourceLocations.PrimitiveBank
    covers sourceIndex}
  {coefficients : LinearAlgebra.Gaussian.Energy.GaussianVector genus} {data :
    RowData occurrence faceIndex}
  (sourceFirst : occurrence.start.re = width) (sourceLast : occurrence.finish.re = width)
  {allowance : InverseRootPolynomial.Coordinate} (budget :
    LengthErrorBudget
    (RectangularDyadicPairedTrace.dyadicCount depth) allowance)
  (owners : OwnerRequest occurrence
    budget.tolerance) (later : owners.index ≤ faceIndex)
  (original : OwnedReadings data (fun
    vertex => trace.point (trace.vertices.indexed vertex)))

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.OwnerRequest
  Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.ParentBlocks in
/-- Extract the cached rows for this physical piece and retain its selected parent. -/
def verticalFragment : OwnedFragment (originals := originals) (coefficients := coefficients) data :=
  let readings := fun basisRow => Trace.pieceReadings trace (Fin.cast left.boundaryRows_eq.symm row) (original basisRow)
  let transport := block.verticalParameters trace row sourceFirst sourceLast
  let owned := Sample.build (fun vertex => ConjugateIncrementComparison.conjugateFirst
    (⟨ownedValue readings coefficients vertex, ownedValue readings coefficients vertex⟩ :
      PrimitivePoint))
  let source := Sample.build (fun vertex => ConjugateIncrementComparison.conjugateFirst
    (⟨PrimitiveBank.value originals coefficients (transport.parameters vertex), PrimitiveBank.value originals
      coefficients (transport.parameters vertex)⟩ : PrimitivePoint))
  OwnedFragment.ofTrace block.member block.located forward transport
    (by intro edge; rw [trace.segments_eq]; exact dyadic_ordered _ depth edge)
    budget owners later readings owned source

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.OwnerRequest in
/-- The retained vertical fragment's coefficient reading is the exact combination of the original physical piece values.
-/
theorem verticalFragment_values (values : Fin genus → side.Vertex depth → Gaussian)
    (readback : ∀ basisRow vertex, (original basisRow).values vertex = values basisRow (trace.vertices.indexed vertex))
    (vertex : Fin (RectangularDyadicPairedTrace.dyadicCount depth + 1)) :
    ownedValue (block.verticalFragment (originals := originals) (coefficients := coefficients) trace row
      sourceFirst sourceLast budget owners later original).readings coefficients vertex =
      FiniteSum.Fin.sumFin (fun basisRow => coefficients basisRow * values basisRow (row, vertex)) := by
  apply FiniteSum.Fin.sumFin_congr
  intro basisRow
  exact congrArg (fun value => coefficients basisRow * value)
    (Trace.pieceReadings_spec trace (Fin.cast left.boundaryRows_eq.symm row) (original basisRow)
      (values basisRow) (readback basisRow) vertex)

end Vertical
end ParentBlock
end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.ParentBlocks
