module
import Purelib.Data.Gaussian.Basic
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Differentials.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Geometry.Rational.Box.Basic

import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.Primitives
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.ArcSamples
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.ChartAreaRequest
public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.ChartEndpointReadings
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.ChartEnergy
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.CorrectedCells
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.EndpointPairs
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.EnergyBlocks
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.ParentCells
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.ParentOwners
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.RegularBounds
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.VertexTree
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.HyperellipticReciprocal
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalExteriorCollar
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalInnerInverse
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalCover
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalModels
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalPrimitives
import Purelib.Geometry.Path.Gaussian.BoundaryRibbon
import Purelib.Integration.Path.IncrementAreaReplacement
import Purelib.Integration.Path.IncrementRestoration
import Purelib.Curves.Hyperelliptic.Branches.UniformPrimitiveSheetCompatibility
import Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore
import Purelib.Approximation.InverseRootPolynomial
public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.RestoredEnergyBlocks
public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.ChartCorrectedCells
import Mathlib.Algebra.Ring.Defs
import Mathlib.Order.Defs.PartialOrder
import Purelib.Approximation.Gaussian.Division.Prepared.Basic
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.EnergyRequest
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.ArcCoarsening
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.ArcOwners
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.ChartReadings
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.VertexPaths
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.VertexRequests
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalRootChannels
import Purelib.Data.Gaussian.Field
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Curves.Hyperelliptic.Integration.PreparedConstantModels
import Purelib.Integration.InverseModel.InverseModelRootChannels
import Purelib.Integration.InverseModel.InverseModelRootSamples
import Purelib.Roots.SquareRoot.Continuation.CertifiedSquareRoot
import Purelib.Integration.Rectangular.RootRadialGeometry
import Purelib.Roots.SquareRoot.Continuation.SquareRootChannelOwnership
import Purelib.Roots.SquareRoot.Continuation.SquareRootContinuationChain
import Purelib.Tactic.Ring

open Purelib.Approximation

open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian

open Purelib

open Purelib.Data.Rat

open Purelib.Curves

open Purelib.Data

open Purelib.Geometry

open Purelib.Integration

open Purelib.Curves.Hyperelliptic

public section

/-!
# Restored energy blocks from the actual chart and endpoint readings

Owner transport reuses the original chart roots. The literal path is the
existing corrected replacement, including the merged incoming connector.
-/

namespace Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.RestoredEnergyCells

open Purelib.Data.Gaussian.Basic.Canonical

variable {genus count : Nat} {curve : Basic.HyperellipticCurve genus} {differential :
  Differentials.Basic.Differential genus}
  {collar : ReciprocalExteriorCollar.Data curve} {cap :
    ReciprocalInnerInverse.Data curve collar}
  {parent : Integration.PreparedSubdivisionModelCore.CenteredEdge curve differential}
  {patch : Branches.UniformPrimitiveSheetCompatibility.PreparedPatch parent} {data :
    UniformReciprocalModels.Data patch count}
  {edge : ClearSheetContinuation.Subdivision.ParameterEdge} {cell :
    UniformReciprocalCover.Cell data edge}
  {regular : RegularBounds.Data cap} {owners :
    ParentOwners.OwnedEndpoints regular cell}
  {comparison : ArcSamples.Data regular cell} {target energyTarget joining :
    InverseRootPolynomial.Coordinate} {floor energyFloor pairFloor : Nat}
  {index depth stage minimum energyDepth : Nat} {box : Rational.Box}
  {sample : Cap.Primitives.Sample cap differential index box} {source :
    UniformReciprocalPrimitives.SourcePrimitive data index}
  {request : ChartAreaRequest.AreaRequest comparison owners target floor} {charts :
    VertexTree.ChartMesh request.mesh sample minimum}
  {original : ParentCells.ComparedCell comparison source sample depth}
  {pairRequest : EndpointPairs.PairRequest owners.bounds joining pairFloor}

/-- Restore the actual chart energy block with its original source and endpoint readings.

Reuse the retained radial roots, keep both endpoint corrections and preserve the literal replacement path. -/
@[expose] def ofEvaluation (evaluated : ChartAreaRequest.AreaRequest.Evaluation
  charts original stage)
    (energy : ChartEnergy.AreaRequest.Evaluation.RequestedEnergy evaluated
      energyTarget energyFloor)
    (branch : HyperellipticReciprocal.originOrder curve = 1) (sameDepth :
      energy.request.depth = energyDepth)
    (pair : ChartEndpointReadings.Evaluation.EndpointPair evaluated pairRequest)
      (joinNonnegative : 0 ≤ joining) :
    RestoredEnergyBlocks.RestoredEnergyBlock sample energyDepth target energyTarget
      joining := open Purelib.Data.Rat in by
  let raw := EnergyBlocks.EnergyBlock.build evaluated energy branch sameDepth
  have firstSource : original.sample.firstValue = evaluated.vertices.first.sourceValue := by
    rw [original.sample.firstValue_eq, evaluated.vertices.first.source_eq]
  have lastSource : original.sample.lastValue = evaluated.vertices.last.sourceValue := by
    rw [original.sample.lastValue_eq, evaluated.vertices.last.source_eq]
  have firstOffset : Gaussian.Norm.Basic.normSq (raw.firstValue - pair.pair.firstValue) < request.tolerance :=
    by
    change Gaussian.Norm.Basic.normSq (evaluated.vertices.first.chartValue - pair.pair.firstValue) < _
    rw [pair.first_value, show evaluated.vertices.first.chartValue - evaluated.vertices.first.root.value =
      -(evaluated.vertices.first.root.value - evaluated.vertices.first.chartValue) by ring1,
        Gaussian.Norm.Basic.normSq_neg]
    exact evaluated.vertices.first.chart_accurate
  have lastOffset : Gaussian.Norm.Basic.normSq (raw.lastValue - pair.pair.lastValue) < request.tolerance := by
    change Gaussian.Norm.Basic.normSq (evaluated.vertices.last.chartValue - pair.pair.lastValue) < _
    rw [pair.last_value, show evaluated.vertices.last.chartValue - evaluated.vertices.last.root.value =
      -(evaluated.vertices.last.root.value - evaluated.vertices.last.chartValue) by ring1,
        Gaussian.Norm.Basic.normSq_neg]
    exact evaluated.vertices.last.chart_accurate
  have firstChart : Gaussian.Norm.Basic.normSq (raw.firstValue - original.sample.firstValue) ≤ 4 * target := by
    change Gaussian.Norm.Basic.normSq (evaluated.vertices.first.chartValue - original.sample.firstValue) ≤ _
    rw [firstSource, show evaluated.vertices.first.chartValue - evaluated.vertices.first.sourceValue =
      -(evaluated.vertices.first.sourceValue - evaluated.vertices.first.chartValue) by ring1,
        Gaussian.Norm.Basic.normSq_neg]
    exact evaluated.vertices.first.accurate.le.trans
      (Fraction.Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
        (ChartCorrectedCells.tolerance_le_target request) (by decide))
  have lastChart : Gaussian.Norm.Basic.normSq (original.sample.lastValue - raw.lastValue) ≤ 4 * target := by
    rw [lastSource]
    exact evaluated.vertices.last.accurate.le.trans
      (Fraction.Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
        (ChartCorrectedCells.tolerance_le_target request) (by decide))
  have lastOld : Gaussian.Norm.Basic.normSq (pair.pair.lastValue - original.sample.lastValue) ≤ joining := by
    rw [show pair.pair.lastValue - original.sample.lastValue = -(original.sample.lastValue - pair.pair.lastValue) by
      ring1, Gaussian.Norm.Basic.normSq_neg]
    exact pair.pair.last_close.le.trans (Fraction.Order.Field.divide_le_self joinNonnegative (by
        decide : (1 : InverseRootPolynomial.Coordinate) ≤ 4))
  exact ⟨raw,
    ⟨original.sample.firstValue, pair.pair.firstValue,
      Path.IncrementRestoration.potential raw.firstRadial raw.firstValue pair.pair.firstValue⟩,
    ⟨original.sample.lastValue, pair.pair.lastValue,
      Path.IncrementRestoration.potential raw.lastRadial raw.lastValue pair.pair.lastValue⟩,
    ⟨pair.pair.first_close.le.trans (Fraction.Order.Field.divide_le_self joinNonnegative (by
        decide : (1 : InverseRootPolynomial.Coordinate) ≤ 4)),
      firstChart, firstOffset.le.trans (ChartCorrectedCells.tolerance_le_target request),
      firstOffset.le.trans request.small, rfl⟩,
    ⟨lastOld, lastChart, lastOffset.le.trans (ChartCorrectedCells.tolerance_le_target request),
      lastOffset.le.trans request.small, rfl⟩,
    Path.IncrementAreaReplacement.bracket raw.summary (raw.firstValue - original.sample.firstValue)
      (original.sample.lastValue - raw.lastValue)⟩

/-- Readback is to the existing literal replacement path, including the
source vertices and the merged incoming connector. -/
theorem ofEvaluation_path (evaluated : ChartAreaRequest.AreaRequest.Evaluation
  charts original stage)
    (energy : ChartEnergy.AreaRequest.Evaluation.RequestedEnergy evaluated
      energyTarget energyFloor)
    (branch : HyperellipticReciprocal.originOrder curve = 1) (sameDepth :
      energy.request.depth = energyDepth)
    (pair : ChartEndpointReadings.Evaluation.EndpointPair evaluated pairRequest)
      (joinNonnegative : 0 ≤ joining) (previous : InverseRootPolynomial.Gaussian) :
    (ofEvaluation evaluated energy branch sameDepth pair
      joinNonnegative).path previous =
      let old := CorrectedCells.CorrectedCell.build original pair.pair
        (pair.pair.firstValue - previous)
      let restored := ChartCorrectedCells.Restored.build evaluated
      old.first :: ((restored.first :: (evaluated.vertices.path.chartPath ++ [restored.last])) ++ [old.last]) := by
  have firstSource : original.sample.firstValue = evaluated.vertices.first.sourceValue := by
    rw [original.sample.firstValue_eq, evaluated.vertices.first.source_eq]
  have lastSource : original.sample.lastValue = evaluated.vertices.last.sourceValue := by
    rw [original.sample.lastValue_eq, evaluated.vertices.last.source_eq]
  change (original.sample.firstValue - previous) :: (((evaluated.vertices.first.chartValue - original.sample.firstValue)
    ::
      (evaluated.vertices.path.chartPath ++ [original.sample.lastValue - evaluated.vertices.last.chartValue])) ++
        [pair.pair.lastValue - original.sample.lastValue]) =
    (original.sample.firstValue - pair.pair.firstValue + (pair.pair.firstValue - previous)) ::
      (((evaluated.vertices.first.chartValue - evaluated.vertices.first.sourceValue) ::
        (evaluated.vertices.path.chartPath ++ [evaluated.vertices.last.sourceValue -
          evaluated.vertices.last.chartValue])) ++ [pair.pair.lastValue - original.sample.lastValue])
  rw [show original.sample.firstValue - pair.pair.firstValue + (pair.pair.firstValue - previous) =
    original.sample.firstValue - previous by ring1,
    firstSource, lastSource]

/-- Shifted potentials at adjacent retained endpoints obey the same finite
join comparison, with an explicit allowance for their chart offsets. -/
theorem join_bound (first last : RestoredEnergyBlocks.RestoredEnergyBlock sample
  energyDepth target energyTarget joining)
    (joinSmall : joining ≤ 1)
    (base : Gaussian.Norm.Basic.normSq (last.raw.firstRadial - first.raw.lastRadial - Path.BoundaryRibbon.area
      first.raw.lastValue last.raw.firstValue) ≤ joining)
    (gap : Gaussian.Norm.Basic.normSq (last.firstValue - first.lastValue) ≤ joining) :
    Gaussian.Norm.Basic.normSq (last.joinError first.lastValue first.lastPotential) ≤ 80 * target + 2 * joining
      := by
  rw [RestoredEnergyBlocks.RestoredEnergyBlock.joinError, last.first_potential,
    first.last_potential]
  exact Path.IncrementRestoration.potential_join_bound base first.last_offset last.first_offset last.first_small
    (gap.trans joinSmall)

end Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.RestoredEnergyCells
