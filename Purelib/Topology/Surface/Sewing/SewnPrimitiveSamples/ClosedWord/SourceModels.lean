module

public import Purelib.Topology.Surface.Sewing.SewnPrimitiveSamples.ClosedWord
public import Purelib.Topology.Surface.Sewing.SewnPrimitivePaths
public import Purelib.Integration.Program.Gaussian.Basic
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Gaussian.Norm.Sum.Bounds
import Purelib.Data.List.Map
import Purelib.Integration.Polynomial.Gaussian.Path.Basic
import Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts
import Purelib.Topology.Surface.Sewing.CutCycleChains

/-! # Refinement samples on the original chord occurrences of a closed cut -/

namespace Purelib.Topology.Surface.Sewing.SewnPrimitiveSamples.CachedSample

open Purelib.Algebra.FiniteSum.Rational.Squares (coordinateSum)
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius quarterRadius_add_scales quarterRadius_mul)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Gaussian.Norm.Sum.Basic (gaussianSum gaussianSum_map_flatMap)
open Purelib.Data.Gaussian.Norm.Sum.Bounds (normSq_gaussianSum_map_sub_quarter_le_sum)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order.Arithmetic (add_le_add_direct mul_le_mul_of_nonneg_left_direct)
open Purelib.Integration.Polynomial.Gaussian.Cell.Basic (CellModel)
open Purelib.Integration.Polynomial.Gaussian.Path.Basic (PathModel)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Topology.Polygon.Stokes (OrientedTriangle)
open Purelib.Topology.Surface.Cut.BoundaryWord (ClosedCutWord)
open Purelib.Topology.Surface.Sewing.PrimitiveSewing (PrimitiveValues)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts (SourceEdge)
open Purelib.Topology.Surface.Sewing.SewnPrimitivePaths.SewnPrimitiveFaces (PathSources)
open Purelib.Topology.Surface.Sewing.SewingTree (SewnPatch)

variable {vertexCount faceCount : Nat} {faces : Fin faceCount → OrientedTriangle vertexCount}
  {patch : SewnPatch faces} {localValues : Fin faceCount → PrimitiveValues 3}

/-- Compare one original closed chord jump with its refinement model at a paid stage.

The model must retain the ordered cells of the supplied original edge
blocks, traversing every source occurrence in the chord's source bank.
Each block has its own squared-discrepancy scale. The conclusion adds the
original sewing allowance to their count-weighted quarter-radius sum.
-/
public theorem closedCutModel_jump_bound (sample : CachedSample patch localValues)
    (prepared : ClosedCutWord.CyclePreparation patch.cut.vertexLabels patch.cut.boundary patch.cut.anchor)
    (index : Fin prepared.1.word.alphabet.count)
    {sources : PathSources patch.cut (prepared.2.2.1.val.cycles index).path.cutEdges}
    (reading : PathSources.Sample sources sample.faces)
    (program : RefinementProgram) (stage : Nat)
    (blocks : SourceEdge faceCount → PathModel) (scale : SourceEdge faceCount → Rational)
    (cells : (program.model stage).cells = sources.sources.flatMap (fun source => (blocks source).cells))
    (paid : ∀ source ∈ sources.sources,
      normSq (source.increment localValues - (blocks source).integralSample) ≤ quarterRadius (scale source) stage) :
    let cycle := prepared.2.2.1.val.cycles index
    normSq ((sample.sewn.values cycle.finish - sample.sewn.values cycle.start) - (program.model stage).integralSample) ≤
      2 * (reading.bound + quarterRadius
        ((sources.sources.length : Rational) * coordinateSum (sources.sources.map scale)) stage) := by
  have programValue : (program.model stage).integralSample =
      gaussianSum (sources.sources.map (fun source => (blocks source).integralSample)) := by
    rw [PathModel.integralSample_eq_gaussianSum, cells,
      gaussianSum_map_flatMap sources.sources (fun source => (blocks source).cells) CellModel.integralSample]
    apply congrArg gaussianSum
    apply Purelib.Data.List.Map.map_congr_left
    intro source _
    exact (PathModel.integralSample_eq_gaussianSum (blocks source)).symm
  apply reading.compare_bound (prepared.2.2.1.val.cycles index).path.endpoints
  rw [reading.value_eq_sources, programValue]
  exact normSq_gaussianSum_map_sub_quarter_le_sum sources.sources
    (fun source => source.increment localValues) (fun source => (blocks source).integralSample) scale stage paid

/-- Both payments on the original chord give one scale for the actual sewn endpoint jump.

The supplied original sewing allowance decays at the same stage as each
source block's error. The list fold retains every original ordered source
occurrence, including repeated occurrences and their orientations.
-/
public theorem closedCutModel_jump_quarter (sample : CachedSample patch localValues)
    (prepared : ClosedCutWord.CyclePreparation patch.cut.vertexLabels patch.cut.boundary patch.cut.anchor)
    (index : Fin prepared.1.word.alphabet.count)
    {sources : PathSources patch.cut (prepared.2.2.1.val.cycles index).path.cutEdges}
    (reading : PathSources.Sample sources sample.faces)
    (program : RefinementProgram) (stage : Nat)
    (blocks : SourceEdge faceCount → PathModel) (scale : SourceEdge faceCount → Rational)
    (sewingScale : Rational) (sewingPaid : reading.bound ≤ quarterRadius sewingScale stage)
    (cells : (program.model stage).cells = sources.sources.flatMap (fun source => (blocks source).cells))
    (paid : ∀ source ∈ sources.sources,
      normSq (source.increment localValues - (blocks source).integralSample) ≤ quarterRadius (scale source) stage) :
    let cycle := prepared.2.2.1.val.cycles index
    normSq ((sample.sewn.values cycle.finish - sample.sewn.values cycle.start) - (program.model stage).integralSample) ≤
      quarterRadius (2 * (sewingScale +
        (sources.sources.length : Rational) * coordinateSum (sources.sources.map scale))) stage := by
  apply (sample.closedCutModel_jump_bound prepared index reading program stage blocks scale cells paid).trans
  let blockScale := (sources.sources.length : Rational) * coordinateSum (sources.sources.map scale)
  have bounded := mul_le_mul_of_nonneg_left_direct
    (add_le_add_direct sewingPaid (show quarterRadius blockScale stage ≤ quarterRadius blockScale stage from le_rfl))
    (by decide : (0 : Rational) ≤ 2)
  exact bounded.trans_eq (by
    rw [quarterRadius_add_scales, mul_comm (2 : Rational), quarterRadius_mul]
    exact congrArg (fun value => quarterRadius value stage) (mul_comm _ _))

end Purelib.Topology.Surface.Sewing.SewnPrimitiveSamples.CachedSample
