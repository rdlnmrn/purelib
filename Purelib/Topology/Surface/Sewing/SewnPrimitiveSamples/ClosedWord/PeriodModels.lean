module

public import Purelib.Topology.Surface.Sewing.SewnPrimitiveSamples.ClosedWord.Periods
public import Purelib.Approximation.Budget.WeightedPeriods
public import Purelib.Integration.Program.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Topology.Surface.Sewing.CutCycleChains
import Purelib.Topology.Surface.Sewing.VertexSewing
import Purelib.Integration.Polynomial.Gaussian.Path.Basic
import Purelib.Tactic.Ring

/-! # Signed period rows of the original cut compared with refinement samples -/

namespace Purelib.Topology.Surface.Sewing.SewnPrimitiveSamples.CachedSample

open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_eq_canonical normSq_neg)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Approximation.Budget.WeightedPeriods (Coefficients)
open Purelib.Topology.Polygon.Stokes (OrientedTriangle)
open Purelib.Topology.Surface.Cut.BoundaryWord (ClosedCutWord)
open Purelib.Topology.Surface.Sewing.CutCycleChains (CutCycleChain)
open Purelib.Topology.Surface.Sewing.PrimitiveSewing (PrimitiveValues)
open Purelib.Topology.Surface.Sewing.SewingTree (SewnPatch)

variable {vertexCount faceCount : Nat} {faces : Fin faceCount → OrientedTriangle vertexCount}
  {patch : SewnPatch faces} {localValues : Fin faceCount → PrimitiveValues 3}

/-- A signed chain's squared scalar error uses the cached mass of its original coefficients.

Each component compares the actual two sampled cut endpoints with the
model at the supplied stage. The same model is used by the conclusion and
no estimate for the weighted sum itself is assumed.
-/
private theorem cycleIncrement_model_bound (sample : CachedSample patch localValues)
    (chain : CutCycleChain patch.cut.vertexLabels
      (patch.cut.boundary.map (VertexSewing.OrientedEdge.map patch.cut.vertexLabels)))
    (coefficients : Coefficients chain.weights) (stage : Nat) (models : Fin chain.count → RefinementProgram)
    (bounds : Fin chain.count → Rational)
    (paid : ∀ index, let cycle := chain.cycles index
      normSq ((sample.sewn.values cycle.finish - sample.sewn.values cycle.start) -
        ((models index).model stage).integralSample) ≤ bounds index) :
    normSq ((chain.increment sample.energyValues).right -
      coefficients.combine (fun index => ((models index).model stage).integralSample)) ≤
      coefficients.charge bounds := by
  let jumps := fun index => let cycle := chain.cycles index
    sample.sewn.values cycle.finish - sample.sewn.values cycle.start
  have scalar := (sample.cycleIncrement_right chain).trans (coefficients.combine_eq jumps).symm
  rw [scalar, normSq_eq_canonical]
  exact coefficients.normSq_difference_le jumps _ bounds
    (fun index => (normSq_eq_canonical _).symm.trans_le (paid index))

/-- Compare the row at its original chord indices using its saved weight vector. -/
private theorem closedCutRow_model_bound (sample : CachedSample patch localValues)
    (prepared : ClosedCutWord.CyclePreparation patch.cut.vertexLabels patch.cut.boundary patch.cut.anchor)
    (row : Fin prepared.1.word.alphabet.count)
    (coefficients : Coefficients (prepared.2.2.2.val row))
    (models : Fin prepared.1.word.alphabet.count → RefinementProgram) (stage : Nat)
    (bounds : Fin prepared.1.word.alphabet.count → Rational)
    (paid : ∀ index, let cycle := prepared.2.2.1.val.cycles index
      normSq ((sample.sewn.values cycle.finish - sample.sewn.values cycle.start) -
        ((models index).model stage).integralSample) ≤ bounds index) :
    normSq (((prepared.2.2.row row).increment sample.energyValues).right -
      coefficients.combine (fun index => ((models index).model stage).integralSample)) ≤
      coefficients.charge bounds := by
  rw [prepared.2.2.row_eq row]
  exact sample.cycleIncrement_model_bound
    ⟨prepared.1.word.alphabet.count, prepared.2.2.1.val.cycles, prepared.2.2.2.val row⟩
    coefficients stage models bounds paid

/-- One set of paid chord bounds controls both original oriented handle readings.

The two coefficient caches belong to the pivot's original rows. Their
combinations read one bank of stage samples in the retained chord order.
The A sign negates the second row, and the B sign keeps the first row.
-/
public theorem closedCutPeriods_model_bound (sample : CachedSample patch localValues)
    (prepared : ClosedCutWord.CyclePreparation patch.cut.vertexLabels patch.cut.boundary patch.cut.anchor)
    {reading : prepared.2.2.PrimitiveSample sample.energyValues}
    (rows : prepared.2.2.IncrementRows reading) (index : Fin prepared.2.1.2.pivots.length)
    (first : Coefficients (prepared.2.2.2.val (prepared.2.1.2.pivots[index.val]'index.isLt).2))
    (last : Coefficients (prepared.2.2.2.val (prepared.2.1.2.pivots[index.val]'index.isLt).1))
    (models : Fin prepared.1.word.alphabet.count → RefinementProgram) (stage : Nat)
    (bounds : Fin prepared.1.word.alphabet.count → Rational)
    (paid : ∀ index, let cycle := prepared.2.2.1.val.cycles index
      normSq ((sample.sewn.values cycle.finish - sample.sewn.values cycle.start) -
        ((models index).model stage).integralSample) ≤ bounds index) :
    let values := (sample.closedCutPeriodsOfRows prepared rows).val index
    let centers := fun index => ((models index).model stage).integralSample
    normSq (values.1 - -(first.combine centers)) ≤ first.charge bounds ∧
      normSq (values.2 - last.combine centers) ≤ last.charge bounds := by
  let pivot := prepared.2.1.2.pivots[index.val]'index.isLt
  let centers := fun index => ((models index).model stage).integralSample
  have read := (sample.closedCutPeriodsOfRows prepared rows).property index
  have handle := prepared.2.2.handle_eq index
  change prepared.2.2.handle index = ((prepared.2.2.row pivot.2).negate, prepared.2.2.row pivot.1) at handle
  rw [handle] at read
  change normSq (((sample.closedCutPeriodsOfRows prepared rows).val index).1 - -(first.combine centers)) ≤
      first.charge bounds ∧
    normSq (((sample.closedCutPeriodsOfRows prepared rows).val index).2 - last.combine centers) ≤ last.charge bounds
  rw [read]
  constructor
  · let value := ((prepared.2.2.row pivot.2).increment sample.energyValues).right
    have sign : ((prepared.2.2.row pivot.2).negate.increment sample.energyValues).right = -value := by
      rw [CutCycleChain.increment_negate]
      change 0 - value = -value
      ring1
    rw [sign, show -value - -(first.combine centers) = -(value - first.combine centers) by ring1, normSq_neg]
    exact sample.closedCutRow_model_bound prepared pivot.2 first models stage bounds paid
  · exact sample.closedCutRow_model_bound prepared pivot.1 last models stage bounds paid

end Purelib.Topology.Surface.Sewing.SewnPrimitiveSamples.CachedSample
