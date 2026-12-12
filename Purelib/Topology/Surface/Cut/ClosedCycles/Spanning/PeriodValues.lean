module

public import Purelib.Topology.Surface.Cut.ClosedCycles.Spanning
public import Purelib.Approximation.Budget.WeightedPeriods
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Algebra.Ring.IntCast
import Purelib.Data.Fin
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Vector.Basic
import Purelib.Topology.Polygon.Stokes
import Purelib.Topology.Surface.Boundary.BoundaryCoordinates
import Purelib.Topology.Surface.Chord.Spanning
import Purelib.Topology.Surface.Sewing.CutCycleChains
import Purelib.Topology.Surface.Sewing.SewingConnected
import Purelib.Topology.Surface.Sewing.SewingRetraction

/-! # Finite period combinations from the actual closed-walk span -/

public section

namespace Purelib.Topology.Surface.Cut.BoundaryWord.ClosedCutWord.CyclePreparation.WalkSpan

open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_add sumFin_congr sumFin_neg sumFin_split)
open Purelib.Algebra.Ring
open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Approximation.Budget.WeightedPeriods (Coefficients)
open Purelib.Topology.Polygon.Stokes (OrientedEdge OrientedTriangle)
open Purelib.Topology.Surface.Boundary.BoundaryCoordinates (WordCoordinates)
open Purelib.Topology.Surface.Chord.Spanning
open Purelib.Topology.Surface.Sewing
open Purelib.Topology.Surface.Sewing.SewingConnected
open Purelib.Topology.Surface.Sewing.SewingRetraction (faceValue wordValue)

variable {vertices faceCount : Nat} {faces : Fin faceCount → OrientedTriangle vertices}
  {forest : SewingForest faces} {polygon : SewingForest.SinglePolygon forest}
  {cycles : CyclePreparation polygon.patch.cut.vertexLabels polygon.patch.cut.boundary polygon.patch.cut.anchor}
  {edges : List (OrientedEdge vertices)}

/-- The original signed A block followed by the original signed B block of the retained span. -/
def periodWeights (result : WalkSpan polygon cycles edges) :
    Data.Vector Int (cycles.2.1.2.pivots.length + cycles.2.1.2.pivots.length) :=
  let dual := cycles.2.1.2.normal.reduction.dualForward result.span.coefficients
  vectorOfFn (Data.Fin.addCases
    (fun index : Fin cycles.2.1.2.pivots.length => -dual (cycles.2.1.2.pivots[index.val]'index.isLt).2)
    (fun index : Fin cycles.2.1.2.pivots.length => dual (cycles.2.1.2.pivots[index.val]'index.isLt).1))

/-- The A coefficient is the negative second coordinate of the original pivot. -/
theorem periodWeights_first (result : WalkSpan polygon cycles edges) (index : Fin cycles.2.1.2.pivots.length) :
    let dual := cycles.2.1.2.normal.reduction.dualForward result.span.coefficients
    result.periodWeights (Fin.castAdd cycles.2.1.2.pivots.length index) =
      -dual (cycles.2.1.2.pivots[index.val]'index.isLt).2 := by
  rw [periodWeights, vectorOfFn_apply]
  exact Data.Fin.addCases_left _ _ _

/-- The B coefficient is the first coordinate of the same original pivot. -/
theorem periodWeights_last (result : WalkSpan polygon cycles edges) (index : Fin cycles.2.1.2.pivots.length) :
    let dual := cycles.2.1.2.normal.reduction.dualForward result.span.coefficients
    result.periodWeights (Fin.natAdd cycles.2.1.2.pivots.length index) =
      dual (cycles.2.1.2.pivots[index.val]'index.isLt).1 := by
  rw [periodWeights, vectorOfFn_apply]
  exact Data.Fin.addCases_right _ _ _

/-- Cache the exact integer period weights and their original coefficient magnitudes. -/
def periodCoefficients (result : WalkSpan polygon cycles edges) : Coefficients result.periodWeights :=
  Coefficients.build result.periodWeights

/-- The cached row weighting evaluates the original chain on its same chord paths. -/
private theorem rowCochain_eq (value : OrientedEdge vertices → Canonical)
    (row : Fin cycles.1.word.alphabet.count) :
    WordCoordinates.combine (cycles.2.2.2.val row)
        (vectorOfFn fun column => wordValue value (cycles.2.2.1.val.cycles column).path.surfaceEdges) =
      CutCycleChain.edgeValue (cycles.2.2.row row) value := by
  rw [cycles.2.2.row_eq row]
  unfold CutCycleChain.edgeValue WordCoordinates.combine
  exact sumFin_congr (fun column => congrArg (_ * ·) (vectorOfFn_apply _ column))

/-- Negating the actual row multiplicities negates their complete cochain reading. -/
private theorem edgeValue_negate {source target : Nat} {labels : Fin source → Fin target}
    {ambient : List (OrientedEdge target)} (chain : CutCycleChains.CutCycleChain labels ambient)
    (value : OrientedEdge target → Canonical) :
    CutCycleChain.edgeValue chain.negate value = -CutCycleChain.edgeValue chain value := by
  unfold CutCycleChain.edgeValue CutCycleChains.CutCycleChain.negate WordCoordinates.combine
  rw [← sumFin_neg]
  apply sumFin_congr
  intro index
  dsimp only
  have castNeg : ((-chain.weights index : Int) : Canonical) = -(chain.weights index : Canonical) :=
    IntCast.neg _
  rw [vectorOfFn_apply, castNeg, neg_mul]

/-- Evaluate the original saved handles in A/B block order with one bank of chord readings.

The same original chord-word cochains are computed once and reused by
both signed blocks. The display order is the order of the original pivots.
-/
def periodCochains
    (cycles : CyclePreparation polygon.patch.cut.vertexLabels polygon.patch.cut.boundary polygon.patch.cut.anchor)
    (value : OrientedEdge vertices → Canonical) :
    Data.Vector Canonical (cycles.2.1.2.pivots.length + cycles.2.1.2.pivots.length) :=
  let values := vectorOfFn fun column => wordValue value (cycles.2.2.1.val.cycles column).path.surfaceEdges
  let row := fun index => WordCoordinates.combine (cycles.2.2.2.val index) values
  vectorOfFn (Data.Fin.addCases
    (fun index : Fin cycles.2.1.2.pivots.length => -row (cycles.2.1.2.pivots[index.val]'index.isLt).2)
    (fun index : Fin cycles.2.1.2.pivots.length => row (cycles.2.1.2.pivots[index.val]'index.isLt).1))

/-- The first block reads the actual saved A chain. -/
theorem periodCochains_first (value : OrientedEdge vertices → Canonical) (index : Fin cycles.2.1.2.pivots.length) :
    periodCochains cycles value (Fin.castAdd cycles.2.1.2.pivots.length index) =
      CutCycleChain.edgeValue (cycles.2.2.handle index).1 value := by
  rw [periodCochains, vectorOfFn_apply, Data.Fin.addCases_left, cycles.2.2.handle_eq index]
  dsimp only
  rw [edgeValue_negate, rowCochain_eq]

/-- The second block reads the actual saved B chain. -/
theorem periodCochains_last (value : OrientedEdge vertices → Canonical) (index : Fin cycles.2.1.2.pivots.length) :
    periodCochains cycles value (Fin.natAdd cycles.2.1.2.pivots.length index) =
      CutCycleChain.edgeValue (cycles.2.2.handle index).2 value := by
  rw [periodCochains, vectorOfFn_apply, Data.Fin.addCases_right, cycles.2.2.handle_eq index]
  dsimp only
  rw [rowCochain_eq]

/-- The existing weighted period arithmetic reads the original walk and exact signed face correction. -/
theorem combine_periodValue (result : WalkSpan polygon cycles edges)
    (coefficients : Coefficients result.periodWeights)
    (value : OrientedEdge vertices → Canonical) (anti : ∀ edge, value edge.reverse = -value edge) :
    wordValue value edges =
      coefficients.combine (periodCochains cycles value) + faceValue faces value result.route.correction := by
  have reads := result.value_eq value anti
  rw [coefficients.combine_eq, sumFin_split, ← sumFin_add]
  apply reads.trans
  apply congrArg (· + faceValue faces value result.route.correction)
  apply sumFin_congr
  intro index
  rw [result.periodWeights_first, result.periodWeights_last, periodCochains_first, periodCochains_last]

end Purelib.Topology.Surface.Cut.BoundaryWord.ClosedCutWord.CyclePreparation.WalkSpan

end
