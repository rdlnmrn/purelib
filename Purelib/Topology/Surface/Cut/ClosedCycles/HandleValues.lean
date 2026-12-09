module

public import Purelib.Topology.Surface.Cut.ClosedCycles
public import Purelib.Topology.Surface.Chord.Spanning
import Purelib.Topology.Surface.Boundary.BoundaryCoordinates
import Purelib.Topology.Surface.Sewing.SewingRetraction
import Purelib.LinearAlgebra.Alternating.Reduction.Dual
import Purelib.LinearAlgebra.Alternating.NormalForm.Spanning
import Purelib.LinearAlgebra.Alternating.NormalForm.Intersection
import Purelib.Topology.Surface.Sewing.CutCycleChains
import Purelib.Topology.Surface.Sewing.VertexSewing
import Purelib.Topology.Polygon.Stokes
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Vector.Basic

/-! # Surface edge readings on the same signed closed-cut handles -/

public section

namespace Purelib.Topology.Surface.Cut.BoundaryWord.ClosedCutWord.Normalization.Cycles

open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Topology.Polygon.Stokes (OrientedEdge)
open Purelib.Topology.Surface.Boundary.BoundaryCoordinates (WordCoordinates)
open Purelib.Topology.Surface.Chord.Spanning
open Purelib.Topology.Surface.Chord.Spanning.CutBoundaryWord.ChordCycleBank
  (chain_value_eq_pairing retained_chain_value)
open Purelib.Topology.Surface.Sewing
open Purelib.Topology.Surface.Sewing.SewingRetraction (wordValue)
open Purelib.Topology.Surface.Sewing.VertexSewing (OrientedEdge.map)

variable {source target : Nat} {labels : Fin source → Fin target} {edges : List (OrientedEdge source)}
  {retained : ClosedCutWord labels edges} {normal : retained.Normalization} {anchor : Fin source}

/-- Both saved chains use the original chord bank with the normal form's signed integral rows. -/
private theorem handle_weights_eq (cycles : normal.Cycles anchor) (index : Fin normal.2.pivots.length) :
    let pivot := normal.2.pivots[index.val]'index.isLt
    cycles.handle index =
      (⟨retained.word.alphabet.count, cycles.1.val.cycles, normal.2.normal.firstWeights pivot⟩,
        ⟨retained.word.alphabet.count, cycles.1.val.cycles, normal.2.normal.lastWeights pivot⟩) := by
  let pivot := normal.2.pivots[index.val]'index.isLt
  change cycles.handle index =
    (⟨retained.word.alphabet.count, cycles.1.val.cycles, normal.2.normal.firstWeights pivot⟩,
      ⟨retained.word.alphabet.count, cycles.1.val.cycles, normal.2.normal.lastWeights pivot⟩)
  have read := cycles.handle_eq index
  change cycles.handle index = ((cycles.row pivot.2).negate, cycles.row pivot.1) at read
  rw [read, cycles.row_eq pivot.2, cycles.row_eq pivot.1, CutCycleChains.CutCycleChain.negate, cycles.2.property]
  rfl

/-- An integer combination of the original chord paths evaluates on the same signed A/B chains.

The full dual image supplies minus the second pivot coefficient for the
first chain and the first pivot coefficient for the second chain. The
ordered sum reads the original retained pivot occurrences.
-/
theorem chain_value_eq_handles (cycles : normal.Cycles anchor)
    (weights : Data.Vector Int retained.word.alphabet.count)
    (value : OrientedEdge target → Canonical) (anti : ∀ edge, value edge.reverse = -value edge) :
    WordCoordinates.combine weights (fun column => wordValue value (cycles.1.val.cycles column).path.surfaceEdges) =
      let dual := normal.2.normal.reduction.dualForward weights
      sumFin (fun index : Fin normal.2.pivots.length =>
        let pivot := normal.2.pivots[index.val]'index.isLt
        ((-dual pivot.2 : Int) : Canonical) * CutCycleChain.edgeValue (cycles.handle index).1 value +
          ((dual pivot.1 : Int) : Canonical) * CutCycleChain.edgeValue (cycles.handle index).2 value) := by
  let readings := vectorOfFn fun column => value (OrientedEdge.map labels (retained.word.alphabet.generators column))
  have readings_eq := vectorOfFn_apply
    (fun column => value (OrientedEdge.map labels (retained.word.alphabet.generators column)))
  have paired := retained.oneSided_false
  refine (chain_value_eq_pairing cycles.1.val normal.1 paired weights value anti readings readings_eq).trans ?_
  refine (normal.2.normal.pairing_integer_handles weights readings).trans ?_
  apply sumFin_congr
  intro index
  let pivot := normal.2.pivots[index.val]'index.isLt
  have handle := handle_weights_eq cycles index
  change cycles.handle index =
    (⟨retained.word.alphabet.count, cycles.1.val.cycles, normal.2.normal.firstWeights pivot⟩,
      ⟨retained.word.alphabet.count, cycles.1.val.cycles, normal.2.normal.lastWeights pivot⟩) at handle
  have first := retained_chain_value cycles.1.val normal.1 paired (cycles.handle index).1
    (normal.2.normal.firstWeights pivot) (congrArg Prod.fst handle) value anti readings readings_eq
  have last := retained_chain_value cycles.1.val normal.1 paired (cycles.handle index).2
    (normal.2.normal.lastWeights pivot) (congrArg Prod.snd handle) value anti readings readings_eq
  exact congrArg₂ (· + ·) (congrArg (_ * ·) first.symm) (congrArg (_ * ·) last.symm)

end Purelib.Topology.Surface.Cut.BoundaryWord.ClosedCutWord.Normalization.Cycles

end
