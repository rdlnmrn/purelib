module

public import Purelib.RootIsolation.Progressive.Power.Unit.Chain.Lift
public import Purelib.Geometry.Rational.Polygon.Chain.Edges
import Purelib.Data.Fin.Product.Code
import Purelib.Data.List.Flatten
import Purelib.Data.List.Flatten.Index
import Purelib.Data.List.Map
import Purelib.Data.Nat.Division
import Purelib.Data.Nat.Remainder
import Purelib.Tactic.QuotientFreeOmega

/-! # Directed parameter edges of a unit lift and their three retained phases -/

namespace Purelib.RootIsolation.Power.Unit.Chain.Basic.UnitChain

open Purelib.Data
open Purelib.Data.Nat.Positive (RootDegree)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Gaussian.UnitCircle.Basic (UnitVertex)
open Purelib.Geometry.Rational

/-- The lifted parameter edge word expands each original move in its original phase order.

The first edge moves along the original chord. The two retained connector
occurrences both stay at that chord's target, preserving their positions
as distinct phases even when an original move is already stationary.
-/
public theorem liftParameterEdges_blocks {degree : RootDegree} {degreeTwo : 2 ≤ degree.value} :
    ∀ {start finish : UnitVertex} (chain : UnitChain degree degreeTwo start finish),
      Polygon.Chain.edges start.value chain.liftParameterVertices =
        (Polygon.Chain.edges start.value chain.vertices).flatMap
          (fun edge => [edge, (edge.2, edge.2), (edge.2, edge.2)])
  | _, _, .nil _ => rfl
  | start, _, .cons (middle := middle) _ remaining =>
      congrArg (fun rest => (start.value, middle.value) :: (middle.value, middle.value) ::
        (middle.value, middle.value) :: rest) (liftParameterEdges_blocks remaining)

/-- Each original move contributes all three ordered lifted edge occurrences. -/
public theorem liftParameterEdges_length {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {start finish : UnitVertex} (chain : UnitChain degree degreeTwo start finish) :
    (Polygon.Chain.edges start.value chain.liftParameterVertices).length =
      3 * (Polygon.Chain.edges start.value chain.vertices).length := by
  let moves := Polygon.Chain.edges start.value chain.vertices
  let phases := fun edge : Canonical × Canonical => [edge, (edge.2, edge.2), (edge.2, edge.2)]
  have counted := List.Flatten.flatMap_length_of_constant moves phases 3 (fun _ _ => rfl)
  exact Eq.trans (congrArg List.length (liftParameterEdges_blocks chain))
    (Eq.trans counted (Nat.mul_comm moves.length 3))

/-- Decode a lifted edge into its exact original move and phase slot. -/
public def liftParameterEdgePhase {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {start finish : UnitVertex} (chain : UnitChain degree degreeTwo start finish)
    (index : Fin (Polygon.Chain.edges start.value chain.liftParameterVertices).length) :
    Fin (Polygon.Chain.edges start.value chain.vertices).length × Fin 3 :=
  let coded := Fin.cast (liftParameterEdges_length chain) index
  ⟨Fin.Product.Code.first (by decide) coded, Fin.Product.Code.second (by decide) coded⟩

/-- The decoded move and phase slot reconstruct the original lifted edge ordinal. -/
public theorem liftParameterEdgePhase_code {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {start finish : UnitVertex} (chain : UnitChain degree degreeTwo start finish)
    (index : Fin (Polygon.Chain.edges start.value chain.liftParameterVertices).length) :
    3 * (chain.liftParameterEdgePhase index).1.val + (chain.liftParameterEdgePhase index).2.val = index.val := by
  let coded := Fin.cast (liftParameterEdges_length chain) index
  exact congrArg Fin.val (Fin.Product.Code.encode_decode (by decide) coded)

/-- The decoded phase reads the same directed endpoints at its original lifted ordinal.

The second and third slots preserve the two separate stationary connector
occurrences of the same move. Calling this law at a reversed ordinal does
not quotient arbitrary equal coordinates or reorder the original phases.
-/
public theorem liftParameterEdgePhase_get {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {start finish : UnitVertex} (chain : UnitChain degree degreeTwo start finish)
    (index : Fin (Polygon.Chain.edges start.value chain.liftParameterVertices).length) :
    let phase := chain.liftParameterEdgePhase index
    let edge := (Polygon.Chain.edges start.value chain.vertices).get phase.1
    (Polygon.Chain.edges start.value chain.liftParameterVertices).get index =
      [edge, (edge.2, edge.2), (edge.2, edge.2)].get phase.2 := by
  let moves := Polygon.Chain.edges start.value chain.vertices
  let phases := fun edge : Canonical × Canonical => [edge, (edge.2, edge.2), (edge.2, edge.2)]
  let phase := chain.liftParameterEdgePhase index
  let coded := Fin.cast (liftParameterEdges_length chain) index
  have positive : 0 < (3 : Nat) := by decide
  have codeRead : 3 * phase.1.val + phase.2.val = index.val :=
    congrArg Fin.val (Fin.Product.Code.encode_decode positive coded)
  have ordinal : index.val = phase.1.val * 3 + phase.2.val :=
    Eq.trans codeRead.symm (congrArg (fun offset => offset + phase.2.val) (Nat.mul_comm 3 phase.1.val))
  have expansion := liftParameterEdges_blocks chain
  have bounded : phase.1.val * 3 + phase.2.val < (moves.flatMap phases).length :=
    List.Flatten.flatMap_index_lt moves phases 3 (fun _ _ => rfl) phase.1 phase.2
  have read := getElem_congr expansion ordinal index.isLt
  exact Eq.trans read (List.Flatten.getElem_flatMap_uniform moves phases 3 (fun _ _ => rfl)
    phase.1.val phase.1.isLt phase.2.val phase.2.isLt bounded)

/-- At the original final lifted occurrence, the phase is the last stationary connector. -/
public theorem liftParameterEdgePhase_last {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {start finish : UnitVertex} (chain : UnitChain degree degreeTwo start finish)
    (index : Fin (Polygon.Chain.edges start.value chain.liftParameterVertices).length)
    (last : index.val + 1 = (Polygon.Chain.edges start.value chain.liftParameterVertices).length) :
    (chain.liftParameterEdgePhase index).2 = Fin.last 2 := by
  have expanded := last.trans (liftParameterEdges_length chain)
  let moves := Polygon.Chain.edges start.value chain.vertices
  have count : index.val + 1 = 3 * moves.length := expanded
  apply Fin.ext
  change index.val % 3 = 2
  match countRead : moves.length with
  | 0 =>
    have impossible : index.val + 1 = 0 := count.trans (congrArg (3 * ·) countRead)
    exact (Nat.noConfusion impossible)
  | previous + 1 =>
    have total : index.val + 1 = 3 * (previous + 1) := count.trans (congrArg (3 * ·) countRead)
    have ordinal : index.val = 3 * previous + 2 := by omega0
    exact (congrArg (· % 3) ordinal).trans
      ((Nat.Remainder.mul_add_mod 3 previous 2).trans rfl)

/-- The original final two lifted edges are the rebase and robust copies of the same terminal vertex.

Their retained phase ordinals differ, and their decoded move index is the
same original last move. This compares their literal directed endpoints.
-/
public theorem liftParameterEdges_final_connectors_eq {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {start finish : UnitVertex} (chain : UnitChain degree degreeTwo start finish)
    (previous final : Fin (Polygon.Chain.edges start.value chain.liftParameterVertices).length)
    (following : previous.val + 1 = final.val)
    (last : final.val + 1 = (Polygon.Chain.edges start.value chain.liftParameterVertices).length) :
    (Polygon.Chain.edges start.value chain.liftParameterVertices).get previous =
      (Polygon.Chain.edges start.value chain.liftParameterVertices).get final := by
  let moves := Polygon.Chain.edges start.value chain.vertices
  let previousPhase := chain.liftParameterEdgePhase previous
  let finalPhase := chain.liftParameterEdgePhase final
  have count : final.val + 1 = 3 * moves.length := last.trans (liftParameterEdges_length chain)
  match countRead : moves.length with
  | 0 =>
    have impossible : final.val + 1 = 0 := count.trans (congrArg (3 * ·) countRead)
    exact Nat.noConfusion impossible
  | earlier + 1 =>
    have total : final.val + 1 = 3 * (earlier + 1) := count.trans (congrArg (3 * ·) countRead)
    have previousRead : previous.val = 3 * earlier + 1 := by omega0
    have finalRead : final.val = 3 * earlier + 2 := by omega0
    have previousSlot : previousPhase.2 = (1 : Fin 3) := by
      apply Fin.ext
      change previous.val % 3 = 1
      exact (congrArg (· % 3) previousRead).trans
        ((Nat.Remainder.mul_add_mod 3 earlier 1).trans rfl)
    have finalSlot : finalPhase.2 = Fin.last 2 := liftParameterEdgePhase_last chain final last
    have sameMove : previousPhase.1 = finalPhase.1 := by
      apply Fin.ext
      change previous.val / 3 = final.val / 3
      have first := (congrArg (· / 3) previousRead).trans
        ((Nat.Division.mul_add_div (by decide : 0 < 3) earlier 1).trans (Nat.add_zero earlier))
      have last := (congrArg (· / 3) finalRead).trans
        ((Nat.Division.mul_add_div (by decide : 0 < 3) earlier 2).trans (Nat.add_zero earlier))
      exact first.trans last.symm
    let firstEdge := moves.get previousPhase.1
    let lastEdge := moves.get finalPhase.1
    have readsPrevious : (Polygon.Chain.edges start.value chain.liftParameterVertices).get previous =
        (firstEdge.2, firstEdge.2) :=
      (liftParameterEdgePhase_get chain previous).trans (congrArg
        (fun slot : Fin 3 => [firstEdge, (firstEdge.2, firstEdge.2), (firstEdge.2, firstEdge.2)].get slot)
        previousSlot)
    have readsFinal : (Polygon.Chain.edges start.value chain.liftParameterVertices).get final =
        (lastEdge.2, lastEdge.2) :=
      (liftParameterEdgePhase_get chain final).trans (congrArg
        (fun slot : Fin 3 => [lastEdge, (lastEdge.2, lastEdge.2), (lastEdge.2, lastEdge.2)].get slot)
        finalSlot)
    exact readsPrevious.trans ((congrArg (fun index => ((moves.get index).2, (moves.get index).2))
      sameMove).trans readsFinal.symm)

/-- The original move edge and source words have the same retained ordinals. -/
public theorem originalParameterEdges_length {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {start finish : UnitVertex} (chain : UnitChain degree degreeTwo start finish) :
    (Polygon.Chain.edges start.value chain.vertices).length = chain.sourceVertices.length := by
  have reading := congrArg List.length (sourceVertices_edges chain)
  have sourceCount := List.Map.length_map (fun vertex : UnitVertex => vertex.value) chain.sourceVertices
  have edgeCount := List.Map.length_map Prod.fst (Polygon.Chain.edges start.value chain.vertices)
  exact Eq.trans edgeCount.symm (Eq.trans reading.symm sourceCount)

/-- The third-to-last lifted edge is the original final moving-phase chord. -/
public theorem liftParameterEdgePhase_final_chord {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {start finish : UnitVertex} (chain : UnitChain degree degreeTwo start finish)
    (index : Fin (Polygon.Chain.edges start.value chain.liftParameterVertices).length)
    (last : index.val + 3 = (Polygon.Chain.edges start.value chain.liftParameterVertices).length) :
    (chain.liftParameterEdgePhase index).2 = (0 : Fin 3) := by
  let moves := Polygon.Chain.edges start.value chain.vertices
  have count : index.val + 3 = 3 * moves.length := last.trans (liftParameterEdges_length chain)
  apply Fin.ext
  change index.val % 3 = 0
  match countRead : moves.length with
  | 0 =>
    have impossible : index.val + 3 = 0 := count.trans (congrArg (3 * ·) countRead)
    exact Nat.noConfusion impossible
  | earlier + 1 =>
    have total : index.val + 3 = 3 * (earlier + 1) := count.trans (congrArg (3 * ·) countRead)
    have ordinal : index.val = 3 * earlier + 0 := by omega0
    exact (congrArg (· % 3) ordinal).trans ((Nat.Remainder.mul_add_mod 3 earlier 0).trans rfl)

/-- A moving lifted edge reads the original source vertex at its exact decoded move index. -/
public theorem liftParameterEdgePhase_source {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {start finish : UnitVertex} (chain : UnitChain degree degreeTwo start finish)
    (index : Fin (Polygon.Chain.edges start.value chain.liftParameterVertices).length)
    (moving : (chain.liftParameterEdgePhase index).2 = (0 : Fin 3)) :
    let ordinal := Fin.cast (originalParameterEdges_length chain) (chain.liftParameterEdgePhase index).1
    ((Polygon.Chain.edges start.value chain.liftParameterVertices).get index).1 =
      (chain.sourceVertices.get ordinal).value := by
  let moves := Polygon.Chain.edges start.value chain.vertices
  let phase := chain.liftParameterEdgePhase index
  let ordinal := Fin.cast (originalParameterEdges_length chain) phase.1
  let edge := moves.get phase.1
  let sources := chain.sourceVertices
  let points := sources.map (fun vertex => vertex.value)
  have sourceBound : ordinal.val < points.length :=
    ordinal.isLt.trans_eq (List.Map.length_map (fun vertex => vertex.value) sources).symm
  have edgeBound : phase.1.val < (moves.map Prod.fst).length :=
    phase.1.isLt.trans_eq (List.Map.length_map Prod.fst moves).symm
  have vertex := List.Map.getElem_map (fun vertex => vertex.value) sources ordinal.val ordinal.isLt sourceBound
  have endpoint := List.Map.getElem_map Prod.fst moves phase.1.val phase.1.isLt edgeBound
  have maps : points[ordinal.val]'sourceBound = (moves.map Prod.fst)[phase.1.val]'edgeBound :=
    getElem_congr (sourceVertices_edges chain) rfl sourceBound
  have phaseRead : (Polygon.Chain.edges start.value chain.liftParameterVertices).get index = edge :=
    (liftParameterEdgePhase_get chain index).trans
      (congrArg (fun slot : Fin 3 => [edge, (edge.2, edge.2), (edge.2, edge.2)].get slot) moving)
  exact (congrArg Prod.fst phaseRead).trans (endpoint.symm.trans (maps.symm.trans vertex))

end Purelib.RootIsolation.Power.Unit.Chain.Basic.UnitChain
