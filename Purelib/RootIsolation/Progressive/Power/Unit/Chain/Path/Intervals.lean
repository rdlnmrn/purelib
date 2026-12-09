module

import Purelib.RootIsolation.Progressive.Power.Unit.Chain.Path.Preparation
public import Purelib.RootIsolation.Progressive.Power.Unit.Chain.Path.Products
public import Purelib.RootIsolation.Progressive.Power.PreparedPath.Lift.Endpoints
import Purelib.RootIsolation.Power.Unit.Chain.Vertices
import Purelib.RootIsolation.Progressive.Power.Unit.Chain.Lift
import Purelib.RootIsolation.Progressive.Power.Unit.Lift.Vertices
import Purelib.Data.List.Membership
import Purelib.RootIsolation.Power.Unit.Move.Budget
import Purelib.RootIsolation.Progressive.Chamber.Path.Transport
import Purelib.RootIsolation.Progressive.Power.Unit.Move.Path.Products
import Purelib.RootIsolation.Progressive.Power.Unit.Rebase.Matching.Preparation
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Polynomial.Power.Gaussian.Reference

/-!
# Intervals of the original retained unit-chain path

Bounded source positions select an interval of the same saved edge fold.
The original source preparations and edge entries remain the parents;
whole-path identities preserve the prefix, interval and suffix order.
-/

public section

namespace Purelib.RootIsolation.Power.Unit.Chain.Basic.UnitChain.EdgeEntries

open Purelib
open Purelib.Data
open Purelib.Data.Nat.Positive (RootDegree)
open Purelib.Geometry.Gaussian.UnitCircle.Basic (UnitVertex)
open Purelib.RootIsolation.Progressive.Chamber.Path.Basic (ChamberPath)
open Purelib.RootIsolation.Progressive.Power.Unit.Move.Path
open Purelib.RootIsolation.Power.Unit.Move.Budget (UnitMoveSmall)
open Purelib.RootIsolation.Progressive.Power.Unit.Rebase.Matching.Preparation (selected)
open Purelib.Polynomial.Power.Gaussian (reference_degree)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Gaussian.Norm.Nonzero (nonzero_of_normSq_eq_one)
open Purelib.RootIsolation.Progressive.Chamber.Frame (ChamberFrame)
open Purelib.RootIsolation.Progressive.Power

/-- Read the actual cached path between two ordered original source occurrences.

Structural recursion discards only the prefix before the first occurrence.
The retained paths between the two positions are appended in their original
order, including stationary cons cells. No edge or endpoint is prepared.
-/
@[expose] def between {degree : RootDegree} {degreeTwo : 2 ≤ degree.value} :
    {start finish : UnitVertex} → (chain : UnitChain degree degreeTwo start finish) →
      (entries : SourcePreparations chain) → (terminal : UnitVertex.Prepared finish degree degreeTwo) →
      (edges : EdgeEntries chain entries terminal) → (first last : Fin chain.sourceVertices.length) →
      first.val ≤ last.val →
        ChamberPath (List.DependentProduct.get chain.sourceVertices entries first).frame.val
          (List.DependentProduct.get chain.sourceVertices entries last).frame.val
  | _, _, .nil _, _, _, _, first, _, _ => Fin.elim0 first
  | _, _, .cons small remaining, entries, terminal, edges, ⟨0, _⟩, last, _ =>
      sourcePrefix (.cons small remaining) entries terminal edges last
  | _, _, .cons _ _, _, _, _, ⟨first + 1, _⟩, ⟨0, _⟩, ordered =>
      (Nat.not_succ_le_zero first ordered).elim
  | _, _, .cons _ remaining, entries, terminal, edges,
      ⟨first + 1, firstBound⟩, ⟨last + 1, lastBound⟩, ordered =>
      between remaining entries.2 terminal edges.2
        ⟨first, Nat.lt_of_succ_lt_succ firstBound⟩
        ⟨last, Nat.lt_of_succ_lt_succ lastBound⟩ (Nat.le_of_succ_le_succ ordered)

/-- The actual interval from the first source occurrence is the original retained prefix path.

The bounded source index has value zero. Structural elimination uses the
same original chain and source/edge tails, including stationary cons cells;
only the complete endpoint types may differ before that scalar readback.
-/
theorem between_zero_heq {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {start finish : UnitVertex} (chain : UnitChain degree degreeTwo start finish)
    (entries : SourcePreparations chain) (terminal : UnitVertex.Prepared finish degree degreeTwo)
    (edges : EdgeEntries chain entries terminal) (first last : Fin chain.sourceVertices.length)
    (ordered : first.val ≤ last.val) (zero : first.val = 0) :
    HEq (between chain entries terminal edges first last ordered)
      (sourcePrefix chain entries terminal edges last) := by
  cases chain with
  | nil => exact Fin.elim0 first
  | cons small remaining =>
      cases first with
      | mk value bound =>
          cases value with
          | zero => exact HEq.rfl
          | succ value => exact Nat.noConfusion zero

/-- Appending the retained interval to its original prefix gives the same later prefix.

Both bounded endpoints refer to the original source-product entries. The
identity preserves every saved edge path and its append order rather than
comparing only their resulting index maps.
-/
theorem sourcePrefix_between {degree : RootDegree} {degreeTwo : 2 ≤ degree.value} :
    ∀ {start finish : UnitVertex} (chain : UnitChain degree degreeTwo start finish)
      (entries : SourcePreparations chain) (terminal : UnitVertex.Prepared finish degree degreeTwo)
      (edges : EdgeEntries chain entries terminal) (first last : Fin chain.sourceVertices.length)
      (ordered : first.val ≤ last.val),
      (sourcePrefix chain entries terminal edges first).append
        (between chain entries terminal edges first last ordered) =
          sourcePrefix chain entries terminal edges last
  | _, _, .nil _, _, _, _, first, _, _ => Fin.elim0 first
  | _, _, .cons _ _, _, _, _, ⟨0, _⟩, _, _ => rfl
  | _, _, .cons _ _, _, _, _, ⟨first + 1, _⟩, ⟨0, _⟩, ordered =>
      (Nat.not_succ_le_zero first ordered).elim
  | _, _, .cons _ remaining, entries, terminal, edges,
      ⟨first + 1, firstBound⟩, ⟨last + 1, lastBound⟩, ordered => by
      let left : Fin remaining.sourceVertices.length := ⟨first, Nat.lt_of_succ_lt_succ firstBound⟩
      let right : Fin remaining.sourceVertices.length := ⟨last, Nat.lt_of_succ_lt_succ lastBound⟩
      have retained := sourcePrefix_between remaining entries.2 terminal edges.2 left right
        (Nat.le_of_succ_le_succ ordered)
      exact (ChamberPath.append_assoc edges.1.path
        (sourcePrefix remaining entries.2 terminal edges.2 left)
        (between remaining entries.2 terminal edges.2 left right (Nat.le_of_succ_le_succ ordered))).trans
          (congrArg (fun path => edges.1.path.append path) retained)

/-- The head edge's saved path reaches its same retained target degree occurrence. -/
private theorem head_targetIndex {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {firstVertex lastVertex : UnitVertex}
    {small : UnitMoveSmall firstVertex.unit lastVertex.unit degree degreeTwo}
    (first : UnitVertex.Prepared firstVertex degree degreeTwo)
    (last : UnitVertex.Prepared lastVertex degree degreeTwo)
    (edge : Preparation.Prepared firstVertex.unit lastVertex.unit degree degreeTwo small
      first.frame last.canonical last.frame) (index : Fin degree.value) :
    last.degreeIndex (edge.path.finalIndex (Fin.cast first.frame_degree.symm index)) =
      Fin.cast (reference_degree lastVertex.value degree) (selected (edge.get index).selection) := by
  let sourceIndex := Fin.cast first.frame_degree.symm index
  have retained := edge.finalIndex sourceIndex
  have original := unitSmallMovePath_finalIndex_degree firstVertex.unit lastVertex.unit degree degreeTwo small
    (Fin.cast (congrArg (fun frame => frame.degree) first.frame.property) sourceIndex)
  have selectedRead := (edge.get index).selected_eq
  apply Fin.ext
  exact (congrArg Fin.val retained).trans
    ((congrArg Fin.val original).trans (congrArg Fin.val selectedRead).symm)

/-- The saved rebase selection is the final degree label of the actual edge.

The aligned phase retains the edge's move and rebase index readbacks. These
identify its selected entry with the target of the original saved path.
-/
theorem prepared_nextLabel_eq_head_targetIndex
    {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {firstVertex lastVertex : UnitVertex}
    {small : UnitMoveSmall firstVertex.unit lastVertex.unit degree degreeTwo}
    (first : UnitVertex.Prepared firstVertex degree degreeTwo)
    (last : UnitVertex.Prepared lastVertex degree degreeTwo)
    (edge : Preparation.Prepared firstVertex.unit lastVertex.unit degree degreeTwo small
      first.frame last.canonical last.frame)
    (phases : edge.Phases)
    (aligned : (⟨edge, phases⟩ : (prepared : Preparation.Prepared
        firstVertex.unit lastVertex.unit degree degreeTwo small first.frame last.canonical last.frame) ×
          prepared.Phases) =
      Preparation.prepareWithPhases firstVertex.unit lastVertex.unit degree degreeTwo small
        first.frame last.canonical last.frame first.sourceOwners last.sourceStates)
    (index : Fin degree.value) :
    Fin.cast ((congrArg ChamberFrame.degree last.canonical.frame_eq).trans
      (Frame.Basic.chamberFrame_degree (nonzero_of_normSq_eq_one lastVertex.unit) degree degreeTwo))
      (phases.rebaseIndex (Fin.cast first.frame_degree.symm index)) =
    last.degreeIndex (edge.path.finalIndex (Fin.cast first.frame_degree.symm index)) := by
  let sourceIndex := Fin.cast first.frame_degree.symm index
  let retained : {value : (prepared : Preparation.Prepared firstVertex.unit lastVertex.unit degree degreeTwo small
        first.frame last.canonical last.frame) × prepared.Phases //
      value = Preparation.prepareWithPhases firstVertex.unit lastVertex.unit degree degreeTwo small
        first.frame last.canonical last.frame first.sourceOwners last.sourceStates} := ⟨⟨edge, phases⟩, aligned⟩
  have moved : Fin.cast (reference_degree lastVertex.value degree) (phases.moveIndex sourceIndex) = index := by
    have read := Preparation.Prepared.Phases.prepared_moveIndex
      first.sourceOwners last.sourceStates retained sourceIndex
    apply Fin.ext
    exact congrArg Fin.val read
  have isolated := Preparation.Prepared.Phases.prepared_rebaseIndex
    first.sourceOwners last.sourceStates retained sourceIndex
  change Fin.cast (congrArg ChamberFrame.degree last.canonical.frame_eq)
      (phases.rebaseIndex sourceIndex) =
    selected ((edge.get (Fin.cast (reference_degree lastVertex.value degree)
      (phases.moveIndex sourceIndex))).selection) at isolated
  rewrite [moved] at isolated
  have pathRead := head_targetIndex first last edge index
  apply Fin.ext
  exact (congrArg Fin.val isolated).trans (congrArg Fin.val pathRead).symm

/-- The selected phase label continues through the original tail path.

Starting the retained tail at the chosen rebase label yields the same terminal
degree occurrence as the saved complete head-and-tail path.
-/
theorem prepared_nextLabel_tail_action
    {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {source middle finish : UnitVertex}
    (small : UnitMoveSmall source.unit middle.unit degree degreeTwo)
    (remaining : UnitChain degree degreeTwo middle finish)
    (entries : SourcePreparations (.cons small remaining))
    (terminal : UnitVertex.Prepared finish degree degreeTwo)
    (edges : EdgeEntries (.cons small remaining) entries terminal)
    (phases : Phases (.cons small remaining) entries terminal edges)
    (aligned : Phases.FromPreparation (.cons small remaining) entries terminal edges phases)
    (index : Fin degree.value) :
    let target := startPreparation remaining entries.2 terminal
    let nextLabel := Fin.cast ((congrArg ChamberFrame.degree target.canonical.frame_eq).trans
      (Frame.Basic.chamberFrame_degree (nonzero_of_normSq_eq_one middle.unit) degree degreeTwo))
      (phases.1.rebaseIndex (Fin.cast entries.1.frame_degree.symm index))
    terminal.degreeIndex ((path remaining entries.2 terminal edges.2).finalIndex
      (Fin.cast target.frame_degree.symm nextLabel)) =
    terminal.degreeIndex ((path (.cons small remaining) entries terminal edges).finalIndex
      (Fin.cast entries.1.frame_degree.symm index)) := by
  let target := startPreparation remaining entries.2 terminal
  let initial := Fin.cast entries.1.frame_degree.symm index
  let nextLabel := Fin.cast ((congrArg ChamberFrame.degree target.canonical.frame_eq).trans
      (Frame.Basic.chamberFrame_degree (nonzero_of_normSq_eq_one middle.unit) degree degreeTwo))
      (phases.1.rebaseIndex initial)
  have chosen : nextLabel = target.degreeIndex (edges.1.path.finalIndex initial) :=
    prepared_nextLabel_eq_head_targetIndex entries.1 target edges.1 phases.1
      (Phases.fromPreparation_head small remaining entries terminal edges phases aligned) index
  have entry : Fin.cast target.frame_degree.symm nextLabel = edges.1.path.finalIndex initial := by
    apply Fin.ext
    have valueRead := congrArg Fin.val chosen
    change nextLabel.val = (Fin.cast target.frame_degree (edges.1.path.finalIndex initial)).val at valueRead
    rewrite [Fin.val_cast] at valueRead
    rewrite [Fin.val_cast]
    exact valueRead
  have joined := edges.1.path.finalIndex_append (path remaining entries.2 terminal edges.2) initial
  exact (congrArg (fun current => terminal.degreeIndex
    ((path remaining entries.2 terminal edges.2).finalIndex current)) entry).trans
      (congrArg terminal.degreeIndex joined.symm)

/-- Compare one saved head edge using the target index of its retained path followed by the empty tail. -/
private def headOutputComparison {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {firstVertex lastVertex : UnitVertex}
    {small : UnitMoveSmall firstVertex.unit lastVertex.unit degree degreeTwo}
    (first : UnitVertex.Prepared firstVertex degree degreeTwo)
    (last : UnitVertex.Prepared lastVertex degree degreeTwo)
    (edge : Preparation.Prepared firstVertex.unit lastVertex.unit degree degreeTwo small
      first.frame last.canonical last.frame) (roots : Preparation.Prepared.Roots edge last.roots)
    (index : Fin degree.value)
    (canonical :
      let reached := last.degreeIndex
        ((edge.path.append (.nil last.frame.val)).finalIndex (Fin.cast first.frame_degree.symm index))
      {value : GeometricApproximation // value = (last.canonical.root last.roots reached).geometric})
    (targetStart sourceStart : Nat) {epsilon : Rat.Fraction.Rational} (positive : 0 < epsilon) :
    let reached := last.degreeIndex
      ((edge.path.append (.nil last.frame.val)).finalIndex (Fin.cast first.frame_degree.symm index))
    Equivalence.Comparison (last.robustRoots.get reached).output.val.toApproximation
      (first.robustRoots.get index).output.val.toApproximation targetStart sourceStart
      (2 * (epsilon + (128 * normSq (lastVertex.value - firstVertex.value) + epsilon))) := by
  let sourceIndex := Fin.cast first.frame_degree.symm index
  let reached := last.degreeIndex ((edge.path.append (.nil last.frame.val)).finalIndex sourceIndex)
  have targetRead : reached = Fin.cast (reference_degree lastVertex.value degree)
      (selected (edge.get index).selection) :=
    (congrArg last.degreeIndex (edge.path.finalIndex_append (.nil last.frame.val) sourceIndex)).trans
      (head_targetIndex first last edge index)
  let retainedCanonical : {value : GeometricApproximation // value =
      (last.canonical.root last.roots
        (Fin.cast (reference_degree lastVertex.value degree)
          (selected (edge.get index).selection))).geometric} :=
    ⟨canonical.val, canonical.property.trans
      (congrArg (fun current => (last.canonical.root last.roots current).geometric) targetRead)⟩
  let comparison := Preparation.Prepared.Roots.outputComparison first last edge roots index
    retainedCanonical targetStart sourceStart positive
  exact comparison.withSamples (last.robustRoots.get reached).output.val.toApproximation
    (first.robustRoots.get index).output.val.toApproximation
    (fun stage => congrArg (fun current => (last.robustRoots.get current).output.val.sample stage) targetRead)
    (fun _ => rfl)

/-- Compare the original robust outputs at two consecutive bounded source occurrences.

The original source, edge and root tails are consumed together. The target
degree occurrence is the actual saved interval action, and its supplied
canonical output is transported only through that scalar index equality.
Both observation starts and the positive movement allowance remain explicit.
-/
def adjacentOutputComparison {degree : RootDegree} {degreeTwo : 2 ≤ degree.value} :
    ∀ {start finish : UnitVertex} (chain : UnitChain degree degreeTwo start finish)
      (entries : SourcePreparations chain) (terminal : UnitVertex.Prepared finish degree degreeTwo)
      (edges : EdgeEntries chain entries terminal) (_roots : RootEntries chain entries terminal edges)
      (first last : Fin chain.sourceVertices.length) (ordered : first.val ≤ last.val)
      (_adjacent : last.val = first.val + 1) (index : Fin degree.value)
      (_canonical :
        let source := List.DependentProduct.get chain.sourceVertices entries first
        let target := List.DependentProduct.get chain.sourceVertices entries last
        let targetIndex := target.degreeIndex
          ((between chain entries terminal edges first last ordered).finalIndex
            (Fin.cast source.frame_degree.symm index))
        {value : GeometricApproximation // value = (target.canonical.root target.roots targetIndex).geometric})
      (targetStart sourceStart : Nat) {epsilon : Rat.Fraction.Rational} (_positive : 0 < epsilon),
      let source := List.DependentProduct.get chain.sourceVertices entries first
      let target := List.DependentProduct.get chain.sourceVertices entries last
      let targetIndex := target.degreeIndex
        ((between chain entries terminal edges first last ordered).finalIndex
          (Fin.cast source.frame_degree.symm index))
      Equivalence.Comparison (target.robustRoots.get targetIndex).output.val.toApproximation
        (source.robustRoots.get index).output.val.toApproximation targetStart sourceStart
        (2 * (epsilon + (128 * normSq
          ((chain.sourceVertices.get last).value - (chain.sourceVertices.get first).value) + epsilon)))
  | _, _, .nil _, _, _, _, _, first, _, _, _, _, _, _, _, _, _ => Fin.elim0 first
  | _, _, .cons _ _, _, _, _, _, ⟨0, _⟩, ⟨0, _⟩, _, adjacent, _, _, _, _, _, _ =>
      Nat.noConfusion adjacent
  | _, _, .cons _ remaining, entries, terminal, edges, roots,
      ⟨0, _⟩, ⟨last + 1, lastBound⟩, _, adjacent, index, canonical, targetStart, sourceStart, _, positive => by
      have zero : last = 0 := Nat.succ.inj adjacent
      cases zero
      cases remaining with
      | nil => exact (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ lastBound)).elim
      | cons nextSmall rest =>
          exact headOutputComparison entries.1 entries.2.1 edges.1 roots.1 index canonical
            targetStart sourceStart positive
  | _, _, .cons _ _, _, _, _, _, ⟨first + 1, _⟩, ⟨0, _⟩, ordered, _, _, _, _, _, _, _ =>
      (Nat.not_succ_le_zero first ordered).elim
  | _, _, .cons _ remaining, entries, terminal, edges, roots,
      ⟨first + 1, firstBound⟩, ⟨last + 1, lastBound⟩, ordered, adjacent, index, canonical,
      targetStart, sourceStart, _, positive =>
      adjacentOutputComparison remaining entries.2 terminal edges.2 roots.2
        ⟨first, Nat.lt_of_succ_lt_succ firstBound⟩ ⟨last, Nat.lt_of_succ_lt_succ lastBound⟩
        (Nat.le_of_succ_le_succ ordered) (Nat.succ.inj adjacent) index canonical
        targetStart sourceStart positive

/-- The original suffix begins with this same retained interval and the later suffix.

The source and edge-product tails remain the supplied values. In particular,
the later source preparation is shared by the two actual path pieces.
-/
theorem between_append_suffix {degree : RootDegree} {degreeTwo : 2 ≤ degree.value} :
    ∀ {start finish : UnitVertex} (chain : UnitChain degree degreeTwo start finish)
      (entries : SourcePreparations chain) (terminal : UnitVertex.Prepared finish degree degreeTwo)
      (edges : EdgeEntries chain entries terminal) (first last : Fin chain.sourceVertices.length)
      (ordered : first.val ≤ last.val),
      (between chain entries terminal edges first last ordered).append
        (suffix chain entries terminal edges last) = suffix chain entries terminal edges first
  | _, _, .nil _, _, _, _, first, _, _ => Fin.elim0 first
  | _, _, .cons small remaining, entries, terminal, edges, ⟨0, _⟩, last, _ =>
      sourcePrefix_append_suffix (.cons small remaining) entries terminal edges last
  | _, _, .cons _ _, _, _, _, ⟨first + 1, _⟩, ⟨0, _⟩, ordered =>
      (Nat.not_succ_le_zero first ordered).elim
  | _, _, .cons _ remaining, entries, terminal, edges,
      ⟨first + 1, firstBound⟩, ⟨last + 1, lastBound⟩, ordered =>
      between_append_suffix remaining entries.2 terminal edges.2
        ⟨first, Nat.lt_of_succ_lt_succ firstBound⟩
        ⟨last, Nat.lt_of_succ_lt_succ lastBound⟩ (Nat.le_of_succ_le_succ ordered)

/-- The prefix, retained interval and suffix reconstruct the whole original cached fold.

No stationary occurrence is removed. The equality is between the actual
assembled paths, not an assumed winding or endpoint-action agreement.
-/
theorem path_split {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {start finish : UnitVertex} (chain : UnitChain degree degreeTwo start finish)
    (entries : SourcePreparations chain) (terminal : UnitVertex.Prepared finish degree degreeTwo)
    (edges : EdgeEntries chain entries terminal) (first last : Fin chain.sourceVertices.length)
    (ordered : first.val ≤ last.val) :
    (sourcePrefix chain entries terminal edges first).append
      ((between chain entries terminal edges first last ordered).append
        (suffix chain entries terminal edges last)) = path chain entries terminal edges :=
  (congrArg (fun remaining => (sourcePrefix chain entries terminal edges first).append remaining)
    (between_append_suffix chain entries terminal edges first last ordered)).trans
      (sourcePrefix_append_suffix chain entries terminal edges first)

/-- The same saved move and root entries at a supplied actual target preparation.

The pair keeps the original transported move and its saved root assignment
under one target-preparation parent. Transport changes that parent index
once without separating or reconstructing either retained cache.
-/
private def EdgeData {degree : RootDegree} {degreeTwo : 2 ≤ degree.value} {source target : UnitVertex}
    (small : UnitMoveSmall source.unit target.unit degree degreeTwo)
    (first : UnitVertex.Prepared source degree degreeTwo) (last : UnitVertex.Prepared target degree degreeTwo) :=
  (edge : Preparation.Prepared source.unit target.unit degree degreeTwo small first.frame last.canonical last.frame) ×
    Preparation.Prepared.Roots edge last.roots

/-- Change only the whole target-preparation index of the same saved edge and root tuple. -/
private def retargetEdge {degree : RootDegree} {degreeTwo : 2 ≤ degree.value} {source target : UnitVertex}
    {small : UnitMoveSmall source.unit target.unit degree degreeTwo}
    {first : UnitVertex.Prepared source degree degreeTwo}
    {before after : UnitVertex.Prepared target degree degreeTwo} (same : before = after)
    (value : EdgeData small first after) : EdgeData small first before :=
  Eq.mpr (congrArg (EdgeData small first) same) value

/-- Appending the same actual tail preserves the whole path through both retained endpoint transports. -/
private theorem retarget_append_heq
    {degree : RootDegree} {degreeTwo : 2 ≤ degree.value} {source target : UnitVertex}
    {small : UnitMoveSmall source.unit target.unit degree degreeTwo}
    {first : UnitVertex.Prepared source degree degreeTwo}
    {before after : UnitVertex.Prepared target degree degreeTwo} (same : before = after)
    (value : EdgeData small first after)
    (beforeFinish afterFinish : (vertex : UnitVertex) × UnitVertex.Prepared vertex degree degreeTwo)
    (finishRead : beforeFinish = afterFinish)
    (left : ChamberPath before.frame.val beforeFinish.2.frame.val)
    (right : ChamberPath after.frame.val afterFinish.2.frame.val) (equal : HEq left right) :
    HEq ((retargetEdge same value).1.path.append left) (value.1.path.append right) := by
  cases same
  cases finishRead
  exact heq_of_eq (congrArg (fun tail => value.1.path.append tail) (eq_of_heq equal))

set_option genInjectivity false in
/-- The exact empty-prefix branch over one retained whole endpoint cache.

This private structure matches Prefix at its zero source occurrence. Its whole
endpoint equality permits index transport while keeping the supplied vertex
and preparation as numerical values.
-/
private structure EmptyPrefix {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    (original : (vertex : UnitVertex) × UnitVertex.Prepared vertex degree degreeTwo) : Type 2 where
  /-- The retained endpoint vertex and preparation matching the original entry. -/
  endpointData : {value : (vertex : UnitVertex) × UnitVertex.Prepared vertex degree degreeTwo // value = original}
  /-- The empty unit chain segment and its paired nil-chain identity. -/
  segmentData : {value : UnitChain degree degreeTwo original.1 endpointData.val.1 //
    (⟨endpointData.val.1, value⟩ : (finish : UnitVertex) × UnitChain degree degreeTwo original.1 finish) =
      ⟨original.1, UnitChain.nil original.1⟩}
  /-- The source preparations along the empty chain segment. -/
  sources : SourcePreparations segmentData.val
  /-- The prepared chain view indexed by the stored endpoint values. -/
  saved : Prepared segmentData.val sources endpointData.val.2
  /-- The root entries together with start-preparation and nil-path identities. -/
  rootsData : {_roots : RootEntries segmentData.val sources endpointData.val.2 saved.edges //
    startPreparation segmentData.val sources endpointData.val.2 = original.2 ∧
      HEq saved.path (ChamberPath.nil original.2.frame.val)}

/-- Retain the supplied endpoint in the empty branch, transporting only the original endpoint index. -/
private def emptyPrefix {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    (selected original : (vertex : UnitVertex) × UnitVertex.Prepared vertex degree degreeTwo)
    (same : selected = original) : EmptyPrefix original := by
  let segment := UnitChain.nil (degree := degree) (degreeAtLeastTwo := degreeTwo) selected.1
  let saved : Prepared segment PUnit.unit selected.2 :=
    ⟨PUnit.unit, .nil selected.2.frame.val, rfl⟩
  let retained : EmptyPrefix selected :=
    ⟨⟨selected, rfl⟩, ⟨segment, rfl⟩, PUnit.unit, saved, ⟨PUnit.unit, rfl, HEq.rfl⟩⟩
  exact Eq.rec (motive := fun endpoint _ => EmptyPrefix endpoint) retained same

set_option genInjectivity false in
/-- The original prepared prefix with its complete selected endpoint retained as data.

The endpoint stores both its UnitVertex and complete preparation. The actual
chain and every later cache are indexed by those retained values; complete
endpoint and chain readbacks preserve the original bounded source identity.
-/
structure Prefix {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {start finish : UnitVertex} (chain : UnitChain degree degreeTwo start finish)
    (entries : SourcePreparations chain) (terminal : UnitVertex.Prepared finish degree degreeTwo)
    (edges : EdgeEntries chain entries terminal) (position : Fin chain.sourceVertices.length) : Type 2 where
  /-- The stored finish vertex and preparation matching the original source-product entry. -/
  endpointData : {value : (vertex : UnitVertex) × UnitVertex.Prepared vertex degree degreeTwo //
    value = ⟨chain.sourceVertices.get position,
      List.DependentProduct.get chain.sourceVertices entries position⟩}
  /-- The retained prefix chain and its paired source-prefix identity. -/
  segmentData : {value : UnitChain degree degreeTwo start endpointData.val.1 //
    (⟨endpointData.val.1, value⟩ : (last : UnitVertex) × UnitChain degree degreeTwo start last) =
      ⟨chain.sourceVertices.get position, chain.sourcePrefix position⟩}
  /-- The same retained source-preparation prefix. -/
  sources : SourcePreparations segmentData.val
  /-- The original prepared-chain view indexed by its stored endpoint values. -/
  saved : Prepared segmentData.val sources endpointData.val.2
  /-- The original root and assignment prefix with start and path identities. -/
  rootsData : {_roots : RootEntries segmentData.val sources endpointData.val.2 saved.edges //
    startPreparation segmentData.val sources endpointData.val.2 = startPreparation chain entries terminal ∧
      HEq saved.path (sourcePrefix chain entries terminal edges position)}

/-- Prepend one original retained edge and root head to its complete prepared tail.

The tail supplies the actual stored finish vertex and preparation. This
nonrecursive construction keeps those values and the original head caches
together, with the same complete source, chain and path readbacks.
-/
private def prependPrefix {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {source middle finish : UnitVertex}
    (small : UnitMoveSmall source.unit middle.unit degree degreeTwo)
    (remaining : UnitChain degree degreeTwo middle finish)
    (entries : SourcePreparations (UnitChain.cons small remaining))
    (terminal : UnitVertex.Prepared finish degree degreeTwo)
    (edges : EdgeEntries (UnitChain.cons small remaining) entries terminal)
    (roots : RootEntries (UnitChain.cons small remaining) entries terminal edges)
    (position : Nat) (bound : position + 1 < (UnitChain.cons small remaining).sourceVertices.length)
    (tail : Prefix remaining entries.2 terminal edges.2 ⟨position, Nat.lt_of_succ_lt_succ bound⟩) :
    Prefix (UnitChain.cons small remaining) entries terminal edges ⟨position + 1, bound⟩ := by
  let position' : Fin remaining.sourceVertices.length := ⟨position, Nat.lt_of_succ_lt_succ bound⟩
  let endpoint := tail.endpointData
  let next := startPreparation remaining entries.2 terminal
  let original : EdgeData small entries.1 next := ⟨edges.1, roots.1⟩
  let head := retargetEdge tail.rootsData.property.1 original
  let segment := UnitChain.cons (target := endpoint.val.1) small tail.segmentData.val
  have segmentRead :
      (⟨endpoint.val.1, segment⟩ : (last : UnitVertex) × UnitChain degree degreeTwo source last) =
        ⟨(UnitChain.cons small remaining).sourceVertices.get ⟨position + 1, bound⟩,
          (UnitChain.cons small remaining).sourcePrefix ⟨position + 1, bound⟩⟩ :=
    congrArg (fun stored : (last : UnitVertex) × UnitChain degree degreeTwo middle last =>
      (⟨stored.1, UnitChain.cons (target := stored.1) small stored.2⟩ :
        (last : UnitVertex) × UnitChain degree degreeTwo source last)) tail.segmentData.property
  let sources : SourcePreparations segment := ⟨entries.1, tail.sources⟩
  let prefixEdges : EdgeEntries segment sources endpoint.val.2 := ⟨head.1, tail.saved.edges⟩
  let prefixPath := head.1.path.append tail.saved.path
  let saved : Prepared segment sources endpoint.val.2 :=
    ⟨prefixEdges, prefixPath, congrArg (fun rest => head.1.path.append rest) tail.saved.path_eq⟩
  have retained : HEq prefixPath
      (sourcePrefix (UnitChain.cons small remaining) entries terminal edges ⟨position + 1, bound⟩) :=
    retarget_append_heq tail.rootsData.property.1 original endpoint.val
      ⟨remaining.sourceVertices.get position',
        List.DependentProduct.get remaining.sourceVertices entries.2 position'⟩
      endpoint.property tail.saved.path
      (sourcePrefix remaining entries.2 terminal edges.2 position') tail.rootsData.property.2
  exact ⟨endpoint, ⟨segment, segmentRead⟩, sources, saved, ⟨⟨head.2, tail.rootsData.val⟩, rfl, retained⟩⟩

/-- Retain a prepared prefix using one supplied whole selected endpoint.

The same endpoint value travels through the original tails. Each new cons
uses its stored finish vertex explicitly, and each edge/root head is the
original retained pair. No source word or target lookup is performed here.
-/
def sourcePrefixPrepared {degree : RootDegree} {degreeTwo : 2 ≤ degree.value} :
    {start finish : UnitVertex} → (chain : UnitChain degree degreeTwo start finish) →
      (entries : SourcePreparations chain) → (terminal : UnitVertex.Prepared finish degree degreeTwo) →
      (edges : EdgeEntries chain entries terminal) → RootEntries chain entries terminal edges →
      (position : Fin chain.sourceVertices.length) →
      (selected : (vertex : UnitVertex) × UnitVertex.Prepared vertex degree degreeTwo) →
      selected = ⟨chain.sourceVertices.get position,
        List.DependentProduct.get chain.sourceVertices entries position⟩ →
          Prefix chain entries terminal edges position
  | _, _, .nil _, _, _, _, _, position, _, _ => Fin.elim0 position
  | source, _, .cons _ _, entries, _, _, _, ⟨0, _⟩, selected, read =>
      let empty := emptyPrefix selected ⟨source, entries.1⟩ read
      ⟨empty.endpointData, empty.segmentData, empty.sources, empty.saved, empty.rootsData⟩
  | _, _, .cons small remaining, entries, terminal, edges, roots,
      ⟨position + 1, bound⟩, selected, read =>
      let position' : Fin remaining.sourceVertices.length := ⟨position, Nat.lt_of_succ_lt_succ bound⟩
      let tail := sourcePrefixPrepared remaining entries.2 terminal edges.2 roots.2 position' selected read
      prependPrefix small remaining entries terminal edges roots position bound tail

namespace Prefix

variable {degree : RootDegree} {degreeTwo : 2 ≤ degree.value} {start finish : UnitVertex}
  {original : UnitChain degree degreeTwo start finish} {entries : SourcePreparations original}
  {terminal : UnitVertex.Prepared finish degree degreeTwo} {edges : EdgeEntries original entries terminal}
  {position : Fin original.sourceVertices.length}

/-- Read the actual stored finish vertex. -/
@[expose] def vertex (cache : Prefix original entries terminal edges position) : UnitVertex := cache.endpointData.val.1

/-- Read the actual retained prefix chain. -/
@[expose] def chain (cache : Prefix original entries terminal edges position) := cache.segmentData.val

/-- The complete endpoint-indexed chain is the same original bounded source prefix. -/
theorem chain_eq (cache : Prefix original entries terminal edges position) :
    (⟨cache.vertex, cache.chain⟩ : (last : UnitVertex) × UnitChain degree degreeTwo start last) =
      ⟨original.sourceVertices.get position, original.sourcePrefix position⟩ := cache.segmentData.property

/-- Read the same complete terminal preparation indexed by its stored vertex. -/
@[expose] def target (cache : Prefix original entries terminal edges position) := cache.endpointData.val.2

/-- The stored vertex and preparation are the same whole original source-product entry. -/
theorem target_eq (cache : Prefix original entries terminal edges position) :
    (⟨cache.vertex, cache.target⟩ : (vertex : UnitVertex) × UnitVertex.Prepared vertex degree degreeTwo) =
      ⟨original.sourceVertices.get position, List.DependentProduct.get original.sourceVertices entries position⟩ :=
  cache.endpointData.property

/-- Read the same original root and assignment prefix. -/
@[expose] def roots (cache : Prefix original entries terminal edges position) :
    RootEntries cache.chain cache.sources cache.target cache.saved.edges := cache.rootsData.val

/-- The prefix begins at the same complete original start preparation. -/
theorem start_eq (cache : Prefix original entries terminal edges position) :
    startPreparation cache.chain cache.sources cache.target = startPreparation original entries terminal :=
  cache.rootsData.property.1

/-- The prepared prefix retains the same original path, including stationary edges. -/
theorem path_heq (cache : Prefix original entries terminal edges position) :
    HEq cache.saved.path (sourcePrefix original entries terminal edges position) := cache.rootsData.property.2

end Prefix

end Purelib.RootIsolation.Power.Unit.Chain.Basic.UnitChain.EdgeEntries

namespace Purelib.RootIsolation.Power.Unit.Chain.Basic.UnitChain

open Purelib.Data.Nat.Positive (RootDegree)
open Purelib.Geometry.Gaussian.UnitCircle.Basic (UnitVertex)

/-- Retain the original unit moves between two ordered bounded source occurrences.

Structural recursion removes only the original prefix and terminal tail.
All intermediate unit vertices and small-move witnesses are unchanged,
including the original stationary cons occurrences.
-/
@[expose] def sourceInterval {degree : RootDegree} {degreeTwo : 2 ≤ degree.value} :
    {start finish : UnitVertex} → (chain : UnitChain degree degreeTwo start finish) →
      (first last : Fin chain.sourceVertices.length) → first.val ≤ last.val →
        UnitChain degree degreeTwo (chain.sourceVertices.get first) (chain.sourceVertices.get last)
  | _, _, .nil _, first, _, _ => Fin.elim0 first
  | _, _, .cons small remaining, ⟨0, _⟩, last, _ => (UnitChain.cons small remaining).sourcePrefix last
  | _, _, .cons _ _, ⟨first + 1, _⟩, ⟨0, _⟩, ordered => (Nat.not_succ_le_zero first ordered).elim
  | _, _, .cons _ remaining, ⟨first + 1, firstBound⟩, ⟨last + 1, lastBound⟩, ordered =>
      sourceInterval remaining ⟨first, Nat.lt_of_succ_lt_succ firstBound⟩
        ⟨last, Nat.lt_of_succ_lt_succ lastBound⟩ (Nat.le_of_succ_le_succ ordered)

end Purelib.RootIsolation.Power.Unit.Chain.Basic.UnitChain

namespace Purelib.RootIsolation.Power.Unit.Chain.Basic.UnitChain.EdgeEntries

open Purelib
open Purelib.Data
open Purelib.Data.Nat.Positive (RootDegree)
open Purelib.Geometry.Gaussian.UnitCircle.Basic (UnitVertex)

set_option genInjectivity false in
/-- The same original prepared interval with its complete selected endpoint retained as data.

The stored vertex and preparation index the actual chain, source product,
saved edges and roots. Complete endpoint and chain equalities preserve the
same original bounded source occurrences and the whole retained path.
-/
structure Interval {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {start finish : UnitVertex} (chain : UnitChain degree degreeTwo start finish)
    (entries : SourcePreparations chain) (terminal : UnitVertex.Prepared finish degree degreeTwo)
    (edges : EdgeEntries chain entries terminal) (first last : Fin chain.sourceVertices.length)
    (ordered : first.val ≤ last.val) : Type 2 where
  /-- The stored finish vertex and preparation matching the last source-product entry. -/
  endpointData : {value : (vertex : UnitVertex) × UnitVertex.Prepared vertex degree degreeTwo //
    value = ⟨chain.sourceVertices.get last,
      List.DependentProduct.get chain.sourceVertices entries last⟩}
  /-- The retained interval chain and its paired source-interval identity. -/
  segmentData : {value : UnitChain degree degreeTwo (chain.sourceVertices.get first) endpointData.val.1 //
    (⟨endpointData.val.1, value⟩ :
      (finish : UnitVertex) × UnitChain degree degreeTwo (chain.sourceVertices.get first) finish) =
        ⟨chain.sourceVertices.get last, chain.sourceInterval first last ordered⟩}
  /-- The retained interval's original source-preparation product. -/
  sources : SourcePreparations segmentData.val
  /-- The original prepared-chain value indexed by its stored endpoint values. -/
  saved : Prepared segmentData.val sources endpointData.val.2
  /-- The saved roots and assignments together with start and path identities. -/
  rootsData : {_roots : RootEntries segmentData.val sources endpointData.val.2 saved.edges //
    startPreparation segmentData.val sources endpointData.val.2 =
      List.DependentProduct.get chain.sourceVertices entries first ∧
        HEq saved.path (between chain entries terminal edges first last ordered)}

/-- Retain the same cached interval while carrying one whole selected endpoint through its tails.

The original source, edge and root tails are discarded together before
the first occurrence. The zero-first branch uses the same supplied vertex
and preparation without another source word or endpoint lookup.
-/
def betweenPrepared {degree : RootDegree} {degreeTwo : 2 ≤ degree.value} :
    {start finish : UnitVertex} → (chain : UnitChain degree degreeTwo start finish) →
      (entries : SourcePreparations chain) → (terminal : UnitVertex.Prepared finish degree degreeTwo) →
      (edges : EdgeEntries chain entries terminal) → RootEntries chain entries terminal edges →
      (first last : Fin chain.sourceVertices.length) → (ordered : first.val ≤ last.val) →
      (selected : (vertex : UnitVertex) × UnitVertex.Prepared vertex degree degreeTwo) →
      selected = ⟨chain.sourceVertices.get last,
        List.DependentProduct.get chain.sourceVertices entries last⟩ →
          Interval chain entries terminal edges first last ordered
  | _, _, .nil _, _, _, _, _, first, _, _, _, _ => Fin.elim0 first
  | _, _, .cons small remaining, entries, terminal, edges, roots,
      ⟨0, _⟩, last, _, selected, read =>
      let pref := sourcePrefixPrepared (UnitChain.cons small remaining) entries terminal edges roots last selected read
      ⟨pref.endpointData, pref.segmentData, pref.sources, pref.saved, pref.rootsData⟩
  | _, _, .cons _ _, _, _, _, _, ⟨first + 1, _⟩, ⟨0, _⟩, ordered, _, _ =>
      (Nat.not_succ_le_zero first ordered).elim
  | _, _, .cons _ remaining, entries, terminal, edges, roots,
      ⟨first + 1, firstBound⟩, ⟨last + 1, lastBound⟩, ordered, selected, read =>
      let inner := betweenPrepared remaining entries.2 terminal edges.2 roots.2
        ⟨first, Nat.lt_of_succ_lt_succ firstBound⟩
        ⟨last, Nat.lt_of_succ_lt_succ lastBound⟩ (Nat.le_of_succ_le_succ ordered) selected read
      ⟨inner.endpointData, inner.segmentData, inner.sources, inner.saved, inner.rootsData⟩

namespace Interval

variable {degree : RootDegree} {degreeTwo : 2 ≤ degree.value} {start finish : UnitVertex}
  {original : UnitChain degree degreeTwo start finish} {entries : SourcePreparations original}
  {terminal : UnitVertex.Prepared finish degree degreeTwo} {edges : EdgeEntries original entries terminal}
  {first last : Fin original.sourceVertices.length} {ordered : first.val ≤ last.val}

/-- Read the actual stored finish vertex. -/
@[expose] def vertex (cache : Interval original entries terminal edges first last ordered) : UnitVertex :=
  cache.endpointData.val.1

/-- Read the actual retained interval chain. -/
@[expose] def chain (cache : Interval original entries terminal edges first last ordered) := cache.segmentData.val

/-- The complete endpoint-indexed chain is the same original ordered interval. -/
theorem chain_eq (cache : Interval original entries terminal edges first last ordered) :
    (⟨cache.vertex, cache.chain⟩ :
      (finish : UnitVertex) × UnitChain degree degreeTwo (original.sourceVertices.get first) finish) =
        ⟨original.sourceVertices.get last, original.sourceInterval first last ordered⟩ := cache.segmentData.property

/-- Read the same complete terminal preparation indexed by its stored vertex. -/
@[expose] def target (cache : Interval original entries terminal edges first last ordered) := cache.endpointData.val.2

/-- The stored vertex and preparation are the same whole original last source-product entry. -/
theorem target_eq (cache : Interval original entries terminal edges first last ordered) :
    (⟨cache.vertex, cache.target⟩ : (vertex : UnitVertex) × UnitVertex.Prepared vertex degree degreeTwo) =
      ⟨original.sourceVertices.get last, List.DependentProduct.get original.sourceVertices entries last⟩ :=
  cache.endpointData.property

/-- Read the same saved roots and assignments at those exact prepared edges. -/
@[expose] def roots (cache : Interval original entries terminal edges first last ordered) :
    RootEntries cache.chain cache.sources cache.target cache.saved.edges := cache.rootsData.val

/-- The interval starts at the complete original first source preparation. -/
theorem start_eq (cache : Interval original entries terminal edges first last ordered) :
    startPreparation cache.chain cache.sources cache.target =
      List.DependentProduct.get original.sourceVertices entries first := cache.rootsData.property.1

/-- The prepared interval is the same complete path between its original occurrences. -/
theorem path_heq (cache : Interval original entries terminal edges first last ordered) :
    HEq cache.saved.path (between original entries terminal edges first last ordered) := cache.rootsData.property.2

/-- Decode the actual geometric lift from this same retained interval and root cache.

The stored chain, source preparations, endpoint and saved edge/root values
are supplied to the original lift operation. Every original move contributes
its same three ordered rational occurrences; no frame or root is prepared.
-/
def prepareLift (cache : Interval original entries terminal edges first last ordered)
    (index : Fin degree.value) : UnitChain.Prepared.Lift cache.saved index :=
  UnitChain.Prepared.prepareLift cache.saved cache.roots index

end Interval

end Purelib.RootIsolation.Power.Unit.Chain.Basic.UnitChain.EdgeEntries

namespace Purelib.RootIsolation.Power.Unit.Chain.Basic.UnitChain

open Purelib.Data.Nat.Positive (RootDegree)
open Purelib.Geometry.Gaussian.UnitCircle.Basic (UnitVertex)

/-- Read the unchanged original chain tail from one bounded source occurrence to its original terminal. -/
@[expose] def sourceSuffix {degree : RootDegree} {degreeTwo : 2 ≤ degree.value} :
    {start finish : UnitVertex} → (chain : UnitChain degree degreeTwo start finish) →
      (position : Fin chain.sourceVertices.length) →
        UnitChain degree degreeTwo (chain.sourceVertices.get position) finish
  | _, _, .nil _, position => Fin.elim0 position
  | _, _, .cons small remaining, ⟨0, _⟩ => .cons small remaining
  | _, _, .cons _ remaining, ⟨position + 1, bound⟩ =>
      sourceSuffix remaining ⟨position, Nat.lt_of_succ_lt_succ bound⟩

end Purelib.RootIsolation.Power.Unit.Chain.Basic.UnitChain

namespace Purelib.RootIsolation.Power.Unit.Chain.Basic.UnitChain.EdgeEntries

open Purelib
open Purelib.Data
open Purelib.Data.Nat.Positive (RootDegree)
open Purelib.Geometry.Gaussian.UnitCircle.Basic (UnitVertex)
open Purelib.RootIsolation.Power.Unit.Move.Budget (UnitMoveSmall)

set_option genInjectivity false in
/-- The original prepared suffix retains its actual source tails and its whole original terminal value.

The terminal is the supplied final preparation, rather than an entry of
the source product. This structure retains the unchanged chain, source,
edge and root tails, with the existing saved suffix-path identity.
-/
structure Suffix {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {start finish : UnitVertex} (chain : UnitChain degree degreeTwo start finish)
    (entries : SourcePreparations chain) (terminal : UnitVertex.Prepared finish degree degreeTwo)
    (edges : EdgeEntries chain entries terminal) (position : Fin chain.sourceVertices.length) : Type 2 where
  /-- The actual original terminal preparation retained as a value. -/
  targetData : {value : UnitVertex.Prepared finish degree degreeTwo // value = terminal}
  /-- The actual unchanged suffix chain and its source-suffix identity. -/
  segmentData : {value : UnitChain degree degreeTwo (chain.sourceVertices.get position) finish //
    value = chain.sourceSuffix position}
  /-- The same original source-preparation tail. -/
  sources : SourcePreparations segmentData.val
  /-- The prepared suffix with its once-assembled retained path. -/
  saved : Prepared segmentData.val sources targetData.val
  /-- The original root and assignment tail with start and suffix-path identities. -/
  rootsData : {_roots : RootEntries segmentData.val sources targetData.val saved.edges //
    startPreparation segmentData.val sources targetData.val =
      List.DependentProduct.get chain.sourceVertices entries position ∧
        HEq saved.path (suffix chain entries terminal edges position)}

/-- Retain the same original terminal and read its actual source, edge and root tails once.

Structural recursion discards only the prefix before the selected source.
At that occurrence the existing suffix operation assembles its saved path
once; no frame, root, assignment or numerical edge is prepared.
-/
def suffixPrepared {degree : RootDegree} {degreeTwo : 2 ≤ degree.value} :
    {start finish : UnitVertex} → (chain : UnitChain degree degreeTwo start finish) →
      (entries : SourcePreparations chain) → (terminal : UnitVertex.Prepared finish degree degreeTwo) →
      (edges : EdgeEntries chain entries terminal) → RootEntries chain entries terminal edges →
      (position : Fin chain.sourceVertices.length) → Suffix chain entries terminal edges position
  | _, _, .nil _, _, _, _, _, position => Fin.elim0 position
  | _, _, .cons small remaining, entries, terminal, edges, roots, ⟨0, bound⟩ =>
      let chain := UnitChain.cons small remaining
      let saved : Prepared chain entries terminal :=
        ⟨edges, ⟨suffix chain entries terminal edges ⟨0, bound⟩, rfl⟩⟩
      ⟨⟨terminal, rfl⟩, ⟨chain, rfl⟩, entries, saved, ⟨roots, rfl, HEq.rfl⟩⟩
  | _, _, .cons _ remaining, entries, terminal, edges, roots, ⟨position + 1, bound⟩ =>
      let inner := suffixPrepared remaining entries.2 terminal edges.2 roots.2
        ⟨position, Nat.lt_of_succ_lt_succ bound⟩
      ⟨inner.targetData, inner.segmentData, inner.sources, inner.saved, inner.rootsData⟩

namespace Suffix

variable {degree : RootDegree} {degreeTwo : 2 ≤ degree.value} {start finish : UnitVertex}
  {original : UnitChain degree degreeTwo start finish} {entries : SourcePreparations original}
  {terminal : UnitVertex.Prepared finish degree degreeTwo} {edges : EdgeEntries original entries terminal}
  {position : Fin original.sourceVertices.length}

/-- Read the actual unchanged suffix chain. -/
@[expose] def chain (cache : Suffix original entries terminal edges position) := cache.segmentData.val

/-- The retained chain is the same original complete tail at that source occurrence. -/
theorem chain_eq (cache : Suffix original entries terminal edges position) :
    cache.chain = original.sourceSuffix position := cache.segmentData.property

/-- Read the actual original terminal preparation retained as a value. -/
@[expose] def target (cache : Suffix original entries terminal edges position) := cache.targetData.val

/-- The suffix retains the whole same supplied terminal preparation. -/
theorem target_eq (cache : Suffix original entries terminal edges position) :
    cache.target = terminal := cache.targetData.property

/-- Read the original root and assignment tail at those same retained edges. -/
@[expose] def roots (cache : Suffix original entries terminal edges position) :
    RootEntries cache.chain cache.sources cache.target cache.saved.edges := cache.rootsData.val

/-- The original ordered overlap phases belonging to this exact retained suffix. -/
@[expose] def Phases (cache : Suffix original entries terminal edges position) : Type 2 :=
  EdgeEntries.Phases cache.chain cache.sources cache.target cache.saved.edges

/-- The suffix begins at the same whole selected source preparation. -/
theorem start_eq (cache : Suffix original entries terminal edges position) :
    startPreparation cache.chain cache.sources cache.target =
      List.DependentProduct.get original.sourceVertices entries position := cache.rootsData.property.1

/-- The prepared suffix is the same actual original path from that source through the final edge. -/
theorem path_heq (cache : Suffix original entries terminal edges position) :
    HEq cache.saved.path (suffix original entries terminal edges position) := cache.rootsData.property.2

/-- Decode the same original rational lift using the retained source, terminal and root-tail values. -/
def prepareLift (cache : Suffix original entries terminal edges position) (index : Fin degree.value) :
    UnitChain.Prepared.Lift cache.saved index :=
  UnitChain.Prepared.prepareLift cache.saved cache.roots index

end Suffix

/-- Read the same original phase tail at a bounded suffix position.

The phase spine is traversed alongside the retained original chain. At the
selected cell it is returned unchanged, including stationary occurrences;
no edge, path, root or overlap is prepared.
-/
def suffixPreparedPhases {degree : RootDegree} {degreeTwo : 2 ≤ degree.value} :
    ∀ {start finish : UnitVertex} (chain : UnitChain degree degreeTwo start finish)
      (entries : SourcePreparations chain) (terminal : UnitVertex.Prepared finish degree degreeTwo)
      (edges : EdgeEntries chain entries terminal) (roots : RootEntries chain entries terminal edges)
      (_phases : EdgeEntries.Phases chain entries terminal edges) (position : Fin chain.sourceVertices.length),
      (suffixPrepared chain entries terminal edges roots position).Phases
  | _, _, .nil _, _, _, _, _, _, position => Fin.elim0 position
  | _, _, .cons _ _, _, _, _, _, phases, ⟨0, _⟩ => phases
  | _, _, .cons _ remaining, entries, terminal, edges, roots, phases, ⟨position + 1, bound⟩ =>
      suffixPreparedPhases remaining entries.2 terminal edges.2 roots.2 phases.2
        ⟨position, Nat.lt_of_succ_lt_succ bound⟩

/-- The original suffix retains the same exact producer-aligned edge and phase tail.

The bounded position follows the actual source, edge, root and phase tails.
Only the complete dependent-pair identity is carried by this proof.
-/
theorem suffixPreparedPhases_fromPreparation {degree : RootDegree} {degreeTwo : 2 ≤ degree.value} :
    ∀ {start finish : UnitVertex} (chain : UnitChain degree degreeTwo start finish)
      (entries : SourcePreparations chain) (terminal : UnitVertex.Prepared finish degree degreeTwo)
      (edges : EdgeEntries chain entries terminal) (roots : RootEntries chain entries terminal edges)
      (phases : EdgeEntries.Phases chain entries terminal edges) (position : Fin chain.sourceVertices.length),
      EdgeEntries.Phases.FromPreparation chain entries terminal edges phases →
      EdgeEntries.Phases.FromPreparation
        (suffixPrepared chain entries terminal edges roots position).chain
        (suffixPrepared chain entries terminal edges roots position).sources
        (suffixPrepared chain entries terminal edges roots position).target
        (suffixPrepared chain entries terminal edges roots position).saved.edges
        (suffixPreparedPhases chain entries terminal edges roots phases position)
  | _, _, .nil _, _, _, _, _, _, position, _ => Fin.elim0 position
  | _, _, .cons _ _, _, _, _, _, _, ⟨0, _⟩, aligned => aligned
  | _, _, .cons small remaining, entries, terminal, edges, roots, phases,
      ⟨position + 1, bound⟩, aligned =>
      suffixPreparedPhases_fromPreparation remaining entries.2 terminal edges.2 roots.2 phases.2
        ⟨position, Nat.lt_of_succ_lt_succ bound⟩
        (EdgeEntries.Phases.fromPreparation_tail small remaining entries terminal edges phases aligned)

/-- The first suffix retains the complete supplied phase spine. -/
theorem suffixPreparedPhases_first {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {source middle finish : UnitVertex} (small : UnitMoveSmall source.unit middle.unit degree degreeTwo)
    (remaining : UnitChain degree degreeTwo middle finish)
    (entries : SourcePreparations (UnitChain.cons small remaining))
    (terminal : UnitVertex.Prepared finish degree degreeTwo)
    (edges : EdgeEntries (UnitChain.cons small remaining) entries terminal)
    (roots : RootEntries (UnitChain.cons small remaining) entries terminal edges)
    (phases : EdgeEntries.Phases (UnitChain.cons small remaining) entries terminal edges)
    (bound : 0 < (UnitChain.cons small remaining).sourceVertices.length) :
    HEq (suffixPreparedPhases (UnitChain.cons small remaining) entries terminal edges roots phases ⟨0, bound⟩)
      phases := (HEq.rfl)

/-- Advancing one original source retains the identical next phase tail. -/
theorem suffixPreparedPhases_next {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {source middle finish : UnitVertex} (small : UnitMoveSmall source.unit middle.unit degree degreeTwo)
    (remaining : UnitChain degree degreeTwo middle finish)
    (entries : SourcePreparations (UnitChain.cons small remaining))
    (terminal : UnitVertex.Prepared finish degree degreeTwo)
    (edges : EdgeEntries (UnitChain.cons small remaining) entries terminal)
    (roots : RootEntries (UnitChain.cons small remaining) entries terminal edges)
    (phases : EdgeEntries.Phases (UnitChain.cons small remaining) entries terminal edges)
    (position : Nat) (bound : position + 1 < (UnitChain.cons small remaining).sourceVertices.length) :
    HEq (suffixPreparedPhases (UnitChain.cons small remaining) entries terminal edges roots phases
      ⟨position + 1, bound⟩)
      (suffixPreparedPhases remaining entries.2 terminal edges.2 roots.2 phases.2
        ⟨position, Nat.lt_of_succ_lt_succ bound⟩) := (HEq.rfl)

/-- Read an actual retained suffix's original phase tail using its exact complete suffix identity.

The suffix value and original phase spine are supplied. The equality
transports only the dependent phase type; the result is the original tail,
with no suffix or phase preparation repeated.
-/
def Suffix.retainedPhases {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {start finish : UnitVertex} (chain : UnitChain degree degreeTwo start finish)
    (entries : SourcePreparations chain) (terminal : UnitVertex.Prepared finish degree degreeTwo)
    (edges : EdgeEntries chain entries terminal) (roots : RootEntries chain entries terminal edges)
    (position : Fin chain.sourceVertices.length)
    (cache : {value : Suffix chain entries terminal edges position //
      value = suffixPrepared chain entries terminal edges roots position})
    (phases : EdgeEntries.Phases chain entries terminal edges) : cache.val.Phases :=
  Eq.mpr (congrArg (fun actual : Suffix chain entries terminal edges position => actual.Phases) cache.property)
    (suffixPreparedPhases chain entries terminal edges roots phases position)

/-- Retaining a suffix phase tail preserves the complete original phase value. -/
theorem Suffix.retainedPhases_data {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {start finish : UnitVertex} (chain : UnitChain degree degreeTwo start finish)
    (entries : SourcePreparations chain) (terminal : UnitVertex.Prepared finish degree degreeTwo)
    (edges : EdgeEntries chain entries terminal) (roots : RootEntries chain entries terminal edges)
    (position : Fin chain.sourceVertices.length)
    (cache : {value : Suffix chain entries terminal edges position //
      value = suffixPrepared chain entries terminal edges roots position})
    (phases : EdgeEntries.Phases chain entries terminal edges) :
    HEq (Suffix.retainedPhases chain entries terminal edges roots position cache phases)
      (suffixPreparedPhases chain entries terminal edges roots phases position) := by
  have transported {α : Type 2} {family : α → Type 2} {first last : α}
      (same : first = last) (saved : family last) :
      HEq (Eq.mpr (congrArg family same) saved) saved := by
    cases same
    rfl
  exact transported cache.property _

/-- The supplied exact suffix retains the original producer-aligned phase tail. -/
theorem Suffix.retainedPhases_fromPreparation {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {start finish : UnitVertex} (chain : UnitChain degree degreeTwo start finish)
    (entries : SourcePreparations chain) (terminal : UnitVertex.Prepared finish degree degreeTwo)
    (edges : EdgeEntries chain entries terminal) (roots : RootEntries chain entries terminal edges)
    (position : Fin chain.sourceVertices.length)
    (cache : {value : Suffix chain entries terminal edges position //
      value = suffixPrepared chain entries terminal edges roots position})
    (phases : EdgeEntries.Phases chain entries terminal edges)
    (aligned : EdgeEntries.Phases.FromPreparation chain entries terminal edges phases) :
    EdgeEntries.Phases.FromPreparation cache.val.chain cache.val.sources cache.val.target cache.val.saved.edges
      (Suffix.retainedPhases chain entries terminal edges roots position cache phases) := by
  rcases cache with ⟨actual, same⟩
  cases same
  change EdgeEntries.Phases.FromPreparation
    (suffixPrepared chain entries terminal edges roots position).chain
    (suffixPrepared chain entries terminal edges roots position).sources
    (suffixPrepared chain entries terminal edges roots position).target
    (suffixPrepared chain entries terminal edges roots position).saved.edges
    (suffixPreparedPhases chain entries terminal edges roots phases position)
  exact suffixPreparedPhases_fromPreparation chain entries terminal edges roots phases position aligned

end Purelib.RootIsolation.Power.Unit.Chain.Basic.UnitChain.EdgeEntries

end

public section

namespace Purelib.RootIsolation.Power.Unit.Chain.Basic.UnitChain

open Purelib
open Purelib.Data.List
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Nat.Positive (RootDegree)
open Purelib.Geometry.Gaussian.UnitCircle.Basic (UnitVertex)
open Purelib.RootIsolation.Progressive.Power.Unit

/-- Each of the three original parameter occurrences reads the same supplied target value. -/
private theorem move_parameter_mem (point target : Canonical)
    (member : List.Mem point (Lift.Vertices.unitMoveParameterVertices target)) : point = target := by
  change List.Mem point [target, target, target] at member
  rcases Membership.mem_cons.mp member with first | remaining
  · exact first
  · rcases Membership.mem_cons.mp remaining with second | last
    · exact second
    · exact Membership.mem_singleton.mp last

/-- A complete original parameter word reads a bounded source value or its separately retained finish.

Structural induction follows the unchanged chain. A genuine move's three
target occurrences retain the actual next source position when one exists;
the final target is kept as the finish alternative, not a fabricated source.
-/
private theorem parameter_mem_sources {degree : RootDegree} {degreeTwo : 2 ≤ degree.value} :
    ∀ {start finish : UnitVertex} (chain : UnitChain degree degreeTwo start finish)
      (point : Canonical), List.Mem point chain.liftParameterVertices →
        point = finish.value ∨ ∃ position : Fin chain.sourceVertices.length,
          point = (chain.sourceVertices.get position).value
  | _, _, .nil _, _, member => nomatch member
  | _, _, .cons (middle := middle) small remaining, point, member => by
    change List.Mem point
      (Lift.Vertices.unitMoveParameterVertices middle.value ++ remaining.liftParameterVertices) at member
    rcases Membership.mem_append.mp member with head | tail
    · have same := move_parameter_mem point middle.value head
      cases remaining with
      | nil => exact .inl same
      | @cons _ _ _ nextSmall rest =>
        have positive : 0 < (UnitChain.cons nextSmall rest).sourceVertices.length := Nat.zero_lt_succ _
        let position : Fin (UnitChain.cons small (UnitChain.cons nextSmall rest)).sourceVertices.length :=
          ⟨1, Nat.succ_lt_succ positive⟩
        exact .inr ⟨position, same⟩
    · rcases parameter_mem_sources remaining point tail with atFinish | ⟨position, same⟩
      · exact .inl atFinish
      · exact .inr ⟨⟨position.val + 1, Nat.succ_lt_succ position.isLt⟩, same⟩

/-- Every occurrence in an original bounded prefix reads a source position no later than its actual cut.

The witness is an original bounded Fin position. Direct structural
recursion retains the supplied prefix and its stationary target copies;
no word is replaced, selected anew or deduplicated.
-/
theorem sourcePrefix_parameter_mem {degree : RootDegree} {degreeTwo : 2 ≤ degree.value} :
    ∀ {start finish : UnitVertex} (chain : UnitChain degree degreeTwo start finish)
      (last : Fin chain.sourceVertices.length) (point : Canonical),
      List.Mem point (chain.sourcePrefix last).liftParameterVertices →
        ∃ position : Fin chain.sourceVertices.length, position.val ≤ last.val ∧
          point = (chain.sourceVertices.get position).value
  | _, _, .nil _, last, _, _ => Fin.elim0 last
  | _, _, .cons _ _, ⟨0, _⟩, _, member => nomatch member
  | _, _, .cons (middle := middle) small remaining, ⟨last + 1, bound⟩, point, member => by
    let last' : Fin remaining.sourceVertices.length := ⟨last, Nat.lt_of_succ_lt_succ bound⟩
    change List.Mem point (Lift.Vertices.unitMoveParameterVertices middle.value ++
      (remaining.sourcePrefix last').liftParameterVertices) at member
    rcases Membership.mem_append.mp member with head | tail
    · have same := move_parameter_mem point middle.value head
      have positive : 0 < remaining.sourceVertices.length := (Nat.zero_le last).trans_lt last'.isLt
      let position : Fin (UnitChain.cons small remaining).sourceVertices.length :=
        ⟨1, Nat.succ_lt_succ positive⟩
      have reading : ((UnitChain.cons small remaining).sourceVertices.get position).value = middle.value :=
        congrArg UnitVertex.value (remaining.sourceVertices_first positive)
      exact ⟨position, Nat.succ_le_succ (Nat.zero_le last), same.trans reading.symm⟩
    · obtain ⟨position, earlier, same⟩ := sourcePrefix_parameter_mem remaining last' point tail
      exact ⟨⟨position.val + 1, Nat.succ_lt_succ position.isLt⟩, Nat.succ_le_succ earlier, same⟩

/-- Every occurrence in an original bounded interval reads a source between its same two actual cuts.

The original Fin positions and their inclusive order bounds are retained.
Only structural recursion removes the original outer prefix; all genuine
and stationary occurrences in the supplied parameter word remain unchanged.
-/
theorem sourceInterval_parameter_mem {degree : RootDegree} {degreeTwo : 2 ≤ degree.value} :
    ∀ {start finish : UnitVertex} (chain : UnitChain degree degreeTwo start finish)
      (first last : Fin chain.sourceVertices.length) (ordered : first.val ≤ last.val) (point : Canonical),
      List.Mem point (chain.sourceInterval first last ordered).liftParameterVertices →
        ∃ position : Fin chain.sourceVertices.length, first.val ≤ position.val ∧ position.val ≤ last.val ∧
          point = (chain.sourceVertices.get position).value
  | _, _, .nil _, first, _, _, _, _ => Fin.elim0 first
  | _, _, .cons small remaining, ⟨0, _⟩, last, _, point, member => by
    obtain ⟨position, earlier, same⟩ := sourcePrefix_parameter_mem (UnitChain.cons small remaining) last point member
    exact ⟨position, Nat.zero_le _, earlier, same⟩
  | _, _, .cons _ _, ⟨first + 1, _⟩, ⟨0, _⟩, ordered, _, _ =>
      (Nat.not_succ_le_zero first ordered).elim
  | _, _, .cons _ remaining, ⟨first + 1, firstBound⟩, ⟨last + 1, lastBound⟩, ordered, point, member => by
    let first' : Fin remaining.sourceVertices.length := ⟨first, Nat.lt_of_succ_lt_succ firstBound⟩
    let last' : Fin remaining.sourceVertices.length := ⟨last, Nat.lt_of_succ_lt_succ lastBound⟩
    obtain ⟨position, later, earlier, same⟩ := sourceInterval_parameter_mem remaining first' last'
      (Nat.le_of_succ_le_succ ordered) point member
    exact ⟨⟨position.val + 1, Nat.succ_lt_succ position.isLt⟩,
      Nat.succ_le_succ later, Nat.succ_le_succ earlier, same⟩

/-- Every occurrence in an original suffix reads a source at or after its actual cut, or the original finish.

The finish remains a separate whole endpoint value because it is absent
from the source word. Structural recursion consumes the original tails;
the same bounded source positions and stationary occurrences are preserved.
-/
theorem sourceSuffix_parameter_mem {degree : RootDegree} {degreeTwo : 2 ≤ degree.value} :
    ∀ {start finish : UnitVertex} (chain : UnitChain degree degreeTwo start finish)
      (first : Fin chain.sourceVertices.length) (point : Canonical),
      List.Mem point (chain.sourceSuffix first).liftParameterVertices →
        point = finish.value ∨ ∃ position : Fin chain.sourceVertices.length,
          first.val ≤ position.val ∧ point = (chain.sourceVertices.get position).value
  | _, _, .nil _, first, _, _ => Fin.elim0 first
  | _, _, .cons small remaining, ⟨0, _⟩, point, member => by
    rcases parameter_mem_sources (UnitChain.cons small remaining) point member with atFinish | ⟨position, same⟩
    · exact .inl atFinish
    · exact .inr ⟨position, Nat.zero_le _, same⟩
  | _, _, .cons _ remaining, ⟨first + 1, bound⟩, point, member => by
    let first' : Fin remaining.sourceVertices.length := ⟨first, Nat.lt_of_succ_lt_succ bound⟩
    rcases sourceSuffix_parameter_mem remaining first' point member with atFinish | ⟨position, later, same⟩
    · exact .inl atFinish
    · exact .inr ⟨⟨position.val + 1, Nat.succ_lt_succ position.isLt⟩, Nat.succ_le_succ later, same⟩

end Purelib.RootIsolation.Power.Unit.Chain.Basic.UnitChain

end

public section

namespace Purelib.RootIsolation.Power.Unit.Chain.Basic.UnitChain.EdgeEntries

open Purelib
open Purelib.Data.List
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Nat.Positive (RootDegree)
open Purelib.Geometry.Gaussian.UnitCircle.Basic (UnitVertex)
open Purelib.RootIsolation.Progressive.Power.Unit

namespace Prefix

variable {degree : RootDegree} {degreeTwo : 2 ≤ degree.value} {start finish : UnitVertex}
  {original : UnitChain degree degreeTwo start finish} {entries : SourcePreparations original}
  {terminal : UnitVertex.Prepared finish degree degreeTwo} {edges : EdgeEntries original entries terminal}
  {last : Fin original.sourceVertices.length}

/-- A retained prepared prefix reads only original source positions through its same bounded cut. -/
theorem parameter_mem (cache : Prefix original entries terminal edges last) (point : Canonical)
    (member : List.Mem point cache.chain.liftParameterVertices) :
    ∃ position : Fin original.sourceVertices.length, position.val ≤ last.val ∧
      point = (original.sourceVertices.get position).value := by
  have wordRead := congrArg (fun value : (finish : UnitVertex) × UnitChain degree degreeTwo start finish =>
    value.2.liftParameterVertices) cache.chain_eq
  exact original.sourcePrefix_parameter_mem last point
    (Eq.mp (congrArg (fun word : List Canonical => List.Mem point word) wordRead) member)

end Prefix

namespace Interval

variable {degree : RootDegree} {degreeTwo : 2 ≤ degree.value} {start finish : UnitVertex}
  {original : UnitChain degree degreeTwo start finish} {entries : SourcePreparations original}
  {terminal : UnitVertex.Prepared finish degree degreeTwo} {edges : EdgeEntries original entries terminal}
  {first last : Fin original.sourceVertices.length} {ordered : first.val ≤ last.val}

/-- A retained prepared interval reads only original source positions between its same two bounded cuts. -/
theorem parameter_mem (cache : Interval original entries terminal edges first last ordered) (point : Canonical)
    (member : List.Mem point cache.chain.liftParameterVertices) :
    ∃ position : Fin original.sourceVertices.length, first.val ≤ position.val ∧ position.val ≤ last.val ∧
      point = (original.sourceVertices.get position).value := by
  have wordRead := congrArg (fun value : (finish : UnitVertex) ×
      UnitChain degree degreeTwo (original.sourceVertices.get first) finish =>
    value.2.liftParameterVertices) cache.chain_eq
  exact original.sourceInterval_parameter_mem first last ordered point
    (Eq.mp (congrArg (fun word : List Canonical => List.Mem point word) wordRead) member)

end Interval

namespace Suffix

variable {degree : RootDegree} {degreeTwo : 2 ≤ degree.value} {start finish : UnitVertex}
  {original : UnitChain degree degreeTwo start finish} {entries : SourcePreparations original}
  {terminal : UnitVertex.Prepared finish degree degreeTwo} {edges : EdgeEntries original entries terminal}
  {first : Fin original.sourceVertices.length}

/-- A retained prepared suffix reads a later original source or its separately retained actual finish. -/
theorem parameter_mem (cache : Suffix original entries terminal edges first) (point : Canonical)
    (member : List.Mem point cache.chain.liftParameterVertices) :
    point = finish.value ∨ ∃ position : Fin original.sourceVertices.length,
      first.val ≤ position.val ∧ point = (original.sourceVertices.get position).value := by
  have wordRead := congrArg (fun value : UnitChain degree degreeTwo (original.sourceVertices.get first) finish =>
    value.liftParameterVertices) cache.chain_eq
  exact original.sourceSuffix_parameter_mem first point
    (Eq.mp (congrArg (fun word : List Canonical => List.Mem point word) wordRead) member)

end Suffix

end Purelib.RootIsolation.Power.Unit.Chain.Basic.UnitChain.EdgeEntries

end
