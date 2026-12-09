module

public import Purelib.Riemann.RootContinuation.PowerEndpoints
public import Purelib.RootIsolation.Progressive.Power.Unit.Chain.Path.Products
public import Purelib.RootIsolation.Progressive.Power.Unit.Chain.Path.Intervals
import Purelib.RootIsolation.Progressive.Power.Unit.Chain.Path.Preparation
import Purelib.RootIsolation.Power.Unit.Chain.Vertices

/-!
# Move endpoint programs at original bounded source occurrences

The original chain, source/edge/root tails and phase bank are traversed
together. A bounded source occurrence constructs one endpoint packet at
its already selected label. The selected original phase remains retained
with its exact producer identity.
-/

namespace Purelib.RootIsolation.Power.Unit.Chain.Basic.UnitChain

open Purelib.Data.Nat.Positive (RootDegree)
open Purelib.Geometry.Gaussian.UnitCircle.Basic (UnitVertex)

/-- A suffix beginning at an original source occurrence has a first edge. -/
theorem sourceSuffix_positive {degree : RootDegree} {degreeTwo : 2 ≤ degree.value} :
    ∀ {start finish : UnitVertex} (chain : UnitChain degree degreeTwo start finish)
      (position : Fin chain.sourceVertices.length),
      0 < (chain.sourceSuffix position).sourceVertices.length
  | _, _, .nil _, position => Fin.elim0 position
  | _, _, .cons _ _, ⟨0, _⟩ => Nat.zero_lt_succ _
  | _, _, .cons _ remaining, ⟨position + 1, bound⟩ =>
      sourceSuffix_positive remaining ⟨position, Nat.lt_of_succ_lt_succ bound⟩

end Purelib.RootIsolation.Power.Unit.Chain.Basic.UnitChain

namespace Purelib.RootIsolation.Power.Unit.Chain.Basic.UnitChain.EdgeEntries

open Purelib
open Purelib.Data.Nat.Positive (RootDegree)
open Purelib.Geometry.Gaussian.UnitCircle.Basic (UnitVertex)
open Purelib.RootIsolation.Progressive.Power.Unit.Move.Path
open Purelib.RootIsolation.Power.Unit.Move.Budget (UnitMoveSmall)
open Purelib.Riemann.RootContinuation.CoherentRoot.Chamber.Power
open Purelib.Approximation.Gaussian

/-- The selected original phase and exact move-endpoint packet at one bounded source.

This recursive type view discards only the preceding original source
cells. The selected phase is the same saved value with its original
producer identity. The endpoint tuple keeps the actual source and target
preparations, edge, root bank, label and two protection starts.
-/
@[expose] public def MoveEndpointsAt {degree : RootDegree} {degreeTwo : 2 ≤ degree.value} :
    {start finish : UnitVertex} → (chain : UnitChain degree degreeTwo start finish) →
      (entries : SourcePreparations chain) → (terminal : UnitVertex.Prepared finish degree degreeTwo) →
      (edges : EdgeEntries chain entries terminal) → (roots : RootEntries chain entries terminal edges) →
      (phases : Phases chain entries terminal edges) → (position : Fin chain.sourceVertices.length) →
      (label : Fin degree.value) → (leftStart rightStart : Nat) → Type _
  | _, _, .nil _, _, _, _, _, _, position, _, _, _ => Fin.elim0 position
  | _, _, .cons (source := source) (middle := middle) small remaining,
      entries, terminal, edges, roots, phases, ⟨0, _⟩, label, leftStart, rightStart =>
    let first := entries.1
    let last := startPreparation remaining entries.2 terminal
    {value : Preparation.Prepared.Phases edges.1 // value = phases.1 ∧
      (⟨edges.1, value⟩ :
        (edge : Preparation.Prepared source.unit middle.unit degree degreeTwo small
          first.frame last.canonical last.frame) × Preparation.Prepared.Phases edge) =
        Preparation.prepareWithPhases source.unit middle.unit degree degreeTwo small
          first.frame last.canonical last.frame first.sourceOwners last.sourceStates} ×
      Interior.EdgeMoveEndpoints first last edges.1 roots.1 label leftStart rightStart
  | _, _, .cons _ remaining, entries, terminal, edges, roots, phases,
      ⟨position + 1, bound⟩, label, leftStart, rightStart =>
    MoveEndpointsAt remaining entries.2 terminal edges.2 roots.2 phases.2
      ⟨position, Nat.lt_of_succ_lt_succ bound⟩ label leftStart rightStart

/-- Prepare one actual selected move's endpoints from the original retained source spines.

The supplied label already belongs to the selected source occurrence.
Discarding its prefix leaves that label unchanged. At the selected cell
one original endpoint constructor consumes the actual source/target,
edge and root fields; the same saved phase and producer proof are retained.
-/
public def prepareMoveEndpointsAt {degree : RootDegree} {degreeTwo : 2 ≤ degree.value} :
    ∀ {start finish : UnitVertex} (chain : UnitChain degree degreeTwo start finish)
      (entries : SourcePreparations chain) (terminal : UnitVertex.Prepared finish degree degreeTwo)
      (edges : EdgeEntries chain entries terminal) (roots : RootEntries chain entries terminal edges)
      (phases : Phases chain entries terminal edges)
      (_aligned : Phases.FromPreparation chain entries terminal edges phases)
      (position : Fin chain.sourceVertices.length) (label : Fin degree.value) (leftStart rightStart : Nat),
      MoveEndpointsAt chain entries terminal edges roots phases position label leftStart rightStart
  | _, _, .nil _, _, _, _, _, _, _, position, _, _, _ => Fin.elim0 position
  | _, _, .cons small remaining, entries, terminal, edges, roots, phases, aligned,
      ⟨0, _⟩, label, leftStart, rightStart =>
    let target := startPreparation remaining entries.2 terminal
    let endpoints := Interior.prepareEdgeMoveEndpoints entries.1 target edges.1 roots.1 label leftStart rightStart
    ⟨⟨phases.1, rfl,
      Phases.fromPreparation_head small remaining entries terminal edges phases aligned⟩, endpoints⟩
  | _, _, .cons small remaining, entries, terminal, edges, roots, phases, aligned,
      ⟨position + 1, bound⟩, label, leftStart, rightStart =>
    prepareMoveEndpointsAt remaining entries.2 terminal edges.2 roots.2 phases.2
      (Phases.fromPreparation_tail small remaining entries terminal edges phases aligned)
      ⟨position, Nat.lt_of_succ_lt_succ bound⟩ label leftStart rightStart

/-- A saved suffix beginning at a source occurrence has a first edge. -/
public theorem Suffix.positive {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {start finish : UnitVertex} {chain : UnitChain degree degreeTwo start finish}
    {entries : SourcePreparations chain} {terminal : UnitVertex.Prepared finish degree degreeTwo}
    {edges : EdgeEntries chain entries terminal} {position : Fin chain.sourceVertices.length}
    (cache : Suffix chain entries terminal edges position) : 0 < cache.chain.sourceVertices.length :=
  Eq.mpr (congrArg (fun actual : UnitChain degree degreeTwo (chain.sourceVertices.get position) finish =>
      0 < actual.sourceVertices.length) cache.chain_eq)
    (chain.sourceSuffix_positive position)

/-- The first edge packet, its aligned phase, and its exact first program name. -/
@[expose] public def MoveEndpointsHeadPayload {degree : RootDegree} {degreeTwo : 2 ≤ degree.value} :
    {start finish : UnitVertex} → (chain : UnitChain degree degreeTwo start finish) →
      (entries : SourcePreparations chain) → (terminal : UnitVertex.Prepared finish degree degreeTwo) →
      (edges : EdgeEntries chain entries terminal) → (roots : RootEntries chain entries terminal edges) →
      (phases : Phases chain entries terminal edges) → (positive : 0 < chain.sourceVertices.length) →
      (label : Fin degree.value) → (leftStart rightStart : Nat) → Name.Basic.Named → Type _
  | _, _, .nil _, _, _, _, _, _, positive, _, _, _, _ => (Nat.not_lt_zero _ positive).elim
  | _, _, .cons (source := source) (middle := middle) small remaining,
      entries, terminal, edges, roots, phases, _positive, label, leftStart, rightStart, name =>
    let first := entries.1
    let last := startPreparation remaining entries.2 terminal
    {value : Preparation.Prepared.Phases edges.1 // value = phases.1 ∧
      (⟨edges.1, value⟩ :
        (edge : Preparation.Prepared source.unit middle.unit degree degreeTwo small
          first.frame last.canonical last.frame) × Preparation.Prepared.Phases edge) =
        Preparation.prepareWithPhases source.unit middle.unit degree degreeTwo small
          first.frame last.canonical last.frame first.sourceOwners last.sourceStates} ×
      {packet : Interior.EdgeMoveEndpoints first last edges.1 roots.1 label leftStart rightStart //
        packet.firstProgram.root.value.name = name}

/-- The saved head packet, its first program's name, and its original source handoff. -/
@[expose] public def MoveEndpointsHead {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {start finish : UnitVertex} (chain : UnitChain degree degreeTwo start finish)
    (entries : SourcePreparations chain) (terminal : UnitVertex.Prepared finish degree degreeTwo)
    (edges : EdgeEntries chain entries terminal) (roots : RootEntries chain entries terminal edges)
    (phases : Phases chain entries terminal edges) (positive : 0 < chain.sourceVertices.length)
    (label : Fin degree.value) (leftStart rightStart : Nat) :=
  (name : Name.Basic.Named) ×
    Equivalence.NamedEquivalent name
      (((startPreparation chain entries terminal).robustRoots.get label).output.val.toApproximation.toNamed) ×
    MoveEndpointsHeadPayload chain entries terminal edges roots phases positive label leftStart rightStart name

/-- Prepare one head using its actual stored source, next source, edge, roots and phase. -/
public def prepareMoveEndpointsHead {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {start finish : UnitVertex} (chain : UnitChain degree degreeTwo start finish)
    (positive : 0 < chain.sourceVertices.length) :
    ∀ (entries : SourcePreparations chain) (terminal : UnitVertex.Prepared finish degree degreeTwo)
      (edges : EdgeEntries chain entries terminal) (roots : RootEntries chain entries terminal edges)
      (phases : Phases chain entries terminal edges)
      (_aligned : Phases.FromPreparation chain entries terminal edges phases)
      (label : Fin degree.value) (leftStart rightStart : Nat),
      MoveEndpointsHead chain entries terminal edges roots phases positive label leftStart rightStart := by
  cases chain with
  | nil vertex => exact (Nat.not_lt_zero _ positive).elim
  | cons small remaining =>
      intro entries terminal edges roots phases aligned label leftStart rightStart
      let target := startPreparation remaining entries.2 terminal
      let packet := Interior.prepareEdgeMoveEndpoints entries.1 target edges.1 roots.1 label leftStart rightStart
      exact ⟨packet.firstProgram.root.value.name, packet.leftNamed,
        ⟨phases.1, rfl, Phases.fromPreparation_head small remaining entries terminal edges phases aligned⟩,
        ⟨packet, rfl⟩⟩

/-- The retained rebase endpoints of a supplied move on the same original edge.

The packet keeps the exact saved phase and the rebase programs of its
source label. The retained handoff compares the supplied move's terminal
program with this rebase's initial program.
-/
@[expose] public def RebaseEndpointsForMove
    {source target : UnitVertex} {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {small : UnitMoveSmall source.unit target.unit degree degreeTwo}
    (first : UnitVertex.Prepared source degree degreeTwo) (last : UnitVertex.Prepared target degree degreeTwo)
    (edge : Preparation.Prepared source.unit target.unit degree degreeTwo small
      first.frame last.canonical last.frame)
    (roots : Preparation.Prepared.Roots edge last.roots) (phase : edge.Phases)
    (label : Fin degree.value) (moveLeft moveRight : Nat)
    (move : Interior.EdgeMoveEndpoints first last edge roots label moveLeft moveRight)
    (rebaseLeft rebaseRight : Nat) : Type _ :=
  (packet : Interior.EdgeRebaseEndpoints first last edge roots phase
    (Fin.cast first.frame_degree.symm label) rebaseLeft rebaseRight) ×
    Equivalence.NamedEquivalent move.lastProgram.root.value.name packet.initialProgram.root.value.name

/-- Construct the retained rebase endpoint packet for one original move.

The supplied producer identity and label select the rebase endpoints of
the same edge. The resulting handoff uses that packet and the supplied
move exactly once.
-/
private def prepareRebaseEndpointsForMove
    {source target : UnitVertex} {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {small : UnitMoveSmall source.unit target.unit degree degreeTwo}
    (first : UnitVertex.Prepared source degree degreeTwo) (last : UnitVertex.Prepared target degree degreeTwo)
    (edge : Preparation.Prepared source.unit target.unit degree degreeTwo small
      first.frame last.canonical last.frame)
    (roots : Preparation.Prepared.Roots edge last.roots) (phase : edge.Phases)
    (aligned : (⟨edge, phase⟩ : (prepared : Preparation.Prepared
      source.unit target.unit degree degreeTwo small first.frame last.canonical last.frame) × prepared.Phases) =
        Preparation.prepareWithPhases source.unit target.unit degree degreeTwo small
          first.frame last.canonical last.frame first.sourceOwners last.sourceStates)
    (label : Fin degree.value) (moveLeft moveRight : Nat)
    (move : Interior.EdgeMoveEndpoints first last edge roots label moveLeft moveRight)
    (rebaseLeft rebaseRight : Nat) :
    RebaseEndpointsForMove first last edge roots phase label moveLeft moveRight move rebaseLeft rebaseRight :=
  let packet := Interior.prepareEdgeRebaseEndpoints first last edge roots phase aligned
    (Fin.cast first.frame_degree.symm label) rebaseLeft rebaseRight
  let handoff := Interior.edgeMoveRebaseHandoff first last edge roots phase aligned
    label moveLeft moveRight rebaseLeft rebaseRight move packet
  ⟨packet, handoff⟩

/-- The actual rebase packet and handoff from the supplied saved move packet.

The original head packet supplies both its aligned phase and its exact
move endpoint programs. The rebase endpoint uses that same phase, edge,
root bank and degree label; its handoff names the supplied move program.
-/
@[expose] public def RebaseEndpointsHead {degree : RootDegree} {degreeTwo : 2 ≤ degree.value} :
    {start finish : UnitVertex} → (chain : UnitChain degree degreeTwo start finish) →
      (entries : SourcePreparations chain) → (terminal : UnitVertex.Prepared finish degree degreeTwo) →
      (edges : EdgeEntries chain entries terminal) → (roots : RootEntries chain entries terminal edges) →
      (phases : Phases chain entries terminal edges) → (positive : 0 < chain.sourceVertices.length) →
      (label : Fin degree.value) → (moveLeft moveRight : Nat) →
      (move : MoveEndpointsHead chain entries terminal edges roots phases positive label moveLeft moveRight) →
      (rebaseLeft rebaseRight : Nat) → Type _
  | _, _, .nil _, _, _, _, _, _, positive, _, _, _, _, _, _ => (Nat.not_lt_zero _ positive).elim
  | _, _, .cons _ remaining, entries, terminal, edges, roots, _, _,
      label, moveLeft, moveRight, move, rebaseLeft, rebaseRight =>
    RebaseEndpointsForMove entries.1 (startPreparation remaining entries.2 terminal)
      edges.1 roots.1 move.2.2.1.val label moveLeft moveRight move.2.2.2.val rebaseLeft rebaseRight

/-- Construct rebase endpoint programs using the supplied saved head move and its retained phase.

One rebase packet is constructed with its original source, target, edge,
root and phase data. The handoff consumes that packet and the exact supplied
move packet; neither the move program nor its phase is prepared again.
-/
public def prepareRebaseEndpointsHead {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {start finish : UnitVertex} (chain : UnitChain degree degreeTwo start finish)
    (positive : 0 < chain.sourceVertices.length) :
    ∀ (entries : SourcePreparations chain) (terminal : UnitVertex.Prepared finish degree degreeTwo)
      (edges : EdgeEntries chain entries terminal) (roots : RootEntries chain entries terminal edges)
      (phases : Phases chain entries terminal edges) (label : Fin degree.value)
      (moveLeft moveRight : Nat)
      (move : MoveEndpointsHead chain entries terminal edges roots phases positive label moveLeft moveRight)
      (rebaseLeft rebaseRight : Nat),
      RebaseEndpointsHead chain entries terminal edges roots phases positive label moveLeft moveRight
        move rebaseLeft rebaseRight := by
  cases chain with
  | nil vertex => exact (Nat.not_lt_zero _ positive).elim
  | cons small remaining =>
      intro entries terminal edges roots phases label moveLeft moveRight move rebaseLeft rebaseRight
      exact prepareRebaseEndpointsForMove entries.1 (startPreparation remaining entries.2 terminal)
        edges.1 roots.1 move.2.2.1.val move.2.2.1.property.2 label moveLeft moveRight
        move.2.2.2.val rebaseLeft rebaseRight

end Purelib.RootIsolation.Power.Unit.Chain.Basic.UnitChain.EdgeEntries
