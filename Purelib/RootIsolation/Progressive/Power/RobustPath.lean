module

public import Purelib.RootIsolation.Progressive.Power.Unit.Chain.Path.Endpoints
public import Purelib.Riemann.RootContinuation.PowerEndpoints.Robust

/-!
# Robust endpoint handoffs on a retained unit-chain head

The original move and rebase packets supply the same robust phase and
the handoff from the rebase terminal to the robust initial program.
-/

namespace Purelib.RootIsolation.Power.Unit.Chain.Basic.UnitChain.EdgeEntries

open Purelib
open Purelib.Data.Nat.Positive (RootDegree)
open Purelib.Data.Gaussian.Norm.Nonzero (nonzero_of_normSq_eq_one)
open Purelib.Geometry.Gaussian.UnitCircle.Basic (UnitVertex)
open Purelib.RootIsolation.Progressive.Power
open Purelib.RootIsolation.Progressive.Chamber.Frame (ChamberFrame)
open Purelib.RootIsolation.Power.Unit.Move.Budget (UnitMoveSmall)
open Purelib.RootIsolation.Progressive.Power.Unit.Move.Path
open Purelib.Riemann.RootContinuation.CoherentRoot.Chamber.Power
open Purelib.Approximation.Gaussian

/-- The robust endpoints and the handoff from the original rebase endpoint.

Both packets use the same retained phase and source index. The handoff
relates the rebase terminal program to the initial program of the robust
packet.
-/
@[expose] public def RobustEndpointsForRebase
    {source target : UnitVertex} {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {small : UnitMoveSmall source.unit target.unit degree degreeTwo}
    (first : UnitVertex.Prepared source degree degreeTwo) (last : UnitVertex.Prepared target degree degreeTwo)
    (edge : Preparation.Prepared source.unit target.unit degree degreeTwo small first.frame last.canonical last.frame)
    (roots : Preparation.Prepared.Roots edge last.roots) (phase : edge.Phases) (sourceIndex : first.frame.val.Index)
    (rebaseLeft rebaseRight : Nat)
    (rebase : Interior.EdgeRebaseEndpoints first last edge roots phase sourceIndex rebaseLeft rebaseRight)
    (robustLeft robustRight : Nat) : Type _ :=
  (packet : Interior.EdgeRobustEndpoints first last edge phase sourceIndex robustLeft robustRight) ×
    Equivalence.NamedEquivalent rebase.terminalProgram.root.value.name packet.2.2.2.1.root.value.name

/-- The original robust phase packet and its handoff from the saved rebase terminal.

The supplied move packet owns the actual aligned phase, and the supplied
rebase packet is retained in the result type. Both phase programs compare
through the same original selected canonical root.
-/
@[expose] public def RobustEndpointsHead {degree : RootDegree} {degreeTwo : 2 ≤ degree.value} :
    {start finish : UnitVertex} → (chain : UnitChain degree degreeTwo start finish) →
      (entries : SourcePreparations chain) → (terminal : UnitVertex.Prepared finish degree degreeTwo) →
      (edges : EdgeEntries chain entries terminal) → (roots : RootEntries chain entries terminal edges) →
      (phases : Phases chain entries terminal edges) → (positive : 0 < chain.sourceVertices.length) →
      (label : Fin degree.value) → (moveLeft moveRight : Nat) →
      (move : MoveEndpointsHead chain entries terminal edges roots phases positive label moveLeft moveRight) →
      (rebaseLeft rebaseRight : Nat) →
      (rebase : RebaseEndpointsHead chain entries terminal edges roots phases positive label moveLeft moveRight
        move rebaseLeft rebaseRight) → (robustLeft robustRight : Nat) → Type _
  | _, _, .nil _, _, _, _, _, _, positive, _, _, _, _, _, _, _, _, _ =>
      (Nat.not_lt_zero _ positive).elim
  | _, _, .cons _ remaining, entries, terminal, edges, roots, _, _, label, _, _, move,
      rebaseLeft, rebaseRight, rebase, robustLeft, robustRight =>
    RobustEndpointsForRebase entries.1 (startPreparation remaining entries.2 terminal) edges.1 roots.1
      move.2.2.1.val (Fin.cast entries.1.frame_degree.symm label) rebaseLeft rebaseRight rebase.1 robustLeft robustRight

/-- Prepare the robust handoff from one edge's certified phase and original rebase packet. -/
private def prepareRobustEndpointsForRebase
    {source target : UnitVertex} {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {small : UnitMoveSmall source.unit target.unit degree degreeTwo}
    (first : UnitVertex.Prepared source degree degreeTwo) (last : UnitVertex.Prepared target degree degreeTwo)
    (edge : Preparation.Prepared source.unit target.unit degree degreeTwo small first.frame last.canonical last.frame)
    (roots : Preparation.Prepared.Roots edge last.roots) {saved : edge.Phases}
    (phase : {value : edge.Phases // value = saved ∧
      (⟨edge, value⟩ : (prepared : Preparation.Prepared source.unit target.unit degree degreeTwo small
        first.frame last.canonical last.frame) × prepared.Phases) =
        Preparation.prepareWithPhases source.unit target.unit degree degreeTwo small
          first.frame last.canonical last.frame first.sourceOwners last.sourceStates})
    (sourceIndex : first.frame.val.Index) (rebaseLeft rebaseRight : Nat)
    (rebase : Interior.EdgeRebaseEndpoints first last edge roots phase.val sourceIndex rebaseLeft rebaseRight)
    (robustLeft robustRight : Nat) :
    RobustEndpointsForRebase first last edge roots phase.val sourceIndex rebaseLeft rebaseRight rebase
      robustLeft robustRight :=
  Interior.prepareEdgeRobustHandoff first last edge roots phase.val phase.property.2 sourceIndex
    rebaseLeft rebaseRight robustLeft robustRight rebase

/-- Prepare one robust head using its actual saved phase, rebase packet and root family.

The existing move and rebase packets are supplied as values. One robust
endpoint producer consumes their same aligned phase, then the existing
rebase-to-robust handoff consumes both exact endpoint packets.
-/
public def prepareRobustEndpointsHead {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {start finish : UnitVertex} (chain : UnitChain degree degreeTwo start finish)
    (positive : 0 < chain.sourceVertices.length) :
    ∀ (entries : SourcePreparations chain) (terminal : UnitVertex.Prepared finish degree degreeTwo)
      (edges : EdgeEntries chain entries terminal) (roots : RootEntries chain entries terminal edges)
      (phases : Phases chain entries terminal edges) (label : Fin degree.value)
      (moveLeft moveRight : Nat)
      (move : MoveEndpointsHead chain entries terminal edges roots phases positive label moveLeft moveRight)
      (rebaseLeft rebaseRight : Nat)
      (rebase : RebaseEndpointsHead chain entries terminal edges roots phases positive label moveLeft moveRight
        move rebaseLeft rebaseRight) (robustLeft robustRight : Nat),
      RobustEndpointsHead chain entries terminal edges roots phases positive label moveLeft moveRight
        move rebaseLeft rebaseRight rebase robustLeft robustRight := by
  cases chain with
  | nil vertex => exact (Nat.not_lt_zero _ positive).elim
  | cons small remaining =>
      intro entries terminal edges roots phases label moveLeft moveRight move rebaseLeft rebaseRight rebase
        robustLeft robustRight
      exact prepareRobustEndpointsForRebase entries.1 (startPreparation remaining entries.2 terminal)
        edges.1 roots.1 move.2.2.1 (Fin.cast entries.1.frame_degree.symm label)
        rebaseLeft rebaseRight rebase.1 robustLeft robustRight

/-- Join the saved robust terminal to a next saved move at its selected source occurrence.

The robust packet's terminal name and the supplied next move's original source
name both compare to the same target preparation's actual robust root. The
next move is indexed by the selected occurrence of this exact phase.
-/
public def edgeRobustToNextMove
    {source middle finish : UnitVertex} {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {small : UnitMoveSmall source.unit middle.unit degree degreeTwo}
    (first : UnitVertex.Prepared source degree degreeTwo)
    (remaining : UnitChain degree degreeTwo middle finish)
    (entries : SourcePreparations remaining) (terminal : UnitVertex.Prepared finish degree degreeTwo)
    (edges : EdgeEntries remaining entries terminal) (roots : RootEntries remaining entries terminal edges)
    (phases : Phases remaining entries terminal edges)
    (edge : Preparation.Prepared source.unit middle.unit degree degreeTwo small
      first.frame (startPreparation remaining entries terminal).canonical
        (startPreparation remaining entries terminal).frame)
    (phase : edge.Phases) (sourceIndex : first.frame.val.Index)
    (robustLeft robustRight : Nat)
    (robust : Interior.EdgeRobustEndpoints first (startPreparation remaining entries terminal)
      edge phase sourceIndex robustLeft robustRight)
    (positive : 0 < remaining.sourceVertices.length) (nextLeft nextRight : Nat)
    (next : MoveEndpointsHead remaining entries terminal edges roots phases positive
      (Fin.cast ((congrArg ChamberFrame.degree
          (startPreparation remaining entries terminal).canonical.frame_eq).trans
        (Frame.Basic.chamberFrame_degree (nonzero_of_normSq_eq_one middle.unit) degree degreeTwo))
        (phase.rebaseIndex sourceIndex)) nextLeft nextRight) :
    Equivalence.NamedEquivalent robust.2.2.2.2.1.root.value.name next.1 :=
  robust.2.2.2.2.2.2.2.2.2.2.trans next.2.1.symm

end Purelib.RootIsolation.Power.Unit.Chain.Basic.UnitChain.EdgeEntries
