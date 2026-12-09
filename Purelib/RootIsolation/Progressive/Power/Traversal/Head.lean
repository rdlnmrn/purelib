module

meta import Purelib.Elab.ConstructiveInjectivity
public import Purelib.RootIsolation.Progressive.Power.RobustPath.Points
public import Purelib.RootIsolation.Progressive.Power.Unit.Chain.Path.Rebase
public import Purelib.Riemann.RootContinuation.PowerSubdivision.Terminal
import Purelib.Data.List.DependentProduct

/-!
# Requests and points on retained unit-chain heads

A request carries the independent observation starts and tolerances for one
original chain occurrence. Its move, rebase and robust fields retain the actual
endpoint packets and the original ordered target word.
-/

public section

namespace Purelib.RootIsolation.Power.Unit.Chain.Basic.UnitChain.EdgeEntries

open Purelib
open Purelib.Data
open Purelib.Data.Gaussian.Norm.Nonzero (nonzero_of_normSq_eq_one)
open Purelib.RootIsolation.Progressive.Chamber.Frame (ChamberFrame)
open Purelib.RootIsolation.Progressive.Power
open Purelib.RootIsolation.Progressive.Power.Unit.Move.Path
open Purelib.RootIsolation.Power.Unit.Move.Budget (UnitMoveSmall)
open Purelib.Riemann.Branches.ClearSheetContinuation
open Purelib.Riemann.RootContinuation.CoherentRoot.Chamber
open Purelib.Riemann.RootContinuation.CoherentRoot.Chamber.Power
open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Data.Nat.Positive (RootDegree)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Gaussian.UnitCircle.Basic (UnitVertex)

set_option genInjectivity false in
/-- Endpoint observation starts and positive path precision for one traversal phase. -/
structure PointPhaseEntry where
  /-- Starting observation for the phase's source endpoint. -/
  left : Nat
  /-- Starting observation for the phase's target endpoint. -/
  right : Nat
  /-- Requested precision for the phase's point path. -/
  requested : Rational
  /-- The phase's path precision is positive. -/
  requestedPositive : 0 < requested

constructive_injectivity PointPhaseEntry

set_option genInjectivity false in
/-- Observation starts and path precisions for the move, rebase, and robust phases of one chain edge. -/
structure PointPhaseRequest where
  /-- Move-phase endpoint starts and path precision. -/
  move : PointPhaseEntry
  /-- Rebase-phase endpoint starts and path precision. -/
  rebase : PointPhaseEntry
  /-- Robust-phase endpoint starts and path precision. -/
  robust : PointPhaseEntry

constructive_injectivity PointPhaseRequest

namespace PointPhaseRequest

/-- Starting observation for the move's source endpoint. -/
abbrev moveLeft (p : PointPhaseRequest) : Nat := p.move.left
/-- Starting observation for the move's target endpoint. -/
abbrev moveRight (p : PointPhaseRequest) : Nat := p.move.right
/-- Starting observation for the rebase's source endpoint. -/
abbrev rebaseLeft (p : PointPhaseRequest) : Nat := p.rebase.left
/-- Starting observation for the rebase's target endpoint. -/
abbrev rebaseRight (p : PointPhaseRequest) : Nat := p.rebase.right
/-- Starting observation for the robust phase's source endpoint. -/
abbrev robustLeft (p : PointPhaseRequest) : Nat := p.robust.left
/-- Starting observation for the robust phase's target endpoint. -/
abbrev robustRight (p : PointPhaseRequest) : Nat := p.robust.right
/-- Requested precision for the move point path. -/
abbrev moveRequested (p : PointPhaseRequest) : Rational := p.move.requested
/-- Positivity of `moveRequested`. -/
theorem moveRequestedPositive (p : PointPhaseRequest) : 0 < p.moveRequested := p.move.requestedPositive
/-- Requested precision for the rebase point path. -/
abbrev rebaseRequested (p : PointPhaseRequest) : Rational := p.rebase.requested
/-- Positivity of `rebaseRequested`. -/
theorem rebaseRequestedPositive (p : PointPhaseRequest) : 0 < p.rebaseRequested := p.rebase.requestedPositive
/-- Requested precision for the robust point path. -/
abbrev robustRequested (p : PointPhaseRequest) : Rational := p.robust.requested
/-- Positivity of `robustRequested`. -/
theorem robustRequestedPositive (p : PointPhaseRequest) : 0 < p.robustRequested := p.robust.requestedPositive

end PointPhaseRequest

set_option genInjectivity false in
/-- Subdivision clock and neighbor comparison starts for one chain edge. -/
structure PointNeighborStarts where
  /-- Initial subdivision clock. -/
  initial : Nat
  /-- Target start used by neighbor root comparisons. -/
  rootTargetStart : Nat
  /-- Source start used by neighbor root comparisons. -/
  rootSourceStart : Nat
  /-- Target start used by move-neighbor product comparisons. -/
  moveTargetStart : Nat
  /-- Source start used by move-neighbor product comparisons. -/
  moveSourceStart : Nat
  /-- Target start used by rebase-neighbor product comparisons. -/
  rebaseTargetStart : Nat
  /-- Source start used by rebase-neighbor product comparisons. -/
  rebaseSourceStart : Nat
  /-- Target start used by robust-neighbor product comparisons. -/
  robustTargetStart : Nat
  /-- Source start used by robust-neighbor product comparisons. -/
  robustSourceStart : Nat

constructive_injectivity PointNeighborStarts

set_option genInjectivity false in
/-- Target/source starts and positive tolerance for one handoff comparison. -/
structure PointHandoffEntry where
  /-- Target start for the handoff. -/
  target : Nat
  /-- Source start for the handoff. -/
  source : Nat
  /-- Tolerance for the handoff. -/
  tolerance : Rational
  /-- The handoff tolerance is positive. -/
  positive : 0 < tolerance

constructive_injectivity PointHandoffEntry

set_option genInjectivity false in
/-- Phase-to-phase and cross-edge handoff starts and tolerances for one chain edge. -/
structure PointHandoffRequest where
  /-- Move-to-rebase handoff starts and tolerance. -/
  moveRebase : PointHandoffEntry
  /-- Rebase-to-robust handoff starts and tolerance. -/
  rebaseRobust : PointHandoffEntry
  /-- Robust-to-next-move cross-edge handoff starts and tolerance. -/
  cross : PointHandoffEntry

constructive_injectivity PointHandoffRequest

namespace PointHandoffRequest

/-- Target start for the move-to-rebase handoff. -/
abbrev moveRebaseTarget (h : PointHandoffRequest) : Nat := h.moveRebase.target
/-- Source start for the move-to-rebase handoff. -/
abbrev moveRebaseSource (h : PointHandoffRequest) : Nat := h.moveRebase.source
/-- Tolerance for the move-to-rebase handoff. -/
abbrev moveRebaseTolerance (h : PointHandoffRequest) : Rational := h.moveRebase.tolerance
/-- Positivity of `moveRebaseTolerance`. -/
theorem moveRebasePositive (h : PointHandoffRequest) : 0 < h.moveRebaseTolerance := h.moveRebase.positive
/-- Target start for the rebase-to-robust handoff. -/
abbrev rebaseRobustTarget (h : PointHandoffRequest) : Nat := h.rebaseRobust.target
/-- Source start for the rebase-to-robust handoff. -/
abbrev rebaseRobustSource (h : PointHandoffRequest) : Nat := h.rebaseRobust.source
/-- Tolerance for the rebase-to-robust handoff. -/
abbrev rebaseRobustTolerance (h : PointHandoffRequest) : Rational := h.rebaseRobust.tolerance
/-- Positivity of `rebaseRobustTolerance`. -/
theorem rebaseRobustPositive (h : PointHandoffRequest) : 0 < h.rebaseRobustTolerance := h.rebaseRobust.positive
/-- Target start for the robust-to-next-move handoff. -/
abbrev crossTarget (h : PointHandoffRequest) : Nat := h.cross.target
/-- Source start for the robust-to-next-move handoff. -/
abbrev crossSource (h : PointHandoffRequest) : Nat := h.cross.source
/-- Tolerance for the robust-to-next-move handoff. -/
abbrev crossTolerance (h : PointHandoffRequest) : Rational := h.cross.tolerance
/-- Positivity of `crossTolerance`. -/
theorem crossPositive (h : PointHandoffRequest) : 0 < h.crossTolerance := h.cross.positive

end PointHandoffRequest

set_option genInjectivity false in
/-- Independent finite requests for one original move, rebase and robust edge.

The last cross-edge payment is unused at a final edge. Every tolerance is
positive, and endpoint, neighbor and handoff starts remain distinct.
-/
structure PointRequest where
  /-- Phase endpoint starts and path precisions. -/
  phases : PointPhaseRequest
  /-- Initial subdivision clock and neighbor comparison starts. -/
  neighbors : PointNeighborStarts
  /-- Inter-phase and cross-edge handoff starts and tolerances. -/
  handoffs : PointHandoffRequest

constructive_injectivity PointRequest

namespace PointRequest

/-- Starting observation for the move's source endpoint. -/
abbrev moveLeft (r : PointRequest) : Nat := r.phases.moveLeft
/-- Starting observation for the move's target endpoint. -/
abbrev moveRight (r : PointRequest) : Nat := r.phases.moveRight
/-- Starting observation for the rebase's source endpoint. -/
abbrev rebaseLeft (r : PointRequest) : Nat := r.phases.rebaseLeft
/-- Starting observation for the rebase's target endpoint. -/
abbrev rebaseRight (r : PointRequest) : Nat := r.phases.rebaseRight
/-- Starting observation for the robust phase's source endpoint. -/
abbrev robustLeft (r : PointRequest) : Nat := r.phases.robustLeft
/-- Starting observation for the robust phase's target endpoint. -/
abbrev robustRight (r : PointRequest) : Nat := r.phases.robustRight
/-- Requested precision for the move point path. -/
abbrev moveRequested (r : PointRequest) : Rational := r.phases.moveRequested
/-- Positivity of `moveRequested`. -/
abbrev moveRequestedPositive (r : PointRequest) : 0 < r.moveRequested := r.phases.moveRequestedPositive
/-- Requested precision for the rebase point path. -/
abbrev rebaseRequested (r : PointRequest) : Rational := r.phases.rebaseRequested
/-- Positivity of `rebaseRequested`. -/
abbrev rebaseRequestedPositive (r : PointRequest) : 0 < r.rebaseRequested := r.phases.rebaseRequestedPositive
/-- Requested precision for the robust point path. -/
abbrev robustRequested (r : PointRequest) : Rational := r.phases.robustRequested
/-- Positivity of `robustRequested`. -/
abbrev robustRequestedPositive (r : PointRequest) : 0 < r.robustRequested := r.phases.robustRequestedPositive
/-- Initial subdivision clock. -/
abbrev initial (r : PointRequest) : Nat := r.neighbors.initial
/-- Target start used by neighbor root comparisons. -/
abbrev rootTargetStart (r : PointRequest) : Nat := r.neighbors.rootTargetStart
/-- Source start used by neighbor root comparisons. -/
abbrev rootSourceStart (r : PointRequest) : Nat := r.neighbors.rootSourceStart
/-- Target start used by move-neighbor product comparisons. -/
abbrev moveTargetStart (r : PointRequest) : Nat := r.neighbors.moveTargetStart
/-- Source start used by move-neighbor product comparisons. -/
abbrev moveSourceStart (r : PointRequest) : Nat := r.neighbors.moveSourceStart
/-- Target start used by rebase-neighbor product comparisons. -/
abbrev rebaseTargetStart (r : PointRequest) : Nat := r.neighbors.rebaseTargetStart
/-- Source start used by rebase-neighbor product comparisons. -/
abbrev rebaseSourceStart (r : PointRequest) : Nat := r.neighbors.rebaseSourceStart
/-- Target start used by robust-neighbor product comparisons. -/
abbrev robustTargetStart (r : PointRequest) : Nat := r.neighbors.robustTargetStart
/-- Source start used by robust-neighbor product comparisons. -/
abbrev robustSourceStart (r : PointRequest) : Nat := r.neighbors.robustSourceStart
/-- Target start for the move-to-rebase handoff. -/
abbrev moveRebaseTarget (r : PointRequest) : Nat := r.handoffs.moveRebaseTarget
/-- Source start for the move-to-rebase handoff. -/
abbrev moveRebaseSource (r : PointRequest) : Nat := r.handoffs.moveRebaseSource
/-- Tolerance for the move-to-rebase handoff. -/
abbrev moveRebaseTolerance (r : PointRequest) : Rational := r.handoffs.moveRebaseTolerance
/-- Positivity of `moveRebaseTolerance`. -/
abbrev moveRebasePositive (r : PointRequest) : 0 < r.moveRebaseTolerance := r.handoffs.moveRebasePositive
/-- Target start for the rebase-to-robust handoff. -/
abbrev rebaseRobustTarget (r : PointRequest) : Nat := r.handoffs.rebaseRobustTarget
/-- Source start for the rebase-to-robust handoff. -/
abbrev rebaseRobustSource (r : PointRequest) : Nat := r.handoffs.rebaseRobustSource
/-- Tolerance for the rebase-to-robust handoff. -/
abbrev rebaseRobustTolerance (r : PointRequest) : Rational := r.handoffs.rebaseRobustTolerance
/-- Positivity of `rebaseRobustTolerance`. -/
abbrev rebaseRobustPositive (r : PointRequest) : 0 < r.rebaseRobustTolerance :=
  r.handoffs.rebaseRobustPositive
/-- Target start for the robust-to-next-move handoff. -/
abbrev crossTarget (r : PointRequest) : Nat := r.handoffs.crossTarget
/-- Source start for the robust-to-next-move handoff. -/
abbrev crossSource (r : PointRequest) : Nat := r.handoffs.crossSource
/-- Tolerance for the robust-to-next-move handoff. -/
abbrev crossTolerance (r : PointRequest) : Rational := r.handoffs.crossTolerance
/-- Positivity of `crossTolerance`. -/
abbrev crossPositive (r : PointRequest) : 0 < r.crossTolerance := r.handoffs.crossPositive

end PointRequest

/-- A point request for each actual source occurrence of a retained chain. -/
@[expose] def PointRequests {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {start finish : UnitVertex} (chain : UnitChain degree degreeTwo start finish) :=
  List.DependentProduct chain.sourceVertices (fun _ => PointRequest)

/-- The optional paid crossing from one retained product to the next.

No payment is needed for an absent next head. A present target retains the
exact supplied product and its original directed request.
-/
@[expose] def PointCross (source : CoherentNamed) (target : Option CoherentNamed)
    (request : PointRequest) : Type 1 :=
  match target with
  | none => PUnit.{2}
  | some actual => Interior.AnchoredProductPayment source actual
      request.crossTarget request.crossSource request.crossTolerance request.crossPositive

/-- Exact rebase-continuation type for one supplied move terminal and word.

The original preparations, edge, root bank, phase and move packet are value
arguments. The result is the existing rebase continuation for that point and
request, with its original word and independently retained payment.
-/
@[expose] def PointRebaseField
    {source target : UnitVertex} {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {small : UnitMoveSmall source.unit target.unit degree degreeTwo}
    (request : PointRequest)
    (first : UnitVertex.Prepared source degree degreeTwo)
    (last : UnitVertex.Prepared target degree degreeTwo)
    (edge : Preparation.Prepared source.unit target.unit degree degreeTwo small
      first.frame last.canonical last.frame)
    (roots : Preparation.Prepared.Roots edge last.roots)
    (phase : edge.Phases) (label : Fin degree.value)
    (move : Interior.EdgeMoveEndpoints first last edge roots label request.moveLeft request.moveRight)
    (denominator : CoherentNamed) (apart : Named.Apart denominator.name) (anchor : CoherentNamed)
    (moveTerminal : {value : Interior.AnchoredPoint move.actualBridge.val move.actualInputs 1 InteriorStep.one_inside
        denominator apart anchor //
      value = Interior.AnchoredPoint.ofProgram move.lastPoint move.lastProgram denominator apart anchor})
    (targets : List Subdivision.Endpoint) :=
  @Interior.RebasePointContinuation.{0} source target degree degreeTwo small first last edge roots phase label
    request.moveLeft request.moveRight move denominator apart anchor moveTerminal targets
    request.rebaseRequested request.rebaseTargetStart request.rebaseSourceStart request.rebaseLeft request.rebaseRight
    request.moveRebaseTarget request.moveRebaseSource request.moveRebaseTolerance request.moveRebasePositive

/-- Read the supplied rebase field's original terminal point. -/
@[expose] def PointRebaseField.terminalPoint
    {source target : UnitVertex} {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {small : UnitMoveSmall source.unit target.unit degree degreeTwo}
    (request : PointRequest)
    (first : UnitVertex.Prepared source degree degreeTwo)
    (last : UnitVertex.Prepared target degree degreeTwo)
    (edge : Preparation.Prepared source.unit target.unit degree degreeTwo small
      first.frame last.canonical last.frame)
    (roots : Preparation.Prepared.Roots edge last.roots)
    (phase : edge.Phases) (label : Fin degree.value)
    (move : Interior.EdgeMoveEndpoints first last edge roots label request.moveLeft request.moveRight)
    (denominator : CoherentNamed) (apart : Named.Apart denominator.name) (anchor : CoherentNamed)
    (moveTerminal : {value : Interior.AnchoredPoint move.actualBridge.val move.actualInputs 1 InteriorStep.one_inside
        denominator apart anchor //
      value = Interior.AnchoredPoint.ofProgram move.lastPoint move.lastProgram denominator apart anchor})
    (targets : List Subdivision.Endpoint)
    (rebase : @PointRebaseField source target degree degreeTwo small request first last edge roots phase label move
      denominator apart anchor moveTerminal targets) :
    Interior.RebaseTerminalPoint first last edge roots phase (Fin.cast first.frame_degree.symm label)
      request.rebaseLeft request.rebaseRight rebase.1 denominator apart anchor :=
  @Interior.RebasePointContinuation.terminalPoint source target degree degreeTwo small first last edge roots phase
    label request.moveLeft request.moveRight move denominator apart anchor moveTerminal targets request.rebaseRequested
    request.rebaseTargetStart request.rebaseSourceStart request.rebaseLeft request.rebaseRight request.moveRebaseTarget
    request.moveRebaseSource request.moveRebaseTolerance request.moveRebasePositive rebase

/-- Exact robust-continuation type for a supplied rebase terminal and word.

The original preparations, edge, roots, phase and rebase packet are value
arguments. The result retains the existing robust continuation with the same
point, word and independently retained payment.
-/
@[expose] def PointRobustField
    {source target : UnitVertex} {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {small : UnitMoveSmall source.unit target.unit degree degreeTwo}
    (request : PointRequest)
    (first : UnitVertex.Prepared source degree degreeTwo)
    (last : UnitVertex.Prepared target degree degreeTwo)
    (edge : Preparation.Prepared source.unit target.unit degree degreeTwo small
      first.frame last.canonical last.frame)
    (roots : Preparation.Prepared.Roots edge last.roots)
    (phase : edge.Phases) (sourceIndex : first.frame.val.Index)
    (rebase : Interior.EdgeRebaseEndpoints first last edge roots phase sourceIndex
      request.rebaseLeft request.rebaseRight)
    (denominator : CoherentNamed) (apart : Named.Apart denominator.name) (anchor : CoherentNamed)
    (rebaseTerminal : {value : Interior.AnchoredPoint (phase.rebaseBridge sourceIndex) rebase.inputs 1
        InteriorStep.one_inside denominator apart anchor //
      value = Interior.AnchoredPoint.ofProgram rebase.terminal rebase.terminalProgram denominator apart anchor})
    (targets : List Subdivision.Endpoint) :=
  @Interior.RobustPointContinuation.{0} source target degree degreeTwo small first last edge roots phase sourceIndex
    request.rebaseLeft request.rebaseRight rebase denominator apart anchor rebaseTerminal targets
    request.robustRequested request.robustTargetStart request.robustSourceStart request.robustLeft request.robustRight
    request.rebaseRobustTarget request.rebaseRobustSource request.rebaseRobustTolerance request.rebaseRobustPositive

/-- The paired rebase and robust continuations for one retained move point.

Both stages keep their original packets, point paths, root relations and
payments. The robust stage uses the actual terminal point of the paired
rebase stage and the same supplied target word.
-/
@[expose] def PointPhaseFields
    {source target : UnitVertex} {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {small : UnitMoveSmall source.unit target.unit degree degreeTwo}
    (request : PointRequest)
    (first : UnitVertex.Prepared source degree degreeTwo)
    (last : UnitVertex.Prepared target degree degreeTwo)
    (edge : Preparation.Prepared source.unit target.unit degree degreeTwo small
      first.frame last.canonical last.frame)
    (roots : Preparation.Prepared.Roots edge last.roots)
    (phase : edge.Phases) (label : Fin degree.value)
    (move : Interior.EdgeMoveEndpoints first last edge roots label request.moveLeft request.moveRight)
    (denominator : CoherentNamed) (apart : Named.Apart denominator.name) (anchor : CoherentNamed)
    (moveTerminal : {value : Interior.AnchoredPoint move.actualBridge.val move.actualInputs 1 InteriorStep.one_inside
        denominator apart anchor //
      value = Interior.AnchoredPoint.ofProgram move.lastPoint move.lastProgram denominator apart anchor})
    (targets : List Subdivision.Endpoint) : Type 1 :=
  (rebase : @PointRebaseField source target degree degreeTwo small request first last edge roots phase label move
    denominator apart anchor moveTerminal targets) ×
    @PointRobustField source target degree degreeTwo small request first last edge roots phase
      (Fin.cast first.frame_degree.symm label) rebase.1 denominator apart anchor
      (@PointRebaseField.terminalPoint source target degree degreeTwo small request first last edge roots phase label
        move denominator apart anchor moveTerminal targets rebase) targets

/-- The retained move packet, paid clocks and ordered point path of one head.

All three fields belong to the supplied original chain and source, edge,
root and phase spines. The point path retains the exact move and clock values
and uses the independent observation starts from the supplied request.
-/
@[expose] def PointMoveFields
    {degree : RootDegree} {degreeTwo : 2 ≤ degree.value} {start finish : UnitVertex}
    (chain : UnitChain degree degreeTwo start finish) (positive : 0 < chain.sourceVertices.length)
    (entries : SourcePreparations chain) (terminal : UnitVertex.Prepared finish degree degreeTwo)
    (edges : EdgeEntries chain entries terminal) (roots : RootEntries chain entries terminal edges)
    (phases : Phases chain entries terminal edges) (label : Fin degree.value)
    (denominator : CoherentNamed) (apart : Named.Apart denominator.name) (anchor : CoherentNamed)
    (request : PointRequest) : Type 1 :=
  (move : @MoveEndpointsHead degree degreeTwo start finish chain entries terminal edges roots phases positive
    label request.moveLeft request.moveRight) ×
    (clocks : @MoveClocksHead degree degreeTwo start finish chain entries terminal edges roots phases positive
      label request.moveLeft request.moveRight move denominator apart anchor request.moveRequested request.initial) ×
      @MovePointPathHead.{0} degree degreeTwo start finish chain entries terminal edges roots phases positive
        label request.moveLeft request.moveRight move denominator apart anchor request.moveRequested
        request.initial clocks
        request.rootTargetStart request.rootSourceStart request.moveTargetStart request.moveSourceStart

/-- Pay the move clocks from the original pair of certified head vertices. -/
private def preparePointMoveClocks
    {degree : RootDegree} {degreeTwo : 2 ≤ degree.value} {start finish : UnitVertex}
    (chain : UnitChain degree degreeTwo start finish) (positive : 0 < chain.sourceVertices.length)
    (entries : SourcePreparations chain) (terminal : UnitVertex.Prepared finish degree degreeTwo)
    (edges : EdgeEntries chain entries terminal) (roots : RootEntries chain entries terminal edges)
    (phases : Phases chain entries terminal edges) (label : Fin degree.value)
    (denominator : CoherentNamed) (apart : Named.Apart denominator.name) (anchor : CoherentNamed)
    (r : PointRequest) (vertices : HeadVertices chain)
    (move : MoveEndpointsHead chain entries terminal edges roots phases positive label r.moveLeft r.moveRight) :
    MoveClocksHead chain entries terminal edges roots phases positive label r.moveLeft r.moveRight move
      denominator apart anchor r.moveRequested r.initial :=
  prepareMoveClocksHead chain positive vertices.1.val vertices.1.property vertices.2.val vertices.2.property
    entries terminal edges roots phases label r.moveLeft r.moveRight move denominator apart anchor
    r.moveRequested r.moveRequestedPositive r.initial

/-- Prepare the original move packet, pay its clocks, and retain its shared ordered points. -/
def preparePointMoveFields
    {degree : RootDegree} {degreeTwo : 2 ≤ degree.value} {start finish : UnitVertex}
    (chain : UnitChain degree degreeTwo start finish) (positive : 0 < chain.sourceVertices.length)
    (entries : SourcePreparations chain) (terminal : UnitVertex.Prepared finish degree degreeTwo)
    (edges : EdgeEntries chain entries terminal) (roots : RootEntries chain entries terminal edges)
    (phases : Phases chain entries terminal edges)
    (aligned : Phases.FromPreparation chain entries terminal edges phases)
    (label : Fin degree.value) (denominator : CoherentNamed) (apart : Named.Apart denominator.name)
    (anchor : CoherentNamed) (r : PointRequest)
    (word : {value : List UnitVertex // value = chain.sourceVertices})
    (finishValue : {value : UnitVertex // value = finish}) :
    PointMoveFields chain positive entries terminal edges roots phases label denominator apart anchor r :=
  let vertices := headVerticesFromWord chain positive word finishValue
  let move := prepareMoveEndpointsHead chain positive entries terminal edges roots phases aligned
    label r.moveLeft r.moveRight
  let clocks := preparePointMoveClocks chain positive entries terminal edges roots phases label
    denominator apart anchor r vertices move
  let movePath := prepareMovePointPathHead chain positive entries terminal edges roots phases label
    r.moveLeft r.moveRight move denominator apart anchor r.moveRequested r.initial clocks
    r.rootTargetStart r.rootSourceStart r.moveTargetStart r.moveSourceStart
  ⟨move, clocks, movePath⟩

end Purelib.RootIsolation.Power.Unit.Chain.Basic.UnitChain.EdgeEntries
