module

public import Purelib.RootIsolation.Progressive.Power.Unit.Circuit.Loop.Preparation
public import Purelib.RootIsolation.Progressive.Power.Unit.Circuit.Loop.Intervals
public import Purelib.RootIsolation.Progressive.Power.Unit.Chain.Path.Endpoints

/-!
# Endpoint programs at saved original loop sources

The original bounded source occurrence and its retained prefix-selected
label select one actual numerical edge/root pair and the same aligned
phase. The complete endpoint result retains the original two programs,
protected regions and saved-root comparisons.
-/

namespace Purelib.RootIsolation.Progressive.Power.Unit.Circuit.Loop.Prepared.SourceOutputs

open Purelib.Data.Nat.Positive (RootDegree)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.RootIsolation.Power.Unit.Chain.Basic (UnitChain)

/-- Prepare the actual move endpoints at the same original saved loop source and prefix label.

The whole loop supplies its existing source, edge, root and aligned phase
banks. The occurrence is bounded by its original source word; neither the
prefix action nor any frame, root or numerical edge is prepared again.
Both protection starts remain independent.
-/
public def prepareMoveEndpoints {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    (value : Prepared degree degreeTwo) (phases : value.Phases)
    (aligned : Prepared.Phases.FromPreparation value phases) {parameter : Canonical}
    (outputs : SourceOutputs value parameter) (index : Fin degree.value) (leftStart rightStart : Nat) :
    UnitChain.EdgeEntries.MoveEndpointsAt value.frames.chain.val value.frames.chainEntries value.frames.last
      value.path.1.edges value.roots phases (value.frames.chainIndex outputs.occurrence)
      (outputs.label index) leftStart rightStart :=
  UnitChain.EdgeEntries.prepareMoveEndpointsAt value.frames.chain.val value.frames.chainEntries value.frames.last
    value.path.1.edges value.roots phases aligned (value.frames.chainIndex outputs.occurrence)
    (outputs.label index) leftStart rightStart

open Purelib.Approximation.Gaussian
open Purelib.Geometry.Gaussian.UnitCircle.Basic (UnitVertex)

/-- The original suffix head endpoint packet for the same retained source and prefix label. -/
@[expose] public def SuffixMoveEndpoints {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    (value : Prepared degree degreeTwo) (phases : value.Phases) {parameter : Canonical}
    (outputs : SourceOutputs value parameter)
    (cache : {actual : ToEnd outputs // actual = prepareToEnd value outputs})
    (phaseTail : {actual : cache.val.Phases // actual = retainedToEndPhases value phases outputs cache})
    (index : Fin degree.value) (leftStart rightStart : Nat) :=
  UnitChain.EdgeEntries.MoveEndpointsHead cache.val.chain cache.val.sources cache.val.target
    cache.val.saved.edges cache.val.roots phaseTail.val (UnitChain.EdgeEntries.Suffix.positive cache.val)
    (outputs.label index) leftStart rightStart

/-- Prepare the actual selected suffix head using its retained source, edge, roots and phase tail.

Both supplied caches carry identities to the original loop preparation. The
first endpoint and both saved-root handoffs come from their head values;
no source, suffix, root, phase or prefix label is prepared again.
-/
public def prepareSuffixMoveEndpoints {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    (value : Prepared degree degreeTwo) (phases : value.Phases)
    (aligned : Prepared.Phases.FromPreparation value phases) {parameter : Canonical}
    (outputs : SourceOutputs value parameter)
    (cache : {actual : ToEnd outputs // actual = prepareToEnd value outputs})
    (phaseTail : {actual : cache.val.Phases // actual = retainedToEndPhases value phases outputs cache})
    (index : Fin degree.value) (leftStart rightStart : Nat) :
    SuffixMoveEndpoints value phases outputs cache phaseTail index leftStart rightStart := by
  have originalAligned := retainedToEndPhases_fromPreparation value phases outputs cache aligned
  have tailAligned : UnitChain.EdgeEntries.Phases.FromPreparation cache.val.chain cache.val.sources
      cache.val.target cache.val.saved.edges phaseTail.val :=
    Eq.mpr (congrArg (fun actual : cache.val.Phases =>
      UnitChain.EdgeEntries.Phases.FromPreparation cache.val.chain cache.val.sources cache.val.target
        cache.val.saved.edges actual) phaseTail.property) originalAligned
  exact UnitChain.EdgeEntries.prepareMoveEndpointsHead cache.val.chain (UnitChain.EdgeEntries.Suffix.positive cache.val)
    cache.val.sources cache.val.target cache.val.saved.edges cache.val.roots phaseTail.val tailAligned
    (outputs.label index) leftStart rightStart

/-- The first program in the retained endpoint packet compares with the same saved source output.

The suffix's complete original source identity and the loop's complete frame
lookup identity transport the packet's existing comparison. The source output
and its prefix-selected label are those retained by this exact occurrence.
-/
public def suffixMoveFirstEquivalent {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    (value : Prepared degree degreeTwo) (phases : value.Phases) {parameter : Canonical}
    (outputs : SourceOutputs value parameter)
    (cache : {actual : ToEnd outputs // actual = prepareToEnd value outputs})
    (phaseTail : {actual : cache.val.Phases // actual = retainedToEndPhases value phases outputs cache})
    (index : Fin degree.value) (leftStart rightStart : Nat)
    (packet : SuffixMoveEndpoints value phases outputs cache phaseTail index leftStart rightStart) :
    Equivalence.NamedEquivalent packet.1 (outputs.get index).toApproximation.toNamed := by
  let sourceVertex := value.frames.chain.val.sourceVertices.get (value.frames.chainIndex outputs.occurrence)
  let source := UnitChain.startPreparation cache.val.chain cache.val.sources cache.val.target
  have ownerRead := value.frames.chainEntry_data outputs.occurrence
  have outputRead : (source.robustRoots.get (outputs.label index)).output.val = outputs.get index :=
    (congrArg (fun entry : UnitVertex.Prepared sourceVertex degree degreeTwo =>
      (entry.robustRoots.get (outputs.label index)).output.val) cache.val.start_eq).trans
      ((congrArg (fun entry : (vertex : UnitVertex) × UnitVertex.Prepared vertex degree degreeTwo =>
        (entry.2.robustRoots.get (outputs.label index)).output.val) ownerRead).trans
        (outputs.get_eq index).symm)
  exact Equivalence.NamedEquivalent.transport rfl
    (congrArg (fun output : Geometric.GeometricApproximation => output.toApproximation.toNamed) outputRead)
    packet.2.1

/-- Rebase endpoints attached to the same actual retained suffix move packet. -/
@[expose] public def SuffixRebaseEndpoints {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    (value : Prepared degree degreeTwo) (phases : value.Phases) {parameter : Canonical}
    (outputs : SourceOutputs value parameter)
    (cache : {actual : ToEnd outputs // actual = prepareToEnd value outputs})
    (phaseTail : {actual : cache.val.Phases // actual = retainedToEndPhases value phases outputs cache})
    (index : Fin degree.value) (moveLeft moveRight : Nat)
    (move : SuffixMoveEndpoints value phases outputs cache phaseTail index moveLeft moveRight)
    (rebaseLeft rebaseRight : Nat) :=
  UnitChain.EdgeEntries.RebaseEndpointsHead cache.val.chain cache.val.sources cache.val.target
    cache.val.saved.edges cache.val.roots phaseTail.val (UnitChain.EdgeEntries.Suffix.positive cache.val)
    (outputs.label index) moveLeft moveRight move rebaseLeft rebaseRight

/-- Prepare rebase endpoints and their handoff using the exact supplied suffix move packet.

The packet already retains the original aligned phase. The suffix and its
root and edge tails are supplied values, and the selected label remains the
same prefix-selected label; no preparation is repeated.
-/
public def prepareSuffixRebaseEndpoints {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    (value : Prepared degree degreeTwo) (phases : value.Phases) {parameter : Canonical}
    (outputs : SourceOutputs value parameter)
    (cache : {actual : ToEnd outputs // actual = prepareToEnd value outputs})
    (phaseTail : {actual : cache.val.Phases // actual = retainedToEndPhases value phases outputs cache})
    (index : Fin degree.value) (moveLeft moveRight : Nat)
    (move : SuffixMoveEndpoints value phases outputs cache phaseTail index moveLeft moveRight)
    (rebaseLeft rebaseRight : Nat) :
    SuffixRebaseEndpoints value phases outputs cache phaseTail index moveLeft moveRight
      move rebaseLeft rebaseRight :=
  UnitChain.EdgeEntries.prepareRebaseEndpointsHead cache.val.chain (UnitChain.EdgeEntries.Suffix.positive cache.val)
    cache.val.sources cache.val.target cache.val.saved.edges cache.val.roots phaseTail.val
    (outputs.label index) moveLeft moveRight move rebaseLeft rebaseRight

end Purelib.RootIsolation.Progressive.Power.Unit.Circuit.Loop.Prepared.SourceOutputs
