module

public import Purelib.RootIsolation.Progressive.Power.Unit.Circuit.Loop.Endpoints
public import Purelib.RootIsolation.Progressive.Power.RobustPath

/-!
# Robust endpoint handoff on a retained circuit suffix

The saved move and rebase packets supply the original phase and roots
for the robust endpoint and its rebase handoff.
-/

namespace Purelib.RootIsolation.Progressive.Power.Unit.Circuit.Loop.Prepared.SourceOutputs

open Purelib.Data.Nat.Positive (RootDegree)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.RootIsolation.Power.Unit.Chain.Basic (UnitChain)

/-- The original robust endpoint packet at this same saved suffix source. -/
@[expose] public def SuffixRobustEndpoints {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    (value : Prepared degree degreeTwo) (phases : value.Phases) {parameter : Canonical}
    (outputs : SourceOutputs value parameter)
    (cache : {actual : ToEnd outputs // actual = prepareToEnd value outputs})
    (phaseTail : {actual : cache.val.Phases // actual = retainedToEndPhases value phases outputs cache})
    (index : Fin degree.value) (moveLeft moveRight : Nat)
    (move : SuffixMoveEndpoints value phases outputs cache phaseTail index moveLeft moveRight)
    (rebaseLeft rebaseRight : Nat)
    (rebase : SuffixRebaseEndpoints value phases outputs cache phaseTail index moveLeft moveRight
      move rebaseLeft rebaseRight) (robustLeft robustRight : Nat) :=
  UnitChain.EdgeEntries.RobustEndpointsHead cache.val.chain cache.val.sources cache.val.target
    cache.val.saved.edges cache.val.roots phaseTail.val (UnitChain.EdgeEntries.Suffix.positive cache.val)
    (outputs.label index) moveLeft moveRight move rebaseLeft rebaseRight rebase robustLeft robustRight

/-- Prepare the actual robust endpoint and rebase handoff on the supplied retained suffix.

The existing move packet supplies its own aligned phase, and the original
rebase packet remains the handoff's source. No phase, rebase packet, root
family or move packet is prepared again.
-/
public def prepareSuffixRobustEndpoints {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    (value : Prepared degree degreeTwo) (phases : value.Phases) {parameter : Canonical}
    (outputs : SourceOutputs value parameter)
    (cache : {actual : ToEnd outputs // actual = prepareToEnd value outputs})
    (phaseTail : {actual : cache.val.Phases // actual = retainedToEndPhases value phases outputs cache})
    (index : Fin degree.value) (moveLeft moveRight : Nat)
    (move : SuffixMoveEndpoints value phases outputs cache phaseTail index moveLeft moveRight)
    (rebaseLeft rebaseRight : Nat)
    (rebase : SuffixRebaseEndpoints value phases outputs cache phaseTail index moveLeft moveRight
      move rebaseLeft rebaseRight) (robustLeft robustRight : Nat) :
    SuffixRobustEndpoints value phases outputs cache phaseTail index moveLeft moveRight move
      rebaseLeft rebaseRight rebase robustLeft robustRight :=
  UnitChain.EdgeEntries.prepareRobustEndpointsHead cache.val.chain (UnitChain.EdgeEntries.Suffix.positive cache.val)
    cache.val.sources cache.val.target cache.val.saved.edges cache.val.roots phaseTail.val
    (outputs.label index) moveLeft moveRight move rebaseLeft rebaseRight rebase robustLeft robustRight

end Purelib.RootIsolation.Progressive.Power.Unit.Circuit.Loop.Prepared.SourceOutputs
