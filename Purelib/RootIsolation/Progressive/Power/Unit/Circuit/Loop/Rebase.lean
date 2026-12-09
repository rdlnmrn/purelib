module

public import Purelib.RootIsolation.Progressive.Power.Unit.Circuit.Loop.Points
public import Purelib.RootIsolation.Progressive.Power.Unit.Chain.Path.Rebase

/-!
# Rebase points on a retained circuit suffix

The original suffix reuses its saved move clock word and rebase packet
for ordered anchored points and comparisons on the same rebase bridge.
-/

namespace Purelib.RootIsolation.Progressive.Power.Unit.Circuit.Loop.Prepared.SourceOutputs

open Purelib.Data.Nat.Positive (RootDegree)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.RootIsolation.Power.Unit.Chain.Basic (UnitChain)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)

/-- The original suffix head's rebase points on the same saved dyadic move word. -/
@[expose] public def SuffixRebasePointPath {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    (value : Prepared degree degreeTwo) (phases : value.Phases) {parameter : Canonical}
    (outputs : SourceOutputs value parameter)
    (cache : {actual : ToEnd outputs // actual = prepareToEnd value outputs})
    (phaseTail : {actual : cache.val.Phases // actual = retainedToEndPhases value phases outputs cache})
    (index : Fin degree.value) (moveLeft moveRight : Nat)
    (move : SuffixMoveEndpoints value phases outputs cache phaseTail index moveLeft moveRight)
    (rebaseLeft rebaseRight : Nat)
    (rebase : SuffixRebaseEndpoints value phases outputs cache phaseTail index moveLeft moveRight
      move rebaseLeft rebaseRight)
    (normalization : NormalizedToEnd outputs cache.val index)
    (anchor : CoherentNamed) (requested : Rational) (initial : Nat)
    (clocks : SuffixMoveClocks value phases outputs cache phaseTail index moveLeft moveRight move
      normalization anchor requested initial)
    (rootTargetStart rootSourceStart targetStart sourceStart : Nat)
    (path : SuffixMovePointPath value phases outputs cache phaseTail index moveLeft moveRight move
      normalization anchor requested initial clocks rootTargetStart rootSourceStart targetStart sourceStart) :=
  UnitChain.EdgeEntries.RebasePointPathHead cache.val.chain cache.val.sources cache.val.target
    cache.val.saved.edges cache.val.roots phaseTail.val (UnitChain.EdgeEntries.Suffix.positive cache.val)
    (outputs.label index) moveLeft moveRight move rebaseLeft rebaseRight rebase
    normalization.denominator.1 normalization.denominator.2 anchor requested initial clocks
    rootTargetStart rootSourceStart targetStart sourceStart path

/-- Prepare the original suffix's rebase points using the retained move path's target word.

The supplied suffix, aligned phase, endpoint packet, normalization, anchor
and move point path remain their actual saved values. The new path shares
that exact dyadic word and keeps its own rebase points and payments.
-/
public def prepareSuffixRebasePointPath {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    (value : Prepared degree degreeTwo) (phases : value.Phases) {parameter : Canonical}
    (outputs : SourceOutputs value parameter)
    (cache : {actual : ToEnd outputs // actual = prepareToEnd value outputs})
    (phaseTail : {actual : cache.val.Phases // actual = retainedToEndPhases value phases outputs cache})
    (index : Fin degree.value) (moveLeft moveRight : Nat)
    (move : SuffixMoveEndpoints value phases outputs cache phaseTail index moveLeft moveRight)
    (rebaseLeft rebaseRight : Nat)
    (rebase : SuffixRebaseEndpoints value phases outputs cache phaseTail index moveLeft moveRight
      move rebaseLeft rebaseRight)
    (normalization : NormalizedToEnd outputs cache.val index)
    (anchor : CoherentNamed) (requested : Rational) (requestedPositive : 0 < requested) (initial : Nat)
    (clocks : SuffixMoveClocks value phases outputs cache phaseTail index moveLeft moveRight move
      normalization anchor requested initial)
    (rootTargetStart rootSourceStart targetStart sourceStart : Nat)
    (path : SuffixMovePointPath value phases outputs cache phaseTail index moveLeft moveRight move
      normalization anchor requested initial clocks rootTargetStart rootSourceStart targetStart sourceStart) :
    SuffixRebasePointPath value phases outputs cache phaseTail index moveLeft moveRight move
      rebaseLeft rebaseRight rebase normalization anchor requested initial clocks
      rootTargetStart rootSourceStart targetStart sourceStart path :=
  UnitChain.EdgeEntries.prepareRebasePointPathHead cache.val.chain
    (UnitChain.EdgeEntries.Suffix.positive cache.val) cache.val.sources cache.val.target
    cache.val.saved.edges cache.val.roots phaseTail.val (outputs.label index) moveLeft moveRight move
    rebaseLeft rebaseRight rebase normalization.denominator.1 normalization.denominator.2 anchor
    requested requestedPositive initial clocks rootTargetStart rootSourceStart targetStart sourceStart path

end Purelib.RootIsolation.Progressive.Power.Unit.Circuit.Loop.Prepared.SourceOutputs
