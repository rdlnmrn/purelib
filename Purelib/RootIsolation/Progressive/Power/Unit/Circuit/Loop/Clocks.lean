module

public import Purelib.RootIsolation.Progressive.Power.Unit.Circuit.Loop.Endpoints
public import Purelib.RootIsolation.Progressive.Power.Unit.Chain.Path.Clocks

/-!
# Clocks on a retained circuit suffix

A suffix consumes the existing source word, move packet and normalization.
One initial paid clock preparation uses their same bridge and denominator.
-/

namespace Purelib.RootIsolation.Progressive.Power.Unit.Circuit.Loop.Prepared.SourceOutputs

open Purelib.Data.Nat.Positive (RootDegree)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.RootIsolation.Power.Unit.Chain.Basic (UnitChain)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)

/-- Read the exact retained source-word tail and the saved circuit finish as one head view.

The original source list is dropped only to the saved source occurrence.
Its first two retained vertices determine the head; the last edge uses
that same circuit's retained first vertex as its terminal value.
-/
public def prepareSuffixHeadVertices {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    (value : Prepared degree degreeTwo) {parameter : Canonical} (outputs : SourceOutputs value parameter)
    (cache : {actual : ToEnd outputs // actual = prepareToEnd value outputs}) :
    UnitChain.EdgeEntries.HeadVertices cache.val.chain := by
  let sourceTail := value.frames.sources.val.drop outputs.occurrence.val
  have indexRead : (value.frames.chainIndex outputs.occurrence).val = outputs.occurrence.val := rfl
  have tailRead : sourceTail = cache.val.chain.sourceVertices :=
    (congrArg (fun word => word.drop outputs.occurrence.val) value.frames.sources.property).trans
      ((congrArg (fun position : Nat => value.frames.chain.val.sourceVertices.drop position) indexRead.symm).trans
        ((UnitChain.sourceSuffix_vertices value.frames.chain.val
          (value.frames.chainIndex outputs.occurrence)).symm.trans
          (congrArg UnitChain.sourceVertices cache.val.chain_eq).symm))
  exact UnitChain.EdgeEntries.headVerticesFromWord cache.val.chain
    (UnitChain.EdgeEntries.Suffix.positive cache.val) ⟨sourceTail, tailRead⟩
    ⟨value.frames.vertex value.frames.zero, value.frames.first_vertex⟩

/-- Paid move clocks using the exact saved suffix packet and denominator. -/
@[expose] public def SuffixMoveClocks {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    (value : Prepared degree degreeTwo) (phases : value.Phases) {parameter : Canonical}
    (outputs : SourceOutputs value parameter)
    (cache : {actual : ToEnd outputs // actual = prepareToEnd value outputs})
    (phaseTail : {actual : cache.val.Phases // actual = retainedToEndPhases value phases outputs cache})
    (index : Fin degree.value) (moveLeft moveRight : Nat)
    (move : SuffixMoveEndpoints value phases outputs cache phaseTail index moveLeft moveRight)
    (normalization : NormalizedToEnd outputs cache.val index)
    (anchor : CoherentNamed) (requested : Rational) (initial : Nat) :=
  UnitChain.EdgeEntries.MoveClocksHead cache.val.chain cache.val.sources cache.val.target
    cache.val.saved.edges cache.val.roots phaseTail.val (UnitChain.EdgeEntries.Suffix.positive cache.val)
    (outputs.label index) moveLeft moveRight move normalization.denominator.1 normalization.denominator.2
    anchor requested initial

/-- Prepare clocks using the supplied saved head vertices, move packet and denominator.

The head vertices must be the same values read from the original source
word; the identity is erased and no source tail or endpoint packet is rebuilt.
-/
public def prepareSuffixMoveClocks {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    (value : Prepared degree degreeTwo) (phases : value.Phases) {parameter : Canonical}
    (outputs : SourceOutputs value parameter)
    (cache : {actual : ToEnd outputs // actual = prepareToEnd value outputs})
    (phaseTail : {actual : cache.val.Phases // actual = retainedToEndPhases value phases outputs cache})
    (index : Fin degree.value) (moveLeft moveRight : Nat)
    (move : SuffixMoveEndpoints value phases outputs cache phaseTail index moveLeft moveRight)
    (vertices : {actual : UnitChain.EdgeEntries.HeadVertices cache.val.chain //
      actual = prepareSuffixHeadVertices value outputs cache})
    (normalization : NormalizedToEnd outputs cache.val index) (anchor : CoherentNamed)
    (requested : Rational) (requestedPositive : 0 < requested) (initial : Nat) :
    SuffixMoveClocks value phases outputs cache phaseTail index moveLeft moveRight move
      normalization anchor requested initial :=
  UnitChain.EdgeEntries.prepareMoveClocksHead cache.val.chain (UnitChain.EdgeEntries.Suffix.positive cache.val)
    vertices.val.1.val vertices.val.1.property vertices.val.2.val vertices.val.2.property
    cache.val.sources cache.val.target cache.val.saved.edges cache.val.roots phaseTail.val
    (outputs.label index) moveLeft moveRight move normalization.denominator.1 normalization.denominator.2
    anchor requested requestedPositive initial

end Purelib.RootIsolation.Progressive.Power.Unit.Circuit.Loop.Prepared.SourceOutputs
