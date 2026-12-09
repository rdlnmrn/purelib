module

public import Purelib.RootIsolation.Progressive.Power.Unit.Circuit.Loop.Points
public import Purelib.RootIsolation.Progressive.Power.LoopRobust
public import Purelib.RootIsolation.Progressive.Power.RobustPath.Points
import Purelib.Approximation.Gaussian.Name.Coherent.Division.Equivalence
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Congruence
import Purelib.Approximation.Gaussian.Equivalence.Payment
import Purelib.Data.Gaussian.Norm.Nonzero
import Purelib.RootIsolation.Power.Unit.Circuit.Vertex
import Purelib.Riemann.RootContinuation.CoherentRoot.Chamber.Interior

/-!
# Robust points on a retained circuit suffix

The original suffix reuses its saved move clock word and robust packet
for ordered anchored points and comparisons on the same robust bridge.
-/

namespace Purelib.RootIsolation.Progressive.Power.Unit.Circuit.Loop.Prepared.SourceOutputs

open Purelib
open Purelib.Data.Gaussian.Norm.Nonzero (nonzero_of_normSq_eq_one)
open Purelib.Geometry.Gaussian.UnitCircle.Basic (UnitVertex)
open Purelib.RootIsolation.Progressive.Chamber.Frame (ChamberFrame)
open Purelib.RootIsolation.Progressive.Power
open Purelib.RootIsolation.Power.Unit.Move.Budget (UnitMoveSmall)
open Purelib.RootIsolation.Power.Unit.Circuit
open Purelib.Riemann.RootContinuation.CoherentRoot.Chamber
open Purelib.Riemann.RootContinuation.CoherentRoot.Chamber.Power
open Purelib.Riemann.Branches.ClearSheetContinuation
open Purelib.Approximation.Gaussian
open Purelib.Data.Nat.Positive (RootDegree)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.RootIsolation.Power.Unit.Chain.Basic (UnitChain)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)

/-- The original suffix head's robust points on the same saved dyadic move word. -/
@[expose] public def SuffixRobustPointPath {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    (value : Prepared degree degreeTwo) (phases : value.Phases) {parameter : Canonical}
    (outputs : SourceOutputs value parameter)
    (cache : {actual : ToEnd outputs // actual = prepareToEnd value outputs})
    (phaseTail : {actual : cache.val.Phases // actual = retainedToEndPhases value phases outputs cache})
    (index : Fin degree.value) (moveLeft moveRight : Nat)
    (move : SuffixMoveEndpoints value phases outputs cache phaseTail index moveLeft moveRight)
    (rebaseLeft rebaseRight : Nat)
    (rebase : SuffixRebaseEndpoints value phases outputs cache phaseTail index moveLeft moveRight
      move rebaseLeft rebaseRight)
    (robustLeft robustRight : Nat)
    (robust : SuffixRobustEndpoints value phases outputs cache phaseTail index moveLeft moveRight move
      rebaseLeft rebaseRight rebase robustLeft robustRight)
    (normalization : NormalizedToEnd outputs cache.val index)
    (anchor : CoherentNamed) (requested : Rational) (initial : Nat)
    (clocks : SuffixMoveClocks value phases outputs cache phaseTail index moveLeft moveRight move
      normalization anchor requested initial)
    (rootTargetStart rootSourceStart targetStart sourceStart : Nat)
    (path : SuffixMovePointPath value phases outputs cache phaseTail index moveLeft moveRight move
      normalization anchor requested initial clocks rootTargetStart rootSourceStart targetStart sourceStart) :=
  UnitChain.EdgeEntries.RobustPointPathHead cache.val.chain cache.val.sources cache.val.target
    cache.val.saved.edges cache.val.roots phaseTail.val (UnitChain.EdgeEntries.Suffix.positive cache.val)
    (outputs.label index) moveLeft moveRight move rebaseLeft rebaseRight rebase robustLeft robustRight robust
    normalization.denominator.1 normalization.denominator.2 anchor requested initial clocks
    rootTargetStart rootSourceStart targetStart sourceStart path

/-- Prepare the original suffix's robust points using the retained move path's target word.

The supplied suffix, aligned phase, endpoint packet, normalization, anchor
and move point path remain their actual saved values. The new path shares
that exact dyadic word and keeps its own robust points and payments.
-/
public def prepareSuffixRobustPointPath {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    (value : Prepared degree degreeTwo) (phases : value.Phases) {parameter : Canonical}
    (outputs : SourceOutputs value parameter)
    (cache : {actual : ToEnd outputs // actual = prepareToEnd value outputs})
    (phaseTail : {actual : cache.val.Phases // actual = retainedToEndPhases value phases outputs cache})
    (index : Fin degree.value) (moveLeft moveRight : Nat)
    (move : SuffixMoveEndpoints value phases outputs cache phaseTail index moveLeft moveRight)
    (rebaseLeft rebaseRight : Nat)
    (rebase : SuffixRebaseEndpoints value phases outputs cache phaseTail index moveLeft moveRight
      move rebaseLeft rebaseRight)
    (robustLeft robustRight : Nat)
    (robust : SuffixRobustEndpoints value phases outputs cache phaseTail index moveLeft moveRight move
      rebaseLeft rebaseRight rebase robustLeft robustRight)
    (normalization : NormalizedToEnd outputs cache.val index)
    (anchor : CoherentNamed) (requested : Rational) (requestedPositive : 0 < requested) (initial : Nat)
    (clocks : SuffixMoveClocks value phases outputs cache phaseTail index moveLeft moveRight move
      normalization anchor requested initial)
    (rootTargetStart rootSourceStart targetStart sourceStart : Nat)
    (path : SuffixMovePointPath value phases outputs cache phaseTail index moveLeft moveRight move
      normalization anchor requested initial clocks rootTargetStart rootSourceStart targetStart sourceStart) :
    SuffixRobustPointPath value phases outputs cache phaseTail index moveLeft moveRight move
      rebaseLeft rebaseRight rebase robustLeft robustRight robust normalization anchor requested initial clocks
      rootTargetStart rootSourceStart targetStart sourceStart path :=
  UnitChain.EdgeEntries.prepareRobustPointPathHead cache.val.chain
    (UnitChain.EdgeEntries.Suffix.positive cache.val) cache.val.sources cache.val.target
    cache.val.saved.edges cache.val.roots phaseTail.val (outputs.label index) moveLeft moveRight move
    rebaseLeft rebaseRight rebase robustLeft robustRight robust
    normalization.denominator.1 normalization.denominator.2 anchor
    requested requestedPositive initial clocks rootTargetStart rootSourceStart targetStart sourceStart path

/-- Pay the last robust path point against the original normalized circuit terminal.

The supplied packet and terminal point are the actual last edge's retained
values. Its selected root label must be the same original circuit terminal
occurrence; the comparison keeps both products, their relation and the
requested finite payment.
-/
public def compareRobustTerminal {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    (value : Prepared degree degreeTwo) {parameter : Canonical}
    (outputs : SourceOutputs value parameter) (cache : ToEnd outputs) (index : Fin degree.value)
    {source : UnitVertex}
    {small : UnitMoveSmall source.unit (Vertex.unitCircuitVertex .first degree degreeTwo 0).unit degree degreeTwo}
    (first : UnitVertex.Prepared source degree degreeTwo)
    (edge : Unit.Move.Path.Preparation.Prepared source.unit
      (Vertex.unitCircuitVertex .first degree degreeTwo 0).unit degree degreeTwo small
      first.frame cache.target.canonical cache.target.frame)
    (phase : edge.Phases) (sourceIndex : first.frame.val.Index) (left right : Nat)
    (packet : Interior.EdgeRobustEndpoints first cache.target edge phase sourceIndex left right)
    (normalization : NormalizedToEnd outputs cache index) (anchor : CoherentNamed)
    (point : {value : Interior.AnchoredPoint (phase.robustBridge sourceIndex) packet.1 1
        InteriorStep.one_inside normalization.denominator.1 normalization.denominator.2 anchor //
      value = Interior.AnchoredPoint.ofProgram packet.2.2.1 packet.2.2.2.2.1
        normalization.denominator.1 normalization.denominator.2 anchor})
    (selected_eq : Fin.cast ((congrArg ChamberFrame.degree cache.target.canonical.frame_eq).trans
      (Frame.Basic.chamberFrame_degree
        (nonzero_of_normSq_eq_one (Vertex.unitCircuitVertex .first degree degreeTwo 0).unit)
        degree degreeTwo)) (phase.rebaseIndex sourceIndex) = value.phase.permutation.forward index)
    (savedProduct : {actual : CoherentNamed // actual = CoherentNamed.mul anchor normalization.first})
    (leftStart rightStart : Nat) (tolerance : Rational) (positive : 0 < tolerance) :
    (left : {actual : CoherentNamed // actual = point.val.2.2.2.2.val}) ×
      (right : {actual : CoherentNamed // actual = savedProduct.val}) ×
        (relation : Equivalence.NamedEquivalent left.val.name right.val.name) ×
          {payment : Equivalence.Comparison (Name.Sampling.approximation left.val.name)
              (Name.Sampling.approximation right.val.name) leftStart rightStart tolerance //
            payment = relation.compare leftStart rightStart tolerance positive} := by
  let original := CoherentNamed.ofApproximation
    (cache.target.robustRoots.get (value.phase.permutation.forward index)).output.val.toApproximation
  have pointRead : point.val.2.1.root.value = packet.2.2.2.2.1.root.value := by
    have read := congrArg (fun actual : Interior.AnchoredPoint (phase.robustBridge sourceIndex) packet.1 1
      InteriorStep.one_inside normalization.denominator.1 normalization.denominator.2 anchor =>
        actual.2.1.root.value) point.property
    exact read.trans (Interior.AnchoredPoint.ofProgram_rootValue packet.2.2.1 packet.2.2.2.2.1
      normalization.denominator.1 normalization.denominator.2 anchor)
  have rootRead : Equivalence.NamedEquivalent point.val.2.1.root.value.name original.name := by
    have same := packet.2.2.2.2.2.2.2.2.2.2
    have selectedRead := congrArg (fun label : Fin degree.value =>
      (cache.target.robustRoots.get label).output.val.toApproximation.toNamed) selected_eq
    exact same.transport (congrArg CoherentNamed.name pointRead).symm selectedRead
  have quotientRead : Equivalence.NamedEquivalent point.val.2.2.2.1.val.name normalization.first.name := by
    have same := Name.Coherent.Division.Equivalence.coherentDiv_respects point.val.2.1.root.value original
      normalization.denominator.1 normalization.denominator.1 normalization.denominator.2
      normalization.denominator.2 rootRead (Equivalence.NamedEquivalent.refl normalization.denominator.1.name)
    exact same.transport (congrArg CoherentNamed.name point.val.2.2.2.1.property).symm
      (congrArg CoherentNamed.name normalization.firstData.property).symm
  have productRead : Equivalence.NamedEquivalent point.val.2.2.2.2.val.name savedProduct.val.name := by
    have same := Name.Coherent.Arithmetic.Product.Congruence.coherentMul_respects
      anchor anchor point.val.2.2.2.1.val normalization.first
      (Equivalence.NamedEquivalent.refl anchor.name) quotientRead
    exact same.transport (congrArg CoherentNamed.name point.val.2.2.2.2.property).symm
      (congrArg CoherentNamed.name savedProduct.property).symm
  exact ⟨⟨point.val.2.2.2.2.val, rfl⟩, ⟨savedProduct.val, rfl⟩,
    Equivalence.NamedEquivalent.pay productRead leftStart rightStart tolerance positive⟩

end Purelib.RootIsolation.Progressive.Power.Unit.Circuit.Loop.Prepared.SourceOutputs
