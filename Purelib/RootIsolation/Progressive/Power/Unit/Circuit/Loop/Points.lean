module

public import Purelib.RootIsolation.Progressive.Power.Unit.Circuit.Loop.Clocks
public import Purelib.RootIsolation.Progressive.Power.Unit.Chain.Path.Points
import Purelib.Approximation.Gaussian.Name.Coherent.Division.Equivalence
import Purelib.Approximation.Gaussian.Equivalence.Payment
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Congruence

/-!
# Shared paid subdivision points on a saved circuit suffix

The supplied suffix head, phase, move packet and paid clock retain their
original values and determine one ordered dyadic point path.
-/

namespace Purelib.RootIsolation.Progressive.Power.Unit.Circuit.Loop.Prepared.SourceOutputs

open Purelib.Data.Nat.Positive (RootDegree)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.RootIsolation.Power.Unit.Chain.Basic (UnitChain)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)

/-- Read the same complete first coherent program from the supplied suffix move packet. -/
public def suffixMoveFirstValue {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    (value : Prepared degree degreeTwo) (phases : value.Phases) {parameter : Canonical}
    (outputs : SourceOutputs value parameter)
    (cache : {actual : ToEnd outputs // actual = prepareToEnd value outputs})
    (phaseTail : {actual : cache.val.Phases // actual = retainedToEndPhases value phases outputs cache})
    (index : Fin degree.value) (moveLeft moveRight : Nat)
    (move : SuffixMoveEndpoints value phases outputs cache phaseTail index moveLeft moveRight) :
    {actual : CoherentNamed // actual.name = move.1} :=
  UnitChain.EdgeEntries.MoveEndpointsHead.firstValue cache.val.chain
    (UnitChain.EdgeEntries.Suffix.positive cache.val) cache.val.sources cache.val.target
    cache.val.saved.edges cache.val.roots phaseTail.val (outputs.label index) moveLeft moveRight move

/-- The actual first coherent program compares with the same retained loop source. -/
public def suffixMoveFirstValueEquivalent {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    (value : Prepared degree degreeTwo) (phases : value.Phases) {parameter : Canonical}
    (outputs : SourceOutputs value parameter)
    (cache : {actual : ToEnd outputs // actual = prepareToEnd value outputs})
    (phaseTail : {actual : cache.val.Phases // actual = retainedToEndPhases value phases outputs cache})
    (index : Fin degree.value) (moveLeft moveRight : Nat)
    (move : SuffixMoveEndpoints value phases outputs cache phaseTail index moveLeft moveRight) :
    Equivalence.NamedEquivalent
      (suffixMoveFirstValue value phases outputs cache phaseTail index moveLeft moveRight move).val.name
      (outputs.get index).toApproximation.toNamed := by
  let first := suffixMoveFirstValue value phases outputs cache phaseTail index moveLeft moveRight move
  exact Equivalence.NamedEquivalent.transport first.property.symm rfl
    (suffixMoveFirstEquivalent value phases outputs cache phaseTail index moveLeft moveRight move)

/-- The original paid point path indexed by the supplied retained suffix and move packet. -/
@[expose] public def SuffixMovePointPath {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    (value : Prepared degree degreeTwo) (phases : value.Phases) {parameter : Canonical}
    (outputs : SourceOutputs value parameter)
    (cache : {actual : ToEnd outputs // actual = prepareToEnd value outputs})
    (phaseTail : {actual : cache.val.Phases // actual = retainedToEndPhases value phases outputs cache})
    (index : Fin degree.value) (moveLeft moveRight : Nat)
    (move : SuffixMoveEndpoints value phases outputs cache phaseTail index moveLeft moveRight)
    (normalization : NormalizedToEnd outputs cache.val index)
    (anchor : CoherentNamed) (requested : Rational) (initial : Nat)
    (clocks : SuffixMoveClocks value phases outputs cache phaseTail index moveLeft moveRight move
      normalization anchor requested initial)
    (rootTargetStart rootSourceStart targetStart sourceStart : Nat) :=
  UnitChain.EdgeEntries.MovePointPathHead cache.val.chain cache.val.sources cache.val.target
    cache.val.saved.edges cache.val.roots phaseTail.val (UnitChain.EdgeEntries.Suffix.positive cache.val)
    (outputs.label index) moveLeft moveRight move normalization.denominator.1 normalization.denominator.2
    anchor requested initial clocks rootTargetStart rootSourceStart targetStart sourceStart

/-- Construct the original dyadic point path using the already-saved suffix head and clocks.

The exact supplied move packet determines both original endpoint programs.
The same saved clock selection determines the ordered target word and pays
all consecutive products; the original normalization and anchor are retained.
-/
public def prepareSuffixMovePointPath {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    (value : Prepared degree degreeTwo) (phases : value.Phases) {parameter : Canonical}
    (outputs : SourceOutputs value parameter)
    (cache : {actual : ToEnd outputs // actual = prepareToEnd value outputs})
    (phaseTail : {actual : cache.val.Phases // actual = retainedToEndPhases value phases outputs cache})
    (index : Fin degree.value) (moveLeft moveRight : Nat)
    (move : SuffixMoveEndpoints value phases outputs cache phaseTail index moveLeft moveRight)
    (normalization : NormalizedToEnd outputs cache.val index)
    (anchor : CoherentNamed) (requested : Rational) (initial : Nat)
    (clocks : SuffixMoveClocks value phases outputs cache phaseTail index moveLeft moveRight move
      normalization anchor requested initial)
    (rootTargetStart rootSourceStart targetStart sourceStart : Nat) :
    SuffixMovePointPath value phases outputs cache phaseTail index moveLeft moveRight move
      normalization anchor requested initial clocks rootTargetStart rootSourceStart targetStart sourceStart :=
  UnitChain.EdgeEntries.prepareMovePointPathHead cache.val.chain
    (UnitChain.EdgeEntries.Suffix.positive cache.val) cache.val.sources cache.val.target
    cache.val.saved.edges cache.val.roots phaseTail.val (outputs.label index) moveLeft moveRight move
    normalization.denominator.1 normalization.denominator.2 anchor requested initial clocks
    rootTargetStart rootSourceStart targetStart sourceStart

/-- The retained root, quotient and product of the actual first point on a saved move path. -/
@[expose] public def SuffixMoveInitial {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    (value : Prepared degree degreeTwo) (phases : value.Phases) {parameter : Canonical}
    (outputs : SourceOutputs value parameter)
    (cache : {actual : ToEnd outputs // actual = prepareToEnd value outputs})
    (phaseTail : {actual : cache.val.Phases // actual = retainedToEndPhases value phases outputs cache})
    (index : Fin degree.value) (moveLeft moveRight : Nat)
    (move : SuffixMoveEndpoints value phases outputs cache phaseTail index moveLeft moveRight)
    (normalization : NormalizedToEnd outputs cache.val index)
    (anchor : CoherentNamed) (requested : Rational) (initial : Nat)
    (clocks : SuffixMoveClocks value phases outputs cache phaseTail index moveLeft moveRight move
      normalization anchor requested initial)
    (rootTargetStart rootSourceStart targetStart sourceStart : Nat)
    (path : SuffixMovePointPath value phases outputs cache phaseTail index moveLeft moveRight move
      normalization anchor requested initial clocks rootTargetStart rootSourceStart targetStart sourceStart) :=
  {actual : (first : {value : CoherentNamed // value.name = move.1}) ×
      (normalized : {value : CoherentNamed // value =
        CoherentNamed.div first.val normalization.denominator.1 normalization.denominator.2}) ×
        {value : CoherentNamed // value = CoherentNamed.mul anchor normalized.val} //
    actual = UnitChain.EdgeEntries.MovePointPathHead.initialValues cache.val.chain
      (UnitChain.EdgeEntries.Suffix.positive cache.val) cache.val.sources cache.val.target
      cache.val.saved.edges cache.val.roots phaseTail.val (outputs.label index) moveLeft moveRight move
      normalization.denominator.1 normalization.denominator.2 anchor requested initial clocks
      rootTargetStart rootSourceStart targetStart sourceStart path}

/-- Retain the actual first point's original root, quotient and product together.

The point belongs to the supplied complete path. Its three existing values
are projected once and retain their original program and ownership identities.
-/
public def retainSuffixMoveInitial {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    (value : Prepared degree degreeTwo) (phases : value.Phases) {parameter : Canonical}
    (outputs : SourceOutputs value parameter)
    (cache : {actual : ToEnd outputs // actual = prepareToEnd value outputs})
    (phaseTail : {actual : cache.val.Phases // actual = retainedToEndPhases value phases outputs cache})
    (index : Fin degree.value) (moveLeft moveRight : Nat)
    (move : SuffixMoveEndpoints value phases outputs cache phaseTail index moveLeft moveRight)
    (normalization : NormalizedToEnd outputs cache.val index)
    (anchor : CoherentNamed) (requested : Rational) (initial : Nat)
    (clocks : SuffixMoveClocks value phases outputs cache phaseTail index moveLeft moveRight move
      normalization anchor requested initial)
    (rootTargetStart rootSourceStart targetStart sourceStart : Nat)
    (path : SuffixMovePointPath value phases outputs cache phaseTail index moveLeft moveRight move
      normalization anchor requested initial clocks rootTargetStart rootSourceStart targetStart sourceStart) :
    SuffixMoveInitial value phases outputs cache phaseTail index moveLeft moveRight move normalization anchor
      requested initial clocks rootTargetStart rootSourceStart targetStart sourceStart path :=
  ⟨UnitChain.EdgeEntries.MovePointPathHead.initialValues cache.val.chain
    (UnitChain.EdgeEntries.Suffix.positive cache.val) cache.val.sources cache.val.target
    cache.val.saved.edges cache.val.roots phaseTail.val (outputs.label index) moveLeft moveRight move
    normalization.denominator.1 normalization.denominator.2 anchor requested initial clocks
    rootTargetStart rootSourceStart targetStart sourceStart path, rfl⟩

/-- Compare the saved first path product with the same original anchored source product.

The supplied path view and source product retain their actual quotient and
product programs. The saved numerator and denominator supply the quotient
handoff, followed by the common anchor; no product or quotient is prepared
again. The retained relation selects the returned comparison at the supplied
tolerance and starts, with its exact identity preserved.
-/
public def compareSuffixMoveInitialSource {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    (value : Prepared degree degreeTwo) (phases : value.Phases) {parameter : Canonical}
    (outputs : SourceOutputs value parameter)
    (cache : {actual : ToEnd outputs // actual = prepareToEnd value outputs})
    (phaseTail : {actual : cache.val.Phases // actual = retainedToEndPhases value phases outputs cache})
    (index : Fin degree.value) (moveLeft moveRight : Nat)
    (move : SuffixMoveEndpoints value phases outputs cache phaseTail index moveLeft moveRight)
    (normalization : NormalizedToEnd outputs cache.val index)
    (anchor : CoherentNamed) (requested : Rational) (initial : Nat)
    (clocks : SuffixMoveClocks value phases outputs cache phaseTail index moveLeft moveRight move
      normalization anchor requested initial)
    (rootTargetStart rootSourceStart targetStart sourceStart : Nat)
    (path : SuffixMovePointPath value phases outputs cache phaseTail index moveLeft moveRight move
      normalization anchor requested initial clocks rootTargetStart rootSourceStart targetStart sourceStart)
    (point : SuffixMoveInitial value phases outputs cache phaseTail index moveLeft moveRight move normalization anchor
      requested initial clocks rootTargetStart rootSourceStart targetStart sourceStart path)
    (savedProduct : {actual : CoherentNamed // actual = CoherentNamed.mul anchor normalization.last})
    (leftStart rightStart : Nat) (tolerance : Rational) (positive : 0 < tolerance) :
    (left : {actual : CoherentNamed // actual = point.val.2.2.val}) ×
      (right : {actual : CoherentNamed // actual = savedProduct.val}) ×
        (relation : Equivalence.NamedEquivalent left.val.name right.val.name) ×
          {payment : Equivalence.Comparison (Name.Sampling.approximation left.val.name)
              (Name.Sampling.approximation right.val.name) leftStart rightStart tolerance //
            payment = relation.compare leftStart rightStart tolerance positive} := by
  let first := point.val.1
  let quotient := point.val.2.1
  let product := point.val.2.2
  let denominator := normalization.denominator
  have numeratorRead : Equivalence.NamedEquivalent first.val.name normalization.numerator.name :=
    Equivalence.NamedEquivalent.transport first.property.symm
      (congrArg CoherentNamed.name normalization.numerator_eq.symm)
      (suffixMoveFirstEquivalent value phases outputs cache phaseTail index moveLeft moveRight move)
  have quotientRead : Equivalence.NamedEquivalent quotient.val.name normalization.last.name := by
    have same := Name.Coherent.Division.Equivalence.coherentDiv_respects first.val normalization.numerator
      denominator.1 denominator.1 denominator.2 denominator.2 numeratorRead
      (Equivalence.NamedEquivalent.refl denominator.1.name)
    exact Equivalence.NamedEquivalent.transport (congrArg CoherentNamed.name quotient.property.symm)
      (congrArg CoherentNamed.name normalization.last_eq_numerator.symm) same
  have productRead : Equivalence.NamedEquivalent product.val.name savedProduct.val.name := by
    have same := Name.Coherent.Arithmetic.Product.Congruence.coherentMul_respects
      anchor anchor quotient.val normalization.last (Equivalence.NamedEquivalent.refl anchor.name) quotientRead
    exact Equivalence.NamedEquivalent.transport (congrArg CoherentNamed.name product.property.symm)
      (congrArg CoherentNamed.name savedProduct.property.symm) same
  exact ⟨⟨product.val, rfl⟩, ⟨savedProduct.val, rfl⟩,
    Equivalence.NamedEquivalent.pay productRead leftStart rightStart tolerance positive⟩

end Purelib.RootIsolation.Progressive.Power.Unit.Circuit.Loop.Prepared.SourceOutputs
