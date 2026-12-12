module
public import Purelib.Geometry.Rational.Affine.ParameterSubdivision

public import Purelib.Roots.Power.PowerSubdivision.Robust.Readbacks
public import Purelib.Roots.Power.PowerSubdivision.StationaryNames.Incoming

open Purelib.Roots.Coherent.CoherentRoot

/-! # Carried terminal name through the retained robust continuation -/

namespace Purelib.Roots.Coherent.CoherentRoot.Chamber.Power.Interior.RobustPointContinuation

open Purelib.Data.Nat.Positive (RootDegree)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Gaussian.UnitCircle.Basic (UnitVertex)
open Purelib.Roots.Progressive.Power.Unit.Move.Path
open Purelib.Roots.Power.Unit.Move.Budget (UnitMoveSmall)
open Purelib.Roots.Coherent.CoherentRoot.Chamber
open Purelib.Polynomial.ClearSheetContinuation.Subdivision
open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)

/-- Read the original terminal name backwards through the retained robust phase and its incoming handoff.

The saved endpoints supply the two actual root programs. The phase's
existing name comparison uses those programs and the original owner.
-/
public def reversedTerminalName
    {source target : UnitVertex} {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {small : UnitMoveSmall source.unit target.unit degree degreeTwo}
    (first : UnitVertex.Prepared source degree degreeTwo)
    (last : UnitVertex.Prepared target degree degreeTwo)
    (edge : Preparation.Prepared source.unit target.unit degree degreeTwo small
      first.frame last.canonical last.frame)
    (roots : Preparation.Prepared.RootFamily edge last.roots)
    (phase : edge.Phases) (sourceIndex : first.frame.val.Index) (rebaseLeft rebaseRight : Nat)
    (rebase : EdgeRebaseEndpoints first last edge roots phase sourceIndex rebaseLeft rebaseRight)
    (denominator : CoherentNamed) (apart : Named.Apart denominator.name) (anchor : CoherentNamed)
    (rebaseTerminal : {value : AnchoredPoint (phase.rebaseBridge sourceIndex) rebase.inputs 1 InteriorStep.one_inside
        denominator apart anchor //
      value = AnchoredPoint.ofProgram rebase.terminal rebase.terminalProgram denominator apart anchor})
    (targets : List Endpoint) (requested : Rational) (targetStart sourceStart : Nat)
    (robustLeft robustRight handoffTarget handoffSource : Nat) (tolerance : Rational) (positive : 0 < tolerance)
    (continuation : @RobustPointContinuation.{0} source target degree degreeTwo small first last edge roots phase
      sourceIndex rebaseLeft rebaseRight rebase denominator apart anchor rebaseTerminal targets requested
      targetStart sourceStart robustLeft robustRight handoffTarget handoffSource tolerance positive)
    (aligned : (⟨edge, phase⟩ : (saved : Preparation.Prepared source.unit target.unit degree degreeTwo small
        first.frame last.canonical last.frame) × saved.Phases) =
      Preparation.prepareWithPhases source.unit target.unit degree degreeTwo small
        first.frame last.canonical last.frame first.sourceOwners last.sourceStates) :
    let path := @RobustPointContinuation.path source target degree degreeTwo small first last edge roots phase
      sourceIndex rebaseLeft rebaseRight rebase denominator apart anchor rebaseTerminal targets requested
      targetStart sourceStart
      robustLeft robustRight handoffTarget handoffSource tolerance positive continuation
    AnchoredPointPath.ReverseIncomingName path rebaseTerminal.val.2.2.2.2.val :=
  let path := @RobustPointContinuation.path source target degree degreeTwo small first last edge roots phase
    sourceIndex rebaseLeft rebaseRight rebase denominator apart anchor rebaseTerminal targets requested
    targetStart sourceStart
    robustLeft robustRight handoffTarget handoffSource tolerance positive continuation
  let paid := @RobustPointContinuation.handoff source target degree degreeTwo small first last edge roots phase
    sourceIndex rebaseLeft rebaseRight rebase denominator apart anchor rebaseTerminal targets requested
    targetStart sourceStart
    robustLeft robustRight handoffTarget handoffSource tolerance positive continuation
  let names := RobustPointPath.reverseName first last edge phase sourceIndex
    robustLeft robustRight continuation.1 denominator apart anchor requested targetStart sourceStart targets
    path aligned
  AnchoredPointPath.reverseIncomingHandoff path paid names

end Purelib.Roots.Coherent.CoherentRoot.Chamber.Power.Interior.RobustPointContinuation
