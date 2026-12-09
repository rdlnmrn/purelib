module

public import Purelib.Riemann.RootContinuation.PowerSubdivision.StationaryNames.NativePaths

/-! # Read the original stationary continuation paths and their saved handoffs -/

namespace Purelib.Riemann.RootContinuation.CoherentRoot.Chamber.Power.Interior

open Purelib.Data.Nat.Positive (RootDegree)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Gaussian.UnitCircle.Basic (UnitVertex)
open Purelib.RootIsolation.Progressive.Power.Unit.Move.Path
open Purelib.RootIsolation.Power.Unit.Move.Budget (UnitMoveSmall)
open Purelib.Riemann.RootContinuation.CoherentRoot.Chamber
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)

/-- Read the actual saved ordered path of the original robust continuation. -/
@[expose] public def RobustPointContinuation.path
    {source target : UnitVertex} {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {small : UnitMoveSmall source.unit target.unit degree degreeTwo}
    (first : UnitVertex.Prepared source degree degreeTwo)
    (last : UnitVertex.Prepared target degree degreeTwo)
    (edge : Preparation.Prepared source.unit target.unit degree degreeTwo small
      first.frame last.canonical last.frame)
    (roots : Preparation.Prepared.Roots edge last.roots)
    (phase : edge.Phases) (sourceIndex : first.frame.val.Index) (rebaseLeft rebaseRight : Nat)
    (rebase : EdgeRebaseEndpoints first last edge roots phase sourceIndex rebaseLeft rebaseRight)
    (denominator : CoherentNamed) (apart : Named.Apart denominator.name) (anchor : CoherentNamed)
    (rebaseTerminal : {value : AnchoredPoint (phase.rebaseBridge sourceIndex) rebase.inputs 1 InteriorStep.one_inside
        denominator apart anchor //
      value = AnchoredPoint.ofProgram rebase.terminal rebase.terminalProgram denominator apart anchor})
    (targets : List Subdivision.Endpoint) (requested : Rational) (targetStart sourceStart : Nat)
    (robustLeft robustRight handoffTarget handoffSource : Nat) (tolerance : Rational) (positive : 0 < tolerance)
    (continuation : @RobustPointContinuation.{0} source target degree degreeTwo small first last edge roots phase
      sourceIndex rebaseLeft rebaseRight rebase denominator apart anchor rebaseTerminal targets requested
      targetStart sourceStart robustLeft robustRight handoffTarget handoffSource tolerance positive) :
    @RobustPointPath.{0} source target degree degreeTwo small first last edge phase sourceIndex
      robustLeft robustRight continuation.1 denominator apart anchor requested targetStart sourceStart targets :=
  continuation.2.2.1

/-- Read the same stored incoming payment at the original robust path's actual first product. -/
public def RobustPointContinuation.handoff
    {source target : UnitVertex} {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {small : UnitMoveSmall source.unit target.unit degree degreeTwo}
    (first : UnitVertex.Prepared source degree degreeTwo)
    (last : UnitVertex.Prepared target degree degreeTwo)
    (edge : Preparation.Prepared source.unit target.unit degree degreeTwo small
      first.frame last.canonical last.frame)
    (roots : Preparation.Prepared.Roots edge last.roots)
    (phase : edge.Phases) (sourceIndex : first.frame.val.Index) (rebaseLeft rebaseRight : Nat)
    (rebase : EdgeRebaseEndpoints first last edge roots phase sourceIndex rebaseLeft rebaseRight)
    (denominator : CoherentNamed) (apart : Named.Apart denominator.name) (anchor : CoherentNamed)
    (rebaseTerminal : {value : AnchoredPoint (phase.rebaseBridge sourceIndex) rebase.inputs 1 InteriorStep.one_inside
        denominator apart anchor //
      value = AnchoredPoint.ofProgram rebase.terminal rebase.terminalProgram denominator apart anchor})
    (targets : List Subdivision.Endpoint) (requested : Rational) (targetStart sourceStart : Nat)
    (robustLeft robustRight handoffTarget handoffSource : Nat) (tolerance : Rational) (positive : 0 < tolerance)
    (continuation : @RobustPointContinuation.{0} source target degree degreeTwo small first last edge roots phase
      sourceIndex rebaseLeft rebaseRight rebase denominator apart anchor rebaseTerminal targets requested
      targetStart sourceStart robustLeft robustRight handoffTarget handoffSource tolerance positive) :
    let path := @RobustPointContinuation.path source target degree degreeTwo small first last edge roots phase
      sourceIndex rebaseLeft rebaseRight rebase denominator apart anchor rebaseTerminal targets requested
      targetStart sourceStart
      robustLeft robustRight handoffTarget handoffSource tolerance positive continuation
    AnchoredProductPayment rebaseTerminal.val.2.2.2.2.val path.startPoint.val.2.2.2.2.val
      handoffTarget handoffSource tolerance positive :=
  continuation.2.2.2

end Purelib.Riemann.RootContinuation.CoherentRoot.Chamber.Power.Interior
