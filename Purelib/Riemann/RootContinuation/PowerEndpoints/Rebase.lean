module

public import Purelib.Riemann.RootContinuation.PowerEndpoints
import Purelib.Riemann.RootContinuation.CoherentRoot.FactorRegion.Comparison

open Purelib.RootIsolation.Progressive.Power.Unit.Move

/-!
# Comparisons along the retained rebase phase

The saved bridge has the same polynomial at every clock. Supplied root
programs compare through the original endpoint's protected factor region.
-/

namespace Purelib.Riemann.RootContinuation.CoherentRoot.Chamber.Power.Interior

open Purelib
open Purelib.Data.Nat.Positive (RootDegree)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Norm.Nonzero (nonzero_of_normSq_eq_one)
open Purelib.Geometry.Gaussian.UnitCircle.Basic (UnitVertex)
open Purelib.RootIsolation
open Purelib.RootIsolation.Progressive.Power
open Purelib.RootIsolation.Progressive.Chamber.Frame (ChamberFrame)
open Purelib.RootIsolation.Power.Unit.Move.Budget (UnitMoveSmall)
open Purelib.Approximation.Gaussian
open Purelib.Polynomial.Power.Gaussian (rootPolynomial)

/-- Callable type for comparing one supplied rebase clock root to the retained initial root.

Every rebase clock has the original target polynomial and the same retained
initial bridge box. The initial protected factor region compares the exact
supplied clock program through that shared original owner.
-/
@[expose] public def CompareRebaseClockInitial : Type _ :=
  ∀ {source target : UnitVertex} {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {small : UnitMoveSmall source.unit target.unit degree degreeTwo}
    (first : UnitVertex.Prepared source degree degreeTwo)
    (last : UnitVertex.Prepared target degree degreeTwo)
    (edge : Path.Preparation.Prepared source.unit target.unit degree degreeTwo small
      first.frame last.canonical last.frame)
    (roots : Path.Preparation.Prepared.Roots edge last.roots)
    (phases : edge.Phases)
    (_aligned : (⟨edge, phases⟩ : (prepared : Path.Preparation.Prepared
        source.unit target.unit degree degreeTwo small first.frame last.canonical last.frame) × prepared.Phases) =
      Path.Preparation.prepareWithPhases source.unit target.unit degree degreeTwo small
        first.frame last.canonical last.frame first.sourceOwners last.sourceStates)
    (sourceIndex : first.frame.val.Index) (leftStart rightStart : Nat)
    (rebase : EdgeRebaseEndpoints first last edge roots phases sourceIndex leftStart rightStart)
    (time : Rational) (inside : InteriorStep.Inside time)
    (current : InteriorStep.Cached (phases.rebaseBridge sourceIndex) rebase.inputs time inside)
    (program : InteriorStep.Cached.Program current),
    Equivalence.NamedEquivalent program.root.value.name rebase.initialProgram.root.value.name

/-- Compare a supplied rebase clock root to the same retained initial root. -/
public def compareRebaseClockInitial : CompareRebaseClockInitial := by
  intro source target degree degreeTwo small first last edge roots phases aligned sourceIndex leftStart rightStart
    rebase time inside current program
  let initial := rebase.initial
  let initialProgram := rebase.initialProgram
  let region := rebase.leftRegion
  have targetRead : last.canonical.frame.polynomial = rootPolynomial target.value degree :=
    (congrArg ChamberFrame.polynomial last.canonical.frame_eq).trans
      (Frame.Basic.chamberFrame_polynomial (nonzero_of_normSq_eq_one target.unit) degree degreeTwo)
  have currentPoly : current.polynomial.val = rootPolynomial target.value degree :=
    current.polynomial.property.trans
      (rebaseBridge_polynomialAt first last edge phases aligned sourceIndex time)
  have initialBox : initialProgram.track.initial.box = (phases.rebaseBridge sourceIndex).box :=
    initialProgram.initial_box.trans initial.initial_box
  have currentBox : program.track.initial.box = (phases.rebaseBridge sourceIndex).box :=
    program.initial_box.trans current.initial_box
  have sameBox : initialProgram.track.initial.box = program.track.initial.box :=
    initialBox.trans currentBox.symm
  let compared := region.compare_of_eq_same_initial (targetRead.trans currentPoly.symm)
    current.input program.root sameBox
  exact program.root.named_equivalent initialProgram.root compared

/-- Two supplied clocks of the same retained rebase bridge agree as root programs. -/
public def compareRebaseClocks
    {source target : UnitVertex} {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {small : UnitMoveSmall source.unit target.unit degree degreeTwo}
    (first : UnitVertex.Prepared source degree degreeTwo)
    (last : UnitVertex.Prepared target degree degreeTwo)
    (edge : Path.Preparation.Prepared source.unit target.unit degree degreeTwo small
      first.frame last.canonical last.frame)
    (roots : Path.Preparation.Prepared.Roots edge last.roots)
    (phases : edge.Phases)
    (aligned : (⟨edge, phases⟩ : (prepared : Path.Preparation.Prepared
        source.unit target.unit degree degreeTwo small first.frame last.canonical last.frame) × prepared.Phases) =
      Path.Preparation.prepareWithPhases source.unit target.unit degree degreeTwo small
        first.frame last.canonical last.frame first.sourceOwners last.sourceStates)
    (sourceIndex : first.frame.val.Index) (leftStart rightStart : Nat)
    (rebase : EdgeRebaseEndpoints first last edge roots phases sourceIndex leftStart rightStart)
    (firstTime : Rational) (firstInside : InteriorStep.Inside firstTime)
    (firstCache : InteriorStep.Cached (phases.rebaseBridge sourceIndex) rebase.inputs firstTime firstInside)
    (firstProgram : InteriorStep.Cached.Program firstCache)
    (secondTime : Rational) (secondInside : InteriorStep.Inside secondTime)
    (secondCache : InteriorStep.Cached (phases.rebaseBridge sourceIndex) rebase.inputs secondTime secondInside)
    (secondProgram : InteriorStep.Cached.Program secondCache) :
    Equivalence.NamedEquivalent firstProgram.root.value.name secondProgram.root.value.name :=
  let firstCompared := compareRebaseClockInitial first last edge roots phases aligned sourceIndex leftStart rightStart
    rebase firstTime firstInside firstCache firstProgram
  let secondCompared := compareRebaseClockInitial first last edge roots phases aligned sourceIndex leftStart rightStart
    rebase secondTime secondInside secondCache secondProgram
  firstCompared.trans secondCompared.symm

end Purelib.Riemann.RootContinuation.CoherentRoot.Chamber.Power.Interior
