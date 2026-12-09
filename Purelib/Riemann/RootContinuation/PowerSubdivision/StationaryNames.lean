module

public import Purelib.Riemann.RootContinuation.PowerTraversal
import Purelib.Riemann.RootContinuation.PowerEndpoints.Rebase
public import Purelib.Riemann.RootContinuation.PowerEndpoints.Robust
public import Purelib.Approximation.Gaussian.Equivalence

open Purelib.RootIsolation.Progressive.Power.Unit.Move.Path

open Purelib.RootIsolation.Progressive.Power.Unit.Move

/-! # Carried product names on the original stationary point bridges -/

namespace Purelib.Riemann.RootContinuation.CoherentRoot.Chamber.Power.Interior

open Purelib
open Purelib.Data.Nat.Positive (RootDegree)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Gaussian.UnitCircle.Basic (UnitVertex)
open Purelib.RootIsolation.Progressive.Power
open Purelib.RootIsolation.Power.Unit.Move.Budget (UnitMoveSmall)
open Purelib.RootIsolation.Owner.Bridge.Basic (OwnerBridge)
open Purelib.Riemann.Branches.ClearSheetContinuation
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)

/-- The callable name comparison on two supplied points of an original stationary bridge. -/
@[expose] public def CompareRebaseProductNames : Type _ :=
  ∀ {source target : UnitVertex} {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {small : UnitMoveSmall source.unit target.unit degree degreeTwo}
    (first : UnitVertex.Prepared source degree degreeTwo)
    (last : UnitVertex.Prepared target degree degreeTwo)
    (edge : Preparation.Prepared source.unit target.unit degree degreeTwo small
      first.frame last.canonical last.frame)
    (roots : Preparation.Prepared.Roots edge last.roots)
    (phases : edge.Phases)
    (_aligned : (⟨edge, phases⟩ : (prepared : Preparation.Prepared
        source.unit target.unit degree degreeTwo small first.frame last.canonical last.frame) × prepared.Phases) =
      Path.Preparation.prepareWithPhases source.unit target.unit degree degreeTwo small
        first.frame last.canonical last.frame first.sourceOwners last.sourceStates)
    (sourceIndex : first.frame.val.Index) (leftStart rightStart : Nat)
    (rebase : EdgeRebaseEndpoints first last edge roots phases sourceIndex leftStart rightStart)
    (denominator : CoherentNamed) (apart : Named.Apart denominator.name) (anchor : CoherentNamed)
    (sourceClock targetClock : Subdivision.Endpoint)
    (sourcePoint : EndpointPoint (phases.rebaseBridge sourceIndex) rebase.inputs denominator apart anchor sourceClock)
    (targetPoint : EndpointPoint (phases.rebaseBridge sourceIndex) rebase.inputs denominator apart anchor targetClock),
    Equivalence.NamedEquivalent targetPoint.2.2.2.2.val.name sourcePoint.2.2.2.2.val.name

/-- Compare the actual carried names on the same retained rebase bridge. -/
public def compareRebaseProductNames : CompareRebaseProductNames := by
  intro source target degree degreeTwo small first last edge roots phases aligned sourceIndex leftStart rightStart
    rebase denominator apart anchor sourceClock targetClock sourcePoint targetPoint
  let compared := compareRebaseClocks first last edge roots phases aligned sourceIndex leftStart rightStart rebase
    targetClock.parameter targetClock.inside targetPoint.1 targetPoint.2.1
    sourceClock.parameter sourceClock.inside sourcePoint.1 sourcePoint.2.1
  exact targetPoint.product_equivalent sourcePoint compared

/-- The callable name comparison on two supplied points of an original stationary bridge. -/
@[expose] public def CompareRobustProductNames : Type _ :=
  ∀ {source target : UnitVertex} {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {small : UnitMoveSmall source.unit target.unit degree degreeTwo}
    (first : UnitVertex.Prepared source degree degreeTwo)
    (last : UnitVertex.Prepared target degree degreeTwo)
    (edge : Preparation.Prepared source.unit target.unit degree degreeTwo small
      first.frame last.canonical last.frame)
    (phases : edge.Phases)
    (_aligned : (⟨edge, phases⟩ : (prepared : Preparation.Prepared
        source.unit target.unit degree degreeTwo small first.frame last.canonical last.frame) × prepared.Phases) =
      Path.Preparation.prepareWithPhases source.unit target.unit degree degreeTwo small
        first.frame last.canonical last.frame first.sourceOwners last.sourceStates)
    (sourceIndex : first.frame.val.Index) (leftStart rightStart : Nat)
    (robust : EdgeRobustEndpoints first last edge phases sourceIndex leftStart rightStart)
    (denominator : CoherentNamed) (apart : Named.Apart denominator.name) (anchor : CoherentNamed)
    (sourceClock targetClock : Subdivision.Endpoint)
    (sourcePoint : EndpointPoint (phases.robustBridge sourceIndex) robust.1 denominator apart anchor sourceClock)
    (targetPoint : EndpointPoint (phases.robustBridge sourceIndex) robust.1 denominator apart anchor targetClock),
    Equivalence.NamedEquivalent targetPoint.2.2.2.2.val.name sourcePoint.2.2.2.2.val.name

/-- Compare the actual carried names on the same retained robust bridge. -/
public def compareRobustProductNames : CompareRobustProductNames := by
  intro source target degree degreeTwo small first last edge phases aligned sourceIndex leftStart rightStart
    robust denominator apart anchor sourceClock targetClock sourcePoint targetPoint
  let compared := compareRobustClocks first last edge phases aligned sourceIndex leftStart rightStart robust
    targetClock.parameter targetClock.inside targetPoint.1 targetPoint.2.1
    sourceClock.parameter sourceClock.inside sourcePoint.1 sourcePoint.2.1
  exact targetPoint.product_equivalent sourcePoint compared

/-- Read the exact carried-name relation stored alongside the original finite handoff payment. -/
public def AnchoredProductPayment.namedEquivalent {source target : CoherentNamed} {sourceStart targetStart : Nat}
    {tolerance : Rational} {positive : 0 < tolerance}
    (paid : AnchoredProductPayment source target targetStart sourceStart tolerance positive) :
    Equivalence.NamedEquivalent target.name source.name :=
  paid.2.2.1.transport (congrArg CoherentNamed.name paid.1.property)
    (congrArg CoherentNamed.name paid.2.1.property)

end Purelib.Riemann.RootContinuation.CoherentRoot.Chamber.Power.Interior
