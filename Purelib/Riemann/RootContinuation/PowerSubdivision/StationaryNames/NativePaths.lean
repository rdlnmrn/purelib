module

public import Purelib.Riemann.RootContinuation.PowerSubdivision.StationaryNames.Paths
import Purelib.Riemann.RootContinuation.PowerSubdivision.StationaryNames

/-! # Name equivalence on the actual rebase and robust point paths -/

namespace Purelib.Riemann.RootContinuation.CoherentRoot.Chamber.Power.Interior

open Purelib.Data.Nat.Positive (RootDegree)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Gaussian.UnitCircle.Basic (UnitVertex)
open Purelib.RootIsolation.Progressive.Power.Unit.Move.Path
open Purelib.RootIsolation.Power.Unit.Move.Budget (UnitMoveSmall)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)

/-- Compare the carried first and terminal names of the same retained rebase point path. -/
public def RebasePointPath.reverseName
    {source target : UnitVertex} {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {small : UnitMoveSmall source.unit target.unit degree degreeTwo}
    (first : UnitVertex.Prepared source degree degreeTwo)
    (last : UnitVertex.Prepared target degree degreeTwo)
    (edge : Preparation.Prepared source.unit target.unit degree degreeTwo small
      first.frame last.canonical last.frame)
    (roots : Preparation.Prepared.Roots edge last.roots)
    (phases : edge.Phases) (sourceIndex : first.frame.val.Index) (leftStart rightStart : Nat)
    (rebase : EdgeRebaseEndpoints first last edge roots phases sourceIndex leftStart rightStart)
    (denominator : CoherentNamed) (apart : Named.Apart denominator.name) (anchor : CoherentNamed)
    (requested : Rational) (targetStart sourceStart : Nat)
    (targets : List Subdivision.Endpoint)
    (path : @RebasePointPath.{0} source target degree degreeTwo small first last edge roots phases sourceIndex
      leftStart rightStart rebase denominator apart anchor requested targetStart sourceStart targets)
    (aligned : (⟨edge, phases⟩ : (saved : Preparation.Prepared source.unit target.unit degree degreeTwo small
        first.frame last.canonical last.frame) × saved.Phases) =
      Preparation.prepareWithPhases source.unit target.unit degree degreeTwo small
        first.frame last.canonical last.frame first.sourceOwners last.sourceStates) :
    AnchoredPointPath.ReverseName path :=
  AnchoredPointPath.compareEndpoints path
    (compareRebaseProductNames first last edge roots phases aligned sourceIndex leftStart rightStart
      rebase denominator apart anchor Subdivision.Endpoint.first Subdivision.Endpoint.last)

/-- Compare the carried first and terminal names of the same retained robust point path. -/
public def RobustPointPath.reverseName
    {source target : UnitVertex} {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {small : UnitMoveSmall source.unit target.unit degree degreeTwo}
    (first : UnitVertex.Prepared source degree degreeTwo)
    (last : UnitVertex.Prepared target degree degreeTwo)
    (edge : Preparation.Prepared source.unit target.unit degree degreeTwo small
      first.frame last.canonical last.frame)
    (phases : edge.Phases) (sourceIndex : first.frame.val.Index) (leftStart rightStart : Nat)
    (robust : EdgeRobustEndpoints first last edge phases sourceIndex leftStart rightStart)
    (denominator : CoherentNamed) (apart : Named.Apart denominator.name) (anchor : CoherentNamed)
    (requested : Rational) (targetStart sourceStart : Nat) (targets : List Subdivision.Endpoint)
    (path : @RobustPointPath.{0} source target degree degreeTwo small first last edge phases sourceIndex
      leftStart rightStart robust denominator apart anchor requested targetStart sourceStart targets)
    (aligned : (⟨edge, phases⟩ : (saved : Preparation.Prepared source.unit target.unit degree degreeTwo small
        first.frame last.canonical last.frame) × saved.Phases) =
      Preparation.prepareWithPhases source.unit target.unit degree degreeTwo small
        first.frame last.canonical last.frame first.sourceOwners last.sourceStates) :
    AnchoredPointPath.ReverseName path :=
  AnchoredPointPath.compareEndpoints path
    (compareRobustProductNames first last edge phases aligned sourceIndex leftStart rightStart
      robust denominator apart anchor Subdivision.Endpoint.first Subdivision.Endpoint.last)

end Purelib.Riemann.RootContinuation.CoherentRoot.Chamber.Power.Interior
