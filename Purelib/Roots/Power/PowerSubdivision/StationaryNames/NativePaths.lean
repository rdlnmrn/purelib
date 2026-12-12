module
public import Purelib.Geometry.Rational.Affine.ParameterSubdivision

public import Purelib.Roots.Power.PowerSubdivision.StationaryNames.Paths
import Purelib.Roots.Power.PowerSubdivision.StationaryNames

open Purelib.Roots.Coherent.CoherentRoot
open Purelib.Roots.Coherent.CoherentRoot.Chamber

/-! # Name equivalence on the actual rebase and robust point paths -/

namespace Purelib.Roots.Coherent.CoherentRoot.Chamber.Power.Interior

open Purelib.Data.Nat.Positive (RootDegree)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Gaussian.UnitCircle.Basic (UnitVertex)
open Purelib.Roots.Progressive.Power.Unit.Move.Path
open Purelib.Roots.Power.Unit.Move.Budget (UnitMoveSmall)
open Purelib.Polynomial.ClearSheetContinuation.Subdivision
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
    (roots : Preparation.Prepared.RootFamily edge last.roots)
    (phases : edge.Phases) (sourceIndex : first.frame.val.Index) (leftStart rightStart : Nat)
    (rebase : EdgeRebaseEndpoints first last edge roots phases sourceIndex leftStart rightStart)
    (denominator : CoherentNamed) (apart : Named.Apart denominator.name) (anchor : CoherentNamed)
    (requested : Rational) (targetStart sourceStart : Nat)
    (targets : List Endpoint)
    (path : @RebasePointPath.{0} source target degree degreeTwo small first last edge roots phases sourceIndex
      leftStart rightStart rebase denominator apart anchor requested targetStart sourceStart targets)
    (aligned : (⟨edge, phases⟩ : (saved : Preparation.Prepared source.unit target.unit degree degreeTwo small
        first.frame last.canonical last.frame) × saved.Phases) =
      Preparation.prepareWithPhases source.unit target.unit degree degreeTwo small
        first.frame last.canonical last.frame first.sourceOwners last.sourceStates) :
    AnchoredPointPath.ReverseName path :=
  AnchoredPointPath.compareEndpoints path
    (compareRebaseProductNames first last edge roots phases aligned sourceIndex leftStart rightStart
      rebase denominator apart anchor Endpoint.first Endpoint.last)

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
    (requested : Rational) (targetStart sourceStart : Nat) (targets : List Endpoint)
    (path : @RobustPointPath.{0} source target degree degreeTwo small first last edge phases sourceIndex
      leftStart rightStart robust denominator apart anchor requested targetStart sourceStart targets)
    (aligned : (⟨edge, phases⟩ : (saved : Preparation.Prepared source.unit target.unit degree degreeTwo small
        first.frame last.canonical last.frame) × saved.Phases) =
      Preparation.prepareWithPhases source.unit target.unit degree degreeTwo small
        first.frame last.canonical last.frame first.sourceOwners last.sourceStates) :
    AnchoredPointPath.ReverseName path :=
  AnchoredPointPath.compareEndpoints path
    (compareRobustProductNames first last edge phases aligned sourceIndex leftStart rightStart
      robust denominator apart anchor Endpoint.first Endpoint.last)

end Purelib.Roots.Coherent.CoherentRoot.Chamber.Power.Interior
