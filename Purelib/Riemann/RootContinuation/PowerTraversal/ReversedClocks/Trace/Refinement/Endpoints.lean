module

import Purelib.Riemann.RootContinuation.PowerTraversal.ReversedClocks.Trace.Refinement
public import Purelib.Riemann.RootContinuation.PowerTraversal.ReversedClocks.Selection.Endpoints
import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Trace.Interpolation

/-! # Matching on a refined reverse row with retained endpoint fibres -/

namespace Purelib.Riemann.RootContinuation.CoherentRoot.Chamber.Power.Interior

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Nat.Positive (RootDegree)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Geometry.Gaussian.UnitCircle.Basic (UnitVertex)
open Purelib.RootIsolation.Progressive.Power
open Purelib.RootIsolation.Power.Unit.Move.Budget (UnitMoveSmall)
open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)

open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)
open Purelib.RootIsolation.Power.Frame.Preparation renaming Budget -> ParameterBudget
open Purelib.Approximation.Gaussian.Provenance.Power (PowerIdentity)

namespace MovePointPath

variable {source target : UnitVertex} {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
  {small : UnitMoveSmall source.unit target.unit degree degreeTwo}
  {first : UnitVertex.Prepared source degree degreeTwo} {last : UnitVertex.Prepared target degree degreeTwo}
  {move : Unit.Move.Path.Preparation.Prepared source.unit target.unit degree degreeTwo small
    first.frame last.canonical last.frame}
  {roots : Unit.Move.Path.Preparation.Prepared.Roots move last.roots}
  {label : Fin degree.value} {leftStart rightStart : Nat}
  {packet : EdgeMoveEndpoints first last move roots label leftStart rightStart}
  {denominator : CoherentNamed} {apart : Named.Apart denominator.name} {anchor : CoherentNamed}
  {requested : Rational} {initial rootTargetStart rootSourceStart targetStart sourceStart : Nat}
  {clocks : EdgeMoveClocks first last move roots label leftStart rightStart packet
    denominator apart anchor requested initial}

/-- A refined numerical row sends the supplied first endpoint label to the supplied last label.

The coarse observations keep the exact two complete fibres of the fine
trace and localize the actual carried program only at interior positions.
The reverse chord width, original request tolerance, and common depth
are the payments for comparing the two ordered rows.
-/
public theorem refined_matching_of_cached_endpoints
    (path : MovePointPath first last move roots label leftStart rightStart packet denominator apart anchor
      requested initial rootTargetStart rootSourceStart targetStart sourceStart clocks)
    {floor ceiling : Rational} (budget : ParameterBudget floor ceiling degree) (anchorParameter : Canonical)
    (lower : ∀ time, 0 ≤ time ∧ time ≤ 1 → floor ≤ normSq (reverseParameter source target anchorParameter time))
    (upper : ∀ time, 0 ≤ time ∧ time ≤ 1 → normSq (reverseParameter source target anchorParameter time) ≤ budget.upper)
    (denominatorUnit : PowerIdentity denominator degree.value 1)
    (anchorEquation : PowerIdentity anchor degree.value anchorParameter)
    (width : quarterRadius (normSq (source.value * anchorParameter - target.value * anchorParameter))
      clocks.2.1.stage < budget.bound)
    (within : requested ≤ budget.radius ^ 2 / 16)
    {fineFirst : ParameterBudget.Fibre budget (reverseParameter source target anchorParameter)
      lower Subdivision.Endpoint.first}
    (fine : ParameterBudget.Trace budget (reverseParameter source target anchorParameter)
      lower Subdivision.Endpoint.first fineFirst)
    {depth : Nat} (word : Subdivision.EndpointWord depth Subdivision.Endpoint.first Subdivision.Endpoint.last)
    (later : clocks.2.1.stage ≤ depth) (fineWord : fine.targets = word.val.tail)
    (fineEnd : fine.endpoint = Subdivision.Endpoint.last)
    (sourceSelection : RootOwnerFrames.NameSelection
      (fun index => (fineFirst.preparedCache index).approximation.val.toNamed) path.terminalPoint.val.2.2.2.2.val.name)
    (targetSelection : RootOwnerFrames.NameSelection
      (fun index => ((fine.fibreAt Subdivision.Endpoint.last fineEnd).preparedCache index).approximation.val.toNamed)
      path.initialPoint.val.2.2.2.2.val.name) :
    fine.matching.forward sourceSelection.index = targetSelection.index := by
  let parameter := reverseParameter source target anchorParameter
  let right := Subdivision.Endpoint.last
  let fineLast := fine.fibreAt right fineEnd
  let incoming := path.reuseFirstReverseSelection budget anchorParameter lower fineFirst rfl sourceSelection
  let outgoing := path.reuseLastReverseSelection budget anchorParameter lower fineLast rfl targetSelection
  let observations := path.prepareReversedPointSelections budget anchorParameter lower upper
    denominatorUnit anchorEquation incoming.val outgoing.val
  let fibres := path.reversedPointFibres budget anchorParameter lower observations.val
  let coarse := path.prepareReversedTrace budget anchorParameter lower width fibres
  let packed (position : Fin path.clockWord.val.length)
      (fibre : ParameterBudget.Fibre budget parameter lower (path.clockWord.get position)) :
      (point : Canonical) × PSigma fun paid : floor ≤ normSq point => ParameterBudget.FibreAt budget point paid :=
    ⟨_, _, fibre⟩
  have nodeRead (position : Fin path.clockWord.val.length)
      (selected : path.ReversedPointSelection budget anchorParameter lower position)
      (same : observations.val.get position = selected) :
      packed position (fibres.get position) = packed position selected.1 := by
    have read := path.reversedPointFibres_get budget anchorParameter lower observations.val position
    exact congrArg (packed position) (read.trans (congrArg (fun value => value.1) same))
  have fromData := (nodeRead path.clockWord.first incoming.val observations.property.1).trans incoming.property.2
  have intoData := (nodeRead path.clockWord.last outgoing.val observations.property.2).trans outgoing.property.2
  have sourceRead : (fibres.get path.clockWord.first).original = fineFirst.original :=
    congrArg (fun fibre => ParameterBudget.FibreAt.original fibre)
      (ParameterBudget.FibreAt.eq_of_packed_data (fibres.get path.clockWord.first) fineFirst fromData)
  have targetRead : (coarse.2.val.fibreAt right coarse.2.property.2.1).original = fineLast.original :=
    congrArg (fun fibre => ParameterBudget.FibreAt.original fibre)
      (ParameterBudget.FibreAt.eq_of_packed_data (coarse.2.val.fibreAt right coarse.2.property.2.1) fineLast
        ((path.prepareReversedTrace_terminal_data budget anchorParameter lower width fibres).trans intoData))
  have fromIndex : (observations.val.get path.clockWord.first).2.index = sourceSelection.index :=
    (congrArg (fun value => value.2.index) observations.property.1).trans incoming.property.1
  have intoIndex : (observations.val.get path.clockWord.last).2.index = targetSelection.index :=
    (congrArg (fun value => value.2.index) observations.property.2).trans outgoing.property.1
  have matched := path.prepareReversedTrace_refined_matching budget anchorParameter lower observations.val
    width within upper budget lower upper fine word later fineWord fineEnd sourceRead targetRead
  exact ((congrArg fine.matching.forward fromIndex).symm.trans matched).trans intoIndex

end MovePointPath

end Purelib.Riemann.RootContinuation.CoherentRoot.Chamber.Power.Interior
