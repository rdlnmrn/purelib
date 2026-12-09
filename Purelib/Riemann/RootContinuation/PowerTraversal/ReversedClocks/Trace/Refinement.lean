module

public import Purelib.Riemann.RootContinuation.PowerTraversal.ReversedClocks.Trace.Matching
import Purelib.RootIsolation.Power.Frame.TraceComparison.Refinement

/-! # The same selected reverse chord label in a common-refined numerical row -/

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
open Purelib.Data.Vector (DependentVector)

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

variable (path : MovePointPath first last move roots label leftStart rightStart packet denominator apart anchor
    requested initial rootTargetStart rootSourceStart targetStart sourceStart clocks)
  {floor ceiling : Rational} (budget : ParameterBudget floor ceiling degree) (anchorParameter : Canonical)
  (lower : ∀ time, 0 ≤ time ∧ time ≤ 1 → floor ≤ normSq (reverseParameter source target anchorParameter time))
  (observations : DependentVector (path.ReversedPointSelection budget anchorParameter lower))

/-- The refined row sends the same original incoming label to the selected terminal label.

The prepared coarse word comes from the actual paid reverse path. The
fine word refines its ordered occurrences at one common depth, and its
endpoint realizations are the original endpoint frames of the coarse
row. The numerical comparison consequently uses their original labels.
-/
public theorem prepareReversedTrace_refined_matching
    (width : quarterRadius (normSq (source.value * anchorParameter - target.value * anchorParameter))
      clocks.2.1.stage < budget.bound)
    (within : requested ≤ budget.radius ^ 2 / 16)
    (upper : ∀ time, 0 ≤ time ∧ time ≤ 1 →
      normSq (reverseParameter source target anchorParameter time) ≤ budget.upper)
    {fineFloor fineCeiling : Rational} (fineBudget : ParameterBudget fineFloor fineCeiling degree)
    (fineLower : ∀ time, 0 ≤ time ∧ time ≤ 1 →
      fineFloor ≤ normSq (reverseParameter source target anchorParameter time))
    (fineUpper : ∀ time, 0 ≤ time ∧ time ≤ 1 →
      normSq (reverseParameter source target anchorParameter time) ≤ fineBudget.upper)
    {fineFirst : ParameterBudget.Fibre fineBudget (reverseParameter source target anchorParameter)
      fineLower Subdivision.Endpoint.first}
    (fine : ParameterBudget.Trace fineBudget (reverseParameter source target anchorParameter)
      fineLower Subdivision.Endpoint.first fineFirst)
    {depth : Nat} (word : Subdivision.EndpointWord depth Subdivision.Endpoint.first Subdivision.Endpoint.last)
    (later : clocks.2.1.stage ≤ depth) (fineWord : fine.targets = word.val.tail)
    (fineEnd : fine.endpoint = Subdivision.Endpoint.last) :
    let fibres := path.reversedPointFibres budget anchorParameter lower observations
    let prepared := path.prepareReversedTrace budget anchorParameter lower width fibres
    (fibres.get path.clockWord.first).original = fineFirst.original →
    (prepared.2.val.fibreAt Subdivision.Endpoint.last prepared.2.property.2.1).original =
      (fine.fibreAt Subdivision.Endpoint.last fineEnd).original →
    fine.matching.forward (observations.get path.clockWord.first).2.index =
      (observations.get path.clockWord.last).2.index := by
  intro fibres prepared sourceRead targetRead
  let additional := depth - clocks.2.1.stage
  let refines (targets : List Subdivision.Endpoint) :=
    (Subdivision.parameterEdgesFrom Subdivision.Endpoint.first targets).flatMap
      (fun edge => Subdivision.dyadicTargets additional edge.left edge.right)
  have coarseWord : prepared.2.val.targets =
      (path.clockWord.val.reverse.map Subdivision.Endpoint.complement).tail :=
    prepared.2.property.1.trans (congrArg List.tail path.reversedClockWord_eq).symm
  have refineWord : fine.targets = refines prepared.2.val.targets :=
    fineWord.trans ((path.reversedTargets_refine word later).trans (congrArg refines coarseWord.symm))
  have common := ParameterBudget.Trace.matching_refinedTargets_of_original_at upper fineUpper
    prepared.2.val fine additional refineWord Subdivision.Endpoint.last prepared.2.property.2.1 fineEnd
    sourceRead targetRead (observations.get path.clockWord.first).2.index
  exact common.trans (path.prepareReversedTrace_matching budget anchorParameter lower observations width within)

end MovePointPath

end Purelib.Riemann.RootContinuation.CoherentRoot.Chamber.Power.Interior
