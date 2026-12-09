module

public import Purelib.Riemann.RootContinuation.PowerTraversal.ReversedClocks.Selection
import Purelib.Riemann.RootContinuation.PowerTraversal.Readback.Endpoints.Product
import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Trace.Interpolation

/-! # Retained numerical endpoint fibres of a reverse chord -/

namespace Purelib.Riemann.RootContinuation.CoherentRoot.Chamber.Power.Interior

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Nat.Positive (RootDegree)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_zero)
open Purelib.Geometry.Gaussian.UnitCircle.Basic (UnitVertex)
open Purelib.RootIsolation.Progressive.Power
open Purelib.RootIsolation.Power.Unit.Move.Budget (UnitMoveSmall)
open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)

open Purelib.RootIsolation.Power.Frame.Preparation renaming Budget -> ParameterBudget
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)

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
  {parameter : Canonical} {paid : floor ≤ normSq parameter}

/-- Select the carried name at one reverse occurrence in an already prepared complete fibre.

The point equality retags only the scalar parameter of the supplied fibre.
The selected index and the complete prepared fibre data are retained.
-/
public def reuseReversedPointSelection
    (position : Fin path.clockWord.val.length)
    (fibre : ParameterBudget.FibreAt budget parameter paid)
    (same : parameter = reverseParameter source target anchorParameter (path.clockWord.get position).parameter)
    (selected : RootOwnerFrames.NameSelection (fun index => (fibre.preparedCache index).approximation.val.toNamed)
      (path.pointAt position.rev).2.2.2.2.val.name) :
    {observation : path.ReversedPointSelection budget anchorParameter lower position //
      observation.2.index = selected.index ∧
      (⟨_, _, observation.1⟩ :
        (point : Canonical) × PSigma fun bound : floor ≤ normSq point => ParameterBudget.FibreAt budget point bound) =
        ⟨parameter, paid, fibre⟩} := by
  let clock := path.clockWord.get position
  let point := reverseParameter source target anchorParameter clock.parameter
  let bound := lower clock.parameter clock.inside
  let prepared := ParameterBudget.FibreAt.atValue fibre point same bound
  have data := ParameterBudget.FibreAt.atValue_packed_data fibre point same bound
  have nameRead := congrArg (fun value :
    (point : Canonical) × PSigma fun bound : floor ≤ normSq point => ParameterBudget.FibreAt budget point bound =>
      (value.2.2.preparedCache selected.index).approximation.val.toNamed) data
  exact ⟨⟨prepared, selected.index, NamedEquivalent.transport rfl nameRead.symm selected.equivalent⟩, rfl, data⟩

/-- The first reverse observation reuses the supplied fibre and the original forward terminal name. -/
public def reuseFirstReverseSelection
    (fibre : ParameterBudget.FibreAt budget parameter paid)
    (same : parameter = reverseParameter source target anchorParameter 0)
    (selected : RootOwnerFrames.NameSelection (fun index => (fibre.preparedCache index).approximation.val.toNamed)
      path.terminalPoint.val.2.2.2.2.val.name) :
    {observation : path.ReversedPointSelection budget anchorParameter lower path.clockWord.first //
      observation.2.index = selected.index ∧
      (⟨_, _, observation.1⟩ :
        (point : Canonical) × PSigma fun bound : floor ≤ normSq point => ParameterBudget.FibreAt budget point bound) =
        ⟨parameter, paid, fibre⟩} := by
  have timeRead : (path.clockWord.get path.clockWord.first).parameter = 0 :=
    congrArg Subdivision.Endpoint.parameter path.clockWord.get_first
  have parameterRead : parameter =
      reverseParameter source target anchorParameter (path.clockWord.get path.clockWord.first).parameter :=
    same.trans (congrArg (reverseParameter source target anchorParameter) timeRead.symm)
  exact path.reuseReversedPointSelection budget anchorParameter lower path.clockWord.first fibre parameterRead
    ⟨selected.index, NamedEquivalent.transport
      (congrArg CoherentNamed.name path.reversedPointAt_first_product).symm rfl selected.equivalent⟩

/-- The last reverse observation reuses the supplied fibre and the original forward initial name. -/
public def reuseLastReverseSelection
    (fibre : ParameterBudget.FibreAt budget parameter paid)
    (same : parameter = reverseParameter source target anchorParameter 1)
    (selected : RootOwnerFrames.NameSelection (fun index => (fibre.preparedCache index).approximation.val.toNamed)
      path.initialPoint.val.2.2.2.2.val.name) :
    {observation : path.ReversedPointSelection budget anchorParameter lower path.clockWord.last //
      observation.2.index = selected.index ∧
      (⟨_, _, observation.1⟩ :
        (point : Canonical) × PSigma fun bound : floor ≤ normSq point => ParameterBudget.FibreAt budget point bound) =
        ⟨parameter, paid, fibre⟩} := by
  have timeRead : (path.clockWord.get path.clockWord.last).parameter = 1 :=
    congrArg Subdivision.Endpoint.parameter path.clockWord.get_last
  have parameterRead : parameter =
      reverseParameter source target anchorParameter (path.clockWord.get path.clockWord.last).parameter :=
    same.trans (congrArg (reverseParameter source target anchorParameter) timeRead.symm)
  exact path.reuseReversedPointSelection budget anchorParameter lower path.clockWord.last fibre parameterRead
    ⟨selected.index, NamedEquivalent.transport
      (congrArg CoherentNamed.name path.reversedPointAt_last_product).symm rfl selected.equivalent⟩

end MovePointPath

end Purelib.Riemann.RootContinuation.CoherentRoot.Chamber.Power.Interior
