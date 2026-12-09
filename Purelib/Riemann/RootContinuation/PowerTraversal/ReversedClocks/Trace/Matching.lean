module

public import Purelib.Riemann.RootContinuation.PowerTraversal.ReversedClocks.Selection
public import Purelib.Riemann.RootContinuation.PowerTraversal.ReversedClocks.Trace
import Purelib.Riemann.RootContinuation.PowerTraversal.ReversedPayments.Matching

/-! # The retained reverse numeric row follows its actual localized carried names -/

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
open Purelib.RootIsolation.Power.Frame renaming Move -> FrameMove
open Purelib.RootIsolation.Power.Frame.Preparation renaming Budget -> ParameterBudget
open Purelib.Data.Vector (DependentVector)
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
  (observations : DependentVector (path.ReversedPointSelection budget anchorParameter lower))

/-- Use the complete fibres already retained by the original carried-name selections. -/
public def reversedPointFibres :
    ParameterBudget.Trace.TargetFibres budget (reverseParameter source target anchorParameter)
      lower path.clockWord.val :=
  observations.map (fun _ observation _ => observation.1)

/-- The numerical coefficient word reuses the same complete fibre at each original reverse occurrence. -/
public theorem reversedPointFibres_get (position : Fin path.clockWord.val.length) :
    (path.reversedPointFibres budget anchorParameter lower observations).get position =
      (observations.get position).1 :=
  DependentVector.map_get observations (fun _ observation _ => observation.1) position

/-- The original carried name is tied to the same selected label in the numerical node cache. -/
private def observationRead (position : Fin path.clockWord.val.length) :
    NamedEquivalent (path.pointAt position.rev).2.2.2.2.val.name
      (((path.reversedPointFibres budget anchorParameter lower observations).get position).preparedCache
        (observations.get position).2.index).approximation.val.toNamed :=
  NamedEquivalent.transport rfl
    (congrArg (fun fibre : ParameterBudget.Fibre budget (reverseParameter source target anchorParameter)
      lower (path.clockWord.get position) => (fibre.preparedCache
        (observations.get position).2.index).approximation.val.toNamed)
      (path.reversedPointFibres_get budget anchorParameter lower observations position).symm)
    (observations.get position).2.equivalent

/-- The actual reverse numerical row carries the original selected incoming label to its retained outgoing label.

Every numerical move reads the same two retained fibres used for its
carried-name selections. The original reversed adjacent payment identifies
the forward action of that move. The original ordered fold then carries
the first selected label to the terminal selected label.
-/
public theorem prepareReversedTrace_matching
    (width : quarterRadius (normSq (source.value * anchorParameter - target.value * anchorParameter))
      clocks.2.1.stage < budget.bound)
    (within : requested ≤ budget.radius ^ 2 / 16) :
    let fibres := path.reversedPointFibres budget anchorParameter lower observations
    let prepared := path.prepareReversedTrace budget anchorParameter lower width fibres
    prepared.2.val.matching.forward (observations.get path.clockWord.first).2.index =
      (observations.get path.clockWord.last).2.index := by
  let fibres := path.reversedPointFibres budget anchorParameter lower observations
  let prepared := path.prepareReversedTrace budget anchorParameter lower width fibres
  let labels (position : Fin (path.targets.val.length + 1)) := (observations.get position).2.index
  let steps (position : Fin path.targets.val.length) := (prepared.1.get position).matching
  have step (position : Fin path.targets.val.length) :
      (steps position).forward (labels position.castSucc) = labels position.succ := by
    let numerical := prepared.1.get position
    let sourceFibre := fibres.get position.castSucc
    let targetFibre := fibres.get position.succ
    have localRead := path.reversedPayment_targetIndex position sourceFibre targetFibre numerical
      (labels position.castSucc) (labels position.succ)
      (path.observationRead budget anchorParameter lower observations position.castSucc)
      (path.observationRead budget anchorParameter lower observations position.succ) within
    exact (FrameMove.matching_forward numerical (labels position.castSucc)).trans localRead
  exact (prepared.2.property.2.2 (labels path.clockWord.first)).trans
    (Fin.Bijection.along_ofFn_forward steps labels step)

end MovePointPath

end Purelib.Riemann.RootContinuation.CoherentRoot.Chamber.Power.Interior
