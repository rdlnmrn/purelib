module

public import Purelib.Riemann.RootContinuation.PowerTraversal.ReversedClocks.Polynomial
public import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Trace.Moves
public import Purelib.Data.Rat.Geometric.QuarterRadius
public import Purelib.Data.Vector.Dependent
public import Purelib.Riemann.Branches.ClearSheetContinuation
import Purelib.Data.Rat.Fraction.Field

/-! # Numerical transport on the original reverse chord's paid clock word -/

namespace Purelib.Riemann.RootContinuation.CoherentRoot.Chamber.Power.Interior

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Nat.Positive (RootDegree)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational
open Purelib.Data
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_nonneg)
open Purelib.Geometry.Gaussian.UnitCircle.Basic (UnitVertex)
open Purelib.RootIsolation.Progressive.Power
open Purelib.RootIsolation.Power.Unit.Move.Budget (UnitMoveSmall)
open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)

open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)
open Purelib.RootIsolation.Power.Frame renaming Move -> FrameMove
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

/-- Pay and pack the numerical moves on the exact original reverse word and its supplied fibres.

The width concerns the same scaled affine chord and the original paid
depth. The retained source and target nodes are values consumed by the
move producer. The resulting trace uses the complete ordered vector and
reports that very vector's forward action.
-/
public def prepareReversedTrace
    (path : MovePointPath first last move roots label leftStart rightStart packet denominator apart anchor
      requested initial rootTargetStart rootSourceStart targetStart sourceStart clocks)
    {floor ceiling : Rational} (budget : ParameterBudget floor ceiling degree)
    (anchorParameter : Canonical)
    (lower : ∀ time, 0 ≤ time ∧ time ≤ 1 → floor ≤ normSq (reverseParameter source target anchorParameter time))
    (width : quarterRadius (normSq (source.value * anchorParameter - target.value * anchorParameter))
      clocks.2.1.stage < budget.bound)
    (nodes : ParameterBudget.Trace.TargetFibres budget (reverseParameter source target anchorParameter)
      lower path.clockWord.val) :
    let parameter := reverseParameter source target anchorParameter
    let targets := path.clockWord.val.tail
    (moves : DependentVector fun index : Fin targets.length =>
      FrameMove (ParameterBudget.Fibre.frame (nodes.get index.castSucc))
        (ParameterBudget.Fibre.frame (nodes.get index.succ))) ×
    {trace : ParameterBudget.Trace budget parameter lower Subdivision.Endpoint.first (nodes.get path.clockWord.first) //
      trace.targets = targets ∧ trace.endpoint = Subdivision.Endpoint.last ∧
        ∀ index, trace.matching.forward index =
          (Fin.Bijection.along id (List.ofFn (fun position => (moves.get position).matching))).forward index} := by
  let parameter := reverseParameter source target anchorParameter
  let direction := source.value * anchorParameter - target.value * anchorParameter
  let coefficient := normSq direction
  let left := Subdivision.Endpoint.first
  let right := Subdivision.Endpoint.last
  let targets := path.clockWord.val.tail
  let maximum := quarterRadius (coefficient * (left.parameter - right.parameter) ^ 2) clocks.2.1.stage
  have base : (left.parameter - right.parameter) ^ 2 = (1 : Rational) := by decide
  have within : maximum < budget.bound :=
    (congrArg (fun scalar : Rational => quarterRadius (coefficient * scalar) clocks.2.1.stage) base).trans_lt
      ((congrArg (fun scalar : Rational => quarterRadius scalar clocks.2.1.stage)
        (Purelib.Data.Rat.Fraction.Field.mul_one_direct coefficient)).trans_lt width)
  have variation (begin finish : Rational) (_first : 0 ≤ begin ∧ begin ≤ 1) (_last : 0 ≤ finish ∧ finish ≤ 1) :
      normSq (parameter begin - parameter finish) ≤ coefficient * (begin - finish) ^ 2 :=
    (Affine.normSq_line_sub (target.value * anchorParameter) direction begin finish).le
  have targetsRead : targets = Subdivision.dyadicTargets clocks.2.1.stage left right :=
    congrArg List.tail path.clockWord.property
  have bounded : ParameterBudget.TargetsBounded parameter maximum left targets :=
    Eq.mpr (congrArg (ParameterBudget.TargetsBounded parameter maximum left) targetsRead)
      (ParameterBudget.TargetsBounded.dyadic parameter coefficient (normSq_nonneg direction) variation
        clocks.2.1.stage left right (by decide))
  let moves := ParameterBudget.Trace.TargetFibres.prepareMoves budget parameter lower maximum within
    left targets nodes bounded
  have ordered (index : Fin targets.length) :=
    (ParameterBudget.TargetsBounded.consecutive parameter maximum left targets bounded index).1
  have small (index : Fin targets.length) : ParameterBudget.ImageSmall budget parameter
      (path.clockWord.get index.castSucc) (path.clockWord.get index.succ) := fun time before after =>
    ((ParameterBudget.TargetsBounded.consecutive parameter maximum left targets bounded index).2
      time before after).trans_lt within
  let trace := ParameterBudget.Trace.ofMoves budget parameter lower left targets nodes moves ordered small
  have stored : trace.targets = targets :=
    ParameterBudget.Trace.ofMoves_targets budget parameter lower left targets nodes moves ordered small
  have endRead : trace.endpoint = right :=
    (ParameterBudget.Trace.endpoint_eq_finalTarget budget parameter lower trace).trans
      ((congrArg (Subdivision.finalTarget left) (stored.trans targetsRead)).trans
        (Subdivision.dyadicTargets_finalTarget clocks.2.1.stage left right))
  exact ⟨moves, trace, stored, endRead,
    ParameterBudget.Trace.ofMoves_matching budget parameter lower left targets nodes moves ordered small⟩

/-- The prepared reverse trace ends at the same complete fibre supplied at the last original occurrence.

The retained endpoint law and final dependent-vector readback identify
the whole node. In particular, the matching comparison can use its
original frame without isolating another endpoint.
-/
public theorem prepareReversedTrace_terminal_data
    (path : MovePointPath first last move roots label leftStart rightStart packet denominator apart anchor
      requested initial rootTargetStart rootSourceStart targetStart sourceStart clocks)
    {floor ceiling : Rational} (budget : ParameterBudget floor ceiling degree)
    (anchorParameter : Canonical)
    (lower : ∀ time, 0 ≤ time ∧ time ≤ 1 → floor ≤ normSq (reverseParameter source target anchorParameter time))
    (width : quarterRadius (normSq (source.value * anchorParameter - target.value * anchorParameter))
      clocks.2.1.stage < budget.bound)
    (nodes : ParameterBudget.Trace.TargetFibres budget (reverseParameter source target anchorParameter)
      lower path.clockWord.val) :
    let parameter := reverseParameter source target anchorParameter
    let prepared := path.prepareReversedTrace budget anchorParameter lower width nodes
    let lastClock := path.clockWord.get path.clockWord.last
    let right := Subdivision.Endpoint.last
    (⟨parameter right.parameter, lower right.parameter right.inside,
      prepared.2.val.fibreAt right prepared.2.property.2.1⟩ :
      (point : Canonical) × PSigma fun paid : floor ≤ normSq point => ParameterBudget.FibreAt budget point paid) =
      ⟨parameter lastClock.parameter, lower lastClock.parameter lastClock.inside, nodes.get path.clockWord.last⟩ := by
  dsimp only
  unfold prepareReversedTrace
  dsimp only
  refine (ParameterBudget.Trace.fibreAt_data budget _ lower _ Subdivision.Endpoint.last _).trans ?_
  let final := Subdivision.finalTarget Subdivision.Endpoint.first path.clockWord.val.tail
  refine (ParameterBudget.Trace.fibreAt_data budget _ lower _ final
    (ParameterBudget.Trace.ofMoves_endpoint budget _ lower Subdivision.Endpoint.first
      path.clockWord.val.tail nodes _ _ _)).symm.trans ?_
  refine (congrArg (fun fibre : ParameterBudget.Fibre budget (reverseParameter source target anchorParameter)
      lower final =>
    (⟨_, _, fibre⟩ :
      (point : Canonical) × PSigma fun paid : floor ≤ normSq point => ParameterBudget.FibreAt budget point paid))
    (ParameterBudget.Trace.ofMoves_terminal budget _ lower Subdivision.Endpoint.first
      path.clockWord.val.tail nodes _ _ _)).trans ?_
  exact ParameterBudget.Trace.TargetFibres.final_data budget _ lower
    Subdivision.Endpoint.first path.clockWord.val.tail nodes

end MovePointPath

end Purelib.Riemann.RootContinuation.CoherentRoot.Chamber.Power.Interior
