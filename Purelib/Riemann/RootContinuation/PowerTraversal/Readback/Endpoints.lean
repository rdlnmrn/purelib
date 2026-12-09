module

public import Purelib.Riemann.RootContinuation.PowerTraversal.Readback
public import Purelib.Riemann.RootContinuation.PowerTraversal.ReversedClocks

/-! # The actual paid move path retains both saved endpoint programs -/

namespace Purelib.Riemann.RootContinuation.CoherentRoot.Chamber.Power.Interior

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Nat.Positive (RootDegree)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Gaussian.UnitCircle.Basic (UnitVertex)
open Purelib.RootIsolation.Progressive.Power
open Purelib.RootIsolation.Power.Unit.Move.Budget (UnitMoveSmall)
open Purelib.RootIsolation.Owner.Bridge.Basic (OwnerBridge)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)

namespace AnchoredSteps

variable {left right : GaussianPolynomial} {bridge : OwnerBridge left right}
  {inputs : InteriorStep.Inputs bridge}
  {denominator : CoherentNamed} {apart : Named.Apart denominator.name} {anchor : CoherentNamed}
  {requested : Rational} {targetStart sourceStart : Nat}

/-- The last bounded occurrence is the same complete original terminal point. -/
private theorem pointAt_final
    (terminal : EndpointPoint bridge inputs denominator apart anchor Subdivision.Endpoint.last) :
    ∀ (current : Subdivision.Endpoint) (point : EndpointPoint bridge inputs denominator apart anchor current)
      (targets : List Subdivision.Endpoint)
      (steps : AnchoredSteps bridge inputs denominator apart anchor requested targetStart sourceStart
        current point targets),
      AnchoredSteps.endsWith terminal current point targets steps →
        HEq (pointAt current point targets steps (Fin.last targets.length)) terminal
  | _, _, [], _, same => same
  | _, _, next :: remaining, steps, same =>
    pointAt_final terminal next steps.1 remaining steps.2.2 same

end AnchoredSteps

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

/-- The last reverse occurrence is the actual full initial point of the original forward move. -/
public theorem pointAt_first
    (path : MovePointPath first last move roots label leftStart rightStart packet denominator apart anchor
      requested initial rootTargetStart rootSourceStart targetStart sourceStart clocks) :
    path.pointAt path.clockWord.first = path.initialPoint.val :=
  AnchoredSteps.pointAt_zero _ path.initialPoint.val path.targets.val path.steps.val

/-- The first reverse occurrence is the actual full terminal point of the original forward move. -/
public theorem pointAt_last
    (path : MovePointPath first last move roots label leftStart rightStart packet denominator apart anchor
      requested initial rootTargetStart rootSourceStart targetStart sourceStart clocks) :
    HEq (path.pointAt path.clockWord.last) path.terminalPoint.val := by
  have selected : path.clockWord.last = Fin.last path.targets.val.length := Fin.ext rfl
  exact Eq.mpr (congrArg (fun index => HEq (path.pointAt index) path.terminalPoint.val) selected)
    (AnchoredSteps.pointAt_final path.terminalPoint.val _ path.initialPoint.val path.targets.val
      path.steps.val path.steps.property)

/-- The first reversed visit reuses the original forward terminal point and all its cached values. -/
public theorem reversedPointAt_first
    (path : MovePointPath first last move roots label leftStart rightStart packet denominator apart anchor
      requested initial rootTargetStart rootSourceStart targetStart sourceStart clocks) :
    HEq (path.pointAt path.clockWord.first.rev) path.terminalPoint.val :=
  Eq.mpr (congrArg (fun index => HEq (path.pointAt index) path.terminalPoint.val) (Fin.ext rfl)) path.pointAt_last

/-- The last reversed visit reuses the original forward initial point and all its cached values. -/
public theorem reversedPointAt_last
    (path : MovePointPath first last move roots label leftStart rightStart packet denominator apart anchor
      requested initial rootTargetStart rootSourceStart targetStart sourceStart clocks) :
    HEq (path.pointAt path.clockWord.last.rev) path.initialPoint.val := by
  have firstRev : path.clockWord.first.rev = path.clockWord.last := Fin.ext rfl
  have lastRev : path.clockWord.last.rev = path.clockWord.first :=
    (congrArg Fin.rev firstRev).symm.trans (Fin.rev_rev _)
  exact Eq.mpr (congrArg (fun index => HEq (path.pointAt index) path.initialPoint.val) lastRev)
    (heq_of_eq path.pointAt_first)

end MovePointPath

end Purelib.Riemann.RootContinuation.CoherentRoot.Chamber.Power.Interior
