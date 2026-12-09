module

public import Purelib.Riemann.RootContinuation.PowerTraversal.Readback
public import Purelib.Approximation.Gaussian.Equivalence
public import Purelib.Approximation.Gaussian.Name.Sampling
import Purelib.Tactic.QuotientFreeOmega

/-! # The original paid move comparisons in reverse occurrence order -/

namespace Purelib.Riemann.RootContinuation.CoherentRoot.Chamber.Power.Interior

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Approximation.Gaussian
open Purelib.Data.Nat.Positive (RootDegree)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational
open Purelib.Geometry.Gaussian.UnitCircle.Basic (UnitVertex)
open Purelib.RootIsolation.Progressive.Power
open Purelib.RootIsolation.Power.Unit.Move.Budget (UnitMoveSmall)
open Purelib.RootIsolation.Owner.Bridge.Basic (OwnerBridge)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)

/-- Read a paid comparison on the actual endpoint programs, preserving both saved observation stages. -/
@[expose] public def NeighborPayment.forPoints
    {left right : GaussianPolynomial} {bridge : OwnerBridge left right} {inputs : InteriorStep.Inputs bridge}
    {denominator : CoherentNamed} {apart : Named.Apart denominator.name} {anchor : CoherentNamed}
    {source target : Subdivision.Endpoint}
    {first : EndpointPoint bridge inputs denominator apart anchor source}
    {last : EndpointPoint bridge inputs denominator apart anchor target}
    {requested : Rational} {targetStart sourceStart : Nat}
    (paid : NeighborPayment first last requested targetStart sourceStart) :
    Equivalence.Comparison (Name.Sampling.approximation last.2.2.2.2.val.name)
      (Name.Sampling.approximation first.2.2.2.2.val.name) targetStart sourceStart requested :=
  paid.2.2.withSamples (Name.Sampling.approximation last.2.2.2.2.val.name)
    (Name.Sampling.approximation first.2.2.2.2.val.name)
    (fun index => congrArg (fun value : CoherentNamed => (Name.Sampling.approximation value.name).sample index)
      paid.1.property.symm)
    (fun index => congrArg (fun value : CoherentNamed => (Name.Sampling.approximation value.name).sample index)
      paid.2.1.property.symm)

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

/-- An original reversed edge's source is the original forward edge's target. -/
private theorem reverse_source {count : Nat} (position : Fin count) :
    position.castSucc.rev = position.rev.succ := by
  apply Fin.ext
  have within := position.isLt
  change count + 1 - (position.val + 1) = (count - (position.val + 1)) + 1
  omega0

/-- An original reversed edge's target is the original forward edge's source. -/
private theorem reverse_target {count : Nat} (position : Fin count) :
    position.succ.rev = position.rev.castSucc := by
  apply Fin.ext
  have within := position.isLt
  change count + 1 - (position.val + 1 + 1) = count - (position.val + 1)
  omega0

/-- Reuse the original paid comparison at the matching reversed edge occurrence.

The endpoints, whole root programs and squared tolerance are the original
forward data. The independent sample stages are exchanged with the
source and target orientation.
-/
public def reversedPaymentAt
    (path : MovePointPath first last move roots label leftStart rightStart packet denominator apart anchor
      requested initial rootTargetStart rootSourceStart targetStart sourceStart clocks)
    (position : Fin path.targets.val.length) :
    NeighborPayment (path.pointAt position.castSucc.rev) (path.pointAt position.succ.rev)
      requested sourceStart targetStart := by
  let original := path.paymentAt position.rev
  let payment (sourcePos targetPos : Fin (path.targets.val.length + 1)) :=
    NeighborPayment (path.pointAt sourcePos) (path.pointAt targetPos) requested sourceStart targetStart
  let reversed : payment position.rev.succ position.rev.castSucc :=
    ⟨original.2.1, original.1, original.2.2.symm⟩
  exact Eq.mpr (congrArg₂ payment (reverse_source position) (reverse_target position)) reversed

end MovePointPath

end Purelib.Riemann.RootContinuation.CoherentRoot.Chamber.Power.Interior
