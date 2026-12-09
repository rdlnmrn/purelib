module

public import Purelib.Riemann.RootContinuation.PowerTraversal.Readback
public import Purelib.Riemann.RootContinuation.PowerTraversal.ReversedClocks
public import Purelib.Approximation.Gaussian.Provenance.Power
public import Purelib.Geometry.Rational.Affine
import Purelib.Geometry.Rational.Affine.Segment

/-! # The original anchored polynomial along the directed reverse chord -/

namespace Purelib.Riemann.RootContinuation.CoherentRoot.Chamber.Power.Interior

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Provenance.Power (PowerIdentity)
open Purelib.Data.Nat.Positive (RootDegree)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational
open Purelib.Geometry.Gaussian.UnitCircle.Basic (UnitVertex)
open Purelib.RootIsolation.Progressive.Power
open Purelib.RootIsolation.Power.Unit.Move.Budget (UnitMoveSmall)
open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)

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

/-- The anchored coefficient of the reversed original chord at its increasing reverse clock. -/
@[expose] public def reverseParameter (source target : UnitVertex) (anchorParameter : Canonical)
    (time : Rational) : Canonical :=
  Affine.line (target.value * anchorParameter)
    (source.value * anchorParameter - target.value * anchorParameter) time

/-- The anchored coefficient reads the original forward chord at the complementary clock. -/
public theorem reverseParameter_forward (source target : UnitVertex) (anchorParameter : Canonical)
    (time : Rational) :
    reverseParameter source target anchorParameter time =
      anchorParameter * Affine.line source.value (target.value - source.value) (1 - time) :=
  (Affine.Segment.line_mul_right target.value source.value anchorParameter time).trans
    ((congrArg (fun point : Canonical => point * anchorParameter)
      (Affine.line_reverse source.value target.value time)).trans (Purelib.Data.Gaussian.Basic.mul_comm _ _))

/-- At each reverse occurrence the original anchored program has the exact reverse affine parameter.

The bounded ordinal reverses the original complete point word. The
anchor, denominator, degree and actual cached program are all the
values from the original forward chord.
-/
public def reversedPointPower
    (path : MovePointPath first last move roots label leftStart rightStart packet denominator apart anchor
      requested initial rootTargetStart rootSourceStart targetStart sourceStart clocks)
    (position : Fin path.clockWord.val.length)
    (denominatorUnit : PowerIdentity denominator degree.value 1)
    (anchorParameter : Canonical) (anchorEquation : PowerIdentity anchor degree.value anchorParameter) :
    PowerIdentity (path.pointAt position.rev).2.2.2.2.val degree.value
      (reverseParameter source target anchorParameter (path.clockWord.get position).parameter) := by
  let time := (path.clockWord.get position.rev).parameter
  have same := (congrArg (reverseParameter source target anchorParameter)
    (path.reversedClock_parameter position)).trans
    ((Affine.Segment.line_mul_right target.value source.value anchorParameter (1 - time)).trans
      ((congrArg (fun point : Canonical => point * anchorParameter)
        (Affine.Segment.line_reverse source.value target.value time)).trans (Purelib.Data.Gaussian.Basic.mul_comm _ _)))
  let equation := path.pointPower position.rev denominatorUnit anchorParameter anchorEquation
  exact Equivalence.NamedEquivalent.transport rfl
    (congrArg (fun point : Canonical => (CoherentNamed.Coherence.exact point).name) same.symm) equation

end MovePointPath

end Purelib.Riemann.RootContinuation.CoherentRoot.Chamber.Power.Interior
