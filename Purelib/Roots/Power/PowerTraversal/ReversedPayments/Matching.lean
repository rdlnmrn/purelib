module

public import Purelib.Roots.Power.PowerTraversal.ReversedPayments
public import Purelib.Roots.Power.Frame.Preparation.Budget.Comparison.Paid

/-! # Match the actual paid reverse step to its numerical endpoint label -/

namespace Purelib.Roots.Coherent.CoherentRoot.Chamber.Power.Interior

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Data.Nat.Positive (RootDegree)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Gaussian.UnitCircle.Basic (UnitVertex)
open Purelib.Roots.Progressive.Power
open Purelib.Roots.Power.Unit.Move.Budget (UnitMoveSmall)
open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)

open Purelib.Roots.Power.Frame.Preparation renaming Budget -> ParameterBudget

namespace MovePointPath

variable {source target : UnitVertex} {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
  {small : UnitMoveSmall source.unit target.unit degree degreeTwo}
  {first : UnitVertex.Prepared source degree degreeTwo} {last : UnitVertex.Prepared target degree degreeTwo}
  {move : Unit.Move.Path.Preparation.Prepared source.unit target.unit degree degreeTwo small
    first.frame last.canonical last.frame}
  {roots : Unit.Move.Path.Preparation.Prepared.RootFamily move last.roots}
  {label : Fin degree.value} {leftStart rightStart : Nat}
  {packet : EdgeMoveEndpoints first last move roots label leftStart rightStart}
  {denominator : CoherentNamed} {apart : Named.Apart denominator.name} {anchor : CoherentNamed}
  {requested : Rational} {initial rootTargetStart rootSourceStart targetStart sourceStart : Nat}
  {clocks : EdgeMoveClocks first last move roots label leftStart rightStart packet
    denominator apart anchor requested initial}

/-- One retained reverse comparison identifies the numerical move between its actual endpoint fibres.

Both labels refer to the prepared endpoint caches. Their carried-root
readings occur at the two original adjacent path points, and the reversed
payment supplies the original stages and requested displacement.
-/
public theorem reversedPayment_targetIndex
    (path : MovePointPath first last move roots label leftStart rightStart packet denominator apart anchor
      requested initial rootTargetStart rootSourceStart targetStart sourceStart clocks)
    (position : Fin path.targets.val.length)
    {lowerBound ceiling : Rational} {a b : Canonical}
    {budget : ParameterBudget lowerBound ceiling degree}
    {aLower : lowerBound ≤ Purelib.Data.Gaussian.Norm.Basic.normSq a}
    {bLower : lowerBound ≤ Purelib.Data.Gaussian.Norm.Basic.normSq b}
    (firstFibre : ParameterBudget.FibreAt budget a aLower)
    (lastFibre : ParameterBudget.FibreAt budget b bLower)
    (numerical : Purelib.Roots.Power.Frame.Move firstFibre.frame lastFibre.frame)
    (incoming outgoing : Fin degree.value)
    (sourceRead : NamedEquivalent (path.pointAt position.castSucc.rev).2.2.2.2.val.name
      (firstFibre.preparedCache incoming).approximation.val.toNamed)
    (targetRead : NamedEquivalent (path.pointAt position.succ.rev).2.2.2.2.val.name
      (lastFibre.preparedCache outgoing).approximation.val.toNamed)
    (within : requested ≤ budget.radius ^ 2 / 16) :
    numerical.targetIndex incoming = outgoing :=
  firstFibre.move_targetIndex_of_carried_payment lastFibre numerical incoming outgoing
    sourceRead targetRead (path.reversedPaymentAt position).forPoints within

end MovePointPath

end Purelib.Roots.Coherent.CoherentRoot.Chamber.Power.Interior
