module
public import Purelib.Geometry.Rational.Affine.ParameterSubdivision

public import Purelib.Roots.Power.PowerTraversal.Readback.Endpoints

/-! # The carried products of both original reverse move endpoints -/

namespace Purelib.Roots.Coherent.CoherentRoot.Chamber.Power.Interior

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Nat.Positive (RootDegree)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Gaussian.UnitCircle.Basic (UnitVertex)
open Purelib.Roots.Progressive.Power
open Purelib.Roots.Power.Unit.Move.Budget (UnitMoveSmall)
open Purelib.Roots.Owner.Bridge.Basic (OwnerBridge)
open Purelib.Polynomial.ClearSheetContinuation.Subdivision
open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)

/-- Equal clock indices and the same whole point identify its original cached product. -/
private theorem product_of_endpoint_heq {left right : GaussianPolynomial} {bridge : OwnerBridge left right}
    {inputs : InteriorStep.Inputs bridge}
    {denominator : CoherentNamed} {apart : Named.Apart denominator.name} {anchor : CoherentNamed}
    {first last : Endpoint} (clock : first = last)
    (a : EndpointPoint bridge inputs denominator apart anchor first)
    (b : EndpointPoint bridge inputs denominator apart anchor last) (same : HEq a b) :
    a.2.2.2.2.val = b.2.2.2.2.val := by
  cases clock
  exact congrArg (fun point : EndpointPoint bridge inputs denominator apart anchor first =>
    point.2.2.2.2.val) (eq_of_heq same)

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

/-- The first reverse visit reads the exact cached original forward terminal product. -/
public theorem reversedPointAt_first_product
    (path : MovePointPath first last move roots label leftStart rightStart packet denominator apart anchor
      requested initial rootTargetStart rootSourceStart targetStart sourceStart clocks) :
    (path.pointAt path.clockWord.first.rev).2.2.2.2.val = path.terminalPoint.val.2.2.2.2.val := by
  have firstRev : path.clockWord.first.rev = path.clockWord.last := Fin.ext rfl
  have clock : path.clockWord.get path.clockWord.first.rev = Endpoint.last :=
    (congrArg path.clockWord.get firstRev).trans path.clockWord.get_last
  exact product_of_endpoint_heq clock _ _ path.reversedPointAt_first

/-- The last reverse visit reads the exact cached original forward initial product. -/
public theorem reversedPointAt_last_product
    (path : MovePointPath first last move roots label leftStart rightStart packet denominator apart anchor
      requested initial rootTargetStart rootSourceStart targetStart sourceStart clocks) :
    (path.pointAt path.clockWord.last.rev).2.2.2.2.val = path.initialPoint.val.2.2.2.2.val := by
  have firstRev : path.clockWord.first.rev = path.clockWord.last := Fin.ext rfl
  have lastRev : path.clockWord.last.rev = path.clockWord.first :=
    (congrArg Fin.rev firstRev).symm.trans (Fin.rev_rev _)
  have clock : path.clockWord.get path.clockWord.last.rev = Endpoint.first :=
    (congrArg path.clockWord.get lastRev).trans path.clockWord.get_first
  exact product_of_endpoint_heq clock _ _ path.reversedPointAt_last

end MovePointPath

end Purelib.Roots.Coherent.CoherentRoot.Chamber.Power.Interior
