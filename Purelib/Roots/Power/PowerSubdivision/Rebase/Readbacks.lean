module
public import Purelib.Geometry.Rational.Affine.ParameterSubdivision

public import Purelib.Roots.Power.PowerSubdivision.Rebase.Readbacks.Path

open Purelib.Roots.Coherent.CoherentRoot

/-! # Read the saved handoff of a rebase continuation -/

namespace Purelib.Roots.Coherent.CoherentRoot.Chamber.Power.Interior

open Purelib.Data.Nat.Positive (RootDegree)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Gaussian.UnitCircle.Basic (UnitVertex)
open Purelib.Roots.Progressive.Power.Unit.Move.Path
open Purelib.Roots.Power.Unit.Move.Budget (UnitMoveSmall)
open Purelib.Roots.Coherent.CoherentRoot.Chamber
open Purelib.Polynomial.ClearSheetContinuation.Subdivision
open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)

/-- Read the same stored incoming payment at the original rebase path's actual first product. -/
public def RebasePointContinuation.handoff
    {source target : UnitVertex} {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {small : UnitMoveSmall source.unit target.unit degree degreeTwo}
    (first : UnitVertex.Prepared source degree degreeTwo)
    (last : UnitVertex.Prepared target degree degreeTwo)
    (edge : Preparation.Prepared source.unit target.unit degree degreeTwo small
      first.frame last.canonical last.frame)
    (roots : Preparation.Prepared.RootFamily edge last.roots)
    (phase : edge.Phases) (label : Fin degree.value) (moveLeft moveRight : Nat)
    (movePacket : EdgeMoveEndpoints first last edge roots label moveLeft moveRight)
    (denominator : CoherentNamed) (apart : Named.Apart denominator.name) (anchor : CoherentNamed)
    (moveTerminal : {value : AnchoredPoint movePacket.actualBridge.val movePacket.actualInputs 1 InteriorStep.one_inside
        denominator apart anchor //
      value = AnchoredPoint.ofProgram movePacket.lastPoint movePacket.lastProgram denominator apart anchor})
    (targets : List Endpoint) (requested : Rational) (targetStart sourceStart : Nat)
    (rebaseLeft rebaseRight handoffTarget handoffSource : Nat) (tolerance : Rational) (positive : 0 < tolerance)
    (continuation : @RebasePointContinuation.{0} source target degree degreeTwo small first last edge roots phase
      label moveLeft moveRight movePacket denominator apart anchor moveTerminal targets requested targetStart
      sourceStart rebaseLeft rebaseRight handoffTarget handoffSource tolerance positive) :
    let path := @RebasePointContinuation.path source target degree degreeTwo small first last edge roots phase
      label moveLeft moveRight movePacket denominator apart anchor moveTerminal targets requested targetStart
      sourceStart
      rebaseLeft rebaseRight handoffTarget handoffSource tolerance positive continuation
    AnchoredProductPayment moveTerminal.val.2.2.2.2.val path.startPoint.val.2.2.2.2.val
      handoffTarget handoffSource tolerance positive :=
  continuation.2.2.2

end Purelib.Roots.Coherent.CoherentRoot.Chamber.Power.Interior
