module

public import Purelib.Riemann.RootContinuation.PowerSubdivision.StationaryNames.NativePaths

/-! # Read the retained path of a rebase continuation -/

namespace Purelib.Riemann.RootContinuation.CoherentRoot.Chamber.Power.Interior

open Purelib.Data.Nat.Positive (RootDegree)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Gaussian.UnitCircle.Basic (UnitVertex)
open Purelib.RootIsolation.Progressive.Power.Unit.Move.Path
open Purelib.RootIsolation.Power.Unit.Move.Budget (UnitMoveSmall)
open Purelib.Riemann.RootContinuation.CoherentRoot.Chamber
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)

/-- Read the actual saved ordered path of the original rebase continuation. -/
@[expose] public def RebasePointContinuation.path
    {source target : UnitVertex} {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {small : UnitMoveSmall source.unit target.unit degree degreeTwo}
    (first : UnitVertex.Prepared source degree degreeTwo)
    (last : UnitVertex.Prepared target degree degreeTwo)
    (edge : Preparation.Prepared source.unit target.unit degree degreeTwo small
      first.frame last.canonical last.frame)
    (roots : Preparation.Prepared.Roots edge last.roots)
    (phase : edge.Phases) (label : Fin degree.value) (moveLeft moveRight : Nat)
    (movePacket : EdgeMoveEndpoints first last edge roots label moveLeft moveRight)
    (denominator : CoherentNamed) (apart : Named.Apart denominator.name) (anchor : CoherentNamed)
    (moveTerminal : {value : AnchoredPoint movePacket.actualBridge.val movePacket.actualInputs 1 InteriorStep.one_inside
        denominator apart anchor //
      value = AnchoredPoint.ofProgram movePacket.lastPoint movePacket.lastProgram denominator apart anchor})
    (targets : List Subdivision.Endpoint) (requested : Rational) (targetStart sourceStart : Nat)
    (rebaseLeft rebaseRight handoffTarget handoffSource : Nat) (tolerance : Rational) (positive : 0 < tolerance)
    (continuation : @RebasePointContinuation.{0} source target degree degreeTwo small first last edge roots phase
      label moveLeft moveRight movePacket denominator apart anchor moveTerminal targets requested targetStart
      sourceStart rebaseLeft rebaseRight handoffTarget handoffSource tolerance positive) :
    @RebasePointPath.{0} source target degree degreeTwo small first last edge roots phase (Fin.cast
      first.frame_degree.symm label)
      rebaseLeft rebaseRight continuation.1 denominator apart anchor requested targetStart sourceStart targets :=
  continuation.2.2.1

end Purelib.Riemann.RootContinuation.CoherentRoot.Chamber.Power.Interior
