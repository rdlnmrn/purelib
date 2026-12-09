module

public import Purelib.Riemann.RootContinuation.PowerSubdivision.StationaryNames.Paths
import Purelib.Riemann.RootContinuation.PowerSubdivision.StationaryNames

/-! # The incoming program name on one retained stationary path -/

namespace Purelib.Riemann.RootContinuation.CoherentRoot.Chamber.Power.Interior.AnchoredPointPath

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.RootIsolation.Owner.Bridge.Basic (OwnerBridge)
open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)

variable {left right : GaussianPolynomial} {bridge : OwnerBridge left right}
  {inputs : InteriorStep.Inputs bridge}
  {initial : InteriorStep.Cached bridge inputs 0 InteriorStep.zero_inside}
  {initialProgram : InteriorStep.Cached.Program initial}
  {terminal : InteriorStep.Cached bridge inputs 1 InteriorStep.one_inside}
  {terminalProgram : InteriorStep.Cached.Program terminal}
  {denominator : CoherentNamed} {apart : Named.Apart denominator.name} {anchor : CoherentNamed}
  {requested : Rational} {targetStart sourceStart : Nat}
  {targets : List Subdivision.Endpoint}

variable (path : AnchoredPointPath bridge inputs initial initialProgram terminal terminalProgram denominator apart
    anchor requested targetStart sourceStart targets)

/-- The name of a retained stationary path's last product compared to the incoming product. -/
@[expose] public def ReverseIncomingName (incoming : CoherentNamed) :=
  NamedEquivalent path.endPoint.val.2.2.2.2.val.name incoming.name

/-- Read the original stationary terminal name through an existing incoming payment.

Both the source of the retained path and the earlier product are the
existing handoff's endpoints. Its original stages and tolerance are kept.
-/
public def reverseIncomingHandoff
    {incoming : CoherentNamed} {handoffTarget handoffSource : Nat}
    {tolerance : Rational} {positive : 0 < tolerance}
    (paid : AnchoredProductPayment incoming path.startPoint.val.2.2.2.2.val
      handoffTarget handoffSource tolerance positive)
    (names : path.ReverseName) :
    path.ReverseIncomingName incoming :=
  names.trans paid.namedEquivalent

end Purelib.Riemann.RootContinuation.CoherentRoot.Chamber.Power.Interior.AnchoredPointPath
