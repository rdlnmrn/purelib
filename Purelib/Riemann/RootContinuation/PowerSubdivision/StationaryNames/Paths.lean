module

import Purelib.Riemann.RootContinuation.PowerSubdivision.StationaryNames.Handoff
import Purelib.Riemann.RootContinuation.PowerTraversal.Initial
public import Purelib.Riemann.RootContinuation.PowerSubdivision.Terminal

/-! # Reverse name through the original two stationary paths and their saved handoffs -/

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

/-- A stationary path compares the carried products of its cached first and final programs. -/
@[expose] public def ReverseName :=
  NamedEquivalent path.endPoint.val.2.2.2.2.val.name path.startPoint.val.2.2.2.2.val.name

/-- Compare the actual endpoint products on the same saved stationary point word.

The comparator receives the original endpoint programs from the supplied
path. It does not prepare either endpoint or request a new payment.
-/
public def compareEndpoints
    (compare : ∀ (source : EndpointPoint bridge inputs denominator apart anchor Subdivision.Endpoint.first)
      (target : EndpointPoint bridge inputs denominator apart anchor Subdivision.Endpoint.last),
      NamedEquivalent target.2.2.2.2.val.name source.2.2.2.2.val.name) :
    path.ReverseName :=
  compare (initialPoint bridge inputs initial initialProgram terminal terminalProgram denominator apart anchor
    requested targetStart sourceStart targets path).val
    (terminalPoint bridge inputs initial initialProgram terminal terminalProgram denominator apart anchor
      requested targetStart sourceStart targets path).val

/-- Read the actual final stationary name through both original paths and saved handoffs.

The two phase comparisons belong to the complete supplied paths. The
handoffs use those same endpoint products as indices and retain their
independent requests and observation starts.
-/
public def reverseStationaryHandoffs
    {robustLeft robustRight : GaussianPolynomial} {robustBridge : OwnerBridge robustLeft robustRight}
    {robustInputs : InteriorStep.Inputs robustBridge}
    {robustInitial : InteriorStep.Cached robustBridge robustInputs 0 InteriorStep.zero_inside}
    {robustInitialProgram : InteriorStep.Cached.Program robustInitial}
    {robustTerminal : InteriorStep.Cached robustBridge robustInputs 1 InteriorStep.one_inside}
    {robustTerminalProgram : InteriorStep.Cached.Program robustTerminal}
    {robustRequested : Rational} {robustTargetStart robustSourceStart : Nat}
    {robustTargets : List Subdivision.Endpoint}
    (robust : AnchoredPointPath robustBridge robustInputs robustInitial robustInitialProgram robustTerminal
      robustTerminalProgram denominator apart anchor robustRequested robustTargetStart robustSourceStart robustTargets)
    (rebaseNames : path.ReverseName) (robustNames : robust.ReverseName)
    {moveEnd : CoherentNamed} {moveHandoffTarget moveHandoffSource robustHandoffTarget robustHandoffSource : Nat}
    {moveTolerance robustTolerance : Rational}
    {movePositive : 0 < moveTolerance} {robustPositive : 0 < robustTolerance}
    (moveRebase : AnchoredProductPayment moveEnd path.startPoint.val.2.2.2.2.val
      moveHandoffTarget moveHandoffSource moveTolerance movePositive)
    (rebaseRobust : AnchoredProductPayment path.endPoint.val.2.2.2.2.val robust.startPoint.val.2.2.2.2.val
      robustHandoffTarget robustHandoffSource robustTolerance robustPositive) :
    NamedEquivalent robust.endPoint.val.2.2.2.2.val.name moveEnd.name :=
  moveRebase.reverseStationaryNames rebaseRobust rebaseNames robustNames

end Purelib.Riemann.RootContinuation.CoherentRoot.Chamber.Power.Interior.AnchoredPointPath
