module

public import Purelib.Curves.Hyperelliptic.Preparation.Path.RootTransport.Leg
public import Purelib.RootIsolation.Track.Projection

/-! # Separating projections of the retained affine root frames

Each projection uses the original specialized fibre's refiner and the
actual separated owner family. Persistent root indices remain unchanged
when the states are refined for the chosen chart.
-/

namespace Purelib.Curves.Hyperelliptic.Preparation.Path.Prepared

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Dense.Bivariate
open Purelib.RootIsolation.Track

variable {family : Basic.DenseBivariate Canonical} {origin direction : Canonical}
  {interval : Interval.Bounds} {data : Prepared family origin direction interval} {bounds : data.RootBounds}
  {budget : RootStepBudget bounds}

/-- Project a retained owner family at its exact original parameter.

The supplied fibre provides the original cached refiner. Each new sample
is a certified refinement in the corresponding retained owner box.
-/
public def RootStepBudget.Family.projection {count : Nat} {parameter : Rational}
    (frame : budget.Family parameter count) (fibre : RootFibre data parameter) :
    Projection.Selection (fun index : Fin count => fibre.track (frame.atIndex index).val) :=
  @Projection.Selection.ofTracks (data.polynomialAt parameter) count
    (fun index => (frame.atIndex index).val.box)
    (fun index => fibre.track (frame.atIndex index).val)
    (fun left right different => Eq.mpr
      (congrArg₂ Box.Separated (fibre.track_initialBox (frame.atIndex left).val)
        (fibre.track_initialBox (frame.atIndex right).val))
      (frame.separated different))

/-- Project the original degree-indexed starting isolation in its retained square. -/
public def RootContinuation.initialProjection (continuation : data.RootContinuation) :
    Projection.Selection continuation.initialIsolation.trackAt :=
  Projection.Selection.ofTracks continuation.initialIsolation.trackAt
    continuation.initialIsolation.trackAt_pairwiseSeparated

/-- Project the exact terminal frame while retaining the original starting indices. -/
public def RootContinuation.terminalProjection (continuation : data.RootContinuation) :
    Projection.Selection (fun index : Fin (data.polynomialAt interval.lower).natDegree =>
      continuation.terminalFibre.track (continuation.terminal.atIndex index).val) :=
  continuation.terminal.projection continuation.terminalFibre

end Purelib.Curves.Hyperelliptic.Preparation.Path.Prepared
