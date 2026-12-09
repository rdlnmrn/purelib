module

public import Purelib.RootIsolation.Power.Track.Neighborhood.Coordinates.Progressive
import Purelib.RootIsolation.Power.Isolation
import Purelib.RootIsolation.Power.Track.Continuation
import Purelib.RootIsolation.Track.Comparison.Refinement
import Purelib.RootIsolation.Track.Inverse.CoordinateSamples
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Polynomial.Clearance.Box.Line.Elimination.Provider

/-!
# Exact parameter comparison of retained inverse banks

Two inverse banks over the same original winding box can have distinct
ambient and small inverse boxes. At a common exact parameter the finite
Rouché transport of the original winding box compares both already
retained target tracks.
-/

namespace Purelib.RootIsolation.Power.Track.Neighborhood.Coordinates.Progressive

open Purelib.Data
open Purelib.RootIsolation
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Geometry.Rational (Box)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Riemann.Readings.PreparedObservationNeighborhoods (ObservationNeighborhood)
open Purelib.Riemann.RootContinuation

variable {polynomial : CoefficientPolynomial} {degree : Nat.Positive.RootDegree}
  {count otherCount : Nat} {site : ObservationNeighborhood polynomial count}
  {otherSite : ObservationNeighborhood polynomial otherCount}
  {ambient otherAmbient : Box}
  {track : Power.Track (polynomial.eval site.center) degree ambient}
  {otherTrack : Power.Track (polynomial.eval otherSite.center) degree otherAmbient}
  {neighborhood : Neighborhood polynomial degree site track}
  {otherNeighborhood : Neighborhood polynomial degree otherSite otherTrack}

/-- Read the actual index-zero inverse cache at the exact supplied parameter. -/
private def exactCoordinate (coordinates : Coordinates neighborhood) (point : Canonical)
    (inside : coordinates.box.Contains point)
    (samples : Progressive coordinates (GeometricApproximation.exact point) (fun _ => inside)) :
    coordinates.Coordinate point inside := by
  have target := (coordinates.parameterDelta_sample (GeometricApproximation.exact point) 0).trans
    (congrArg (fun value => polynomial.eval value - polynomial.eval site.center)
      (GeometricApproximation.exact_sample point 0))
  exact ((samples 0).transport (otherInside := coordinates.target_inside inside) target).1

/-- Compare two original point coordinates through their shared transported winding owner.

The first retained neighborhood pays transport of its initial winding
state. Both actual coordinate tracks refine the intervening target owner
through their own retained small inverse boxes.
-/
private def point_equivalent (coordinates : Coordinates neighborhood)
    (otherCoordinates : Coordinates otherNeighborhood) (point : Canonical)
    (inside : coordinates.box.Contains point) (otherInside : otherCoordinates.box.Contains point)
    (first : coordinates.Coordinate point inside) (second : otherCoordinates.Coordinate point otherInside)
    (sameBox : track.initial.box = otherTrack.initial.box) :
    NamedEquivalent first.value.name second.value.name := by
  let input := Power.Isolation.isolationInput (coordinates.parameter_nonzero inside) degree
    neighborhood.degreeAtLeastTwo
  let elimination := input.elimination
  let clearances := Polynomial.Clearance.Box.Line.Elimination.Provider.AxisClearances.canonical elimination
  have movement := neighborhood.movement_small (coordinates.refines_original.contains inside)
  let common := Continuation.transportedTrack input elimination track.initial movement
  let firstTrack := coordinates.powerTrack point inside first
  let secondTrack := otherCoordinates.powerTrack point otherInside second
  have commonBox : common.initial.box = track.initial.box :=
    Continuation.transportedTrack_initial_box input elimination track.initial movement
  have firstBox : firstTrack.initial.box = coordinates.inverse.state.box :=
    coordinates.powerTrack_initial_eq point inside first
  have secondBox : secondTrack.initial.box = otherCoordinates.inverse.state.box :=
    otherCoordinates.powerTrack_initial_eq point otherInside second
  have firstRefines : firstTrack.initial.box.Refines common.initial.box := by
    rewrite [firstBox, commonBox]
    exact coordinates.inverse.refinesInitial
  have secondRefines : secondTrack.initial.box.Refines common.initial.box := by
    rewrite [secondBox, commonBox, sameBox]
    exact otherCoordinates.inverse.refinesInitial
  let firstCompared := RootIsolation.Track.Comparison.namedEquivalent_of_initial_refines
    input elimination clearances common firstTrack firstRefines
  let secondCompared := RootIsolation.Track.Comparison.namedEquivalent_of_initial_refines
    input elimination clearances common secondTrack secondRefines
  exact (firstCompared.symm.trans secondCompared).transport
    (congrArg CoherentNamed.name (coordinates.powerTrack_named point inside first))
    (congrArg CoherentNamed.name (otherCoordinates.powerTrack_named point otherInside second))

/-- The two retained inverse programs agree at an exact parameter in both coordinate boxes.

The shared initial box identifies the winding owner used by the finite
comparison. Both original parameter and inverse banks remain supplied as
values. The comparison reads an exact-target coordinate from each existing
sample family and transports the result back to those same programs.
-/
public def exact_equivalent_of_shared_source_box (coordinates : Coordinates neighborhood)
    (otherCoordinates : Coordinates otherNeighborhood) (point : Canonical)
    (inside : coordinates.box.Contains point) (otherInside : otherCoordinates.box.Contains point)
    (first : Progressive coordinates (GeometricApproximation.exact point) (fun _ => inside))
    (second : Progressive otherCoordinates (GeometricApproximation.exact point) (fun _ => otherInside))
    (sameBox : track.initial.box = otherTrack.initial.box) :
    NamedEquivalent first.value.name second.value.name :=
  let firstPoint := exactCoordinate coordinates point inside first
  let secondPoint := exactCoordinate otherCoordinates point otherInside second
  (exact_equivalent point inside first firstPoint).trans
    ((point_equivalent coordinates otherCoordinates point inside otherInside firstPoint secondPoint sameBox).trans
      (exact_equivalent point otherInside second secondPoint).symm)

end Purelib.RootIsolation.Power.Track.Neighborhood.Coordinates.Progressive
