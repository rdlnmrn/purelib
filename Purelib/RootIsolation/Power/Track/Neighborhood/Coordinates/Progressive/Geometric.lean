module

public import Purelib.RootIsolation.Power.Track.Neighborhood.Coordinates.Progressive
import Purelib.RootIsolation.Track.Inverse.CoordinateSamples.Geometric
import Purelib.RootIsolation.Power.Track.Value
import Purelib.RootIsolation.Power.Track.Neighborhood
import Purelib.RootIsolation.Power.Track.Neighborhood.Coordinates
import Purelib.Polynomial.Dense.Gaussian.Basic
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Data.Nat.Positive
import Purelib.Riemann.Readings.PreparedObservationNeighborhoods
import Purelib.Approximation.Gaussian.Geometric

/-!
# Geometric outputs from original prepared progressive samples

The retained input preparation already owns the source polynomial,
derivative separation, displaced input and complete sample family. Their
same actual values feed the original inverse output materializer.
-/

public section

namespace Purelib.RootIsolation.Power.Track.Neighborhood.Coordinates.Progressive.InputPreparation

open Purelib
open Purelib.Data
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Geometry.Rational (Box)
open Purelib.Riemann.Readings.PreparedObservationNeighborhoods (ObservationNeighborhood)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.RootIsolation.Track.Inverse.Neighborhood (CoordinateSamples)

variable {polynomial : CoefficientPolynomial} {degree : Nat.Positive.RootDegree} {count : Nat}
  {site : ObservationNeighborhood polynomial count} {ambient : Box}
  {track : RootIsolation.Power.Track (polynomial.eval site.center) degree ambient}
  {neighborhood : Neighborhood polynomial degree site track}

/-- Materialize the same progressive samples from their saved original numerical parents.

The coordinate bank and input are actual value arguments. The saved source
polynomial, separation and displaced input are forwarded with their exact
identities. The preparation's stored sample family is passed as a value.
-/
def geometric (actualCoordinates : Coordinates neighborhood) (actualInput : GeometricApproximation)
    {actualInside : ∀ index, actualCoordinates.box.Contains (actualInput.sample index)}
    (preparation : InputPreparation actualCoordinates actualInput actualInside) : GeometricApproximation :=
  CoordinateSamples.geometricOfValues preparation.sourcePolynomial.val preparation.sourcePolynomial.property
    ambient preparation.sourceSeparation.val preparation.sourceSeparation.property actualCoordinates.inverse
    preparation.parameterDelta.val preparation.parameterDelta.property preparation.2.2.2.2

/-- Prepared materialization preserves the complete original progressive geometric program. -/
theorem geometric_eq (actualCoordinates : Coordinates neighborhood) (actualInput : GeometricApproximation)
    {actualInside : ∀ index, actualCoordinates.box.Contains (actualInput.sample index)}
    (preparation : InputPreparation actualCoordinates actualInput actualInside) :
    geometric actualCoordinates actualInput preparation = preparation.samples.geometric :=
  CoordinateSamples.geometricOfValues_eq preparation.sourcePolynomial.val preparation.sourcePolynomial.property
    ambient preparation.sourceSeparation.val preparation.sourceSeparation.property actualCoordinates.inverse
    preparation.parameterDelta.val preparation.parameterDelta.property preparation.samples

end Purelib.RootIsolation.Power.Track.Neighborhood.Coordinates.Progressive.InputPreparation
