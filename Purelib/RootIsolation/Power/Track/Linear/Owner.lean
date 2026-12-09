module

public import Purelib.RootIsolation.Power.Track.Linear
import Purelib.RootIsolation.Owner.Local.Basic
import Purelib.RootIsolation.Track.Linear
import Purelib.Polynomial.Power.Gaussian.Linear
import Purelib.Polynomial.Dense.Gaussian.Basic
import Purelib.Polynomial.Dense.Gaussian.Linear.Translated
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Geometry.Rational.Box.Refinement
import Purelib.Data.Gaussian.Basic

/-! Complete an actual retained degree-one power owner to its original
winding-track type. The original box and clearance survive polynomial
index transport, so prepared roots and transported owners share this worker.
-/

public section

namespace Purelib.RootIsolation.Power.Track

open Purelib
open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Gaussian.Linear
open Purelib.Polynomial.Power.Gaussian
open Purelib.RootIsolation.Owner.Local.Basic (LocalOwner)
open Purelib.RootIsolation.Track.Basic (WindingOneTrack)

/-- Complete the same original linear owner while transporting its exact polynomial index.

The polynomial equality changes no owner value, box or clearance. The
committed linear worker supplies its original total refinement and both
scalar initial-state readbacks.
-/
private def prepareTranslatedOwner (parameter : Canonical) (polynomial : CoefficientPolynomial)
    (same : polynomial = Translated.translatedCoordinate parameter) (owner : LocalOwner polynomial)
    (ambient : Geometry.Rational.Box) (refines : owner.box.Refines ambient) :
    {track : WindingOneTrack polynomial ambient // track.initial.box = owner.box ∧
      track.initial.clearance.bound = owner.clearance.bound} := by
  cases same
  let track := RootIsolation.Track.Linear.ofOwner parameter owner refines
  exact ⟨track, RootIsolation.Track.Linear.ofOwner_initial parameter owner refines⟩

/-- Retain the complete original linear power track of one supplied actual local owner.

The same owner and ambient are consumed as values before refinement
requests. The original track keeps its original box and clearance; no
root, owner or ambient is replaced during the coefficient-index transport.
-/
def prepareDegreeOneOwner (parameter : Canonical) (degree : Nat.Positive.RootDegree) (one : degree.value = 1)
    (owner : LocalOwner (rootPolynomial parameter degree))
    (ambient : Geometry.Rational.Box) (refines : owner.box.Refines ambient) :
    {track : Track parameter degree ambient // track.initial.box = owner.box ∧
      track.initial.clearance.bound = owner.clearance.bound} :=
  prepareTranslatedOwner parameter (rootPolynomial parameter degree)
    (rootPolynomial_eq_translated_of_degree_one parameter degree one) owner ambient refines

end Purelib.RootIsolation.Power.Track
