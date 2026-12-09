module

public import Purelib.RootIsolation.Power.Track.Value
public import Purelib.RootIsolation.Track.Linear
import Purelib.Polynomial.Power.Gaussian
import Purelib.Polynomial.Power.Gaussian.Linear
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Nat.Positive
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Name.Coherent.Power
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Approximation.Gaussian.Sequence

/-! A degree-one power polynomial retains the same exact linear coefficient
program and the original winding-track type. Its division-safe operational
root program compares to that same radicand through its original power law.
-/

public section

namespace Purelib.RootIsolation.Power.Track

open Purelib
open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Nat.Positive (RootDegree)
open Purelib.Polynomial.Power.Gaussian (rootPolynomial rootPolynomial_eq_translated_of_degree_one)
open Purelib.Polynomial.Dense.Gaussian.Bounds.RootRadius.Box (largeSquareBox)
open Purelib.RootIsolation.Track.Basic (WindingOneTrack)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)

/-- Construct the same original positive-degree power track when its actual degree is one.

The scalar degree readback identifies the original finite coefficient table
with the exact translated coordinate. Equality transport preserves the
original polynomial and coefficient-square indices of the automatic track.
-/
def ofDegreeOne (parameter : Canonical) (degree : RootDegree) (one : degree.value = 1) :
    Track parameter degree (largeSquareBox (rootPolynomial parameter degree)) := by
  have polynomialSame := rootPolynomial_eq_translated_of_degree_one parameter degree one
  exact Eq.mpr (congrArg (fun polynomial => WindingOneTrack polynomial (largeSquareBox polynomial)) polynomialSame)
    (RootIsolation.Track.Linear.ofRoot parameter)

/-- Compare a saved degree-one root with its radicand through the same retained raw power equation.

The original positive-power comparison and scalar degree transport are
unchanged. The actual tail, raw name, root value and supplied raw power
relation remain inputs, without preparing the raw equation a second time.
-/
def root_equivalent_parameter_of_degree_one_of_values {parameter : Canonical} {degree : RootDegree}
    {ambient : Geometry.Rational.Box}
    (nonzero : parameter ≠ 0) (track : Track parameter degree ambient) (one : degree.value = 1)
    (source : Sequence.ApproximationData) (source_eq : source = track.approximation)
    (raw : CoherentNamed) (raw_eq : raw = CoherentNamed.ofApproximation source)
    (value : CoherentNamed) (value_eq : value = root nonzero track)
    (rawPower : NamedEquivalent (Name.Coherent.Power.positivePower raw (degree.value - 1)).name
      (Name.Basic.Named.exact parameter)) :
    NamedEquivalent value.name (Name.Basic.Named.exact parameter) :=
  (root_power_of_values_from_raw nonzero track source source_eq raw raw_eq value value_eq rawPower).transport
    (congrArg (fun count => (Name.Coherent.Power.positivePower value count).name)
      (congrArg (fun count : Nat => count - 1) one)) rfl

/-- Every retained degree-one power track has its actual root program equivalent to its same radicand.

The original positive-power equation reduces only its scalar exponent to
zero additional factors. The operational comparison retains both programs,
request starts and independently later readings; no clock is identified.
-/
def root_equivalent_parameter_of_degree_one {parameter : Canonical} {degree : RootDegree}
    {ambient : Geometry.Rational.Box}
    (nonzero : parameter ≠ 0) (track : Track parameter degree ambient) (one : degree.value = 1) :
    NamedEquivalent (root nonzero track).name (Name.Basic.Named.exact parameter) :=
  (root_power nonzero track).transport
    (congrArg (fun count => (Name.Coherent.Power.positivePower (root nonzero track) count).name)
      (congrArg (fun count : Nat => count - 1) one)) rfl

end Purelib.RootIsolation.Power.Track
