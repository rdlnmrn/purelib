module

public import Purelib.Curves.Superelliptic.Charts.Infinity.Map
import Purelib.RootIsolation.Power.Track.Neighborhood.Coordinates.Progressive
import Purelib.Approximation.Gaussian.Geometric.Apart

/-!
# Affine inputs in the original infinity source

A source input pairs the original inverse cache with the apartness of
that same geometric parameter. Its affine outputs use the original
division and inverse programs.
-/

namespace Purelib.Curves.Superelliptic.Charts.Infinity

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (Equivalent NamedEquivalent)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.RootIsolation.Power.Track.Neighborhood.Coordinates (Progressive)

variable {sheets : Nat}

/-- The exact pair of the original inverse cache and its input's apartness. -/
public abbrev SourceInput (curve : Curve sheets) (sheet : Fin sheets) (input : GeometricApproximation)
    (inside : ∀ index, (curve.infinityInverseCoordinates sheet).box.Contains (input.sample index)) :=
  (curve.infinityInverseCoordinates sheet).Progressive input inside ×
    Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process

namespace SourceInput

/-- Prepare an actual input in the original inverse bank with a uniform positive quadrance floor. -/
public def ofBounds (curve : Curve sheets) (sheet : Fin sheets) (input : GeometricApproximation)
    (inside : ∀ index, (curve.infinityInverseCoordinates sheet).box.Contains (input.sample index))
    (lower : Rational) (positive : 0 < lower) (paid : ∀ index, lower ≤ normSq (input.sample index)) :
    SourceInput curve sheet input inside :=
  ⟨Progressive.ofInput (curve.infinityInverseCoordinates sheet) input inside,
    input.possibleApart lower positive paid⟩

variable {curve : Curve sheets} {sheet : Fin sheets} {input : GeometricApproximation}
  {inside : ∀ index, (curve.infinityInverseCoordinates sheet).box.Contains (input.sample index)}

/-- Read both original affine outputs using the same saved inverse and division preparation. -/
@[expose] public def images (source : SourceInput curve sheet input inside) : CoherentNamed × CoherentNamed :=
  imageOfParameter curve (input.prepared source.2) (input.preparedApart source.2) source.1.value

/-- Equivalent inputs identify both actual affine readings in the same original bank. -/
public def respects (first : SourceInput curve sheet input inside) {other : GeometricApproximation}
    {otherInside : ∀ index, (curve.infinityInverseCoordinates sheet).box.Contains (other.sample index)}
    (second : SourceInput curve sheet other otherInside)
    (same : Equivalent input.toApproximation other.toApproximation) :
    NamedEquivalent first.images.1.name second.images.1.name ×
      NamedEquivalent first.images.2.name second.images.2.name :=
  ⟨progressiveBase_respects curve input other first.2 second.2 same,
    progressiveValue_respects curve sheet input other first.1 second.1 first.2 second.2 same⟩

end SourceInput
end Purelib.Curves.Superelliptic.Charts.Infinity
