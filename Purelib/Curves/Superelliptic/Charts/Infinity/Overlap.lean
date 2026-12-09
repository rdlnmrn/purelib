module

public import Purelib.Curves.Superelliptic.Charts.Infinity.Map
public import Purelib.Curves.Superelliptic.Sheets.Neighborhoods
import Purelib.RootIsolation.Power.Track.Neighborhood.Coordinates.Progressive
import Purelib.Approximation.Gaussian.Geometric.Equivalence
import Purelib.Approximation.Gaussian.Geometric.Tail
import Purelib.Approximation.Gaussian.Sequence.Name.Equivalence

/-!
# Original infinity and ordinary sheet programs on a shared source

Retained tails of the actual infinity x samples lie in an ordinary sheet's
parameter box, and its y tails lie in that sheet's small inverse source box.
The retained affine curve equation then identifies those same y programs
with the original ordinary inverse caches. Equivalent infinity parameter
refinements preserve the selected original ordinary fibre label.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity

open Purelib
open Purelib.Data
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Polynomial.Approximation.Gaussian.Evaluation

variable {sheets : Nat}

namespace Overlap

/-- The original shared-region tail and inverse caches over two actual supplied affine sample streams.

The ordinary bank is an actual value with its original curve observation
and sheet owner. The dependent tuple retains one common floor, the base-tail
containment, its original Progressive caches and value-tail source containment.
-/
@[expose] def Samples (curve : Curve sheets) (center : Gaussian.Basic.Canonical)
    (nonzero : curve.polynomial.eval center ≠ 0) (sheet : Fin sheets)
    (ordinary : RootIsolation.Power.Track.Neighborhood.Coordinates
      (curve.sheetNeighborhoods center nonzero sheet).2.2)
    (base value : GeometricApproximation) : Type 1 :=
  (floor : Nat) ×
    PSigma fun (inside : ∀ index, ordinary.box.Contains ((base.tail floor).sample index)) =>
      {_cache : ordinary.Progressive (base.tail floor) inside //
        ∀ index, ordinary.inverse.state.box.Contains ((value.tail floor).sample index)}

namespace Samples

variable {curve : Curve sheets} {center : Gaussian.Basic.Canonical}
  {nonzero : curve.polynomial.eval center ≠ 0} {sheet : Fin sheets}
  {ordinary other : RootIsolation.Power.Track.Neighborhood.Coordinates
    (curve.sheetNeighborhoods center nonzero sheet).2.2}
  {base otherBase value otherValue : GeometricApproximation}

/-- Reindex the same retained tail caches along an equality of their actual original ordinary banks. -/
@[expose] def reindex (same : ordinary = other) (baseSame : base = otherBase) (valueSame : value = otherValue)
    (samples : Samples curve center nonzero sheet ordinary base value) :
    Samples curve center nonzero sheet other otherBase otherValue := by
  cases same
  cases baseSame
  cases valueSame
  exact samples

/-- Reindexing the ordinary owner preserves the retained numerical floor. -/
theorem reindex_floor (same : ordinary = other) (baseSame : base = otherBase)
    (valueSame : value = otherValue)
    (samples : Samples curve center nonzero sheet ordinary base value) :
    (samples.reindex same baseSame valueSame).1 = samples.1 := by
  cases same
  cases baseSame
  cases valueSame
  rfl

/-- A power equation for the same retained y tail identifies its original ordinary Progressive output. -/
def equivalent (base value : GeometricApproximation)
    (samples : Samples curve center nonzero sheet ordinary base value)
    (equation : NamedEquivalent
      (Name.Coherent.Power.positivePower
        (CoherentNamed.ofApproximation (value.tail samples.1).toApproximation) (sheets - 1)).name
      (Horner.polynomialEval curve.polynomial
        (CoherentNamed.ofApproximation (base.tail samples.1).toApproximation)).name) :
    NamedEquivalent (CoherentNamed.ofApproximation (value.tail samples.1).toApproximation).name
      samples.2.2.val.value.name :=
  RootIsolation.Power.Track.Neighborhood.Coordinates.Progressive.equivalent_of_power_equation
    samples.2.2.val (value.tail samples.1) samples.2.2.property equation

/-- Actual affine comparisons and the same supplied tail-equation operation identify the retained ordinary output.

Both supplied affine names and both actual streams are kept. Their original
tail comparisons feed the same power/Horner transports. The continuation
retains the actual affine comparison beside the ordinary comparison, so both
are prepared before the final transitive comparison is requested.
-/
def equivalent_of_values_with (base value : GeometricApproximation)
    (samples : Samples curve center nonzero sheet ordinary base value)
    (baseName valueName : CoherentNamed)
    (baseEquivalent : NamedEquivalent baseName.name base.toApproximation.toNamed)
    (valueEquivalent : NamedEquivalent valueName.name value.toApproximation.toNamed)
    (equation : NamedEquivalent (Power.positivePower valueName (sheets - 1)).name
      (Horner.polynomialEval curve.polynomial baseName).name)
    (finish : (tailEquation : NamedEquivalent
      (Name.Coherent.Power.positivePower
        (CoherentNamed.ofApproximation (value.tail samples.1).toApproximation) (sheets - 1)).name
      (Horner.polynomialEval curve.polynomial
        (CoherentNamed.ofApproximation (base.tail samples.1).toApproximation)).name) →
      (actualValue : NamedEquivalent valueName.name
        (CoherentNamed.ofApproximation (value.tail samples.1).toApproximation).name) →
      NamedEquivalent valueName.name
        (CoherentNamed.ofApproximation (value.tail samples.1).toApproximation).name ×
      NamedEquivalent (CoherentNamed.ofApproximation (value.tail samples.1).toApproximation).name
        samples.2.2.val.value.name) :
    NamedEquivalent valueName.name samples.2.2.val.value.name := by
  have actualValue := valueEquivalent.trans (Sequence.Name.Equivalence.approximationEquivalent_toNamed
    (value.tail_equivalent samples.1))
  have actualBase := baseEquivalent.trans (Sequence.Name.Equivalence.approximationEquivalent_toNamed
    (base.tail_equivalent samples.1))
  have samplePower := (Power.positivePower_respects
    (CoherentNamed.ofApproximation (value.tail samples.1).toApproximation) valueName
    actualValue.symm (sheets - 1)).trans
      (equation.trans (Horner.horner_respects baseName
        (CoherentNamed.ofApproximation (base.tail samples.1).toApproximation)
        (CoherentNamed.Coherence.exact 0) (CoherentNamed.Coherence.exact 0)
        actualBase (NamedEquivalent.refl _) curve.polynomial.coeffs))
  let comparisons := finish samplePower actualValue
  exact comparisons.1.trans comparisons.2

/-- The affine equation and two actual sample comparisons identify the retained ordinary output.

Both supplied affine names and both actual streams are kept. Their original
tail comparisons feed the same power/Horner transports, and the original
small-source uniqueness law reads the saved ordinary Progressive cache.
-/
def equivalent_of_values (base value : GeometricApproximation)
    (samples : Samples curve center nonzero sheet ordinary base value)
    (baseName valueName : CoherentNamed)
    (baseEquivalent : NamedEquivalent baseName.name base.toApproximation.toNamed)
    (valueEquivalent : NamedEquivalent valueName.name value.toApproximation.toNamed)
    (equation : NamedEquivalent (Power.positivePower valueName (sheets - 1)).name
      (Horner.polynomialEval curve.polynomial baseName).name) :
    NamedEquivalent valueName.name samples.2.2.val.value.name :=
  equivalent_of_values_with base value samples baseName valueName baseEquivalent valueEquivalent equation
    (fun tailEquation actualValue => ⟨actualValue, equivalent base value samples tailEquation⟩)

end Samples

end Overlap

/-- Original ordinary inverse caches for an infinity program contained in their actual parameter and source regions.

The original curve, infinity source, parameter, unit caches and preparation
remain indices. The dependent pair retains one sampling floor, the ordinary
parameter containment, its original inverse caches and affine y containment.
It introduces no replacement root or copied sheet owner.
-/
@[expose] def Overlap (curve : Curve sheets) (sheet : Fin sheets) (input : GeometricApproximation)
    (inside : ∀ index, (curve.infinityInverseCoordinates sheet).box.Contains (input.sample index))
    (coordinate : (curve.infinityInverseCoordinates sheet).Progressive input inside)
    (apart : Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process)
    (center : Gaussian.Basic.Canonical) (nonzero : curve.polynomial.eval center ≠ 0) (ordinarySheet : Fin sheets) :
    Type 1 :=
  Overlap.Samples curve center nonzero ordinarySheet (curve.sheetInverseCoordinates center nonzero ordinarySheet)
    (progressiveBaseSamples curve input apart) (progressiveValueSamples curve sheet input inside coordinate apart)

namespace Overlap

/-- Construct the original ordinary inverse cache family from the two actual shared-region containments.

The ordinary source is the original curve fibre owner at the retained
observation and label. Its progressive cache consumes the retained infinity
x tail; the y tail consumes that same floor and original infinity caches.
-/
@[expose] def ofContainment (curve : Curve sheets) (sheet : Fin sheets) (input : GeometricApproximation)
    (inside : ∀ index, (curve.infinityInverseCoordinates sheet).box.Contains (input.sample index))
    (coordinate : (curve.infinityInverseCoordinates sheet).Progressive input inside)
    (apart : Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process)
    (center : Gaussian.Basic.Canonical) (nonzero : curve.polynomial.eval center ≠ 0) (ordinarySheet : Fin sheets)
    (floor : Nat)
    (baseInside : ∀ index, (curve.sheetInverseCoordinates center nonzero ordinarySheet).box.Contains
      (((progressiveBaseSamples curve input apart).tail floor).sample index))
    (valueInside : ∀ index, (curve.sheetInverseCoordinates center nonzero ordinarySheet).inverse.state.box.Contains
      (((progressiveValueSamples curve sheet input inside coordinate apart).tail floor).sample index)) :
    Overlap curve sheet input inside coordinate apart center nonzero ordinarySheet :=
  ⟨floor, baseInside, curve.sheetProgressiveCoordinates center nonzero ordinarySheet
    ((progressiveBaseSamples curve input apart).tail floor) baseInside, valueInside⟩

variable {curve : Curve sheets} {sheet : Fin sheets} {input : GeometricApproximation}
  {inside : ∀ index, (curve.infinityInverseCoordinates sheet).box.Contains (input.sample index)}
  {coordinate : (curve.infinityInverseCoordinates sheet).Progressive input inside}
  {apart : Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process}
  {center : Gaussian.Basic.Canonical} {nonzero : curve.polynomial.eval center ≠ 0} {ordinarySheet : Fin sheets}

/-- The retained floor used by both original affine sample tails and the ordinary inverse cache. -/
@[expose] def floor (overlap : Overlap curve sheet input inside coordinate apart center nonzero ordinarySheet) : Nat :=
  overlap.1

/-- The original affine x sample stream with indices clamped to the retained overlap floor. -/
@[expose] def baseSamples (overlap : Overlap curve sheet input inside coordinate apart center nonzero ordinarySheet) :
    GeometricApproximation := (progressiveBaseSamples curve input apart).tail overlap.floor

/-- The same original affine y sample stream with indices clamped to the retained overlap floor. -/
@[expose] def valueSamples (overlap : Overlap curve sheet input inside coordinate apart center nonzero ordinarySheet) :
    GeometricApproximation := (progressiveValueSamples curve sheet input inside coordinate apart).tail overlap.floor

/-- Project the complete original ordinary inverse cache family on the retained actual infinity x samples. -/
@[expose] def ordinaryCoordinate
    (overlap : Overlap curve sheet input inside coordinate apart center nonzero ordinarySheet) :
    (curve.sheetInverseCoordinates center nonzero ordinarySheet).Progressive
      overlap.baseSamples overlap.2.1 := overlap.2.2.1

/-- The original affine x program agrees with the exact retained x tail consumed by its ordinary inverse cache. -/
def base_equivalent (overlap : Overlap curve sheet input inside coordinate apart center nonzero ordinarySheet) :
    NamedEquivalent (progressiveBase curve input apart).name overlap.baseSamples.toApproximation.toNamed :=
  (progressiveBase_equivalent curve input apart).trans
    (Sequence.Name.Equivalence.approximationEquivalent_toNamed
      ((progressiveBaseSamples curve input apart).tail_equivalent overlap.floor))

/-- The actual infinity affine y program agrees with the same retained ordinary sheet's original inverse caches.

Both coordinate programs satisfy the original affine curve equation at the
same actual x stream. The infinity y samples remain in the ordinary owner's
paid small source box, whose retained derivative margin identifies the two
programs without selecting a new root.
-/
def equivalent (overlap : Overlap curve sheet input inside coordinate apart center nonzero ordinarySheet) :
    NamedEquivalent (progressiveValue curve sheet input inside coordinate apart).name
      overlap.ordinaryCoordinate.value.name :=
  Samples.equivalent_of_values (progressiveBaseSamples curve input apart)
    (progressiveValueSamples curve sheet input inside coordinate apart) overlap
    (progressiveBase curve input apart) (progressiveValue curve sheet input inside coordinate apart)
    (progressiveBase_equivalent curve input apart)
    (progressiveValue_equivalent curve sheet input inside coordinate apart)
    (progressiveEquation curve sheet input inside coordinate apart)

/-- The actual infinity affine y samples and retained ordinary inverse samples are operationally equivalent. -/
def sample_equivalent (overlap : Overlap curve sheet input inside coordinate apart center nonzero ordinarySheet) :
    Equivalent (progressiveValueSamples curve sheet input inside coordinate apart).toApproximation
      overlap.ordinaryCoordinate.geometric.toApproximation :=
  GeometricApproximation.equivalent_of_named
    (progressiveValueSamples curve sheet input inside coordinate apart) overlap.ordinaryCoordinate.geometric
    ((progressiveValue_equivalent curve sheet input inside coordinate apart).symm.trans overlap.equivalent)

/-- Equivalent infinity refinements on shared ordinary regions retain the same original ordinary fibre label.

Each refinement keeps its own infinity and ordinary cache families and
parameter preparation. Their actual affine y programs agree operationally;
the two overlap comparisons identify the ordinary readings, whose original
separated owner boxes force the labels at the same observation to agree.
-/
theorem ordinarySheet_eq {first second : GeometricApproximation}
    {firstInside : ∀ index, (curve.infinityInverseCoordinates sheet).box.Contains (first.sample index)}
    {secondInside : ∀ index, (curve.infinityInverseCoordinates sheet).box.Contains (second.sample index)}
    {firstCoordinate : (curve.infinityInverseCoordinates sheet).Progressive first firstInside}
    {secondCoordinate : (curve.infinityInverseCoordinates sheet).Progressive second secondInside}
    {firstApart : Process.Apart.Possible.PossibleApart
      (CoherentNamed.ofApproximation first.toApproximation).name.process}
    {secondApart : Process.Apart.Possible.PossibleApart
      (CoherentNamed.ofApproximation second.toApproximation).name.process}
    {firstSheet secondSheet : Fin sheets}
    (firstOverlap : Overlap curve sheet first firstInside firstCoordinate firstApart center nonzero firstSheet)
    (secondOverlap : Overlap curve sheet second secondInside secondCoordinate secondApart center nonzero secondSheet)
    (parameters : Equivalent first.toApproximation second.toApproximation) : firstSheet = secondSheet :=
  curve.sheetProgressiveCoordinates_index_eq center nonzero firstSheet secondSheet
    firstOverlap.baseSamples secondOverlap.baseSamples
    firstOverlap.2.1 secondOverlap.2.1 firstOverlap.ordinaryCoordinate secondOverlap.ordinaryCoordinate
    (firstOverlap.equivalent.symm.trans
      ((progressiveValue_respects curve sheet first second firstCoordinate secondCoordinate
        firstApart secondApart parameters).trans secondOverlap.equivalent))

end Overlap

end Purelib.Curves.Superelliptic.Charts.Infinity
