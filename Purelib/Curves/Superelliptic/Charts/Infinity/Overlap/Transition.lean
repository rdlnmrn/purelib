module

public import Purelib.Curves.Superelliptic.Charts.Infinity.Overlap.Neighborhood
public import Purelib.Curves.Superelliptic.Charts.Infinity.Jet
public import Purelib.LinearAlgebra.Gaussian.Multiplication
import Purelib.Curves.Superelliptic.Charts.Infinity.Injectivity
import Purelib.RootIsolation.Power.Track.Neighborhood.Coordinates.Progressive
import Purelib.Polynomial.Approximation.Gaussian.Evaluation.Horner

/-!
# Injective oriented ordinary transitions of original infinity charts

Two infinity programs in the same original ordinary sheet are identified
by their affine x programs. The retained ordinary inverse caches first
identify their y programs, then the original coprime power certificate
identifies both original parameters. The actual x-jet's Gaussian slope
gives a rational planar matrix with positive signed determinant.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.Overlap

open Purelib
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Polynomial.Approximation.Gaussian.Evaluation

variable {sheets : Nat}

/-- Equal affine x programs in the same original ordinary sheet identify the original coprime infinity parameters.

Each infinity program retains its own unit caches and parameter preparation.
Both ordinary cache families keep the same original observation and sheet
owner. Their polynomial-input comparison identifies the actual y programs,
and the original coprime infinity map then recovers parameter equivalence.
-/
def parameters_equivalent_of_base (curve : CoprimeCurve sheets) (sheet : Fin sheets)
    (first second : GeometricApproximation)
    {firstInside : ∀ index, (curve.toCurve.infinityInverseCoordinates sheet).box.Contains (first.sample index)}
    {secondInside : ∀ index, (curve.toCurve.infinityInverseCoordinates sheet).box.Contains (second.sample index)}
    {firstCoordinate : (curve.toCurve.infinityInverseCoordinates sheet).Progressive first firstInside}
    {secondCoordinate : (curve.toCurve.infinityInverseCoordinates sheet).Progressive second secondInside}
    {firstApart : Process.Apart.Possible.PossibleApart
      (CoherentNamed.ofApproximation first.toApproximation).name.process}
    {secondApart : Process.Apart.Possible.PossibleApart
      (CoherentNamed.ofApproximation second.toApproximation).name.process}
    {center : Data.Gaussian.Basic.Canonical} {nonzero : curve.polynomial.eval center ≠ 0} {ordinarySheet : Fin sheets}
    (firstOverlap : Overlap curve.toCurve sheet first firstInside firstCoordinate firstApart
      center nonzero ordinarySheet)
    (secondOverlap : Overlap curve.toCurve sheet second secondInside secondCoordinate secondApart
      center nonzero ordinarySheet)
    (bases : NamedEquivalent (Infinity.progressiveBase curve.toCurve first firstApart).name
      (Infinity.progressiveBase curve.toCurve second secondApart).name) :
    Equivalent first.toApproximation second.toApproximation := by
  have retainedBases := firstOverlap.base_equivalent.symm.trans (bases.trans secondOverlap.base_equivalent)
  have polynomialValues := Horner.horner_respects
    (CoherentNamed.ofApproximation firstOverlap.baseSamples.toApproximation)
    (CoherentNamed.ofApproximation secondOverlap.baseSamples.toApproximation)
    (CoherentNamed.Coherence.exact 0) (CoherentNamed.Coherence.exact 0)
    retainedBases (NamedEquivalent.refl _) curve.polynomial.coeffs
  have ordinaryValues := RootIsolation.Power.Track.Neighborhood.Coordinates.Progressive.equivalent_of_parameter_values
    firstOverlap.ordinaryCoordinate secondOverlap.ordinaryCoordinate polynomialValues
  have values := firstOverlap.equivalent.trans (ordinaryValues.trans secondOverlap.equivalent.symm)
  exact Infinity.parameters_equivalent_of_affine curve.toCurve sheet first second firstCoordinate secondCoordinate
    firstApart secondApart bases values

namespace Neighborhood

/-- Equal ordinary base programs of two prepared streams in the same coprime overlap region identify their parameters.

Both prepared values come from the same original point's ordinary owner.
Their independent floors, unit caches and parameter preparations remain
attached to the actual input programs throughout the comparison.
-/
def parameters_equivalent_of_base (curve : CoprimeCurve sheets) (sheet : Fin sheets)
    {point : Data.Gaussian.Basic.Canonical}
    {pointInside : (curve.toCurve.infinityInverseCoordinates sheet).box.Contains point} {nonzero : point ≠ 0}
    {anchor : AtPoint curve.toCurve sheet point pointInside nonzero}
    (neighborhood : Neighborhood anchor) (first second : GeometricApproximation)
    {firstInside : ∀ index, neighborhood.box.Contains (first.sample index)}
    {secondInside : ∀ index, neighborhood.box.Contains (second.sample index)}
    (firstPrepared : Prepared anchor first (fun index => neighborhood.refines_source.contains (firstInside index)))
    (secondPrepared : Prepared anchor second (fun index => neighborhood.refines_source.contains (secondInside index)))
    (bases : NamedEquivalent (Infinity.progressiveBase curve.toCurve first firstPrepared.apart).name
      (Infinity.progressiveBase curve.toCurve second secondPrepared.apart).name) :
    Equivalent first.toApproximation second.toApproximation :=
  Overlap.parameters_equivalent_of_base curve sheet first second firstPrepared.overlap secondPrepared.overlap bases

end Neighborhood

end Purelib.Curves.Superelliptic.Charts.Infinity.Overlap

namespace Purelib.Curves.Superelliptic.Charts.Infinity.Jet

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.LinearAlgebra

variable {sheets : Nat} {curve : Curve sheets} {sheet : Fin sheets}
  {firstPoint secondPoint : Data.Gaussian.Basic.Canonical}
  {firstInside : (curve.infinityInverseCoordinates sheet).box.Contains firstPoint}
  {secondInside : (curve.infinityInverseCoordinates sheet).box.Contains secondPoint}
  {first : (curve.infinityInverseCoordinates sheet).Coordinate firstPoint firstInside}
  {second : (curve.infinityInverseCoordinates sheet).Coordinate secondPoint secondInside}

/-- The rational planar matrix of the actual retained affine x-jet slope at its displayed stage. -/
@[expose] def baseTrace_matrix (jet : Jet curve sheet firstPoint secondPoint firstInside secondInside first second)
    (firstNonzero : firstPoint ≠ 0) (secondNonzero : secondPoint ≠ 0) (index : Nat) :
    Coordinates2.Matrix Fraction.Rational :=
  LinearAlgebra.Gaussian.multiplicationMatrix ((jet.baseTrace firstNonzero secondNonzero).certificate index).slope

/-- The actual x-transition matrix's signed determinant is the same retained jet slope's quadrance. -/
theorem baseTrace_matrix_determinant
    (jet : Jet curve sheet firstPoint secondPoint firstInside secondInside first second)
    (firstNonzero : firstPoint ≠ 0) (secondNonzero : secondPoint ≠ 0) (index : Nat) :
    Coordinates2.Matrix.determinant (jet.baseTrace_matrix firstNonzero secondNonzero index) =
      Data.Gaussian.Norm.Basic.normSq ((jet.baseTrace firstNonzero secondNonzero).certificate index).slope :=
  LinearAlgebra.Gaussian.multiplicationMatrix_determinant _

/-- Every actual punctured ordinary x-transition jet has a strictly positive signed planar determinant. -/
theorem baseTrace_matrix_determinant_positive
    (jet : Jet curve sheet firstPoint secondPoint firstInside secondInside first second)
    (firstNonzero : firstPoint ≠ 0) (secondNonzero : secondPoint ≠ 0) (index : Nat) :
    0 < Coordinates2.Matrix.determinant (jet.baseTrace_matrix firstNonzero secondNonzero index) :=
  LinearAlgebra.Gaussian.multiplicationMatrix_determinant_positive _
    (jet.baseTrace_slope_nonzero firstNonzero secondNonzero index)

/-- The actual x-transition jet preserves positive signed area of the two original ordered tangent directions.

The retained nonzero Gaussian slope acts on both directions through the
same multiplication operation. Its exact quadrance is the positive area
factor; neither tangent direction nor its order is replaced.
-/
theorem baseTrace_orientedPairing_positive
    (jet : Jet curve sheet firstPoint secondPoint firstInside secondInside first second)
    (firstNonzero : firstPoint ≠ 0) (secondNonzero : secondPoint ≠ 0) (index : Nat)
    (firstDirection secondDirection : Data.Gaussian.Basic.Canonical)
    (positive : 0 < firstDirection.re * secondDirection.im - secondDirection.re * firstDirection.im) :
    let slope := ((jet.baseTrace firstNonzero secondNonzero).certificate index).slope
    0 < (slope * firstDirection).re * (slope * secondDirection).im -
      (slope * secondDirection).re * (slope * firstDirection).im :=
  LinearAlgebra.Gaussian.orientedPairing_mul_positive _ firstDirection secondDirection
    (jet.baseTrace_slope_nonzero firstNonzero secondNonzero index) positive

end Purelib.Curves.Superelliptic.Charts.Infinity.Jet

namespace Purelib.Curves.Superelliptic.Charts.Infinity.Overlap.Neighborhood

open Purelib
open Purelib.Data
open Purelib.RootIsolation
open Purelib.Geometry.Rational
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Polynomial.Approximation.Gaussian.Evaluation
open Purelib.Riemann.RootContinuation
open Purelib.Riemann.Readings.PreparedObservationNeighborhoods

variable {sheets : Nat} {curve : Curve sheets} {count : Nat}
  {site : ObservationNeighborhood (curve.infinityPolynomial curve.infinityBasePower) count}
  {ambient : Box}
  {track : Power.Track ((curve.infinityPolynomial curve.infinityBasePower).eval site.center) curve.rootDegree ambient}
  {sourceNeighborhood : Power.Track.Neighborhood (curve.infinityPolynomial curve.infinityBasePower)
    curve.rootDegree site track}
  {coordinates : Power.Track.Neighborhood.Coordinates sourceNeighborhood}
  {point : Gaussian.Basic.Canonical} {pointInside : coordinates.box.Contains point} {nonzero : point ≠ 0}
  {anchor : AtPoint.PreparedCoordinates curve coordinates point pointInside nonzero}

namespace PreparedCoordinates

/-- The actual affine base name agrees with the exact saved tail read by its same ordinary output. -/
def base_equivalent {input : GeometricApproximation}
    {inside : ∀ index, coordinates.box.Contains (input.sample index)}
    (prepared : PreparedCoordinates curve coordinates anchor input inside) :
    NamedEquivalent (Infinity.progressiveBase curve input prepared.apart).name
      (prepared.baseSamples.tail prepared.overlap.1).toApproximation.toNamed :=
  ((NamedEquivalent.refl (Infinity.progressiveBase curve input prepared.apart).name).transport rfl
    (congrArg (fun stream : GeometricApproximation => stream.toApproximation.toNamed)
      prepared.baseSamples_eq).symm).trans
    (Sequence.Name.Equivalence.approximationEquivalent_toNamed
      (prepared.baseSamples.tail_equivalent prepared.overlap.1))

/-- Equal affine bases on one actual saved ordinary bank identify the same original component parameters.

The actual ordinary tails identify their y outputs through the original
polynomial-input comparison. Both original unit outputs and independent
parameter apartness values then enter divided-power injectivity.
-/
def parameters_equivalent_of_base (first second : GeometricApproximation)
    {firstInside : ∀ index, coordinates.box.Contains (first.sample index)}
    {secondInside : ∀ index, coordinates.box.Contains (second.sample index)}
    (firstPrepared : PreparedCoordinates curve coordinates anchor first firstInside)
    (secondPrepared : PreparedCoordinates curve coordinates anchor second secondInside)
    (bases : NamedEquivalent (Infinity.progressiveBase curve first firstPrepared.apart).name
      (Infinity.progressiveBase curve second secondPrepared.apart).name) :
    Equivalent first.toApproximation second.toApproximation := by
  have actualBases := firstPrepared.base_equivalent.symm.trans
    (bases.trans secondPrepared.base_equivalent)
  have polynomialValues := Horner.horner_respects
    (CoherentNamed.ofApproximation (firstPrepared.baseSamples.tail firstPrepared.overlap.1).toApproximation)
    (CoherentNamed.ofApproximation (secondPrepared.baseSamples.tail secondPrepared.overlap.1).toApproximation)
    (CoherentNamed.Coherence.exact 0) (CoherentNamed.Coherence.exact 0)
    actualBases (NamedEquivalent.refl _) curve.polynomial.coeffs
  let center := (point ^ curve.infinityBasePower)⁻¹
  have fibreNonzero : curve.polynomial.eval center ≠ 0 :=
    Infinity.affine_parameter_nonzero_of_unit curve point nonzero (coordinates.parameter_nonzero pointInside)
  let ordinarySite := ObservationNeighborhood.ofPoint curve.polynomial 0 center fibreNonzero
  let ordinaryParent := curve.sheetNeighborhoods center fibreNonzero anchor.2.label
  have ordinaryValues := Power.Track.Neighborhood.Coordinates.Progressive.equivalent_of_parameter_values
    (polynomial := curve.polynomial) (degree := curve.rootDegree) (site := ordinarySite)
    (ambient := ordinaryParent.1) (track := ordinaryParent.2.1) (neighborhood := ordinaryParent.2.2)
    firstPrepared.overlap.2.2.val secondPrepared.overlap.2.2.val polynomialValues
  have firstValue := value_equivalent_with curve firstPrepared (fun tailEquation actualValue =>
    ⟨actualValue, Power.Track.Neighborhood.Coordinates.Progressive.equivalent_of_power_equation
      (polynomial := curve.polynomial) (degree := curve.rootDegree) (site := ordinarySite)
      (ambient := ordinaryParent.1) (track := ordinaryParent.2.1) (neighborhood := ordinaryParent.2.2)
      firstPrepared.overlap.2.2.val (firstPrepared.valueSamples.tail firstPrepared.overlap.1)
      firstPrepared.overlap.2.2.property tailEquation⟩)
  have secondValue := value_equivalent_with curve secondPrepared (fun tailEquation actualValue =>
    ⟨actualValue, Power.Track.Neighborhood.Coordinates.Progressive.equivalent_of_power_equation
      (polynomial := curve.polynomial) (degree := curve.rootDegree) (site := ordinarySite)
      (ambient := ordinaryParent.1) (track := ordinaryParent.2.1) (neighborhood := ordinaryParent.2.2)
      secondPrepared.overlap.2.2.val (secondPrepared.valueSamples.tail secondPrepared.overlap.1)
      secondPrepared.overlap.2.2.property tailEquation⟩)
  have values := firstValue.trans (ordinaryValues.trans secondValue.symm)
  exact Infinity.parameters_equivalent_of_values curve coordinates first second
    firstPrepared.output secondPrepared.output firstPrepared.apart secondPrepared.apart bases values

end PreparedCoordinates

end Purelib.Curves.Superelliptic.Charts.Infinity.Overlap.Neighborhood
