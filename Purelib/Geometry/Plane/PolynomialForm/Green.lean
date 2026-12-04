module

public import Purelib.Geometry.Plane.PolynomialForm.Pullback
public import Purelib.Geometry.Plane.Point.RationalMap.Polynomial.Seam
public import Purelib.Geometry.Rational.Box.Polynomial.Source
public import Purelib.Integration.Program.Gaussian.Cached.Basic
public import Purelib.Integration.CertifiedProgram.Comparison
import Purelib.Integration.Polynomial.Gaussian.Cell.Bounds
import Purelib.Polynomial.Ascending.Gaussian.Restriction.Basic
import Purelib.Data.Gaussian.Basic
import Purelib.Polynomial.Multivariate.Rational.Integral.Bounds
import Purelib.Tactic.Ring

/-!
# Polynomial Green laws on original mapped boxes

Coordinate trace equality derives the genuine tangent seam law. Actual
pullback coefficients then agree on that seam. Reversing the original upper
source parameter proves cancellation of the retained oriented samples.
-/

public section

namespace Purelib.Geometry.Plane.PolynomialForm.Pullback

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box (PolynomialBoundary)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Polynomial.Ascending.Gaussian
open Purelib.Integration.Polynomial.Gaussian.Segment.Basic (PolynomialSegment)
open Purelib.Integration.Program.Gaussian.Cached.Basic (CachedProgram)
open Purelib.Integration
open Purelib.CCL.Progressive
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)

/-- The original pulled exterior moment is the exact signed moment of the composed target density.

The two polynomial tables are formed independently from differentiation and
the Jacobian weight. The original coefficient Green integral uses the first
table and the physical chart density uses the second.
-/
theorem exterior_moment_eq {map : RationalMap} (unit : map.UnitDenominators)
    (expressions : RationalMap.Expressions map) (original : VectorData (Sparse Rational 2) 2) (box : Box) :
    Sparse.rectangleIntegral box (exterior (coefficients expressions original)) =
      Sparse.rectangleIntegral box (density expressions (exterior original)) := by
  apply Sparse.rectangleIntegral_eq_of_eval_eq
  intro abscissa ordinate _ _ _ _
  let point : Point Rational := ⟨abscissa, ordinate⟩
  exact (exterior_eval unit expressions original point).trans
    (density_eval unit expressions (exterior original) point).symm

variable {first second : RationalMap} {firstBox secondBox : Box}

/-- Genuine coordinate trace equality gives equality of the actual same-form pullback coefficients on the seam. -/
theorem seam_coefficient (seam : first.RightTopSeam firstBox second secondBox)
    (firstUnit : first.UnitDenominators) (secondUnit : second.UnitDenominators)
    (firstExpressions : RationalMap.Expressions first) (secondExpressions : RationalMap.Expressions second)
    (original : VectorData (Sparse Rational 2) 2) (parameter : Rational) :
    (coefficients firstExpressions original 1).eval (Point.environment ⟨firstBox.xUpper, parameter⟩) =
      (coefficients secondExpressions original 0).eval (Point.environment ⟨parameter, secondBox.yUpper⟩) := by
  rewrite [coefficients_eval firstUnit, coefficients_eval secondUnit,
    seam.points firstUnit secondUnit parameter,
    seam.partials firstUnit secondUnit firstExpressions secondExpressions parameter 0,
    seam.partials firstUnit secondUnit firstExpressions secondExpressions parameter 1]
  rfl

/-- The original coordinate seam cancels the actual increasing-right and descending-upper source samples.

The upper source is first reversed with its own original polynomial and
endpoints. Equal coordinate traces and their derived derivatives identify
its displaced reading with the original right source. Exact source reversal
then supplies the negative sign; no integral balance is assumed.
-/
theorem seam_samples_cancel (seam : first.RightTopSeam firstBox second secondBox)
    (firstUnit : first.UnitDenominators) (secondUnit : second.UnitDenominators)
    (firstExpressions : RationalMap.Expressions first) (secondExpressions : RationalMap.Expressions second)
    (original : VectorData (Sparse Rational 2) 2)
    (firstBoundary : PolynomialBoundary firstBox
      (coefficients firstExpressions original 0) (coefficients firstExpressions original 1))
    (secondBoundary : PolynomialBoundary secondBox
      (coefficients secondExpressions original 0) (coefficients secondExpressions original 1)) :
    firstBoundary.rightSource.integralSample + secondBoundary.topSource.integralSample = 0 := by
  have readings : firstBoundary.rightSource.integralSample = secondBoundary.topSource.reversed.integralSample := by
    apply firstBoundary.rightSource.model.integralSample_eq_of_displaced_coefficient
      secondBoundary.topSource.reversed.model
    intro parameter lower upper
    change ((⟨firstBox.yUpper, 0⟩ : Canonical) - ⟨firstBox.yLower, 0⟩) *
        Evaluation.eval firstBoundary.rightSource.polynomial ⟨parameter, 0⟩ =
      ((⟨secondBox.xUpper, 0⟩ : Canonical) - ⟨secondBox.xLower, 0⟩) *
        Evaluation.eval (Restriction.Basic.reverse secondBoundary.topSource.polynomial) ⟨parameter, 0⟩
    rewrite [firstBoundary.rightSource_eval, Restriction.Basic.eval_reverse]
    have reflected : (1 : Canonical) - ⟨parameter, 0⟩ = ⟨1 - parameter, 0⟩ := by
      apply Data.Gaussian.Basic.ext
      · rfl
      · change (0 : Rational) - 0 = 0
        decide
    rewrite [reflected, secondBoundary.topSource_eval]
    have coordinate : secondBox.xUpper + (1 - parameter) * (secondBox.xLower - secondBox.xUpper) =
        firstBox.yLower + parameter * (firstBox.yUpper - firstBox.yLower) := by
      rewrite [seam.1, seam.2.1]
      ring1
    change ((⟨firstBox.yUpper, 0⟩ : Canonical) - ⟨firstBox.yLower, 0⟩) *
        ⟨(coefficients firstExpressions original 1).eval (Point.environment
          ⟨firstBox.xUpper, firstBox.yLower + parameter * (firstBox.yUpper - firstBox.yLower)⟩), 0⟩ =
      ((⟨secondBox.xUpper, 0⟩ : Canonical) - ⟨secondBox.xLower, 0⟩) *
        ⟨(coefficients secondExpressions original 0).eval (Point.environment
          ⟨secondBox.xUpper + (1 - parameter) * (secondBox.xLower - secondBox.xUpper), secondBox.yUpper⟩), 0⟩
    rewrite [coordinate, seam_coefficient seam firstUnit secondUnit firstExpressions secondExpressions,
      seam.1, seam.2.1]
    rfl
  rewrite [PolynomialSegment.reversed_integralSample] at readings
  rewrite [readings, Canonical.neg_add_cancel]
  rfl

/-- The two retained original boundary integrals reduce to their six uncanceled side samples.

Each moment differentiates the same retained pulled coefficient bank. The
coordinate seam, its true first-bank derivative law and original source
parameter reversal derive the single canceled pair. The six remaining
occurrences retain their original positively oriented boundary order.
-/
theorem integral_sewn (seam : first.RightTopSeam firstBox second secondBox)
    (firstUnit : first.UnitDenominators) (secondUnit : second.UnitDenominators)
    (firstExpressions : RationalMap.Expressions first) (secondExpressions : RationalMap.Expressions second)
    (original : VectorData (Sparse Rational 2) 2)
    (firstBoundary : PolynomialBoundary firstBox
      (coefficients firstExpressions original 0) (coefficients firstExpressions original 1))
    (secondBoundary : PolynomialBoundary secondBox
      (coefficients secondExpressions original 0) (coefficients secondExpressions original 1)) :
    firstBoundary.integral + secondBoundary.integral =
      firstBoundary.bottomSource.integralSample + secondBoundary.leftSource.integralSample +
        secondBoundary.bottomSource.integralSample + secondBoundary.rightSource.integralSample +
        firstBoundary.topSource.integralSample + firstBoundary.leftSource.integralSample := by
  have cancel := seam_samples_cancel seam firstUnit secondUnit firstExpressions secondExpressions original
    firstBoundary secondBoundary
  rewrite [← firstBoundary.source_sample, ← secondBoundary.source_sample]
  dsimp only [PolynomialBoundary.source, Purelib.Integration.Polynomial.Gaussian.Partition.Source.sourceSample]
  calc
    _ = (firstBoundary.rightSource.integralSample + secondBoundary.topSource.integralSample) +
      (firstBoundary.bottomSource.integralSample + secondBoundary.leftSource.integralSample +
        secondBoundary.bottomSource.integralSample + secondBoundary.rightSource.integralSample +
        firstBoundary.topSource.integralSample + firstBoundary.leftSource.integralSample) := by ring1
    _ = _ := by rewrite [cancel, Canonical.zero_add]; rfl

/-- The actual polynomial Green moments of both original patches reduce to their six uncanceled side samples.

Each moment differentiates the same retained pulled coefficient bank. The
coordinate seam, its true first-bank derivative law and original source
parameter reversal derive the single canceled pair. The six remaining
occurrences retain their original positively oriented boundary order.
-/
theorem green_sewn (seam : first.RightTopSeam firstBox second secondBox)
    (firstUnit : first.UnitDenominators) (secondUnit : second.UnitDenominators)
    (firstExpressions : RationalMap.Expressions first) (secondExpressions : RationalMap.Expressions second)
    (original : VectorData (Sparse Rational 2) 2)
    (firstBoundary : PolynomialBoundary firstBox
      (coefficients firstExpressions original 0) (coefficients firstExpressions original 1))
    (secondBoundary : PolynomialBoundary secondBox
      (coefficients secondExpressions original 0) (coefficients secondExpressions original 1)) :
    (⟨Sparse.rectangleIntegral firstBox (exterior (coefficients firstExpressions original)), 0⟩ : Canonical) +
      ⟨Sparse.rectangleIntegral secondBox (exterior (coefficients secondExpressions original)), 0⟩ =
      firstBoundary.bottomSource.integralSample + secondBoundary.leftSource.integralSample +
        secondBoundary.bottomSource.integralSample + secondBoundary.rightSource.integralSample +
        firstBoundary.topSource.integralSample + firstBoundary.leftSource.integralSample := by
  have balance := integral_sewn seam firstUnit secondUnit firstExpressions secondExpressions original
    firstBoundary secondBoundary
  have firstGreen : firstBoundary.integral =
      (⟨Sparse.rectangleIntegral firstBox (exterior (coefficients firstExpressions original)), 0⟩ : Canonical) :=
    firstBoundary.green
  have secondGreen : secondBoundary.integral =
      (⟨Sparse.rectangleIntegral secondBox (exterior (coefficients secondExpressions original)), 0⟩ : Canonical) :=
    secondBoundary.green
  rewrite [firstGreen, secondGreen] at balance
  exact balance

/-- The same supplied cached programs add to an outer sample view derived from the genuine coordinate seam.

Constructor equalities are proof-only provenance for the two actual stored
programs. The supplied geometric stream reads the six surviving original
source samples. Their operational output equality follows from exact
Green/source readback and the derived seam cancellation, with no requested
output balance or period used as a premise.
-/
def outputs_sewn (seam : first.RightTopSeam firstBox second secondBox)
    (firstUnit : first.UnitDenominators) (secondUnit : second.UnitDenominators)
    (firstExpressions : RationalMap.Expressions first) (secondExpressions : RationalMap.Expressions second)
    (original : VectorData (Sparse Rational 2) 2)
    (firstBoundary : PolynomialBoundary firstBox
      (coefficients firstExpressions original 0) (coefficients firstExpressions original 1))
    (secondBoundary : PolynomialBoundary secondBox
      (coefficients secondExpressions original 0) (coefficients secondExpressions original 1))
    (firstPolicy : IntegrationPrograms.PartitionPolicy firstBoundary.source)
    (secondPolicy : IntegrationPrograms.PartitionPolicy secondBoundary.source)
    (firstProgram secondProgram : CachedProgram)
    (firstOriginal : firstProgram = firstBoundary.program firstPolicy)
    (secondOriginal : secondProgram = secondBoundary.program secondPolicy)
    (outer : GeometricApproximation)
    (outerSamples : ∀ stage, outer.sample stage =
      firstBoundary.bottomSource.integralSample + secondBoundary.leftSource.integralSample +
        secondBoundary.bottomSource.integralSample + secondBoundary.rightSource.integralSample +
        firstBoundary.topSource.integralSample + firstBoundary.leftSource.integralSample) :
    Equivalence.NamedEquivalent (CoherentNamed.add firstProgram.output secondProgram.output).name
      (CoherentNamed.ofApproximation outer.toApproximation).name := by
  apply CertifiedProgram.Program.add_output_equivalent_of_samples_eq firstProgram secondProgram outer
  intro stage
  have firstSample : (firstProgram.stage stage).sample = firstBoundary.integral := by
    rewrite [firstOriginal]
    exact firstBoundary.program_sample firstPolicy stage
  have secondSample : (secondProgram.stage stage).sample = secondBoundary.integral := by
    rewrite [secondOriginal]
    exact secondBoundary.program_sample secondPolicy stage
  rewrite [firstSample, secondSample, outerSamples stage]
  exact (integral_sewn seam firstUnit secondUnit firstExpressions secondExpressions original
    firstBoundary secondBoundary).symm

end Purelib.Geometry.Plane.PolynomialForm.Pullback
