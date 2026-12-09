module

import Purelib.Data.Gaussian.Fraction.NaturalDenominator.ScaledNumerator
import Purelib.Data.Nat.BitWidth
import Purelib.Data.Rat.Fraction.Resource.Model
import Purelib.Geometry.Rational.Box.Resource
import Purelib.LinearAlgebra.PolynomialMatrix.Inverse.Scaled.Resource.Gaussian.Data
import Purelib.Polynomial.Dense.Gaussian.Denominator.Clearing.LCM
import Purelib.Polynomial.Dense.Gaussian.Denominator.Clearing.Resource
import Purelib.Polynomial.Dense.Resource
import Purelib.Polynomial.Elimination.Separated.Bezout
import Purelib.Polynomial.Elimination.Separated.Normalized.Resource.Operation
import Purelib.Polynomial.Winding.Box.Resource
public import Purelib.RootIsolation.Resource.Budget
import Purelib.RootIsolation.Resource.Input
import Purelib.RootIsolation.Subdivision.Raw.Request
import Purelib.RootIsolation.Subdivision.Raw.Resource
import Purelib.RootIsolation.Subdivision.Raw.Resource.Winding
import Purelib.Data.Gaussian.Basic
import Purelib.Data.GaussianInt.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Dense.Gaussian.Basic
import Purelib.Polynomial.Elimination.Axis.Certificate
import Purelib.RootIsolation.State.Raw

open Purelib.Data

open Purelib

open Purelib.Data.Rat

open Purelib.Geometry.Rational

open Purelib.LinearAlgebra

open Purelib.Polynomial

open Purelib.RootIsolation
open Purelib.Polynomial.Dense.Gaussian.Denominator
open Purelib.RootIsolation.Subdivision.Raw.Resource (subdivisionSearchBudget)
open Purelib.RootIsolation.Subdivision.Raw.Resource.Winding (refinementWindingStepBudget refinementWindingBoxes)

section
@[expose] public section

/-!
# RFAP-I calculation-size certificate

This module composes the normalized eliminant/Bézout, Sturm endpoint,
safe-cut, winding, coefficient-clearing, and repeated-subdivision envelopes.
The resulting `T` and `B` are finite recurrences in displayed input data.
-/

namespace Purelib.RootIsolation.Resource.Basic

set_option genInjectivity false in
/-- Operation-count bounds for coefficient clearing, eliminants, subdivision, safe cuts and winding. -/
structure StageThreeStepResourcesWithin (input : Resource.Input.StageThreeInput) (steps : Nat) : Prop where
  /-- The original coefficient-clearing operation count fits the supplied step bound. -/
  coefficientClearingSteps :
    Clearing.Resource.coefficientClearingOperationBudget
      input.polynomial.normalize.coeffs ≤ steps
  /-- The original vertical eliminant operation count fits the step bound. -/
  verticalEliminantSteps :
    Elimination.Separated.Normalized.Resource.Operation.eliminantOperationBudget input.polynomial ≤ steps
  /-- The original quarter-turn eliminant operation count fits the step bound. -/
  horizontalEliminantSteps :
    Elimination.Separated.Normalized.Resource.Operation.eliminantOperationBudget input.horizontalPolynomial ≤ steps
  /-- The original fixed-depth subdivision search count fits the step bound. -/
  searchCalls : subdivisionSearchBudget input.degreeBound input.depth ≤ steps
  /-- The original safe-cut field operations fit the step bound. -/
  safeCutSteps : Resource.Budget.safeCutFieldOperationBudget input ≤ steps
  /-- The original finite winding calculations fit the step bound. -/
  windingSteps :
    refinementWindingStepBudget input.elimination input.state input.depth ≤ steps

set_option genInjectivity false in
/-- Magnitude bounds for vertical and horizontal eliminants, safe evaluation and separated Bézout data. -/
structure StageThreeEliminationResourcesWithin (input : Resource.Input.StageThreeInput) : Prop where
  /-- The retained vertical eliminant coefficients fit the combined magnitude budget. -/
  verticalElimination : Dense.Resource.PolynomialWithin Fraction.Resource.Model.rationalModel
    (id input.elimination.vertical) (Resource.Budget.stageThreeMagnitudeBudget input)
  /-- The retained horizontal eliminant coefficients fit the combined magnitude budget. -/
  horizontalElimination : Dense.Resource.PolynomialWithin Fraction.Resource.Model.rationalModel
    (id input.elimination.horizontal) (Resource.Budget.stageThreeMagnitudeBudget input)
  /-- The original safe-evaluation envelope fits the combined magnitude budget. -/
  safeEvaluationEnvelope :
    Resource.Budget.safeEvaluationMagnitudeBudget input ≤ Resource.Budget.stageThreeMagnitudeBudget input
  /-- The original vertical separated Bézout data fit the combined magnitude budget. -/
  verticalBezout : PolynomialMatrix.Inverse.Scaled.Resource.Gaussian.Data.DataWithin
    (Elimination.Separated.Bezout.separatedData (id input.polynomial))
    (Resource.Budget.stageThreeMagnitudeBudget input)
  /-- The original quarter-turn separated Bézout data fit the combined magnitude budget. -/
  horizontalBezout : PolynomialMatrix.Inverse.Scaled.Resource.Gaussian.Data.DataWithin
    (Elimination.Separated.Bezout.separatedData (id input.horizontalPolynomial))
    (Resource.Budget.stageThreeMagnitudeBudget input)

set_option genInjectivity false in
/-- Magnitude and bit-width bounds for cleared coefficients, refined box and inspected winding boxes. -/
structure StageThreeBoxResourcesWithin (input : Resource.Input.StageThreeInput) (bits : Nat) : Prop where
  /-- The original coefficient denominator-clearing scale fits the combined magnitude budget. -/
  coefficientScale : Clearing.LCM.lcmScale
    input.polynomial.normalize.coeffs ≤ Resource.Budget.stageThreeMagnitudeBudget input
  /-- Every original cleared Gaussian coefficient has real and imaginary magnitudes within the budget. -/
  clearedCoefficients : ∀ coefficient ∈ input.polynomial.normalize.coeffs,
    max
      (Gaussian.Fraction.NaturalDenominator.ScaledNumerator.scaledGaussianCoefficient
        (Clearing.LCM.lcmScale input.polynomial.normalize.coeffs)
        coefficient).re.natAbs
      (Gaussian.Fraction.NaturalDenominator.ScaledNumerator.scaledGaussianCoefficient
        (Clearing.LCM.lcmScale input.polynomial.normalize.coeffs)
        coefficient).im.natAbs ≤ Resource.Budget.stageThreeMagnitudeBudget input
  /-- The requested original refined box coordinates fit the combined magnitude budget. -/
  refinedBox : Box.Resource.BoxWithin
    (Subdivision.Raw.Request.refineTo input.elimination input.state input.threshold).box
    (Resource.Budget.stageThreeMagnitudeBudget input)
  /-- Every original inspected winding box has its retained arithmetic resource certificate. -/
  windingBoxes : ∀ box ∈
      refinementWindingBoxes input.elimination input.state input.depth,
    Winding.Box.Resource.BoxWindingResourcesWithin input.polynomial box
      (Resource.Budget.stageThreeMagnitudeBudget input)
  /-- The supplied bit count is exactly the width of the combined original magnitude budget. -/
  bitBudget : Data.Nat.BitWidth.natWidth (Resource.Budget.stageThreeMagnitudeBudget input) = bits

set_option genInjectivity false in
/-- Checked operation and magnitude bounds for the original finite raw-isolation calculation.

The certificate covers retained elimination and Bézout data, coefficient clearing, safe evaluation, refined coordinates
and every inspected winding box, with the exact resulting bit width. -/
structure StageThreeResourcesWithin (input : Resource.Input.StageThreeInput)
    (steps bits : Nat) : Prop where
  /-- Operation-count bounds for clearing, eliminants, search, safe cuts and winding. -/
  stepBounds : StageThreeStepResourcesWithin input steps
  /-- Magnitude bounds for eliminants, safe evaluation and separated Bézout data. -/
  eliminationBounds : StageThreeEliminationResourcesWithin input
  /-- Magnitude and bit-width bounds for cleared coefficients, refined box and winding boxes. -/
  boxBounds : StageThreeBoxResourcesWithin input bits

namespace StageThreeResourcesWithin

variable {input : Resource.Input.StageThreeInput} {steps bits : Nat}

/-- The original coefficient-clearing operation count fits the supplied step bound. -/
theorem coefficientClearingSteps (h : StageThreeResourcesWithin input steps bits) :
    Clearing.Resource.coefficientClearingOperationBudget
      input.polynomial.normalize.coeffs ≤ steps :=
  h.stepBounds.coefficientClearingSteps

/-- The original vertical eliminant operation count fits the step bound. -/
theorem verticalEliminantSteps (h : StageThreeResourcesWithin input steps bits) :
    Elimination.Separated.Normalized.Resource.Operation.eliminantOperationBudget input.polynomial ≤ steps :=
  h.stepBounds.verticalEliminantSteps

/-- The original quarter-turn eliminant operation count fits the step bound. -/
theorem horizontalEliminantSteps (h : StageThreeResourcesWithin input steps bits) :
    Elimination.Separated.Normalized.Resource.Operation.eliminantOperationBudget input.horizontalPolynomial ≤ steps :=
  h.stepBounds.horizontalEliminantSteps

/-- The original fixed-depth subdivision search count fits the step bound. -/
theorem searchCalls (h : StageThreeResourcesWithin input steps bits) :
    subdivisionSearchBudget input.degreeBound input.depth ≤ steps :=
  h.stepBounds.searchCalls

/-- The original safe-cut field operations fit the step bound. -/
theorem safeCutSteps (h : StageThreeResourcesWithin input steps bits) :
    Resource.Budget.safeCutFieldOperationBudget input ≤ steps :=
  h.stepBounds.safeCutSteps

/-- The original finite winding calculations fit the step bound. -/
theorem windingSteps (h : StageThreeResourcesWithin input steps bits) :
    refinementWindingStepBudget input.elimination input.state input.depth ≤ steps :=
  h.stepBounds.windingSteps

/-- The retained vertical eliminant coefficients fit the combined magnitude budget. -/
theorem verticalElimination (h : StageThreeResourcesWithin input steps bits) :
    Dense.Resource.PolynomialWithin Fraction.Resource.Model.rationalModel
      (id input.elimination.vertical) (Resource.Budget.stageThreeMagnitudeBudget input) :=
  h.eliminationBounds.verticalElimination

/-- The retained horizontal eliminant coefficients fit the combined magnitude budget. -/
theorem horizontalElimination (h : StageThreeResourcesWithin input steps bits) :
    Dense.Resource.PolynomialWithin Fraction.Resource.Model.rationalModel
      (id input.elimination.horizontal) (Resource.Budget.stageThreeMagnitudeBudget input) :=
  h.eliminationBounds.horizontalElimination

/-- The original safe-evaluation envelope fits the combined magnitude budget. -/
theorem safeEvaluationEnvelope (h : StageThreeResourcesWithin input steps bits) :
    Resource.Budget.safeEvaluationMagnitudeBudget input ≤ Resource.Budget.stageThreeMagnitudeBudget input :=
  h.eliminationBounds.safeEvaluationEnvelope

/-- The original vertical separated Bézout data fit the combined magnitude budget. -/
theorem verticalBezout (h : StageThreeResourcesWithin input steps bits) :
    PolynomialMatrix.Inverse.Scaled.Resource.Gaussian.Data.DataWithin
      (Elimination.Separated.Bezout.separatedData (id input.polynomial))
      (Resource.Budget.stageThreeMagnitudeBudget input) :=
  h.eliminationBounds.verticalBezout

/-- The original quarter-turn separated Bézout data fit the combined magnitude budget. -/
theorem horizontalBezout (h : StageThreeResourcesWithin input steps bits) :
    PolynomialMatrix.Inverse.Scaled.Resource.Gaussian.Data.DataWithin
      (Elimination.Separated.Bezout.separatedData (id input.horizontalPolynomial))
      (Resource.Budget.stageThreeMagnitudeBudget input) :=
  h.eliminationBounds.horizontalBezout

/-- The original coefficient denominator-clearing scale fits the combined magnitude budget. -/
theorem coefficientScale (h : StageThreeResourcesWithin input steps bits) :
    Clearing.LCM.lcmScale
      input.polynomial.normalize.coeffs ≤ Resource.Budget.stageThreeMagnitudeBudget input :=
  h.boxBounds.coefficientScale

/-- Every original cleared Gaussian coefficient has real and imaginary magnitudes within the budget. -/
theorem clearedCoefficients (h : StageThreeResourcesWithin input steps bits) :
    ∀ coefficient ∈ input.polynomial.normalize.coeffs,
      max
        (Gaussian.Fraction.NaturalDenominator.ScaledNumerator.scaledGaussianCoefficient
          (Clearing.LCM.lcmScale input.polynomial.normalize.coeffs)
          coefficient).re.natAbs
        (Gaussian.Fraction.NaturalDenominator.ScaledNumerator.scaledGaussianCoefficient
          (Clearing.LCM.lcmScale input.polynomial.normalize.coeffs)
          coefficient).im.natAbs ≤ Resource.Budget.stageThreeMagnitudeBudget input :=
  h.boxBounds.clearedCoefficients

/-- The requested original refined box coordinates fit the combined magnitude budget. -/
theorem refinedBox (h : StageThreeResourcesWithin input steps bits) :
    Box.Resource.BoxWithin
      (Subdivision.Raw.Request.refineTo input.elimination input.state input.threshold).box
      (Resource.Budget.stageThreeMagnitudeBudget input) :=
  h.boxBounds.refinedBox

/-- Every original inspected winding box has its retained arithmetic resource certificate. -/
theorem windingBoxes (h : StageThreeResourcesWithin input steps bits) :
    ∀ box ∈ refinementWindingBoxes input.elimination input.state input.depth,
      Winding.Box.Resource.BoxWindingResourcesWithin input.polynomial box
        (Resource.Budget.stageThreeMagnitudeBudget input) :=
  h.boxBounds.windingBoxes

/-- The supplied bit count is exactly the width of the combined original magnitude budget. -/
theorem bitBudget (h : StageThreeResourcesWithin input steps bits) :
    Data.Nat.BitWidth.natWidth (Resource.Budget.stageThreeMagnitudeBudget input) = bits :=
  h.boxBounds.bitBudget

end StageThreeResourcesWithin
end Purelib.RootIsolation.Resource.Basic

end
