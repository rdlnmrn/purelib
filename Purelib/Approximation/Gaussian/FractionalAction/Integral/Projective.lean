module

public import Purelib.Approximation.Gaussian.Name.Coherent.Homography.Preparation
public import Purelib.Approximation.Gaussian.FractionalAction.Integral.Basic
public import Purelib.LinearAlgebra.Coordinates2.Integral
import Purelib.Approximation.Gaussian.FractionalAction.Integral.Homogeneous
import Purelib.Approximation.Gaussian.Name.Coherent.Homography.Quotient
import Purelib.Approximation.Gaussian.Division.Cancellation
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Congruence

/-! # Single-source affine readout of a folded integral matrix -/

public section

namespace Purelib.Approximation.Gaussian.FractionalAction.Integral.Projective

open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.LinearAlgebra.Coordinates2.Matrix (ofIntegralMatrix)
open Purelib.LinearAlgebra.Matrix.Basic (IntegralMatrix)
open Name.Coherent (CoherentNamed)
open Name.Coherent.Arithmetic.Product.Congruence (coherentMul_respects)
open Process.Homography (PreparedChart)
open Division.Prepared (DenominatorPreparation)
open Basic (fractionalDenominator fractionalNumerator fractionalLinear)

/-- Enter the chart for the folded matrix using just its final row-zero denominator preparation. -/
def chart (matrix : IntegralMatrix) (input : CoherentNamed)
    (prepared : DenominatorPreparation (fractionalDenominator matrix input)) :
    PreparedChart input (ofIntegralMatrix matrix) :=
  PreparedChart.ofDenominator input (ofIntegralMatrix matrix)
    ⟨prepared.prepared, prepared.apart,
      (Homogeneous.fractionalRow_affine matrix input 0).symm.trans prepared.equivalent⟩

/-- Clearing a projective chart's denominator gives the original, convention-locked row-one numerator. -/
def cleared (matrix : IntegralMatrix) (input : CoherentNamed)
    (selected : PreparedChart input (ofIntegralMatrix matrix)) :
    NamedEquivalent ((fractionalDenominator matrix input).mul selected.output).name
      (fractionalNumerator matrix input).name :=
  (coherentMul_respects _ _ selected.output selected.output (Homogeneous.fractionalRow_affine matrix input 0)
    (NamedEquivalent.refl _)).trans ((input.homographyAt_cleared selected.base.source selected.floor).trans
      (Homogeneous.fractionalRow_affine matrix input 1).symm)

/-- Any single-source affine chart agrees with the prepared quotient of the two original integral rows.

The preparation and chart may have been obtained independently and at
different states. Only the final denominator must be apart.
-/
def equivalent (matrix : IntegralMatrix) (input : CoherentNamed)
    (selected : PreparedChart input (ofIntegralMatrix matrix))
    (prepared : DenominatorPreparation (fractionalDenominator matrix input)) :
    NamedEquivalent selected.output.name (fractionalLinear matrix input prepared).name := by
  apply Division.Cancellation.coherentMul_cancel_left prepared.prepared _ _ prepared.apart
  exact (coherentMul_respects _ _ selected.output selected.output prepared.equivalent.symm
    (NamedEquivalent.refl _)).trans
    ((cleared matrix input selected).trans (Basic.prepared_denominator_mul_fractionalLinear matrix input prepared).symm)

end Purelib.Approximation.Gaussian.FractionalAction.Integral.Projective
