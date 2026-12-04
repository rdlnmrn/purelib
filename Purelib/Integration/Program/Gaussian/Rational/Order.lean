module

public import Purelib.Integration.Program.Gaussian.Rational
public import Purelib.Polynomial.Ascending.Rational.Integral.Order
import Purelib.Polynomial.Ascending.Gaussian.RationalEmbedding.Integral
import Purelib.Polynomial.Ascending.Gaussian.Integral
import Purelib.Integration.Polynomial.Gaussian.Cell.Basic
import Purelib.Polynomial.Ascending.Rational.Reciprocal
import Purelib.Polynomial.Ascending.Rational.Evaluation
import Purelib.Polynomial.Ascending.Rational.Basic
import Purelib.Polynomial.Ascending.Rational.Integral
import Purelib.Data.Gaussian.Basic
import Purelib.Tactic.Ring

/-!
# Order readbacks of original finite rational source cells

The same retained unit cell embeds its actual finite reciprocal-prefix
polynomial. The original coefficient embedding preserves its exact integral;
whole-cell polynomial order therefore bounds that same original sample.
-/

public section

namespace Purelib.Integration.Program.Gaussian.Basic.RefinementProgram

open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Polynomial.Ascending
open Purelib.Polynomial.Ascending.Rational.Basic (CoefficientPolynomial)
open Purelib.Integration.Polynomial.Gaussian.Cell.Basic (CellModel)

/-- Read the actual original unit-cell sample through its same retained finite rational quotient table. -/
theorem rationalCell_sample (scaledNumerator residual : CoefficientPolynomial) (block : Nat) (bound : Rational)
    (nonnegative : 0 ≤ bound) (stage : Nat) :
    (rationalCell scaledNumerator residual block bound nonnegative stage).integralSample =
      Rational.Integral.definiteIntegral
        (Rational.Reciprocal.quotientPrefix scaledNumerator
          (Rational.Reciprocal.powerAndSum residual (block * (stage + 1)))) 0 1 := by
  dsimp only [CellModel.integralSample]
  rewrite [rationalCell_displacement, rationalCell_polynomial, Gaussian.Basic.one_mul]
  exact Gaussian.RationalEmbedding.Integral.definiteIntegral_ofRational _ 0 1

/-- A genuine whole-cell lower coefficient bound bounds the same original finite reciprocal-cell sample. -/
theorem le_rationalCell_sample (scaledNumerator residual : CoefficientPolynomial) (block : Nat) (bound : Rational)
    (nonnegative : 0 ≤ bound) (stage : Nat) (lower : Rational)
    (uniform : ∀ time : Rational, 0 ≤ time → time ≤ 1 → lower ≤
      Rational.Evaluation.scalarEval time (Rational.Reciprocal.quotientPrefix scaledNumerator
        (Rational.Reciprocal.powerAndSum residual (block * (stage + 1))))) :
    lower ≤ (rationalCell scaledNumerator residual block bound nonnegative stage).integralSample.re := by
  rewrite [rationalCell_sample]
  have actual := Rational.Integral.le_definiteIntegral
    (Rational.Reciprocal.quotientPrefix scaledNumerator
      (Rational.Reciprocal.powerAndSum residual (block * (stage + 1)))) 0 1 lower (by decide) uniform
  exact (show lower = (1 - 0 : Rational) * lower by ring1).trans_le actual

/-- The same original rational cell's finite sample is real at every actual stage. -/
theorem rationalCell_sample_im (scaledNumerator residual : CoefficientPolynomial) (block : Nat) (bound : Rational)
    (nonnegative : 0 ≤ bound) (stage : Nat) :
    (rationalCell scaledNumerator residual block bound nonnegative stage).integralSample.im = 0 := by
  rewrite [rationalCell_sample]
  exact Rational.Integral.definiteIntegral_im _ 0 1

end Purelib.Integration.Program.Gaussian.Basic.RefinementProgram
