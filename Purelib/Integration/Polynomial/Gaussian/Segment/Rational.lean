module

public import Purelib.Integration.Polynomial.Gaussian.Segment.Basic
import Purelib.Polynomial.Ascending.Rational.Basic
public import Purelib.Polynomial.Ascending.Gaussian.RationalEmbedding.Basic
import Purelib.Polynomial.Ascending.Gaussian.RationalEmbedding.Evaluation
import Purelib.Polynomial.Ascending.Gaussian.RationalEmbedding.Integral
import Purelib.Polynomial.Ascending.Gaussian.Restriction.Basic
import Purelib.Polynomial.Ascending.Gaussian.Restriction.Integral
public import Purelib.Polynomial.Ascending.Rational.GaussianEvaluation
public import Purelib.Polynomial.Ascending.Rational.Integral
import Purelib.Data.Gaussian.Basic
import Purelib.Tactic.Ring

/-!
# Original rational polynomial intervals as source segments

The original rational table is embedded coefficient by coefficient and its
actual endpoint interval is restricted to the original unit parameter.
The original source segment retains this local table. Exact integral and
whole-cell evaluation readbacks consume those same original coefficients.
-/

public section

namespace Purelib.Integration.Polynomial.Gaussian.Segment.Basic.PolynomialSegment

open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial
open Ascending.Rational.Basic (CoefficientPolynomial)

/-- Embed and restrict the same original rational polynomial once into an original oriented source segment. -/
@[expose] def ofRationalInterval (polynomial : CoefficientPolynomial) (start finish : Canonical) : PolynomialSegment :=
  let embedded := Ascending.Gaussian.RationalEmbedding.Basic.ofRational polynomial
  let localPolynomial := Ascending.Gaussian.Restriction.Basic.restrict embedded start finish
  ⟨start, finish, localPolynomial⟩

/-- The original source segment's actual local table reads its original rational polynomial at every affine point. -/
theorem ofRationalInterval_eval (polynomial : CoefficientPolynomial) (start finish parameter : Canonical) :
    Ascending.Gaussian.Evaluation.eval (ofRationalInterval polynomial start finish).polynomial parameter =
      Ascending.Rational.GaussianEvaluation.eval polynomial (start + (finish - start) * parameter) := by
  dsimp only [ofRationalInterval]
  rewrite [Ascending.Gaussian.Restriction.Basic.eval_restrict,
    Ascending.Gaussian.RationalEmbedding.Evaluation.eval_ofRational]
  rfl

/-- Real endpoints and parameter read the original rational polynomial at its actual affine coordinate. -/
theorem ofRationalInterval_eval_real (polynomial : CoefficientPolynomial) (start finish parameter : Rational) :
    Ascending.Gaussian.Evaluation.eval
        (ofRationalInterval polynomial ⟨start, 0⟩ ⟨finish, 0⟩).polynomial ⟨parameter, 0⟩ =
      Ascending.Rational.GaussianEvaluation.eval polynomial ⟨start + parameter * (finish - start), 0⟩ := by
  rewrite [ofRationalInterval_eval]
  have coordinate : (⟨start, 0⟩ : Canonical) + (⟨finish, 0⟩ - ⟨start, 0⟩) * ⟨parameter, 0⟩ =
      ⟨start + parameter * (finish - start), 0⟩ := by
    apply Gaussian.Basic.ext <;>
      simp only [-eq_self, -iff_self, Gaussian.Basic.add_re, Gaussian.Basic.add_im,
        Gaussian.Basic.sub_re, Gaussian.Basic.sub_im,
        Gaussian.Basic.mul_re, Gaussian.Basic.mul_im] <;> ring1
  exact congrArg (Ascending.Rational.GaussianEvaluation.eval polynomial) coordinate

/-- The same original source segment's actual integral sample is its original oriented rational coefficient integral. -/
theorem ofRationalInterval_sample (polynomial : CoefficientPolynomial) (start finish : Canonical) :
    (ofRationalInterval polynomial start finish).integralSample =
      Ascending.Rational.Integral.definiteIntegral polynomial start finish := by
  change (finish - start) * Ascending.Gaussian.Integral.definiteIntegral
    (Ascending.Gaussian.Restriction.Basic.restrict
      (Ascending.Gaussian.RationalEmbedding.Basic.ofRational polynomial) start finish) 0 1 = _
  rewrite [Ascending.Gaussian.Restriction.Integral.definiteIntegral_restrict,
    Ascending.Gaussian.RationalEmbedding.Integral.definiteIntegral_ofRational]
  rfl

end Purelib.Integration.Polynomial.Gaussian.Segment.Basic.PolynomialSegment
