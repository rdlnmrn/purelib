module

public import Purelib.Polynomial.Power.Gaussian
public import Purelib.Polynomial.Dense.Gaussian.Linear.Translated
public import Purelib.Polynomial.Dense.Gaussian.Newton.Box.Anchor
import Purelib.Polynomial.Dense.Gaussian.Linear.Translated.Squarefree
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Field
import Purelib.Tactic.Ring

/-! A degree-one power polynomial retains the original translated linear
table. Its derivative and original normalized Newton update therefore have
exact scalar readbacks on every supplied anchor box.
-/

public section

namespace Purelib.Polynomial.Power.Gaussian

open Purelib
open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Gaussian
open Purelib.Polynomial.Dense.Gaussian.Linear
open Purelib.Polynomial.Dense.Gaussian.Newton.Box

/-- The original degree-one power coefficient table is its same translated coordinate. -/
theorem rootPolynomial_eq_translated_of_degree_one (parameter : Canonical) (degree : Nat.Positive.RootDegree)
    (one : degree.value = 1) : rootPolynomial parameter degree = Translated.translatedCoordinate parameter := by
  apply DensePolynomial.ext
  change 1 :: (List.replicate (degree.value - 1) 0 ++ [-parameter]) = [1, -parameter]
  rewrite [one]
  rfl

/-- The original degree-one power polynomial has the same exact constant-one formal derivative. -/
theorem derivative_eq_one_of_degree_one (parameter : Canonical) (degree : Nat.Positive.RootDegree)
    (one : degree.value = 1) : GCD.derivative (rootPolynomial parameter degree) = DensePolynomial.constant 1 :=
  (congrArg GCD.derivative (rootPolynomial_eq_translated_of_degree_one parameter degree one)).trans
    (Translated.Squarefree.translatedCoordinate_derivative parameter)

/-- Every original anchor Newton update of a degree-one power polynomial is its same displayed radicand.

Only the actual polynomial and derivative scalar evaluations are read.
The original normalized quotient reduces its unit denominator before the
finite ring calculation; no new root or Newton program is substituted.
-/
theorem anchorNewtonCenter_eq_of_degree_one (parameter : Canonical) (degree : Nat.Positive.RootDegree)
    (one : degree.value = 1) (source : Geometry.Rational.Box) :
    Anchor.anchorNewtonCenter (rootPolynomial parameter degree) source = parameter := by
  have valueRead : (rootPolynomial parameter degree).eval source.anchor = source.anchor - parameter :=
    (congrArg (fun polynomial : CoefficientPolynomial => polynomial.eval source.anchor)
      (rootPolynomial_eq_translated_of_degree_one parameter degree one)).trans
        (Translated.translatedCoordinate_eval parameter source.anchor)
  have derivativeRead : (GCD.derivative (rootPolynomial parameter degree)).eval source.anchor = 1 :=
    (congrArg (fun polynomial : CoefficientPolynomial => polynomial.eval source.anchor)
      (derivative_eq_one_of_degree_one parameter degree one)).trans (DensePolynomial.eval_constant 1 source.anchor)
  exact (Anchor.anchorNewtonCenter_eq _ source).trans (by
    rewrite [valueRead, derivativeRead]
    change source.anchor - (source.anchor - parameter) * Data.Gaussian.Field.inv 1 = parameter
    rewrite [Data.Gaussian.Field.inv_one_direct, Data.Gaussian.Basic.mul_one]
    ring1)

end Purelib.Polynomial.Power.Gaussian
