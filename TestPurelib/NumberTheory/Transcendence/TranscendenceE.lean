module

import Purelib.Approximation.Gaussian.Division.Prepared.Basic
import Purelib.Approximation.Gaussian.Exponential.E
import Purelib.Approximation.Gaussian.Exponential.Progressive.Range.Coherent
import Purelib.Approximation.Gaussian.Exponential.Taylor.Basic
import Purelib.Approximation.Gaussian.Name.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction
import Purelib.NumberTheory.Transcendence.HermiteDivisibility
import Purelib.NumberTheory.Transcendence.TranscendenceE
import Purelib.Polynomial.Approximation.Gaussian.Evaluation.Horner
import Purelib.Polynomial.Ascending.Integer.Basic

/-!
# Quantitative transcendence of `e` regressions

Verifies explicit positive transcendence margins, eventual lower bounds on finite
Taylor truncations `truncatedExp 1 N`, leading-zero stripping, and productive
`Division.Prepared` witnesses on `E.factorial`, `E.horner`, and
`Progressive.Range.Coherent.exp (Named.exact 1)` for linear, quadratic, cubic,
and `X`-divisible integer polynomials.
-/

namespace TestPurelib.NumberTheory.Transcendence.TranscendenceE

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Exponential
open Purelib.Approximation.Gaussian.Exponential.Taylor.Basic (truncatedExp)
open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.NumberTheory.Transcendence.HermiteDivisibility (coeff)
open Purelib.NumberTheory.Transcendence.TranscendenceE
open Purelib.Polynomial.Approximation.Gaussian.Evaluation
open Purelib.Polynomial.Ascending.Integer.Basic (eval)

example : (0 : Rational) < transcendenceEMarginSq [-2, 1] :=
  transcendenceEMarginSq_pos [-2, 1]

example : (0 : Rational) < transcendenceEMarginSq [-7, 0, 1] :=
  transcendenceEMarginSq_pos [-7, 0, 1]

example : (0 : Rational) < transcendenceEMarginSq [1, -3, 1] :=
  transcendenceEMarginSq_pos [1, -3, 1]

example : (0 : Rational) < transcendenceEMarginSq [0, 0, -2, 1] :=
  transcendenceEMarginSq_pos [0, 0, -2, 1]

example : ∃ N0 : Nat, ∀ N : Nat, N0 ≤ N →
    transcendenceEMarginSq [-7, 0, 1] ≤ normSq (eval [-7, 0, 1] (truncatedExp 1 N)) :=
  eval_truncatedExp_one_eventually_ge [-7, 0, 1] ⟨0, by decide⟩

example : Division.Prepared (Horner.polynomialEval (toDenseGaussian [-2, 1]) E.factorial) :=
  prepared_poly_e_factorial [-2, 1] ⟨0, by decide⟩

example : Division.Prepared (Horner.polynomialEval (toDenseGaussian [-7, 0, 1]) E.factorial) :=
  prepared_poly_e_factorial [-7, 0, 1] ⟨0, by decide⟩

example : Division.Prepared (Horner.polynomialEval (toDenseGaussian [1, -3, 1]) E.horner) :=
  prepared_poly_e_horner [1, -3, 1] ⟨0, by decide⟩

example : Division.Prepared
    (Horner.polynomialEval (toDenseGaussian [0, -7, 0, 1]) (Progressive.Range.Coherent.exp (Named.exact 1))) :=
  prepared_poly_e_automatic [0, -7, 0, 1] ⟨1, by decide⟩

example : Division.Prepared
    (Horner.polynomialEval (toDenseGaussian [-20, 0, 0, 1]) (Progressive.Range.Coherent.exp (Named.exact 1))) :=
  prepared_poly_e_automatic [-20, 0, 0, 1] ⟨0, by decide⟩

end TestPurelib.NumberTheory.Transcendence.TranscendenceE
