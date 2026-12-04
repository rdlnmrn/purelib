module

import Purelib.Approximation.Gaussian.Division.Prepared.Basic
import Purelib.Approximation.Gaussian.Pi.Integral
import Purelib.Approximation.Gaussian.Pi.Polygon
import Purelib.Approximation.Rational.Pi.Polygon
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Constants
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.RationalEmbedding
import Purelib.Data.Rat.Fraction
import Purelib.Geometry.Gaussian.UnitCircle.Polygon
import Purelib.NumberTheory.Transcendence.LindemannPi
import Purelib.NumberTheory.Transcendence.TranscendenceE
import Purelib.Polynomial.Approximation.Gaussian.Evaluation.Horner
import Purelib.Polynomial.Ascending.Integer.Basic

/-!
# Quantitative transcendence of `π` regressions

Verifies `quadImagPoly` algebraic factorization, explicit positive transcendence margins,
eventual lower bounds on dyadic inscribed-polygon areas, and certified `Division.Prepared`
witnesses on both `Pi.Polygon.named` and `Pi.Integral.named` for linear, quadratic, cubic,
and `X`-divisible integer polynomials.
-/

namespace TestPurelib.NumberTheory.Transcendence.LindemannPi

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Pi
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Constants (imaginaryUnit)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Gaussian.RationalEmbedding (realPoint)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Gaussian
open Purelib.NumberTheory.Transcendence.LindemannPi
open Purelib.NumberTheory.Transcendence.TranscendenceE (toDenseGaussian)
open Purelib.Polynomial.Approximation.Gaussian.Evaluation
open Purelib.Polynomial.Ascending.Integer.Basic (eval)

example (z : Canonical) :
    eval (quadImagPoly [-3, 1]) z =
      eval [-3, 1] (imaginaryUnit * z) * eval [-3, 1] (-imaginaryUnit * z) :=
  eval_quadImagPoly [-3, 1] z

example : (0 : Rational) < transcendencePiMarginSq [-3, 1] :=
  transcendencePiMarginSq_pos [-3, 1]

example : (0 : Rational) < transcendencePiMarginSq [-10, 0, 1] :=
  transcendencePiMarginSq_pos [-10, 0, 1]

example : (0 : Rational) < transcendencePiMarginSq [1, 0, 1] :=
  transcendencePiMarginSq_pos [1, 0, 1]

example : (0 : Rational) < transcendencePiMarginSq [0, -3, 1] :=
  transcendencePiMarginSq_pos [0, -3, 1]

example : ∃ stage0 : Nat, ∀ stage : Nat, stage0 ≤ stage →
    transcendencePiMarginSq [-10, 0, 1] ≤
      normSq (eval [-10, 0, 1] (realPoint (UnitCircle.Polygon.area
        (Purelib.Approximation.Rational.Pi.Polygon.dyadicExtra stage)))) :=
  eval_polygon_area_eventually_ge [-10, 0, 1] ⟨0, by decide⟩

example : Division.Prepared (Horner.polynomialEval (toDenseGaussian [-3, 1]) Polygon.named) :=
  prepared_poly_pi_polygon [-3, 1] ⟨0, by decide⟩

example : Division.Prepared (Horner.polynomialEval (toDenseGaussian [-22, 7]) Polygon.named) :=
  prepared_poly_pi_polygon [-22, 7] ⟨0, by decide⟩

example : Division.Prepared (Horner.polynomialEval (toDenseGaussian [-10, 0, 1]) Polygon.named) :=
  prepared_poly_pi_polygon [-10, 0, 1] ⟨0, by decide⟩

example : Division.Prepared (Horner.polynomialEval (toDenseGaussian [0, -3, 1]) Polygon.named) :=
  prepared_poly_pi_polygon [0, -3, 1] ⟨1, by decide⟩

example : Division.Prepared (Horner.polynomialEval (toDenseGaussian [-10, 0, 1]) Integral.named) :=
  prepared_poly_pi_integral [-10, 0, 1] ⟨0, by decide⟩

example : Division.Prepared (Horner.polynomialEval (toDenseGaussian [-31, 0, 0, 1]) Integral.named) :=
  prepared_poly_pi_integral [-31, 0, 0, 1] ⟨0, by decide⟩

end TestPurelib.NumberTheory.Transcendence.LindemannPi
