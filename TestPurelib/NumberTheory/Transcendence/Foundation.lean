module

import Purelib.NumberTheory.Prime.Above
meta import Purelib.NumberTheory.Prime.Above
import Purelib.NumberTheory.Transcendence.Hermite
import Purelib.NumberTheory.Transcendence.HermiteDivisibility
import Purelib.NumberTheory.Transcendence.PolynomialIntegralBound
import Purelib.NumberTheory.Transcendence.Preparation
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.RationalEmbedding
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Polynomial.Ascending.Gaussian.Basic
import Purelib.Polynomial.Ascending.Gaussian.Evaluation
import Purelib.Polynomial.Ascending.Gaussian.Integral

/-!
# Milestone 1 foundation regressions

Verifies constructive prime selection above a threshold, exact finite Hermite
integration by parts, integer Hermite divisibility, polynomial unit-interval
integral norm bounds, and the quantitative margin-to-`Division.Prepared` bridge.
-/

namespace TestPurelib.NumberTheory.Transcendence.Foundation

open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Gaussian.RationalEmbedding (realPoint)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.NumberTheory.Prime.Above
open Purelib.NumberTheory.Transcendence.Hermite
open Purelib.NumberTheory.Transcendence.HermiteDivisibility
open Purelib.NumberTheory.Transcendence.PolynomialIntegralBound
open Purelib.NumberTheory.Transcendence.Preparation
open Purelib.Polynomial.Ascending.Gaussian

#guard (primeAbove 0).value = 2
#guard (primeAbove 2).value = 3
#guard (primeAbove 10).value = 11
#guard (primeAbove 20).value = 23

example (n : Nat) : n < (primeAbove n).value := (primeAbove n).above
example (n : Nat) : Purelib.NumberTheory.Prime (primeAbove n).value := (primeAbove n).prime

example :
    coeff (intHermiteSum 3 (ishift 2 [1, 1])) 0 = 8 := by decide

example (p : Nat) (hp : 1 ≤ p) (g : List Int) (n : Nat) (hle : p - 1 ≤ n) :
    ∃ rest : Int,
      coeff (intHermiteSum n (ishift (p - 1) g)) 0 =
        (Purelib.Data.Nat.Factorial.Basic.factorial (p - 1) : Int) *
          (coeff g 0 + (p : Int) * rest) :=
  intHermiteSum_ishift_zero_decomp p hp g n hle

example (f : CoefficientPolynomial) (x : Canonical) (N : Nat) :
    Purelib.Approximation.Gaussian.Exponential.Taylor.Basic.truncatedExp x (N + 1) *
        Evaluation.eval (hermiteSumForG f) 0 -
      Evaluation.eval (hermiteSumForG f) x =
    Integral.definiteIntegral
        (Arithmetic.mul (revTruncatedExpPoly x (N + 1)) f) 0 x -
      Integral.definiteIntegral
        (Arithmetic.mul (revTaylorTermPoly x (N + 1)) (hermiteSumForG f)) 0 x :=
  hermite_truncated_identity f x N

example :
    normSq (Integral.definiteIntegral ⟨[1]⟩ 0 1) ≤ (1 : Rational) * 1 :=
  definiteIntegral_normSq_le_of_unit_bound ⟨[1]⟩ 1 (by decide) (fun u _ _ => by
    change normSq ((1 : Canonical) + realPoint u * 0) ≤ 1 * 1
    rw [Purelib.Data.Gaussian.Basic.mul_zero, Purelib.Data.Gaussian.Basic.add_zero]
    decide)

example :
    Purelib.Approximation.Gaussian.Division.Prepared (CoherentNamed.Coherence.exact (2 : Canonical)) :=
  prepared_of_late_sample_margin (CoherentNamed.Coherence.exact (2 : Canonical)) 1
    (by decide) 0 (fun _ _ => by
      change (4 : Rational) * 1 ≤ normSq (2 : Canonical)
      decide)

end TestPurelib.NumberTheory.Transcendence.Foundation
