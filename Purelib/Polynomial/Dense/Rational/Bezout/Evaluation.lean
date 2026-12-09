module

public import Purelib.Algebra.Galois.PolyNorm
public import Purelib.Polynomial.Dense.Rational.Bezout.Basic

/-! Evaluation of a rational polynomial Bézout certificate in a scalar extension. -/

namespace Purelib.Polynomial.Dense.Rational.Bezout.Basic.CoprimeCertificate

open Purelib.Algebra.Galois
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)

/-- The original Bézout coefficients give the same unit identity after scalar extension. -/
public theorem evalPolyRing_identity {K : Type*} [CommRing K] {p q : CoordinatePolynomial}
    (certificate : CoprimeCertificate p q) (embedding : RingMap Rational K) (point : K) :
    1 = evalPolyRing embedding certificate.left point * evalPolyRing embedding p point +
      evalPolyRing embedding certificate.right point * evalPolyRing embedding q point := by
  have identity := evalPolyRing_eval_congr charZero_rational embedding
    (p := DensePolynomial.constant 1) (q := certificate.left * p + certificate.right * q) point
    (fun x => by
      rw [DensePolynomial.eval_constant, DensePolynomial.eval_add, DensePolynomial.eval_mul,
        DensePolynomial.eval_mul]
      exact certificate.identity x)
  rw [evalPolyRing_constant, embedding.map_one, evalPolyRing_add charZero_rational,
    evalPolyRing_mul charZero_rational, evalPolyRing_mul charZero_rational] at identity
  exact identity

/-- Two polynomials linked by a rational Bézout certificate cannot vanish simultaneously
at any point of a nontrivial commutative ring extension. -/
public theorem evalPolyRing_ne_zero {K : Type*} [CommRing K] {p q : CoordinatePolynomial}
    (certificate : CoprimeCertificate p q) (embedding : RingMap Rational K)
    (nontrivial : (1 : K) ≠ 0) {point : K} (root : evalPolyRing embedding p point = 0) :
    evalPolyRing embedding q point ≠ 0 := by
  intro alsoZero
  have identity := certificate.evalPolyRing_identity embedding point
  rw [root, alsoZero, mul_zero, mul_zero, zero_add] at identity
  exact nontrivial identity

end Purelib.Polynomial.Dense.Rational.Bezout.Basic.CoprimeCertificate
