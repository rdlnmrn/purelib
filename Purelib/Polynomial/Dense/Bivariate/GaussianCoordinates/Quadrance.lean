module

public import Purelib.Algebra.Galois.Gaussian
public import Purelib.Polynomial.Dense.Bivariate.GaussianCoordinates
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Tactic.Ring

/-! The bivariate quadrance of a Gaussian polynomial after extending the real scalar field. -/

public section

namespace Purelib.Polynomial.Dense.Bivariate.GaussianCoordinates

open Purelib.Algebra.Field (ExplicitField)
open Purelib.Algebra.Galois
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Bivariate.Basic (DenseBivariate)
open Purelib.Polynomial.Dense.Bivariate

variable {K : Type*} [ExplicitField K] [DecidableEq K]

private def step (v : DenseBivariate K × DenseBivariate K) (c : Pair K (1 : K)) :=
  coordinateStepOver Basic.outerX Basic.innerX v c.re c.im

/-- The real bivariate polynomial giving the quadrance at two extension coordinates. -/
def quadrancePolynomial (φ : RingMap Rational K) (p : CoefficientPolynomial) : DenseBivariate K :=
  let cs := p.coeffs.map φ.gaussian.toFun
  let v := cs.foldl step (Basic.zero, Basic.zero)
  Basic.add (Basic.mul v.1 v.1) (Basic.mul v.2 v.2)

private theorem read_fold (x y : K) (cs : List (Pair K (1 : K)))
    (f g : DenseBivariate K) (z : Pair K (1 : K)) (re : Basic.eval f x y = z.re) (im : Basic.eval g x y = z.im) :
    let v := cs.foldl step (f, g)
    let w := cs.foldl (fun a c => a * ⟨x, y⟩ + c) z
    Basic.eval v.1 x y = w.re ∧ Basic.eval v.2 x y = w.im := by
  induction cs generalizing f g z with
  | nil => exact ⟨re, im⟩
  | cons c cs ih =>
    apply ih
    · simp only [-eq_self, -iff_self, Basic.eval_add, Basic.eval_sub, Basic.eval_mul, Basic.eval_constant,
        Basic.eval_outerX, Basic.eval_innerX, re, im, Pair.add_re, Pair.mul_re, one_mul]
      rfl
    · simp only [-eq_self, -iff_self, Basic.eval_add, Basic.eval_mul, Basic.eval_constant, Basic.eval_outerX,
        Basic.eval_innerX, re, im, Pair.add_im, Pair.mul_im]
      rfl

/-- Evaluation gives the two-coordinate quadrance of the original Gaussian polynomial in the extension. -/
theorem eval_quadrancePolynomial (φ : RingMap Rational K) (p : CoefficientPolynomial) (x y : K) :
    Basic.eval (quadrancePolynomial φ p) x y = (evalPolyRing φ.gaussian p ⟨x, y⟩).quadrance := by
  obtain ⟨re, im⟩ := read_fold x y (p.coeffs.map φ.gaussian.toFun) Basic.zero Basic.zero 0
    (Basic.eval_zero x y) (Basic.eval_zero x y)
  rw [quadrancePolynomial, Basic.eval_add, Basic.eval_mul, Basic.eval_mul, re, im, Pair.quadrance]
  rw [pow_two, pow_two]
  rfl

/-- At a Gaussian rational sample the quadrance is the embedded exact rational squared norm. -/
theorem eval_quadrancePolynomial_scalar (φ : RingMap Rational K) (p : CoefficientPolynomial) (t : Canonical) :
    Basic.eval (quadrancePolynomial φ p) (φ.toFun t.re) (φ.toFun t.im) = φ.toFun (p.eval t).normSq := by
  rw [eval_quadrancePolynomial]
  change (evalPolyRing φ.gaussian p (φ.gaussian.toFun t)).quadrance = _
  rw [evalPolyRing_at_scalar, Pair.quadrance, Canonical.normSq, φ.map_add, φ.map_mul, φ.map_mul, pow_two, pow_two]
  rfl

end Purelib.Polynomial.Dense.Bivariate.GaussianCoordinates

end
