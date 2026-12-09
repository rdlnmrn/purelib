module

public import Purelib.Polynomial.Dense.Gaussian.Bounds.Box.Taylor
public import Purelib.Calculus.Jet.Quadratic.Basic
import Purelib.Tactic.Ring

/-!
# Quadratic jets of original Gaussian polynomial value displacements

An original polynomial and retained box Taylor coefficient give exact
quadratic jets of its values relative to a fixed origin. Subtracting that
same origin from both values leaves the actual derivative and remainder
bound unchanged, with literal displaced values available for composition.
-/

public section

namespace Purelib.Polynomial.Dense.Gaussian

open Purelib
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational (Box)
open Purelib.Calculus.Jet.Quadratic.Basic

/-- Construct an exact polynomial jet using the original retained Taylor coefficient and fixed value origin.

The output and base are the actual polynomial readings minus the same
origin. The slope is the original formal derivative at the base point,
and the cached coefficient is consumed directly as the remainder factor.
-/
@[expose] def quadraticJet (polynomial : Basic.CanonicalCoefficients.CoefficientPolynomial) (box : Box)
    (origin : Canonical) (coefficient : Fraction.Rational)
    (coefficient_eq : coefficient = Bounds.Box.Taylor.denseTaylorRemainderBound polynomial box)
    (first second : Canonical) (firstInside : box.Contains first) (secondInside : box.Contains second) :
    Certificate (first - second) where
  base := polynomial.eval second - origin
  output := polynomial.eval first - origin
  slope := (GCD.derivative polynomial).eval second
  remainder := (polynomial.eval first - origin) - (polynomial.eval second - origin) -
    (first - second) * (GCD.derivative polynomial).eval second
  expansion := rfl
  factor := coefficient
  factor_nonneg := by
    rw [coefficient_eq]
    exact (Bounds.Box.Taylor.denseTaylorRemainderBound_pos polynomial box).le
  remainder_le := by
    have equal : (polynomial.eval first - origin) - (polynomial.eval second - origin) -
        (first - second) * (GCD.derivative polynomial).eval second =
        polynomial.eval first - polynomial.eval second -
          (GCD.derivative polynomial).eval second * (first - second) := by
      ring1
    rw [equal, ← Data.Gaussian.Norm.Basic.normSq_eq_canonical, ← Data.Gaussian.Norm.Basic.normSq_eq_canonical,
      coefficient_eq]
    exact Bounds.Box.Taylor.normSq_dense_taylor_remainder_le_denseTaylorRemainderBound
      polynomial firstInside secondInside

end Purelib.Polynomial.Dense.Gaussian
