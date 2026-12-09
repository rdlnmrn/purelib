module

public import Purelib.Polynomial.Dense.Gaussian.PowerSum
import Purelib.Data.Gaussian.Power.Bounds
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Algebra.FiniteSum.Rational.Order

/-! # Monotonic reciprocal variation under enlargement of the original radius -/

namespace Purelib.Polynomial.Dense.Gaussian.PowerSum

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Fraction.Order
open Purelib.Data.Gaussian.Power.Bounds.ApproximationQuotientVariation (powerSlope powerSlope_nonnegative)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Geometry.Rational (Box)
open Purelib.Algebra.FiniteSum.Rational.Order.Positivity (sumFin_mono)

variable {count : Nat} {first last : Fraction.Rational}

/-- The original recursive upper bound for a natural power is monotone in its nonnegative quadrance radius. -/
private theorem powerSlope_mono (nonnegative : 0 ≤ first) (ordered : first ≤ last) :
    ∀ exponent, powerSlope first exponent ≤ powerSlope last exponent
  | 0 => Basic.le_refl _
  | exponent + 1 => by
      have product := Arithmetic.mul_le_mul_direct (powerSlope_mono nonnegative ordered exponent) ordered
        nonnegative (powerSlope_nonnegative (nonnegative.trans ordered) exponent)
      have power := Arithmetic.pow_le_pow_direct nonnegative ordered exponent
      exact Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.add_le_add_direct product power) (by decide)

/-- Increase the reciprocal variation radius with the same retained row vector and original box. -/
public theorem variationBound_mono_radius (rows : Data.Vector CoefficientPolynomial count) (box : Box)
    (nonnegative : 0 ≤ first) (ordered : first ≤ last) :
    variationBound rows box first ≤ variationBound rows box last :=
  Arithmetic.mul_le_mul_of_nonneg_left_direct (sumFin_mono _ _ fun index =>
    Arithmetic.mul_le_mul_of_nonneg_left_direct (powerSlope_mono nonnegative ordered (index.val + 1))
      (Bounds.Box.denseEvalNormMajorant_pos (rows index) box).le)
    (Fraction.Cast.Order.natCast_le_direct (Nat.zero_le count))

end Purelib.Polynomial.Dense.Gaussian.PowerSum
