module

public import Purelib.Integration.InverseModel.InverseModelDerivativeBounds
import Purelib.Polynomial.Dense.Gaussian.Bounds.Box.Refinement
import Purelib.Polynomial.Dense.Derivative
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian

/-! # Ambient derivative bounds for constant initial inverse models -/

namespace Purelib.Integration.InverseModel.InverseModelDerivativeBounds.DerivativeBounds

open Purelib
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Basic.Canonical (normSq)
open Purelib.Data.Nat.Positive (RootDegree)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial
open Dense.Gaussian
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Dense.Derivative (derivative)
open Clearance.Box.Region (RegionClearance)
open InverseRootPolynomial (Model)
open InverseRootPolynomial.Power (inverse)

/-- The zero derivative of a constant initial model leaves only the ambient forcing bound.

The finite reciprocal refinement retains the same initial polynomial and
clearance as its exact derivative cache. Bounding the denominator's
derivative on any enclosing box replaces the local box in the forcing
term, while keeping the reciprocal upper bound from the same clearance.
-/
public theorem constant_bound_le_of_refines {polynomial : CoefficientPolynomial} {box ambient : Box}
    {degree : RootDegree} (clearance : RegionClearance polynomial box)
    (initial : Model polynomial box degree) {value : Canonical}
    (constant : initial.value = Dense.Basic.DensePolynomial.constant value) (refines : box.Refines ambient) :
    (build clearance initial).bound ≤
      4 * normSq (inverse degree) * Bounds.Box.denseEvalNormBound (derivative polynomial) ambient *
        (1 + 4 / clearance.bound) ^ (degree.value + 1) := by
  let bounds := build clearance initial
  have zeroInitial : bounds.initialUpper = 0 := by
    calc
      bounds.initialUpper = Bounds.Box.denseEvalNormBound bounds.initialDerivative box := bounds.initialUpper_eq
      _ = Bounds.Box.denseEvalNormBound (derivative initial.value) box :=
        congrArg (fun current : CoefficientPolynomial => Bounds.Box.denseEvalNormBound current box)
          (Dense.Gaussian.Derivative.derivativeByCoefficients_eq initial.value)
      _ = Bounds.Box.denseEvalNormBound (derivative (Dense.Basic.DensePolynomial.constant value)) box :=
        congrArg (fun current : CoefficientPolynomial => Bounds.Box.denseEvalNormBound (derivative current) box)
          constant
      _ = Bounds.Box.denseEvalNormBound (0 : CoefficientPolynomial) box :=
        congrArg (fun current : CoefficientPolynomial => Bounds.Box.denseEvalNormBound current box)
          (Dense.Derivative.derivative_constant value)
      _ = 0 := rfl
  have polynomialUpper : bounds.polynomialUpper ≤ Bounds.Box.denseEvalNormBound (derivative polynomial) ambient :=
    (Bounds.Box.denseHornerNormBounds_mono (derivative polynomial) refines).1
  have fourInverse : 0 ≤ (4 : Rational) * normSq (inverse degree) :=
    Arithmetic.mul_nonneg_direct (by decide) (Purelib.Data.Gaussian.Basic.Canonical.normSq_nonneg _)
  have inverseUpper : 0 ≤ 1 + (4 : Rational) / clearance.bound :=
    add_nonneg (by decide) (Field.div_nonneg_direct (by decide) clearance.positive.le)
  have boundRead := bounds.bound_power_eq (inverse degree) rfl
  rw [zeroInitial, bounds.inverseUpper_eq, _root_.zero_add] at boundRead
  exact boundRead.trans_le (Arithmetic.mul_le_mul_of_nonneg_right_direct
    (Arithmetic.mul_le_mul_of_nonneg_left_direct polynomialUpper fourInverse)
    (Arithmetic.pow_nonneg_direct inverseUpper _))

end Purelib.Integration.InverseModel.InverseModelDerivativeBounds.DerivativeBounds
