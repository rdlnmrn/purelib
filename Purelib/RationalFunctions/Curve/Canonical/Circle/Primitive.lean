module

public import Purelib.RationalFunctions.Curve.Canonical.Circle.Turning
public import Purelib.RationalFunctions.Ascending.Rational.Primitive.Pole
public import Purelib.RationalFunctions.Ascending.Rational.Arithmetic
import Purelib.Polynomial.Dense.Gaussian.LinearFactor
import Purelib.Data.Gaussian.RationalEmbedding
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-!
# Rational primitive obstruction for the original circle kernels

The original circle integrand and its exact half retain their coefficient
tables and simple imaginary poles. Each supplied original primitive
computation has a computed failed derivative reading in every proper interval.
-/

public section

namespace Purelib.RationalFunctions.Curve.Canonical.Circle

open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Ascending.Gaussian
open Purelib.Polynomial.Ascending.Rational
open Purelib.Polynomial.Dense.Gaussian.LinearFactor
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Purelib.RationalFunctions.Ascending.Rational.Basic.RationalPolynomial
open Purelib.Algebra.Field (ExplicitField)

/-- Retain the original circle integrand's exact coefficient conversions and displayed simple imaginary pole. -/
@[expose] def kernelPole : Primitive.Pole kernel :=
  let numerator := Dense.Evaluation.toDense (RationalEmbedding.Basic.ofRational kernel.numerator)
  let denominator := Dense.Evaluation.toDense (RationalEmbedding.Basic.ofRational kernel.denominator)
  Primitive.Pole.ofTables kernel numerator denominator rfl rfl (⟨0, 1⟩ : Canonical)
    (linearFactor (⟨0, -1⟩ : Canonical)) (by decide) (by decide) (by decide)

/-- Multiply the original circle kernel by the original constant-half rational expression. -/
@[expose] def halfKernel : RationalPolynomial :=
  let half := RationalPolynomial.ofPolynomial ⟨[1 / 2]⟩
  RationalPolynomial.mul kernel half

/-- The actual original multiplication retains numerator one and denominator one plus the parameter square. -/
theorem halfKernel_tables : halfKernel = ⟨⟨[1]⟩, ⟨[1, 0, 1]⟩⟩ := by
  have numerator : halfKernel.numerator = (⟨[1]⟩ : Basic.CoefficientPolynomial) := by
    apply congrArg Basic.CoefficientPolynomial.mk
    decide
  have denominator : halfKernel.denominator = (⟨[1, 0, 1]⟩ : Basic.CoefficientPolynomial) := by
    apply congrArg Basic.CoefficientPolynomial.mk
    decide
  exact congrArg₂ RationalPolynomial.mk numerator denominator

/-- The exact half of the original kernel retains its original denominator domain at every rational parameter. -/
theorem halfKernel_defined (parameter : Rational) :
    halfKernel.Defined (Gaussian.Cast.Path.ofCoordinate parameter) :=
  RationalPolynomial.mul_defined kernel (RationalPolynomial.ofPolynomial ⟨[1 / 2]⟩) _
    (kernel_defined parameter) (RationalPolynomial.ofPolynomial_defined _ _)

/-- The original half-kernel's Gaussian reading is exactly one over one plus the same rational parameter square. -/
theorem halfKernel_eval (parameter : Rational) :
    halfKernel.eval (Gaussian.Cast.Path.ofCoordinate parameter) =
      Gaussian.RationalEmbedding.PolynomialEmbedding.coordinate (1 / (1 + parameter ^ 2)) := by
  have halfReading : GaussianEvaluation.eval (⟨[1 / 2]⟩ : Basic.CoefficientPolynomial)
      (Gaussian.Cast.Path.ofCoordinate parameter) =
        Gaussian.RationalEmbedding.PolynomialEmbedding.coordinate (1 / 2) := by
    change Gaussian.Scale.scale (1 / 2) 1 + Gaussian.Cast.Path.ofCoordinate parameter * 0 = _
    rw [Gaussian.Basic.mul_zero, Gaussian.Basic.add_zero]
    rfl
  change (RationalPolynomial.mul kernel (RationalPolynomial.ofPolynomial ⟨[1 / 2]⟩)).eval _ = _
  rw [RationalPolynomial.mul_eval _ _ _ (kernel_defined parameter)
    (RationalPolynomial.ofPolynomial_defined _ _), kernel_eval, RationalPolynomial.ofPolynomial_eval, halfReading,
    ← Gaussian.RationalEmbedding.coordinate_mul]
  apply congrArg Gaussian.RationalEmbedding.PolynomialEmbedding.coordinate
  rw [ExplicitField.div_eq_mul_inv, ExplicitField.div_eq_mul_inv]
  have halfTimesTwo : (2 : Rational) * (1 / 2) = 1 := by decide
  calc
    2 * (1 + parameter ^ 2)⁻¹ * (1 / 2) = (2 * (1 / 2)) * (1 + parameter ^ 2)⁻¹ := by ring1
    _ = 1 * (1 + parameter ^ 2)⁻¹ := by rw [halfTimesTwo]

/-- Retain the exact half-kernel's original coefficient conversions and same displayed simple imaginary pole. -/
@[expose] def halfKernelPole : Primitive.Pole halfKernel :=
  let numerator := Dense.Evaluation.toDense (RationalEmbedding.Basic.ofRational halfKernel.numerator)
  let denominator := Dense.Evaluation.toDense (RationalEmbedding.Basic.ofRational halfKernel.denominator)
  Primitive.Pole.ofTables halfKernel numerator denominator rfl rfl (⟨0, 1⟩ : Canonical)
    (linearFactor (⟨0, -1⟩ : Canonical)) (by decide) (by decide) (by decide)

/-- Compute an actual failed derivative reading for any supplied original circle-kernel primitive computation. -/
@[expose] def kernelCounterexample {candidate : RationalPolynomial}
    (computation : Primitive.Computation kernel candidate)
    {a b : Rational} (less : a < b) (initial : Canonical) (defined : candidate.Defined initial) :
    Primitive.Counterexample computation a b :=
  Primitive.Counterexample.ofDefinedAt kernelPole computation less initial defined

/-- Compute a denominator-safe failed derivative reading for the original one-over-quadratic half-kernel. -/
@[expose] def halfKernelCounterexample {candidate : RationalPolynomial}
    (computation : Primitive.Computation halfKernel candidate) {a b : Rational} (less : a < b)
    (initial : Canonical) (defined : candidate.Defined initial) : Primitive.Counterexample computation a b :=
  Primitive.Counterexample.ofDefinedAt halfKernelPole computation less initial defined

/-- The original circle kernel has no original rational-primitive certificate with an original domain witness. -/
theorem no_kernel_primitive {candidate : RationalPolynomial} (certificate : Primitive.Certificate kernel candidate)
    (initial : Canonical) (defined : candidate.Defined initial) : False :=
  Primitive.Certificate.false_of_pole kernelPole certificate initial defined

/-- One over one plus the parameter square has no original rational-primitive certificate on a nonempty domain. -/
theorem no_halfKernel_primitive {candidate : RationalPolynomial}
    (certificate : Primitive.Certificate halfKernel candidate) (initial : Canonical)
    (defined : candidate.Defined initial) : False :=
  Primitive.Certificate.false_of_pole halfKernelPole certificate initial defined

end Purelib.RationalFunctions.Curve.Canonical.Circle
