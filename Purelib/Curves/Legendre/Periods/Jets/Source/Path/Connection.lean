module

public import Purelib.Curves.Hyperelliptic.Differentials.Basis.Parameter.Connection
public import Purelib.Curves.Legendre.Periods.Fibre
public import Purelib.Curves.Legendre.Periods.Jets.Specification
import Purelib.Curves.Hyperelliptic.Differentials.OddPower.Derivative.Parameter
import Purelib.Data.Fin.Two
import Purelib.Polynomial.Dense.Gaussian.Evaluation
import Purelib.Polynomial.Dense.Gaussian.Extensionality
import Purelib.Tactic.Ring

/-! # The Legendre frame and its original first derivative in the parameter connection -/

public section

namespace Purelib.Curves.Legendre.Periods.Jets.Source

open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.InfinityCoefficients (Jet)
open Purelib.Curves.Hyperelliptic.Differentials.Basis
open Purelib.Curves.Hyperelliptic.Differentials.OddPower.Basic (OddPowerDifferential)
open Purelib.Curves.Hyperelliptic.Differentials.OddPower.Derivative
open Purelib.Curves.Legendre.PicardFuchs
open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Dense.Basic.DensePolynomial
open Purelib.Polynomial.Dense.Bivariate
open Purelib.Polynomial.Dense.Bivariate.Basic (GaussianBivariate)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)

/-- The original four Legendre spatial coefficients as polynomials in the moving parameter. -/
@[expose] def connectionFamily : GaussianBivariate :=
  ⟨[⟨[1]⟩, ⟨[-1, -1]⟩, ⟨[1, 0]⟩, ⟨[]⟩]⟩

/-- Specialization is the literal original finite Legendre coefficient table, including the constant slot. -/
theorem connectionFamily_atInner (parameter : Canonical) :
    Specialization.atInner parameter connectionFamily = Paths.polynomial parameter := by
  apply Dense.Basic.DensePolynomial.ext
  change ([(⟨[1]⟩ : CoefficientPolynomial).eval parameter, (⟨[-1, -1]⟩ : CoefficientPolynomial).eval parameter,
    (⟨[1, 0]⟩ : CoefficientPolynomial).eval parameter, (⟨[]⟩ : CoefficientPolynomial).eval parameter]) =
    [1, -(1 + parameter), parameter, 0]
  have leading : (⟨[1]⟩ : CoefficientPolynomial).eval parameter = 1 := by
    change 0 * parameter + 1 = _
    ring1
  have quadratic : (⟨[-1, -1]⟩ : CoefficientPolynomial).eval parameter = -(1 + parameter) := by
    change (0 * parameter + -1) * parameter + -1 = _
    ring1
  have linear : (⟨[1, 0]⟩ : CoefficientPolynomial).eval parameter = parameter := by
    change (0 * parameter + 1) * parameter + 0 = _
    ring1
  rw [leading, quadratic, linear]
  rfl

/-- Keep the actual original frame curve and its squarefree witness as an admitted connection fibre. -/
@[expose] def connectionFibre {parameter : Canonical} (frame : Paths.Frame parameter) :
    Parameter.Fibre (genus := 1) connectionFamily parameter :=
  ⟨Fibre.frameCurve frame, (Fibre.frameCurve_polynomial frame).trans (connectionFamily_atInner parameter).symm⟩

/-- The original degree-three frame admits the connection without an even infinity correction. -/
theorem connectionLeading {parameter : Canonical} (frame : Paths.Frame parameter) :
    Parameter.EvenLeading connectionFamily parameter (connectionFibre frame) :=
  fun even => (show (3 : Nat) ≠ 4 by decide +kernel) even |>.elim

/-- The finite parameter derivative of the original cubic has the original first-row factor with reversed sign. -/
theorem connectionFamily_inner_eval (parameter point : Canonical) :
    (Specialization.atInner parameter (Bivariate.Derivative.inner connectionFamily)).eval point =
      -Polynomials.basePolynomial.eval point := by
  change (((0 * point + 0) * point + (0 * parameter + -1)) * point +
    (0 * parameter + 1)) * point + 0 = _
  rw [Polynomials.basePolynomial_eval]
  ring1

/-- The genus-one odd canonical basis on the actual frame recovers the two original Legendre numerator rows. -/
theorem connectionColumn {parameter : Canonical} (frame : Paths.Frame parameter)
    (jet : Jet (Fibre.frameCurve frame)) (coordinate : Fin 2) :
    column (Fibre.frameCurve frame) jet coordinate = Specification.valueNumerator coordinate := by
  rcases Purelib.Data.Fin.Two.finTwo_cases coordinate with zero | one
  · subst coordinate
    rfl
  · subst coordinate
    rw [Specification.valueNumerator, ite_eq_right (by decide +kernel : (1 : Fin 2) ≠ 0)]
    rfl

/-- The generic row-zero coefficient is the actual original Legendre first derivative specification.

This equality uses the retained degree and coefficient tables of the original
frame. The scale, numerator, reciprocal exponent and cached coefficient
expression therefore refer to the same actual stage channel.
-/
theorem connectionFirstSpecification {parameter : Canonical} (frame : Paths.Frame parameter)
    (jet : Jet (Fibre.frameCurve frame)) (coordinate : Fin 2) :
    Parameter.columnDifferential connectionFamily parameter (connectionFibre frame) jet coordinate =
      Specification.firstDerivativeSpecification parameter coordinate := by
  have degree : (connectionFibre frame).val.polynomial.natDegree = 2 * 1 + 1 :=
    Paths.polynomial_natDegree parameter
  let genericNumerator := Parameter.columnDifferential connectionFamily parameter (connectionFibre frame) jet
    coordinate |>.numerator
  have numerator : genericNumerator = Specification.firstDerivativeNumerator coordinate := by
    unfold genericNumerator
    change (Parameter.differential connectionFamily parameter (connectionFibre frame)
      (Parameter.columnFamily connectionFamily parameter (connectionFibre frame) jet coordinate) 0 1).numerator = _
    rw [Parameter.columnFamily_odd connectionFamily parameter (connectionFibre frame) jet coordinate degree,
      Parameter.oddColumnFamily_derivative_numerator connectionFamily parameter (connectionFibre frame)
        jet coordinate 1 degree]
    apply Dense.Gaussian.Extensionality.gaussian_normalized_eq_of_eval_eq (normalize_scale _ _)
    · rcases Purelib.Data.Fin.Two.finTwo_cases coordinate with zero | one
      · subst coordinate
        rfl
      · subst coordinate
        rw [Specification.firstDerivativeNumerator, ite_eq_right (by decide +kernel : (1 : Fin 2) ≠ 0)]
        rfl
    · intro point
      rw [eval_scale, eval_mul, connectionFamily_inner_eval]
      change -1 * ((column (Fibre.frameCurve frame) jet coordinate).eval point *
        -Polynomials.basePolynomial.eval point) = _
      rw [connectionColumn frame jet coordinate]
      rcases Purelib.Data.Fin.Two.finTwo_cases coordinate with zero | one
      · subst coordinate
        rw [Specification.valueNumerator, Specification.firstDerivativeNumerator, ite_eq_left rfl, ite_eq_left rfl,
          Dense.Gaussian.Evaluation.constantOnePolynomial_eval]
        ring1
      · subst coordinate
        rw [Specification.valueNumerator, Specification.firstDerivativeNumerator,
          ite_eq_right (by decide +kernel : (1 : Fin 2) ≠ 0), ite_eq_right (by decide +kernel : (1 : Fin 2) ≠ 0),
          Dense.Gaussian.Evaluation.coordinatePolynomial_eval,
          Polynomials.basePolynomial_eval, Polynomials.weightedBasePolynomial_eval]
        ring1
  change OddPowerDifferential.ofCoefficients (Paths.polynomial parameter) genericNumerator 1
    (1 / 2 : Canonical) = _
  rw [numerator]
  rfl

end Purelib.Curves.Legendre.Periods.Jets.Source

end
