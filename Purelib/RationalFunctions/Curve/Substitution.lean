module

import Purelib.Data.Rat.Fraction
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Cast
import Purelib.Data.Gaussian.Field
import Purelib.Data.Rat.Fraction.Field
import Purelib.Polynomial.Dense.Arithmetic
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Dense.Gaussian.Basic
public import Purelib.Polynomial.Dense.Gaussian.Components
public import Purelib.Polynomial.Dense.Gaussian.Substitution.Composition
public import Purelib.Polynomial.Dense.Multiplication
public import Purelib.RationalFunctions.Curve.Basic
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Polynomial.Dense.Basic

section
public section

/-!
# Finite rational curves and denominator-cleared polynomial evaluation

A rationally parameterized Gaussian curve is represented by two finite dense
Gaussian polynomials `N(t)` and `D(t)`.  Evaluation means `N(t) / D(t)` only
at an explicitly supplied nonzero denominator.  A Horner fold computes
`D(t)^n p(N(t)/D(t))` without division; its real and imaginary coefficient
polynomials are therefore suitable for finite gcd and Sturm calculations.
-/

namespace Purelib.RationalFunctions.Curve

open Purelib.Data
open Purelib.Polynomial

set_option genInjectivity false in
/-- Polynomial accumulators for denominator-cleared Horner evaluation.

The value accumulator represents the cleared partial substitution, and the denominator-power accumulator retains the
factor used to clear it. Both are finite dense Gaussian polynomials. -/
structure ClearingState where
  /-- The accumulated denominator-cleared polynomial value. -/ value :
    Basic.CanonicalCoefficients.CoefficientPolynomial
  /-- The accumulated power of the displayed denominator polynomial. -/ denominatorPower :
    Basic.CanonicalCoefficients.CoefficientPolynomial

constructive_injectivity ClearingState

/-- Initialize cleared Horner evaluation with zero value and unit denominator power.

Both accumulators retain the original constant dense polynomials. This is
the initial state of the finite coefficient fold. -/
@[expose] def ClearingState.initial : ClearingState :=
  ⟨0, DensePolynomial.constant 1⟩

/-- Advance denominator-cleared Horner evaluation by one Gaussian coefficient.

Multiply the retained denominator power by the denominator polynomial. The next value is the old value times the
numerator plus the coefficient times that next denominator power. -/
@[expose] def ClearingState.step
    (numerator denominator : Basic.CanonicalCoefficients.CoefficientPolynomial)
    (state : ClearingState) (coefficient : Gaussian.Basic.Canonical) : ClearingState :=
  let nextPower := state.denominatorPower * denominator
  { value := state.value * numerator + DensePolynomial.scale coefficient nextPower
    denominatorPower := nextPower }

/-- Fold the cleared Horner step over the polynomial's retained coefficient list.

The fold uses the curve's exact numerator and denominator polynomials, starting with zero value and unit denominator
power. -/
@[expose] def clearingState
    (p : Basic.CanonicalCoefficients.CoefficientPolynomial) (curve : RationalCurve) :
      ClearingState :=
  p.coeffs.foldl
    (ClearingState.step curve.numerator curve.denominator)
    ClearingState.initial

/-- Read the polynomial value from denominator-cleared Horner substitution. -/
@[expose] def clearedEval
    (p : Basic.CanonicalCoefficients.CoefficientPolynomial) (curve : RationalCurve) :
      (DensePolynomial
      Gaussian.Basic.Canonical) :=
  (clearingState p curve).value

/-- The cleared Horner fold preserves its evaluation invariant.

Assume the numerator evaluation equals the displayed affine value times the denominator evaluation. An initial
cleared-value identity then transports through the coefficient list to the corresponding scalar Horner fold. -/
private theorem fold_clearing_spec
    (numerator denominator : Basic.CanonicalCoefficients.CoefficientPolynomial)
    (parameterValue parameter : Gaussian.Basic.Canonical)
    (numeratorIdentity : numerator.eval parameter =
      parameterValue * denominator.eval parameter) :
    ∀ (coefficients : List Gaussian.Basic.Canonical) (state : ClearingState)
      (accumulator : Gaussian.Basic.Canonical),
      state.value.eval parameter =
          state.denominatorPower.eval parameter * accumulator →
      let final := coefficients.foldl
        (ClearingState.step numerator denominator) state
      final.value.eval parameter =
        final.denominatorPower.eval parameter *
          coefficients.foldl
            (fun value coefficient => value * parameterValue + coefficient)
            accumulator
  | [], state, accumulator, invariant => invariant
  | coefficient :: coefficients, state, accumulator, invariant => by
      simp only [List.foldl_cons]
      apply fold_clearing_spec numerator denominator parameterValue parameter
        numeratorIdentity coefficients
        (ClearingState.step numerator denominator state coefficient)
        (accumulator * parameterValue + coefficient)
      simp only [ClearingState.step, DensePolynomial.eval_add, DensePolynomial.eval_mul,
        DensePolynomial.eval_scale]
      rw [invariant, numeratorIdentity]
      ring1

/-- At a nonzero curve denominator, cleared substitution equals the retained denominator power times polynomial
evaluation.

Both polynomial accumulators are evaluated at the Gaussian embedding of the same rational parameter. The scalar
polynomial is evaluated at the curve's affine point. -/
theorem eval_clearedEval
    (p : Basic.CanonicalCoefficients.CoefficientPolynomial) (curve : RationalCurve)
    (parameter : Rat.Fraction.Rational)
    (denominatorNonzero : curve.denominatorAt parameter ≠ 0) :
    (clearedEval p curve).eval
        (Gaussian.Cast.Path.ofCoordinate parameter) =
      (clearingState p curve).denominatorPower.eval
          (Gaussian.Cast.Path.ofCoordinate parameter) *
        p.eval (curve.point parameter) := by
  let parameterGaussian :=
    Gaussian.Cast.Path.ofCoordinate parameter
  have numeratorIdentity : curve.numerator.eval parameterGaussian =
      curve.point parameter * curve.denominator.eval parameterGaussian := by
    change curve.numeratorAt parameter =
      (curve.numeratorAt parameter * (curve.denominatorAt parameter)⁻¹) *
        curve.denominatorAt parameter
    symm
    calc
      (curve.numeratorAt parameter * (curve.denominatorAt parameter)⁻¹) *
          curve.denominatorAt parameter =
          curve.numeratorAt parameter *
            ((curve.denominatorAt parameter)⁻¹ *
              curve.denominatorAt parameter) :=
        Gaussian.Basic.mul_assoc _ _ _
      _ = curve.numeratorAt parameter * 1 := by
        rw [Gaussian.Basic.Canonical.inv_mul_cancel _
          denominatorNonzero]
      _ = curve.numeratorAt parameter :=
        Gaussian.Basic.mul_one _
  have initialInvariant :
      ClearingState.initial.value.eval parameterGaussian =
        ClearingState.initial.denominatorPower.eval parameterGaussian * 0 := by
    rw [ClearingState.initial, DensePolynomial.eval_zero, DensePolynomial.eval_constant,
      Gaussian.Basic.mul_zero]
  exact fold_clearing_spec curve.numerator curve.denominator
    (curve.point parameter) parameterGaussian numeratorIdentity p.coeffs
    ClearingState.initial 0 initialInvariant

/-- A cleared Horner fold multiplies the initial denominator-power value by one denominator value per coefficient.

The exponent is the exact length of the retained coefficient list; numerator values and coefficient values do not affect
this accumulator. -/
private theorem fold_denominatorPower_eval
    (numerator denominator : Basic.CanonicalCoefficients.CoefficientPolynomial) (parameter :
      Gaussian.Basic.Canonical) :
    ∀ (coefficients : List Gaussian.Basic.Canonical) (state : ClearingState),
      (coefficients.foldl
          (ClearingState.step numerator denominator) state).denominatorPower.eval
            parameter =
        state.denominatorPower.eval parameter *
          denominator.eval parameter ^ coefficients.length
  | [], _state => by
      change _ = _ * 1
      exact (Gaussian.Basic.mul_one _).symm
  | _coefficient :: coefficients, state => by
      simp only [List.foldl_cons, List.length_cons]
      rw [fold_denominatorPower_eval numerator denominator parameter
        coefficients
          (ClearingState.step numerator denominator state _coefficient)]
      simp only [ClearingState.step, DensePolynomial.eval_mul, pow_succ]
      ring1

/-- The final denominator accumulator evaluates to the denominator value raised to the coefficient-list length. -/
theorem eval_denominatorPower
    (p : Basic.CanonicalCoefficients.CoefficientPolynomial) (curve : RationalCurve)
    (parameter : Rat.Fraction.Rational) :
    (clearingState p curve).denominatorPower.eval
        (Gaussian.Cast.Path.ofCoordinate parameter) =
      curve.denominatorAt parameter ^ p.coeffs.length := by
  change
    (p.coeffs.foldl
        (ClearingState.step curve.numerator curve.denominator)
          ClearingState.initial).denominatorPower.eval
          (Gaussian.Cast.Path.ofCoordinate parameter) = _
  rw [fold_denominatorPower_eval]
  simp only [ClearingState.initial, DensePolynomial.eval_constant,
    Gaussian.Basic.one_mul]
  rfl

/-- A nonzero initial denominator-power value remains nonzero throughout the fold.

The denominator evaluation is assumed nonzero at the fixed Gaussian parameter. Every step multiplies the accumulator by
that same nonzero value. -/
private theorem fold_denominatorPower_ne
    (numerator denominator : Basic.CanonicalCoefficients.CoefficientPolynomial) (parameter :
      Gaussian.Basic.Canonical)
    (denominatorNonzero : denominator.eval parameter ≠ 0) :
    ∀ (coefficients : List Gaussian.Basic.Canonical) (state : ClearingState),
      state.denominatorPower.eval parameter ≠ 0 →
      (coefficients.foldl
        (ClearingState.step numerator denominator) state).denominatorPower.eval
          parameter ≠ 0
  | [], _state, stateNonzero => stateNonzero
  | _coefficient :: coefficients, state, stateNonzero => by
      simp only [List.foldl_cons]
      apply fold_denominatorPower_ne numerator denominator parameter
        denominatorNonzero coefficients
        (ClearingState.step numerator denominator state _coefficient)
      simp only [ClearingState.step, DensePolynomial.eval_mul]
      exact Gaussian.Field.mul_ne_zero_direct
        stateNonzero denominatorNonzero

/-- At a nonzero curve denominator, the final denominator-power evaluation is nonzero. -/
theorem denominatorPower_eval_ne
    (p : Basic.CanonicalCoefficients.CoefficientPolynomial) (curve : RationalCurve)
    (parameter : Rat.Fraction.Rational)
    (denominatorNonzero : curve.denominatorAt parameter ≠ 0) :
    (clearingState p curve).denominatorPower.eval
        (Gaussian.Cast.Path.ofCoordinate parameter) ≠ 0 := by
  apply fold_denominatorPower_ne curve.numerator curve.denominator
    (Gaussian.Cast.Path.ofCoordinate parameter)
    denominatorNonzero p.coeffs ClearingState.initial
  simp only [ClearingState.initial, DensePolynomial.eval_constant]
  intro oneZero
  have realOneZero := congrArg Gaussian.Basic.re oneZero
  exact Rat.Fraction.Field.zero_ne_one realOneZero.symm

/-- Extract the real coordinate polynomial of the cleared substitution. -/
@[expose] def clearedReal
    (p : Basic.CanonicalCoefficients.CoefficientPolynomial) (curve : RationalCurve) :
      (DensePolynomial
      Rat.Fraction.Rational) :=
  Components.realPart (clearedEval p curve)

/-- Extract the imaginary coordinate polynomial of the cleared substitution. -/
@[expose] def clearedImag
    (p : Basic.CanonicalCoefficients.CoefficientPolynomial) (curve : RationalCurve) :
      (DensePolynomial
      Rat.Fraction.Rational) :=
  Components.imagPart (clearedEval p curve)

/-- At a nonzero denominator, both cleared coordinates vanish exactly when the original polynomial vanishes on the
curve.

The nonzero denominator-power evaluation can be cancelled from the exact cleared-substitution identity. The two
coordinate equalities express vanishing of the Gaussian cleared value. -/
theorem cleared_pair_zero_iff
    (p : Basic.CanonicalCoefficients.CoefficientPolynomial) (curve : RationalCurve)
    (parameter : Rat.Fraction.Rational)
    (denominatorNonzero : curve.denominatorAt parameter ≠ 0) :
    (clearedReal p curve).eval parameter = 0 ∧
        (clearedImag p curve).eval parameter = 0 ↔
      p.eval (curve.point parameter) = 0 := by
  have semantics := eval_clearedEval p curve parameter denominatorNonzero
  have powerNonzero :=
    denominatorPower_eval_ne p curve parameter denominatorNonzero
  constructor
  · rintro ⟨realZero, imaginaryZero⟩
    have clearedZero : (clearedEval p curve).eval
        (Gaussian.Cast.Path.ofCoordinate parameter) = 0 := by
      apply Gaussian.Basic.ext
      · change ((clearedEval p curve).eval
          (Gaussian.Cast.Path.ofCoordinate parameter)).re =
          (0 : Rat.Fraction.Rational)
        simpa only [clearedReal,
          Components.eval_realPart] using realZero
      · change ((clearedEval p curve).eval
          (Gaussian.Cast.Path.ofCoordinate parameter)).im =
          (0 : Rat.Fraction.Rational)
        simpa only [clearedImag,
          Components.eval_imagPart] using imaginaryZero
    rw [clearedZero] at semantics
    by_cases root : p.eval (curve.point parameter) = 0
    · exact root
    · have productNonzero :=
        Gaussian.Field.mul_ne_zero_direct
          powerNonzero root
      exact (productNonzero semantics.symm).elim
  · intro root
    have clearedZero : (clearedEval p curve).eval
        (Gaussian.Cast.Path.ofCoordinate parameter) = 0 := by
      rw [semantics, root,
        Gaussian.Basic.mul_zero]
    constructor
    · rw [clearedReal,
        Components.eval_realPart, clearedZero, Gaussian.Basic.zero_re]
    · rw [clearedImag,
        Components.eval_imagPart, clearedZero, Gaussian.Basic.zero_im]

namespace RationalCurve

/-- Precompose both original curve polynomials with the same retained Gaussian polynomial parameter map.

Both substituted tables are computed once in the existing curve owner. The
original source polynomials and the actual parameter map determine those
tables; mapped rational parameters and denominator domains remain explicit
premises of their readback laws.
-/
@[expose] def precompose (curve : RationalCurve) (map : Basic.CanonicalCoefficients.CoefficientPolynomial) :
    RationalCurve :=
  let numerator := Substitution.Composition.compose curve.numerator map
  let denominator := Substitution.Composition.compose curve.denominator map
  ⟨numerator, denominator⟩

/-- Read the same original numerator at the actual mapped rational parameter. -/
theorem numeratorAt_precompose (curve : RationalCurve) (map : Basic.CanonicalCoefficients.CoefficientPolynomial)
    (time mappedTime : Rat.Fraction.Rational)
    (mapped : map.eval (Gaussian.Cast.Path.ofCoordinate time) = Gaussian.Cast.Path.ofCoordinate mappedTime) :
    (curve.precompose map).numeratorAt time = curve.numeratorAt mappedTime := by
  dsimp only [precompose, numeratorAt]
  rewrite [Substitution.Composition.eval_compose, mapped]
  rfl

/-- Read the same original denominator at the same actual mapped rational parameter. -/
theorem denominatorAt_precompose (curve : RationalCurve) (map : Basic.CanonicalCoefficients.CoefficientPolynomial)
    (time mappedTime : Rat.Fraction.Rational)
    (mapped : map.eval (Gaussian.Cast.Path.ofCoordinate time) = Gaussian.Cast.Path.ofCoordinate mappedTime) :
    (curve.precompose map).denominatorAt time = curve.denominatorAt mappedTime := by
  dsimp only [precompose, denominatorAt]
  rewrite [Substitution.Composition.eval_compose, mapped]
  rfl

/-- Actual polynomial precomposition adopts the original denominator domain at the actual mapped parameter. -/
theorem denominatorAt_precompose_ne (curve : RationalCurve) (map : Basic.CanonicalCoefficients.CoefficientPolynomial)
    (time mappedTime : Rat.Fraction.Rational)
    (mapped : map.eval (Gaussian.Cast.Path.ofCoordinate time) = Gaussian.Cast.Path.ofCoordinate mappedTime)
    (defined : curve.denominatorAt mappedTime ≠ 0) : (curve.precompose map).denominatorAt time ≠ 0 := by
  rewrite [curve.denominatorAt_precompose map time mappedTime mapped]
  exact defined

/-- Actual polynomial precomposition reads the original quotient curve at the same mapped rational parameter. -/
theorem point_precompose (curve : RationalCurve) (map : Basic.CanonicalCoefficients.CoefficientPolynomial)
    (time mappedTime : Rat.Fraction.Rational)
    (mapped : map.eval (Gaussian.Cast.Path.ofCoordinate time) = Gaussian.Cast.Path.ofCoordinate mappedTime) :
    (curve.precompose map).point time = curve.point mappedTime := by
  dsimp only [point]
  rewrite [curve.numeratorAt_precompose map time mappedTime mapped,
    curve.denominatorAt_precompose map time mappedTime mapped]
  rfl

end RationalCurve

end Purelib.RationalFunctions.Curve

end
