module

public import Purelib.Polynomial.Dense.Gaussian.Bounds.Box
import Purelib.Data.Gaussian.Fraction.NaturalDenominator.ScaledNumerator
import Purelib.Data.GaussianInt.Embedding
import Purelib.Data.GaussianInt.Norm.Basic
import Purelib.Data.List.Map
import Purelib.Data.Rat.Fraction.Cast
import Purelib.Data.Rat.Fraction.Field
import Purelib.Polynomial.Dense.Gaussian.Denominator.Clearing.LCM
import Purelib.Polynomial.Dense.Integer.Homogeneous
import Purelib.Tactic.Ring

/-! # Cleared arithmetic for the exact dense Gaussian box value bound -/

namespace Purelib.Polynomial.Dense.Gaussian.Bounds.Box

open Purelib
open Purelib.Data
open Purelib.Data.Gaussian
open Purelib.Data.Rat
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial
open _root_.Purelib.Polynomial.Dense.Integer
open _root_.Purelib.Polynomial.Dense.Basic.DensePolynomial (evalCoeffs evalCoeffs_cons_expansion)
open _root_.Purelib.Polynomial.Dense.Gaussian.Denominator.Clearing
open Gaussian.Fraction.NaturalDenominator.ScaledNumerator
  (scaledGaussianCoefficient toGaussian_scaledGaussianCoefficient)

/-- The integer Horner weight of a cleared Gaussian coefficient. -/
private def integerWeight (coefficient : GaussianInt) : Int := (2 : Int) * (GaussianInt.normNat coefficient : Int)

/-- The original Horner weight of a Gaussian coefficient. -/
private def weight (coefficient : Basic.Canonical) : Fraction.Rational := 2 * Norm.Basic.normSq coefficient

/-- The original bound fold's value is weighted scalar Horner evaluation with coefficient (2r). -/
private theorem fold_value (coefficients : List Basic.Canonical) (radius : Fraction.Rational)
    (initial : Bounds.Horner) :
    (coefficients.foldl (Horner.step radius) initial).value =
      (coefficients.map weight).foldl (fun prior coefficient => prior * (2 * radius) + coefficient) initial.value := by
  induction coefficients generalizing initial with
  | nil => rfl
  | cons coefficient rest ih =>
    change (rest.foldl (Horner.step radius) (Horner.step radius initial coefficient)).value =
      (rest.map weight).foldl (fun prior entry => prior * (2 * radius) + entry)
        (initial.value * (2 * radius) + weight coefficient)
    rw [ih]
    have stepValue : (Horner.step radius initial coefficient).value =
        initial.value * (2 * radius) + weight coefficient := by
      unfold Horner.step weight
      ring1
    rw [stepValue]

/-- Scalar coefficient multiplication commutes with the original scalar evaluation. -/
private theorem eval_scale_coeffs (point factor : Fraction.Rational) (coefficients : List Fraction.Rational) :
    evalCoeffs point (coefficients.map (fun coefficient => factor * coefficient)) =
      factor * evalCoeffs point coefficients := by
  induction coefficients with
  | nil => change (0 : Fraction.Rational) = factor * 0; rw [mul_zero]
  | cons coefficient remaining ih =>
    rw [List.map_cons, evalCoeffs_cons_expansion, evalCoeffs_cons_expansion, List.Map.length_map, ih]
    ring1

/-- The real denominator-one embedding has quadrance equal to its squared value. -/
private theorem real_quadrance (scale : Nat) :
    Norm.Basic.normSq (⟨(scale : Fraction.Rational), 0⟩ : Basic.Canonical) = (scale : Fraction.Rational) ^ 2 := by
  rw [Norm.Basic.normSq_eq_canonical]
  change (scale : Fraction.Rational) * scale + 0 * 0 = (scale : Fraction.Rational) ^ 2
  rw [zero_mul, add_zero, pow_two]

/-- Every cleared integer weight is the original rational weight times the one shared squared denominator. -/
private theorem scaledWeight (scale : Nat) (coefficient : Basic.Canonical)
    (realDenominator : (Fraction.Basic.representative coefficient.re).den ∣ scale)
    (imaginaryDenominator : (Fraction.Basic.representative coefficient.im).den ∣ scale) :
    (integerWeight (scaledGaussianCoefficient scale coefficient) : Fraction.Rational) =
      (scale : Fraction.Rational) ^ 2 * weight coefficient := by
  let cleared := scaledGaussianCoefficient scale coefficient
  have bound := GaussianInt.normSq_toGaussian cleared
  rw [toGaussian_scaledGaussianCoefficient scale coefficient realDenominator imaginaryDenominator,
    Norm.Basic.normSq_mul, real_quadrance] at bound
  change ((2 * (GaussianInt.normNat cleared : Int) : Int) : Fraction.Rational) = _
  rw [Fraction.Cast.intCast_mul_direct, Int.cast_natCast, ← bound]
  change (2 : Fraction.Rational) * ((scale : Fraction.Rational) ^ 2 * Norm.Basic.normSq coefficient) =
    (scale : Fraction.Rational) ^ 2 * (2 * Norm.Basic.normSq coefficient)
  ring1

/-- Clearing preserves every original weighted coefficient in its current order. -/
private theorem scaledWeights (scale : Nat) (coefficients : List Basic.Canonical)
    (clears : ∀ coefficient ∈ coefficients, (Fraction.Basic.representative coefficient.re).den ∣ scale ∧
      (Fraction.Basic.representative coefficient.im).den ∣ scale) :
    (((coefficients.map (scaledGaussianCoefficient scale)).map integerWeight).map
      (fun coefficient : Int => (coefficient : Fraction.Rational))) =
      (coefficients.map weight).map (fun coefficient => (scale : Fraction.Rational) ^ 2 * coefficient) := by
  induction coefficients with
  | nil => rfl
  | cons coefficient remaining ih =>
    have paid := clears coefficient (.head remaining)
    have tail := ih (fun entry present => clears entry (.tail coefficient present))
    simp only [List.map_cons, -eq_self, -iff_self]
    rw [scaledWeight scale coefficient paid.1 paid.2, tail]

/-- Raising the retained natural denominator commutes with its rational cast. -/
private theorem castPower (scale power : Nat) :
    ((scale ^ power : Nat) : Fraction.Rational) = (scale : Fraction.Rational) ^ power := by
  induction power with
  | zero => rfl
  | succ power ih => rw [Nat.pow_succ, Fraction.Cast.natCast_mul_direct, ih, pow_succ]

/-- The existing homogeneous integer evaluator clears the retained rational point denominator. -/
private theorem homogeneousRead (point : Fraction.Rational) (coefficients : List Int) :
    (Homogeneous.homogeneousEval point.num point.den coefficients : Fraction.Rational) =
      (point.den : Fraction.Rational) ^ (coefficients.length - 1) *
        Homogeneous.evalIntegers point coefficients := by
  cases coefficients with
  | nil =>
    change (0 : Fraction.Rational) = (point.den : Fraction.Rational) ^ (0 - 1) * 0
    rw [mul_zero]
  | cons coefficient remaining =>
    have positive := (Fraction.Basic.representative point).den_pos
    have paid := Homogeneous.homogeneousEval_cons_eq_scaled point.num
      (den := point.den) positive coefficient remaining
    have display : (point.num : Fraction.Rational) / (point.den : Fraction.Rational) = point :=
      (Fraction.Cast.representative_eq_num_div_den point).symm
    rw [display] at paid
    exact paid

/-- Read the original scalar box majorant from integer weight evaluation with one final rational division.

The least common coefficient denominator is shared by all coefficient
quadrances. The homogeneous integer evaluator also shares the displayed
box-radius denominator power across every term of the original fold. -/
public def denseEvalNormBoundCleared (polynomial : Dense.Basic.DensePolynomial Basic.Canonical) (box : Box) :
    Fraction.Rational :=
  let cleared := LCM.lcmClear polynomial.coeffs
  let radius := 2 * box.normSqBound
  let weights := cleared.coefficients.map integerWeight
  let numerator := Homogeneous.homogeneousEval radius.num radius.den weights
  let denominator := cleared.scale ^ 2 * radius.den ^ (weights.length - 1)
  Fraction.Cast.fromInt numerator / Fraction.Cast.fromInt (Int.ofNat denominator)

/-- The cleared evaluator returns exactly the original value field of the dense box Horner fold. -/
public theorem denseEvalNormBoundCleared_eq (polynomial : Dense.Basic.DensePolynomial Basic.Canonical) (box : Box) :
    denseEvalNormBoundCleared polynomial box = denseEvalNormBound polynomial box := by
  unfold denseEvalNormBoundCleared
  let radius := 2 * box.normSqBound
  let scale := LCM.lcmScale polynomial.coeffs
  let weights := (LCM.lcmClear polynomial.coeffs).coefficients.map integerWeight
  let numerator := Homogeneous.homogeneousEval radius.num radius.den weights
  let denominator := scale ^ 2 * radius.den ^ (weights.length - 1)
  change Fraction.Cast.fromInt numerator / Fraction.Cast.fromInt (Int.ofNat denominator) = _
  have castDenominator : Fraction.Cast.fromInt (Int.ofNat denominator) = (denominator : Fraction.Rational) := by
    rw [Int.ofNat_eq_natCast, Fraction.Cast.natCast_eq_fromInt]
  rw [← Fraction.Cast.intCast_eq_fromInt, castDenominator]
  change (Homogeneous.homogeneousEval radius.num radius.den weights : Fraction.Rational) /
    (denominator : Fraction.Rational) = _
  rw [homogeneousRead]
  have positive : 0 < denominator := Nat.mul_pos
    (Nat.pow_pos (LCM.lcmScale_pos polynomial.coeffs))
    (Nat.pow_pos (Fraction.Basic.representative radius).den_pos)
  have denominatorNonzero : (denominator : Fraction.Rational) ≠ 0 := by
    intro zero
    exact (Nat.ne_of_gt positive) (Fraction.Cast.Compatibility.natCast_injective_direct zero)
  have mapped := scaledWeights scale polynomial.coeffs (LCM.lcmScale_clears polynomial.coeffs)
  change (weights.map fun coefficient : Int => (coefficient : Fraction.Rational)) =
    (polynomial.coeffs.map weight).map (fun coefficient => (scale : Fraction.Rational) ^ 2 * coefficient) at mapped
  unfold Homogeneous.evalIntegers
  rw [mapped, eval_scale_coeffs]
  apply Fraction.Field.mul_right_cancel_of_ne denominatorNonzero
  rw [Fraction.Field.div_mul_cancel_of_ne _ _ denominatorNonzero]
  change _ = denseEvalNormBound polynomial box *
    ((scale ^ 2 * radius.den ^ (weights.length - 1) : Nat) : Fraction.Rational)
  rw [Fraction.Cast.natCast_mul_direct, castPower, castPower]
  have value : denseEvalNormBound polynomial box = evalCoeffs radius (polynomial.coeffs.map weight) := by
    unfold denseEvalNormBound denseHornerNormBounds
    exact fold_value polynomial.coeffs box.normSqBound ⟨0, 0⟩
  rw [value]
  ring1

end Purelib.Polynomial.Dense.Gaussian.Bounds.Box
