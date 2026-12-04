module

public import Purelib.Polynomial.Dense.GaussianInt.Evaluation.Homogeneous.NaturalDenominator
import Purelib.Data.Gaussian.Field
import Purelib.Data.GaussianInt.Embedding
import Purelib.Data.List.Fold
import Purelib.Data.Int.Arithmetic
import Purelib.Data.List.Map
import Purelib.Data.Nat.BitWidth
import Purelib.Data.Rat.Fraction.Cast
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Tactic.Ring

/-! # Homogeneous evaluation by adjacent coefficient blocks -/

namespace Purelib.Polynomial.Dense.GaussianInt.Evaluation.Homogeneous.NaturalDenominator

open Purelib.Data
open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Purelib.Polynomial
open _root_.Purelib.Polynomial.Dense.Basic.DensePolynomial (evalCoeffs evalCoeffs_cons_expansion)
open _root_.Purelib.Polynomial.Dense.GaussianInt.Evaluation (evalIntegers)
open Basic.Canonical.Fraction (NaturalDenominator)

/-- The retained positive natural denominator in the Gaussian field. -/
private def denominatorValue (fraction : NaturalDenominator) : Canonical :=
  GaussianInt.toGaussian (GaussianInt.ofNat fraction.denominator)

/-- A positive retained natural denominator gives a nonzero Gaussian. -/
private theorem denominatorValue_ne (fraction : NaturalDenominator) : denominatorValue fraction ≠ 0 := by
  intro zero
  unfold denominatorValue at zero
  rw [GaussianInt.toGaussian_ofNat] at zero
  exact (Nat.ne_of_gt fraction.denominatorPositive)
    (Fraction.Cast.Compatibility.natCast_injective_direct (congrArg Canonical.re zero))

/-- An arbitrary initial scalar contributes its exact shift to the original Horner evaluation. -/
private theorem foldFrom (point : Canonical) (coefficients : List Canonical) (initial : Canonical) :
    coefficients.foldl (fun value coefficient => value * point + coefficient) initial =
      initial * point ^ coefficients.length + evalCoeffs point coefficients := by
  induction coefficients generalizing initial with
  | nil =>
    change initial = initial * point ^ 0 + 0
    rw [pow_zero, Basic.mul_one, Basic.add_zero]
  | cons coefficient tail ih =>
    rw [List.foldl_cons, ih, evalCoeffs_cons_expansion, List.length_cons, pow_succ]
    ring1

/-- Concatenation places the second original table after the first in descending Horner order. -/
private theorem eval_append (point : Canonical) (left right : List GaussianInt) :
    evalIntegers point (left ++ right) =
      evalIntegers point left * point ^ right.length + evalIntegers point right := by
  unfold evalIntegers
  rw [List.Map.map_append]
  unfold evalCoeffs
  rw [List.Fold.foldl_append]
  exact (foldFrom point (right.map GaussianInt.toGaussian)
    ((left.map GaussianInt.toGaussian).foldl (fun value coefficient => value * point + coefficient) 0)).trans
      (by rw [List.Map.length_map]; rfl)

/-- The original homogeneous numerator times the denominator fits an exponent equal to the whole table length. -/
private theorem scaled (fraction : NaturalDenominator) (coefficients : List GaussianInt) :
    GaussianInt.toGaussian (homogeneousEval fraction.numerator fraction.denominator coefficients) *
      denominatorValue fraction = denominatorValue fraction ^ coefficients.length *
      evalIntegers fraction.value coefficients := by
  cases coefficients with
  | nil =>
    change (0 : Canonical) * denominatorValue fraction = denominatorValue fraction ^ 0 * 0
    rw [Basic.zero_mul, Basic.mul_zero]
  | cons coefficient remaining =>
    rw [homogeneousEval_cons_eq_scaled]
    unfold denominatorValue
    rw [GaussianInt.toGaussian_ofNat, List.length_cons, pow_succ]
    ring1

/-- The scaled original homogeneous coefficients combine by actual left and right block lengths. -/
private theorem homogeneous_append (fraction : NaturalDenominator) (left right : List GaussianInt) :
    homogeneousEval fraction.numerator fraction.denominator (left ++ right) =
      homogeneousEval fraction.numerator fraction.denominator left * fraction.numerator ^ right.length +
        (GaussianInt.ofNat fraction.denominator) ^ left.length *
          homogeneousEval fraction.numerator fraction.denominator right := by
  apply GaussianInt.toGaussian_injective
  apply Basic.Canonical.mul_right_cancel_of_nonzero (denominatorValue_ne fraction)
  rw [scaled, GaussianInt.toGaussian_add, GaussianInt.toGaussian_mul, GaussianInt.toGaussian_mul,
    GaussianInt.toGaussian_pow, GaussianInt.toGaussian_pow]
  have numerator : GaussianInt.toGaussian fraction.numerator = fraction.value * denominatorValue fraction :=
    fraction.value_mul_denominator.symm
  rw [numerator, Purelib.Algebra.Semiring.Normalization.product_pow, List.length_append, pow_add, eval_append]
  change _ = (_ * (fraction.value ^ right.length * denominatorValue fraction ^ right.length) +
    denominatorValue fraction ^ left.length * _) * denominatorValue fraction
  calc
    _ = (denominatorValue fraction ^ left.length * evalIntegers fraction.value left) *
          (fraction.value ^ right.length * denominatorValue fraction ^ right.length) +
        denominatorValue fraction ^ left.length *
          (denominatorValue fraction ^ right.length * evalIntegers fraction.value right) := by ring1
    _ = _ := by rw [← scaled fraction left, ← scaled fraction right]; ring1

/-- The displayed real Gaussian integers preserve natural products. -/
private theorem ofNat_mul (left right : Nat) :
    GaussianInt.ofNat (left * right) = GaussianInt.ofNat left * GaussianInt.ofNat right := by
  apply GaussianInt.ext
  · change ((left * right : Nat) : Int) = (left : Int) * (right : Int) - 0 * 0
    rw [Int.mul_zero, Int.Arithmetic.sub_zero, Int.natCast_mul]
  · change (0 : Int) = (left : Int) * 0 + 0 * (right : Int)
    rw [Int.mul_zero, Int.Arithmetic.zero_mul, Int.add_zero]

/-- The retained natural denominator power is the exact real Gaussian power used in the product. -/
private theorem ofNat_pow (denominator length : Nat) :
    GaussianInt.ofNat (denominator ^ length) = GaussianInt.ofNat denominator ^ length := by
  induction length with
  | zero => rfl
  | succ length ih => rw [Nat.pow_succ, ofNat_mul, ih, pow_succ]

/-- Retain a homogeneous value with the two powers at the whole table length. -/
private abbrev Block := GaussianInt × GaussianInt × Nat

/-- Evaluate adjacent sublists and combine their retained numerator and denominator powers. -/
private def block (fraction : NaturalDenominator) : Nat → List GaussianInt → Block
  | _, [] => (0, 1, 1)
  | _, [coefficient] => (coefficient, fraction.numerator, fraction.denominator)
  | 0, coefficient :: next :: remaining =>
    let coefficients := coefficient :: next :: remaining
    (homogeneousEval fraction.numerator fraction.denominator coefficients,
      fraction.numerator ^ coefficients.length, fraction.denominator ^ coefficients.length)
  | depth + 1, coefficient :: next :: remaining =>
    let coefficients := coefficient :: next :: remaining
    let middle := coefficients.length / 2
    let left := block fraction depth (coefficients.take middle)
    let right := block fraction depth (coefficients.drop middle)
    (left.1 * right.2.1 + GaussianInt.ofNat left.2.2 * right.1, left.2.1 * right.2.1, left.2.2 * right.2.2)

/-- Each balanced block returns the original value and exact whole-table powers. -/
private theorem block_eq (fraction : NaturalDenominator) : ∀ (depth : Nat) (coefficients : List GaussianInt),
    block fraction depth coefficients = (homogeneousEval fraction.numerator fraction.denominator coefficients,
      fraction.numerator ^ coefficients.length, fraction.denominator ^ coefficients.length)
  | 0, [] => rfl
  | 0, [coefficient] => by
    rw [block, homogeneousEval, homogeneousEval]
    simp only [List.length_nil, List.length_cons, pow_zero, Nat.zero_add, pow_one, mul_one, mul_zero, add_zero,
      -eq_self, -iff_self]
    rfl
  | 0, _ :: _ :: _ => rfl
  | _ + 1, [] => rfl
  | _ + 1, [coefficient] => by
    rw [block, homogeneousEval, homogeneousEval]
    simp only [List.length_nil, List.length_cons, pow_zero, Nat.zero_add, pow_one, mul_one, mul_zero, add_zero,
      -eq_self, -iff_self]
    rfl
  | depth + 1, coefficient :: next :: remaining => by
    let coefficients := coefficient :: next :: remaining
    let middle := coefficients.length / 2
    let left := coefficients.take middle
    let right := coefficients.drop middle
    have joined : left ++ right = coefficients := List.take_append_drop _ _
    have length : left.length + right.length = coefficients.length := by
      rw [← List.length_append, joined]
    have homogeneous := homogeneous_append fraction left right
    rw [joined] at homogeneous
    let first := block fraction depth left
    let last := block fraction depth right
    change (first.1 * last.2.1 + GaussianInt.ofNat first.2.2 * last.1,
      first.2.1 * last.2.1, first.2.2 * last.2.2) = _
    dsimp only [first, last]
    rw [block_eq fraction depth left, block_eq fraction depth right, ofNat_pow fraction.denominator left.length]
    change (homogeneousEval fraction.numerator fraction.denominator left * fraction.numerator ^ right.length +
      (GaussianInt.ofNat fraction.denominator) ^ left.length *
        homogeneousEval fraction.numerator fraction.denominator right,
      fraction.numerator ^ left.length * fraction.numerator ^ right.length,
      fraction.denominator ^ left.length * fraction.denominator ^ right.length) =
      (homogeneousEval fraction.numerator fraction.denominator coefficients,
        fraction.numerator ^ coefficients.length, fraction.denominator ^ coefficients.length)
    rw [← homogeneous, ← pow_add, ← pow_add, length]

/-- Evaluate the original homogeneous numerator and retain the full-table denominator power.

The adjacent block calculation shares its computed integer powers with the
returned denominator instead of exponentiating the input denominator again. -/
public def homogeneousEvalBalanced (fraction : NaturalDenominator) (coefficients : List GaussianInt) :
    GaussianInt × Nat :=
  let retained := block fraction (Nat.BitWidth.natWidth coefficients.length) coefficients
  (retained.1, retained.2.2)

/-- Both fields are the original homogeneous numerator and exact whole-table denominator power. -/
public theorem homogeneousEvalBalanced_eq (fraction : NaturalDenominator) (coefficients : List GaussianInt) :
    homogeneousEvalBalanced fraction coefficients =
      (homogeneousEval fraction.numerator fraction.denominator coefficients,
        fraction.denominator ^ coefficients.length) :=
  congrArg (fun retained : Block => (retained.1, retained.2.2))
    (block_eq fraction (Nat.BitWidth.natWidth coefficients.length) coefficients)

/-- The balanced numerator times the original denominator restores the full-length homogeneous identity. -/
public theorem homogeneousEvalBalanced_scaled (fraction : NaturalDenominator) (coefficients : List GaussianInt) :
    GaussianInt.toGaussian
        ((homogeneousEvalBalanced fraction coefficients).1 * GaussianInt.ofNat fraction.denominator) =
      (GaussianInt.toGaussian (GaussianInt.ofNat fraction.denominator)) ^ coefficients.length *
        evalIntegers fraction.value coefficients := by
  rw [homogeneousEvalBalanced_eq, GaussianInt.toGaussian_mul]
  exact scaled fraction coefficients

end Purelib.Polynomial.Dense.GaussianInt.Evaluation.Homogeneous.NaturalDenominator
