module

public import Purelib.Polynomial.Dense.GaussianInt.Evaluation
import Purelib.Polynomial.Ascending.Integer.Packing
import Purelib.Polynomial.Dense.Arithmetic
import Purelib.Data.Gaussian.Cast
import Purelib.Data.Gaussian.Constants
import Purelib.Data.GaussianInt.Embedding
import Purelib.Data.List.Fold
import Purelib.Data.List.Map
import Purelib.Data.List.Reverse
import Purelib.Data.Rat.Fraction.Cast
import Purelib.Tactic.Ring

/-! # Packed convolution of Gaussian-integer coefficients -/

namespace Purelib.Polynomial.Dense.GaussianInt.Multiplication

open Purelib.Data
open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Constants (imaginaryUnit)
open Purelib.Data.Rat
open Purelib.Polynomial.Ascending
open _root_.Purelib.Polynomial.Dense.Basic (DensePolynomial)
open _root_.Purelib.Polynomial.Dense.Basic.DensePolynomial (evalCoeffs eval_add eval_sub eval_scale)
open _root_.Purelib.Polynomial.Dense.GaussianInt.Evaluation (evalIntegers)

/-- Embed integers on the real axis without recursive addition. -/
private def realCoefficient (coordinate : Int) : Basic.Canonical :=
  ⟨Fraction.Cast.fromInt coordinate, 0⟩

/-- The direct integer embedding realizes the original Gaussian integer cast. -/
private theorem realCoefficient_eq (coordinate : Int) :
    realCoefficient coordinate = (coordinate : Basic.Canonical) := by
  apply Basic.ext
  · change Fraction.Cast.fromInt coordinate = (coordinate : Basic.Canonical).re
    rw [Cast.gaussian_int_re, Fraction.Cast.intCast_eq_fromInt]
  · exact (Cast.intCast_im coordinate).symm

/-- Each embedded Gaussian integer splits into the original two signed coordinates. -/
private theorem toGaussian_split (value : GaussianInt) :
    GaussianInt.toGaussian value = (value.re : Basic.Canonical) + imaginaryUnit * (value.im : Basic.Canonical) := by
  rw [← realCoefficient_eq, ← realCoefficient_eq]
  apply Basic.ext <;>
    simp only [GaussianInt.toGaussian, realCoefficient, Basic.add_re, Basic.add_im, Basic.mul_re, Basic.mul_im,
      imaginaryUnit, -eq_self, -iff_self] <;> ring1

/-- Appending one coefficient is the last step of descending Horner evaluation. -/
private theorem evalCoeffs_snoc (point : Basic.Canonical) (coefficients : List Basic.Canonical)
    (last : Basic.Canonical) :
    evalCoeffs point (coefficients ++ [last]) = point * evalCoeffs point coefficients + last := by
  unfold evalCoeffs
  rw [List.Fold.foldl_append]
  change coefficients.foldl (fun value coefficient => value * point + coefficient) 0 * point + last =
    point * coefficients.foldl (fun value coefficient => value * point + coefficient) 0 + last
  ring1

/-- Descending real polynomial cut from an ascending signed integer table. -/
private def realPolynomial (table : List Int) : DensePolynomial Basic.Canonical :=
  ⟨table.reverse.map realCoefficient⟩

/-- The exact real coefficient reversal evaluates by the original ascending integer evaluator. -/
private theorem eval_realPolynomial (table : List Int) (point : Basic.Canonical) :
    (realPolynomial table).eval point = Integer.Basic.eval table point := by
  induction table with
  | nil => rfl
  | cons head tail ih =>
    change evalCoeffs point ((head :: tail).reverse.map realCoefficient) =
      Integer.Basic.eval (head :: tail) point
    rw [List.Reverse.reverse_cons, List.Map.map_append]
    change evalCoeffs point (tail.reverse.map realCoefficient ++ [realCoefficient head]) = _
    rw [evalCoeffs_snoc]
    change point * (realPolynomial tail).eval point + realCoefficient head = _
    rw [ih, realCoefficient_eq, Integer.Basic.eval_cons]
    ring1

/-- The original ascending component tables evaluate to the same Gaussian as their joined embedding. -/
private theorem eval_split_reverse (table : List GaussianInt) (point : Basic.Canonical) :
    evalIntegers point table.reverse =
      Integer.Basic.eval (table.map GaussianInt.re) point +
        imaginaryUnit * Integer.Basic.eval (table.map GaussianInt.im) point := by
  induction table with
  | nil =>
    change (0 : Basic.Canonical) = 0 + imaginaryUnit * 0
    rw [mul_zero, zero_add]
  | cons first rest ih =>
    change evalCoeffs point ((first :: rest).reverse.map GaussianInt.toGaussian) =
      Integer.Basic.eval (first.re :: rest.map GaussianInt.re) point +
        imaginaryUnit * Integer.Basic.eval (first.im :: rest.map GaussianInt.im) point
    rw [List.Reverse.reverse_cons, List.Map.map_append]
    change evalCoeffs point (rest.reverse.map GaussianInt.toGaussian ++ [GaussianInt.toGaussian first]) = _
    rw [evalCoeffs_snoc]
    change point * evalIntegers point rest.reverse + GaussianInt.toGaussian first = _
    rw [ih, toGaussian_split, Integer.Basic.eval_cons, Integer.Basic.eval_cons]
    ring1

/-- Convolve using packed signed-integer products of the four actual component tables.

The output is the original descending Gaussian polynomial with the
Gaussian-integer result coefficients embedded exactly once. -/
public def multiply (left right : List GaussianInt) : DensePolynomial Basic.Canonical :=
  let a := left.reverse
  let b := right.reverse
  let ar := a.map GaussianInt.re
  let ai := a.map GaussianInt.im
  let br := b.map GaussianInt.re
  let bi := b.map GaussianInt.im
  let real := Integer.Basic.sub
    (Integer.Basic.Packing.multiply ar br) (Integer.Basic.Packing.multiply ai bi)
  let imaginary := Integer.Basic.Certificate.add
    (Integer.Basic.Packing.multiply ar bi) (Integer.Basic.Packing.multiply ai br)
  realPolynomial real + (realPolynomial imaginary).scale imaginaryUnit

/-- Packed Gaussian convolution evaluates to the product of the two original evaluations. -/
public theorem eval_multiply (left right : List GaussianInt) (point : Basic.Canonical) :
    (multiply left right).eval point = evalIntegers point left * evalIntegers point right := by
  have leftEval := eval_split_reverse left.reverse point
  have rightEval := eval_split_reverse right.reverse point
  rw [List.Reverse.reverse_reverse] at leftEval rightEval
  unfold multiply
  dsimp only
  simp only [eval_add, eval_scale, eval_realPolynomial, Integer.Basic.eval_sub,
    Integer.Basic.eval_add, Integer.Basic.Packing.multiply_eq,
    Integer.Basic.eval_mul, leftEval, rightEval, -eq_self, -iff_self]
  have imagSquare : imaginaryUnit * imaginaryUnit = -1 := by decide +kernel
  have product (x y z w : Basic.Canonical) :
      x * z - y * w + imaginaryUnit * (x * w + y * z) = (x + imaginaryUnit * y) * (z + imaginaryUnit * w) := by
    calc
      _ = x * z + imaginaryUnit * (x * w + y * z) + (imaginaryUnit * imaginaryUnit) * (y * w) := by
        rw [imagSquare]
        ring1
      _ = _ := by ring1
  exact product _ _ _ _

end Purelib.Polynomial.Dense.GaussianInt.Multiplication
