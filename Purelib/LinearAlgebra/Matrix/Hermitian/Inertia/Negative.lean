module
import Purelib.Algebra.Ring.Multiplication

public import Purelib.LinearAlgebra.Matrix.Hermitian.Inertia.Positive
import Purelib.LinearAlgebra.Matrix.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.QuotientFreeOmega

/-! Negative and zero inertia of retained Hermitian diagonalizations. -/

public section

namespace Purelib.LinearAlgebra.Matrix.Hermitian.SignCounts

open Purelib.Data
open Rat.Fraction (Rational)
open Gaussian.Basic (Canonical)
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Matrix (matrix_ext)
open Multiplication (mul)

/-- Strict negativity of a rational is strict positivity of its negation. -/
theorem negative_iff_neg_positive (value : Rational) : value < 0 ↔ 0 < -value := by
  constructor
  · intro negative
    have result := Rat.Fraction.Order.Arithmetic.neg_lt_neg_direct negative
    rw [neg_zero] at result
    exact result
  · intro positive
    have result := Rat.Fraction.Order.Arithmetic.neg_lt_neg_direct positive
    rw [neg_zero, neg_neg] at result
    exact result

/-- Pointwise equal rational families give equal counts without identifying the functions. -/
theorem ofFamily_congr {n : Nat} (left right : Fin n → Rational)
    (equal : ∀ index, left index = right index) : ofFamily left = ofFamily right := by
  induction n with
  | zero => rfl
  | succ n previous =>
    let leftTail := ofFamily (fun index : Fin n => left index.succ)
    let rightTail := ofFamily (fun index : Fin n => right index.succ)
    have tailEqual : leftTail = rightTail := previous _ _ (fun index => equal index.succ)
    change (if left 0 < 0 then ⟨leftTail.positive, leftTail.negative + 1, leftTail.zero⟩
      else if 0 < left 0 then ⟨leftTail.positive + 1, leftTail.negative, leftTail.zero⟩
      else ⟨leftTail.positive, leftTail.negative, leftTail.zero + 1⟩ : SignCounts) =
      (if right 0 < 0 then ⟨rightTail.positive, rightTail.negative + 1, rightTail.zero⟩
      else if 0 < right 0 then ⟨rightTail.positive + 1, rightTail.negative, rightTail.zero⟩
      else ⟨rightTail.positive, rightTail.negative, rightTail.zero + 1⟩ : SignCounts)
    rw [equal 0, tailEqual]

/-- Negating each original rational exchanges its positive and negative counts. -/
theorem positive_neg_eq_negative {n : Nat} (values : Fin n → Rational) :
    (ofFamily fun index => -values index).positive = (ofFamily values).negative := by
  induction n with
  | zero => rfl
  | succ n previous =>
    let tail := ofFamily (fun index : Fin n => values index.succ)
    let negTail := ofFamily (fun index : Fin n => -values index.succ)
    have tailEqual : negTail.positive = tail.negative := previous (fun index => values index.succ)
    change (if -values 0 < 0 then ⟨negTail.positive, negTail.negative + 1, negTail.zero⟩
      else if 0 < -values 0 then ⟨negTail.positive + 1, negTail.negative, negTail.zero⟩
      else ⟨negTail.positive, negTail.negative, negTail.zero + 1⟩ : SignCounts).positive =
      (if values 0 < 0 then ⟨tail.positive, tail.negative + 1, tail.zero⟩
      else if 0 < values 0 then ⟨tail.positive + 1, tail.negative, tail.zero⟩
      else ⟨tail.positive, tail.negative, tail.zero + 1⟩ : SignCounts).negative
    by_cases negative : values 0 < 0
    · have negPositive : 0 < -values 0 := (negative_iff_neg_positive _).mp negative
      have negNotNegative : ¬ -values 0 < 0 := fun opposite => opposite.2 negPositive.1
      rw [ite_eq_right negNotNegative, ite_eq_left negPositive, ite_eq_left negative]
      exact congrArg (· + 1) tailEqual
    · have negNotPositive : ¬ 0 < -values 0 := fun sign => negative ((negative_iff_neg_positive _).mpr sign)
      rw [ite_eq_right negNotPositive, ite_eq_right negative]
      by_cases negNegative : -values 0 < 0
      · rw [ite_eq_left negNegative]
        by_cases positive : 0 < values 0
        · rw [ite_eq_left positive]
          exact tailEqual
        · rw [ite_eq_right positive]
          exact tailEqual
      · rw [ite_eq_right negNegative]
        by_cases positive : 0 < values 0
        · rw [ite_eq_left positive]
          exact tailEqual
        · rw [ite_eq_right positive]
          exact tailEqual

/-- Entrywise negation is the existing scalar multiplication by negative one. -/
private theorem neg_eq_scale {n : Nat} (matrix : SquareMatrix Canonical n) :
    SquareMatrix.Arithmetic.neg matrix = SquareMatrix.Arithmetic.scale (-1) matrix := by
  apply matrix_ext
  intro row column
  rw [SquareMatrix.Arithmetic.neg_apply, SquareMatrix.Arithmetic.scale_apply,
    Purelib.Algebra.Ring.Multiplication.neg_mul, one_mul]

/-- Congruence of a negated matrix is the negation of the original congruence. -/
private theorem neg_congruence {n : Nat} (matrix basis : SquareMatrix Canonical n) :
    mul (mul (adjoint basis) (SquareMatrix.Arithmetic.neg matrix)) basis =
      SquareMatrix.Arithmetic.neg (mul (mul (adjoint basis) matrix) basis) := by
  rw [neg_eq_scale matrix, SquareMatrix.Arithmetic.mul_scale, SquareMatrix.Arithmetic.scale_mul, ← neg_eq_scale]

/-- Negating a diagonal matrix preserves its off-diagonal zero equations. -/
private theorem neg_diagonal {n : Nat} {matrix : SquareMatrix Canonical n} (diagonal : IsDiagonal matrix) :
    IsDiagonal (SquareMatrix.Arithmetic.neg matrix) := by
  intro row column different
  rw [SquareMatrix.Arithmetic.neg_apply, diagonal row column different, neg_zero]

/-- The original negative count cannot increase under an adjoint congruence of real diagonals. -/
theorem negative_congruence_le {n : Nat} (first second basis : SquareMatrix Canonical n)
    (firstDiagonal : IsDiagonal first) (secondDiagonal : IsDiagonal second)
    (firstReal : ∀ index, (first index index).im = 0)
    (secondReal : ∀ index, (second index index).im = 0)
    (congruence : mul (mul (adjoint basis) second) basis = first) :
    (ofFamily fun index => (first index index).re).negative ≤
      (ofFamily fun index => (second index index).re).negative := by
  have firstNegReal (index : Fin n) : (SquareMatrix.Arithmetic.neg first index index).im = 0 := by
    rw [SquareMatrix.Arithmetic.neg_apply, Gaussian.Basic.neg_im, firstReal index, neg_zero]
  have secondNegReal (index : Fin n) : (SquareMatrix.Arithmetic.neg second index index).im = 0 := by
    rw [SquareMatrix.Arithmetic.neg_apply, Gaussian.Basic.neg_im, secondReal index, neg_zero]
  have negated : mul (mul (adjoint basis) (SquareMatrix.Arithmetic.neg second)) basis =
      SquareMatrix.Arithmetic.neg first := by
    rw [neg_congruence, congruence]
  have bound := positive_congruence_le (SquareMatrix.Arithmetic.neg first) (SquareMatrix.Arithmetic.neg second) basis
    (neg_diagonal firstDiagonal) (neg_diagonal secondDiagonal) firstNegReal secondNegReal negated
  have firstCounts := congrArg SignCounts.positive (ofFamily_congr
    (fun index => (SquareMatrix.Arithmetic.neg first index index).re) (fun index => -(first index index).re)
    (fun index => by rw [SquareMatrix.Arithmetic.neg_apply, Gaussian.Basic.neg_re]))
  have secondCounts := congrArg SignCounts.positive (ofFamily_congr
    (fun index => (SquareMatrix.Arithmetic.neg second index index).re) (fun index => -(second index index).re)
    (fun index => by rw [SquareMatrix.Arithmetic.neg_apply, Gaussian.Basic.neg_re]))
  rw [firstCounts, secondCounts, positive_neg_eq_negative, positive_neg_eq_negative] at bound
  exact bound

end Purelib.LinearAlgebra.Matrix.Hermitian.SignCounts

namespace Purelib.LinearAlgebra.Matrix.Hermitian.Diagonalization

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Multiplication (mul)

/-- Two retained diagonalizations of one Hermitian matrix have the same negative count. -/
theorem negativeCount_eq {n : Nat} {matrix : SquareMatrix Canonical n}
    (hermitian : IsHermitian matrix) (first second : Diagonalization matrix) :
    first.signCounts.negative = second.signCounts.negative := by
  have compare (left right : Diagonalization matrix) : left.signCounts.negative ≤ right.signCounts.negative := by
    let basis := mul right.basisInverse.inverse left.basis
    have related : mul (mul (adjoint basis) right.diagonal) basis = left.diagonal := by
      dsimp only [basis]
      rw [congruence_mul, right.inverse_congruence, left.congruence]
    exact SignCounts.negative_congruence_le left.diagonal right.diagonal basis
      left.diagonal_valid right.diagonal_valid (left.diagonal_entry_im_zero hermitian)
      (right.diagonal_entry_im_zero hermitian) related
  exact Nat.le_antisymm (compare first second) (compare second first)

/-- Two retained diagonalizations of one Hermitian matrix have the same zero count. -/
theorem zeroCount_eq {n : Nat} {matrix : SquareMatrix Canonical n}
    (hermitian : IsHermitian matrix) (first second : Diagonalization matrix) :
    first.signCounts.zero = second.signCounts.zero := by
  have positive := positiveCount_eq hermitian first second
  have negative := negativeCount_eq hermitian first second
  have firstTotal := first.signCounts_total
  have secondTotal := second.signCounts_total
  omega0

/-- The complete sign counts are independent of the retained Hermitian diagonalization. -/
theorem signCounts_eq {n : Nat} {matrix : SquareMatrix Canonical n}
    (hermitian : IsHermitian matrix) (first second : Diagonalization matrix) :
    first.signCounts = second.signCounts := by
  cases left : first.signCounts with
  | mk positive negative zeros =>
    cases right : second.signCounts with
    | mk otherPositive otherNegative otherZero =>
      have hp := positiveCount_eq hermitian first second
      have hn := negativeCount_eq hermitian first second
      have hz := zeroCount_eq hermitian first second
      rw [left, right] at hp hn hz
      cases hp
      cases hn
      cases hz
      rfl

end Purelib.LinearAlgebra.Matrix.Hermitian.Diagonalization
