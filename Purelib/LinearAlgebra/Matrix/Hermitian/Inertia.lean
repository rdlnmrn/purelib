module

public import Purelib.LinearAlgebra.Matrix.Hermitian.Diagonalization
public import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring
import Purelib.Tactic.QuotientFreeOmega
meta import Purelib.Elab.ConstructiveInjectivity

/-! Finite sign counts of the actual diagonal of a Hermitian congruence. -/

public section

namespace Purelib.LinearAlgebra.Matrix.Hermitian

open Purelib.Data
open Gaussian.Basic (Canonical conj)
open Rat.Fraction (Rational)
open Purelib.LinearAlgebra renaming Matrix -> SquareMatrix

set_option genInjectivity false in
/-- Counts of positive, negative and zero entries in a finite real diagonal. -/
structure SignCounts where
  /-- Number of strictly positive entries. -/
  positive : Nat
  /-- Number of strictly negative entries. -/
  negative : Nat
  /-- Number of zero entries. -/
  zero : Nat
deriving @[expose] DecidableEq

constructive_injectivity SignCounts

namespace SignCounts

/-- A rational that is neither strictly negative nor strictly positive is zero. -/
theorem eq_zero_of_neither (value : Rational) (notNegative : ¬ value < 0)
    (notPositive : ¬ 0 < value) : value = 0 := by
  have nonnegative : 0 ≤ value := by
    by_cases h : 0 ≤ value
    · exact h
    · cases Rat.Fraction.Order.Basic.le_total value 0 with
      | inl upper => exact (notNegative ⟨upper, h⟩).elim
      | inr lower => exact (h lower).elim
  have nonpositive : value ≤ 0 := by
    by_cases h : value ≤ 0
    · exact h
    · cases Rat.Fraction.Order.Basic.le_total 0 value with
      | inl lower => exact (notPositive ⟨lower, h⟩).elim
      | inr upper => exact (h upper).elim
  exact Rat.Fraction.Order.Basic.le_antisymm value 0 nonpositive nonnegative

/-- Count the signs of an indexed finite family of rational values. -/
@[expose] def ofFamily : {n : Nat} → (Fin n → Rational) → SignCounts
  | 0, _ => ⟨0, 0, 0⟩
  | _ + 1, values =>
    let tail := ofFamily (fun index => values index.succ)
    if values 0 < 0 then ⟨tail.positive, tail.negative + 1, tail.zero⟩
    else if 0 < values 0 then ⟨tail.positive + 1, tail.negative, tail.zero⟩
    else ⟨tail.positive, tail.negative, tail.zero + 1⟩

/-- The three computed counts account for every original bounded index. -/
theorem ofFamily_total {n : Nat} (values : Fin n → Rational) :
    (ofFamily values).positive + (ofFamily values).negative + (ofFamily values).zero = n := by
  induction n with
  | zero => rfl
  | succ n previous =>
    have tail := previous (fun index => values index.succ)
    let counts := ofFamily (fun index : Fin n => values index.succ)
    change counts.positive + counts.negative + counts.zero = n at tail
    let selected : SignCounts := if values 0 < 0 then ⟨counts.positive, counts.negative + 1, counts.zero⟩
      else if 0 < values 0 then ⟨counts.positive + 1, counts.negative, counts.zero⟩
      else ⟨counts.positive, counts.negative, counts.zero + 1⟩
    change selected.positive + selected.negative + selected.zero = n + 1
    dsimp only [selected]
    by_cases negative : values 0 < 0
    · rw [ite_eq_left negative]
      dsimp only
      omega0
    · rw [ite_eq_right negative]
      by_cases positive : 0 < values 0
      · rw [ite_eq_left positive]
        dsimp only
        omega0
      · rw [ite_eq_right positive]
        dsimp only
        omega0

end SignCounts

namespace Diagonalization

/-- Count the signs of the real coordinates of this retained diagonal matrix. -/
@[expose] def signCounts {n : Nat} {matrix : SquareMatrix Canonical n}
    (result : Diagonalization matrix) : SignCounts :=
  SignCounts.ofFamily fun index => (result.diagonal index index).re

/-- The three sign counts of the retained diagonal total its original dimension. -/
theorem signCounts_total {n : Nat} {matrix : SquareMatrix Canonical n}
    (result : Diagonalization matrix) :
    result.signCounts.positive + result.signCounts.negative + result.signCounts.zero = n :=
  SignCounts.ofFamily_total _

/-- Every retained diagonal entry of a Hermitian matrix has zero imaginary coordinate. -/
theorem diagonal_entry_im_zero {n : Nat} {matrix : SquareMatrix Canonical n}
    (result : Diagonalization matrix) (hermitian : IsHermitian matrix) (index : Fin n) :
    (result.diagonal index index).im = 0 := by
  let entry := result.diagonal index index
  have fixed : entry.im = -entry.im := congrArg Canonical.im (result.diagonal_entry_conjugate hermitian index)
  apply Rat.Fraction.Field.mul_right_cancel_of_ne (show (2 : Rational) ≠ 0 by decide)
  calc
    entry.im * 2 = entry.im + entry.im := by ring1
    _ = -entry.im + entry.im := congrArg (fun x => x + entry.im) fixed
    _ = 0 * 2 := by ring1

end Diagonalization

end Purelib.LinearAlgebra.Matrix.Hermitian
