module

public import Purelib.Curves.Legendre.Periods.Jets.Connection.Euler
import Purelib.Algebra.Field.ExplicitField
import Purelib.Algebra.FiniteSum.Fin.Rational
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Curves.Legendre.PicardFuchs.Connection
import Purelib.Data.Fin.Two
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Gaussian.Norm.Reciprocal
import Purelib.Data.Gaussian.Norm.Reciprocal.MixedDifference
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Two-point variation of the Legendre connection coefficients

The original symbolic matrix entries split into two poles. Common squared
distance floors at the original parameters bound the entry differences and
the full matrix difference. The same estimate applies after affine pullback.
-/

public section

namespace Purelib.Curves.Legendre.Periods.Jets.Connection

open Purelib
open Purelib.Algebra.Field (ExplicitField)
open Purelib.Algebra.FiniteSum.Fin (sumFin_congr sumFin_mul_left)
open Purelib.Algebra.FiniteSum.Fin.Rational (sumFin_two_constant)
open Purelib.Algebra.FiniteSum.Rational.Order.IndexedBudget (sumFin_le)
open Purelib.Curves.Legendre.PicardFuchs.Clearance (ParameterClearance)
open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Purelib.LinearAlgebra.Gaussian
open Purelib.LinearAlgebra.Matrix (matrixOfFn matrixOfFn_apply)

/-- The original connection entries split into reciprocals of twice the two singular-value differences.

Clearing the original denominator gives the same four symbolic numerators
on their original row and column indices. Both reciprocal guards come from
the actual parameter's clearance.
-/
private theorem matrix_entry_reciprocals {parameter : Canonical}
    (clearance : ParameterClearance parameter) (row column : Fin 2) :
    matrix parameter row column =
      if column = 0 then (2 * (1 - parameter))⁻¹
      else if row = 0 then -((2 * (1 - parameter))⁻¹ + (2 * parameter)⁻¹)
      else -(2 * (1 - parameter))⁻¹ := by
  let denominator := ParameterClearance.connectionDenominator parameter
  have twoNonzero : (2 : Canonical) ≠ 0 := by decide +kernel
  have oneCancel := ExplicitField.mul_inv_cancel (2 * (1 - parameter))
    (Field.mul_ne_zero_direct twoNonzero clearance.one_sub_parameter_ne_zero)
  have zeroCancel := ExplicitField.mul_inv_cancel (2 * parameter)
    (Field.mul_ne_zero_direct twoNonzero clearance.parameter_ne_zero)
  have nearOne : (2 * (1 - parameter))⁻¹ * denominator = parameter := by
    calc
      _ = ((2 * (1 - parameter)) * (2 * (1 - parameter))⁻¹) * parameter := by
        dsimp only [denominator, ParameterClearance.connectionDenominator]
        ring1
      _ = _ := by rewrite [oneCancel]; ring1
  have nearZero : (2 * parameter)⁻¹ * denominator = 1 - parameter := by
    calc
      _ = ((2 * parameter) * (2 * parameter)⁻¹) * (1 - parameter) := by
        dsimp only [denominator, ParameterClearance.connectionDenominator]
        ring1
      _ = _ := by rewrite [zeroCancel]; ring1
  apply Field.mul_right_cancel_of_ne clearance.connectionDenominator_ne_zero
  rewrite [matrix_apply, ExplicitField.div_mul_cancel _ clearance.connectionDenominator_ne_zero]
  rcases Data.Fin.Two.finTwo_cases column with same | same
  · subst column
    rcases Data.Fin.Two.finTwo_cases row with same | same
    · subst row
      change (connectionReduction parameter 0).basisConstant = (2 * (1 - parameter))⁻¹ * denominator
      rewrite [connectionReduction_zero]
      exact nearOne.symm
    · subst row
      change (connectionReduction parameter 1).basisConstant = (2 * (1 - parameter))⁻¹ * denominator
      rewrite [connectionReduction_one]
      exact nearOne.symm
  · subst column
    rewrite [ite_eq_right (by decide +kernel : (1 : Fin 2) ≠ 0)]
    rcases Data.Fin.Two.finTwo_cases row with same | same
    · subst row
      rewrite [connectionReduction_zero]
      change (-1 : Canonical) = -((2 * (1 - parameter))⁻¹ + (2 * parameter)⁻¹) * denominator
      calc
        _ = -((2 * (1 - parameter))⁻¹ * denominator + (2 * parameter)⁻¹ * denominator) := by
          rewrite [nearOne, nearZero]
          ring1
        _ = _ := by ring1
    · subst row
      rewrite [ite_eq_right (by decide +kernel : (1 : Fin 2) ≠ 0), connectionReduction_one]
      change -parameter = -(2 * (1 - parameter))⁻¹ * denominator
      calc
        _ = -((2 * (1 - parameter))⁻¹ * denominator) := congrArg Neg.neg nearOne.symm
        _ = _ := by ring1

/-- Compute a single squared-norm variation factor from two common singular-value distance floors.

Each inverse-square term pays the movement of one of the two original
reciprocals. The factor pays their combined contribution to the full matrix.
-/
@[expose] def matrixDifferenceFactor (zeroFloor oneFloor : Rational) : Rational :=
  32 * ((4 * zeroFloor)⁻¹ ^ 2 + (4 * oneFloor)⁻¹ ^ 2)

/-- The original coefficient matrices at two parameters obey the explicit two-pole variation bound.

Both parameters use the same positive squared distance floors from zero
and one. The bound scales with their actual squared displacement and also
applies when the two parameters coincide.
-/
theorem matrix_difference_le {first last : Canonical} {zeroFloor oneFloor : Rational}
    (zeroPositive : 0 < zeroFloor) (onePositive : 0 < oneFloor)
    (firstZero : zeroFloor ≤ Norm.Basic.normSq first) (lastZero : zeroFloor ≤ Norm.Basic.normSq last)
    (firstOne : oneFloor ≤ Norm.Basic.normSq (first - 1)) (lastOne : oneFloor ≤ Norm.Basic.normSq (last - 1)) :
    Norm.matrix (matrixOfFn (fun row column => matrix first row column - matrix last row column)) ≤
      matrixDifferenceFactor zeroFloor oneFloor * Norm.Basic.normSq (first - last) := by
  let firstClearance : ParameterClearance first := ⟨zeroFloor, zeroPositive, firstZero, oneFloor, onePositive, firstOne⟩
  let lastClearance : ParameterClearance last := ⟨zeroFloor, zeroPositive, lastZero, oneFloor, onePositive, lastOne⟩
  let zeroWeight := (4 * zeroFloor)⁻¹ ^ 2
  let oneWeight := (4 * oneFloor)⁻¹ ^ 2
  let displacement := Norm.Basic.normSq (first - last)
  let entryBound := 8 * (zeroWeight + oneWeight) * displacement
  have doubleLower {point : Canonical} {floor : Rational} (lower : floor ≤ Norm.Basic.normSq point) :
      4 * floor ≤ Norm.Basic.normSq (2 * point) := by
    rewrite [Norm.Basic.normSq_mul, show Norm.Basic.normSq (2 : Canonical) = 4 by decide +kernel]
    exact mul_le_mul_of_nonneg_left_direct lower (by decide +kernel)
  have opposite (point : Canonical) : Norm.Basic.normSq (1 - point) = Norm.Basic.normSq (point - 1) := by
    rewrite [show (1 - point : Canonical) = -(point - 1) by ring1, Norm.Basic.normSq_neg]
    rfl
  have zeroDifference : Norm.Basic.normSq ((2 * first)⁻¹ - (2 * last)⁻¹) ≤ 4 * zeroWeight * displacement := by
    have bound := Norm.Reciprocal.difference_normSq_le (mul_pos_direct (by decide +kernel) zeroPositive)
      (doubleLower firstZero) (doubleLower lastZero)
    rewrite [show (2 * first - 2 * last : Canonical) = 2 * (first - last) by ring1,
      Norm.Basic.normSq_mul, show Norm.Basic.normSq (2 : Canonical) = 4 by decide +kernel] at bound
    exact bound.trans_eq (by dsimp only [zeroWeight, displacement]; ring1)
  have oneDifference : Norm.Basic.normSq ((2 * (1 - first))⁻¹ - (2 * (1 - last))⁻¹) ≤
      4 * oneWeight * displacement := by
    have bound := Norm.Reciprocal.difference_normSq_le (mul_pos_direct (by decide +kernel) onePositive)
      (doubleLower (firstOne.trans_eq (opposite first).symm))
      (doubleLower (lastOne.trans_eq (opposite last).symm))
    rewrite [show (2 * (1 - first) - 2 * (1 - last) : Canonical) = -(2 * (first - last)) by ring1,
      Norm.Basic.normSq_neg, Norm.Basic.normSq_mul,
      show Norm.Basic.normSq (2 : Canonical) = 4 by decide +kernel] at bound
    exact bound.trans_eq (by dsimp only [oneWeight, displacement]; ring1)
  have entryBound_eq : 2 * (4 * oneWeight * displacement + 4 * zeroWeight * displacement) = entryBound := by
    dsimp only [entryBound]
    ring1
  have combined := (Norm.Bounds.normSq_add_le_two ((2 * (1 - first))⁻¹ - (2 * (1 - last))⁻¹)
      ((2 * first)⁻¹ - (2 * last)⁻¹)).trans
    ((mul_le_mul_of_nonneg_left_direct (add_le_add_direct oneDifference zeroDifference) (by decide +kernel)).trans_eq
      entryBound_eq)
  have single : Norm.Basic.normSq ((2 * (1 - first))⁻¹ - (2 * (1 - last))⁻¹) ≤ entryBound := by
    have estimate := Norm.Bounds.normSq_add_le_two ((2 * (1 - first))⁻¹ - (2 * (1 - last))⁻¹) 0
    rewrite [Basic.add_zero, Norm.Basic.normSq_zero] at estimate
    exact estimate.trans
      ((mul_le_mul_of_nonneg_left_direct
        (add_le_add_direct oneDifference ((Norm.Basic.normSq_nonneg _).trans zeroDifference))
        (by decide +kernel)).trans_eq entryBound_eq)
  let difference := matrixOfFn (fun row column => matrix first row column - matrix last row column)
  have entries (row column : Fin 2) : Norm.Basic.normSq (difference row column) ≤ entryBound := by
    change Norm.Basic.normSq (matrixOfFn _ row column) ≤ _
    rewrite [matrixOfFn_apply, matrix_entry_reciprocals firstClearance, matrix_entry_reciprocals lastClearance]
    rcases Data.Fin.Two.finTwo_cases column with same | same
    · subst column
      exact single
    · subst column
      rewrite [ite_eq_right (by decide +kernel : (1 : Fin 2) ≠ 0)]
      rcases Data.Fin.Two.finTwo_cases row with same | same
      · subst row
        change Norm.Basic.normSq
          (-((2 * (1 - first))⁻¹ + (2 * first)⁻¹) - -((2 * (1 - last))⁻¹ + (2 * last)⁻¹)) ≤ entryBound
        refine ((congrArg Norm.Basic.normSq ?_).trans (Norm.Basic.normSq_neg _)).trans_le combined
        ring1
      · subst row
        rewrite [ite_eq_right (by decide +kernel : (1 : Fin 2) ≠ 0)]
        change Norm.Basic.normSq (-(2 * (1 - first))⁻¹ - -(2 * (1 - last))⁻¹) ≤ entryBound
        refine ((congrArg Norm.Basic.normSq ?_).trans (Norm.Basic.normSq_neg _)).trans_le single
        ring1
  have rows (row : Fin 2) : Norm.vector (difference row) ≤ 2 * entryBound :=
    (sumFin_le (entries row)).trans_eq (sumFin_two_constant entryBound)
  exact ((sumFin_le rows).trans_eq (sumFin_two_constant (2 * entryBound))).trans_eq (by
    dsimp only [matrixDifferenceFactor, entryBound, zeroWeight, oneWeight, displacement]
    ring1)

/-- Pullback in one fixed direction multiplies the two-point matrix variation by its quadrance. -/
theorem alongMatrix_difference_le {first last : Canonical} (direction : Canonical) {zeroFloor oneFloor : Rational}
    (zeroPositive : 0 < zeroFloor) (onePositive : 0 < oneFloor)
    (firstZero : zeroFloor ≤ Norm.Basic.normSq first) (lastZero : zeroFloor ≤ Norm.Basic.normSq last)
    (firstOne : oneFloor ≤ Norm.Basic.normSq (first - 1)) (lastOne : oneFloor ≤ Norm.Basic.normSq (last - 1)) :
    Norm.matrix (matrixOfFn (fun row column =>
      alongMatrix first direction row column - alongMatrix last direction row column)) ≤
      Norm.Basic.normSq direction * (matrixDifferenceFactor zeroFloor oneFloor * Norm.Basic.normSq (first - last)) := by
  let original := matrixOfFn (fun row column => matrix first row column - matrix last row column)
  let pulled := matrixOfFn (fun row column =>
    alongMatrix first direction row column - alongMatrix last direction row column)
  have entries (row column : Fin 2) : pulled row column = direction * original row column := by
    dsimp only [pulled, original]
    rewrite [matrixOfFn_apply, matrixOfFn_apply, alongMatrix_apply, alongMatrix_apply]
    ring1
  have rows (row : Fin 2) : Norm.vector (pulled row) = Norm.Basic.normSq direction * Norm.vector (original row) :=
    (sumFin_congr (fun column => (congrArg Norm.Basic.normSq (entries row column)).trans
      (Norm.Basic.normSq_mul _ _))).trans (sumFin_mul_left _ _)
  exact ((sumFin_congr rows).trans (sumFin_mul_left _ _)).trans_le
    (mul_le_mul_of_nonneg_left_direct
      (matrix_difference_le zeroPositive onePositive firstZero lastZero firstOne lastOne)
      (Norm.Basic.normSq_nonneg direction))

/-- The squared-norm coefficient for the mixed difference of the two Legendre poles. -/
@[expose] def matrixMixedDifferenceFactor (zeroFloor oneFloor : Rational) : Rational :=
  256 * ((4 * zeroFloor)⁻¹ ^ 3 + (4 * oneFloor)⁻¹ ^ 3)

/-- The original matrix coefficients at two adjacent corners agree to third order after swapping the directions.

Three original parameter values share the positive zero and one floors.
Each of the two original simple poles cancels its linear part in the
weighted difference. No comparison between independently transported
periods or extra derivative certificate is supplied.
-/
theorem matrix_mixed_difference_le {parameter : Canonical} (first last : Canonical)
    {zeroFloor oneFloor : Rational} (zeroPositive : 0 < zeroFloor) (onePositive : 0 < oneFloor)
    (baseZero : zeroFloor ≤ Norm.Basic.normSq parameter) (baseOne : oneFloor ≤ Norm.Basic.normSq (parameter - 1))
    (firstZero : zeroFloor ≤ Norm.Basic.normSq (parameter + first))
    (firstOne : oneFloor ≤ Norm.Basic.normSq (parameter + first - 1))
    (lastZero : zeroFloor ≤ Norm.Basic.normSq (parameter + last))
    (lastOne : oneFloor ≤ Norm.Basic.normSq (parameter + last - 1)) :
    Norm.matrix (matrixOfFn (fun row column =>
      last * (matrix (parameter + first) row column - matrix parameter row column) -
        first * (matrix (parameter + last) row column - matrix parameter row column))) ≤
      matrixMixedDifferenceFactor zeroFloor oneFloor * Norm.Basic.normSq first * Norm.Basic.normSq last *
        (Norm.Basic.normSq first + Norm.Basic.normSq last) := by
  let zeroReciprocal := fun point : Canonical => (2 * point)⁻¹
  let oneReciprocal := fun point : Canonical => (2 * (1 - point))⁻¹
  let mixed := fun reading : Canonical → Canonical =>
    last * (reading (parameter + first) - reading parameter) -
      first * (reading (parameter + last) - reading parameter)
  let displacement := Norm.Basic.normSq first * Norm.Basic.normSq last *
    (Norm.Basic.normSq first + Norm.Basic.normSq last)
  let zeroBound := 32 * (4 * zeroFloor)⁻¹ ^ 3 * displacement
  let oneBound := 32 * (4 * oneFloor)⁻¹ ^ 3 * displacement
  let entryBound := 2 * (oneBound + zeroBound)
  let baseClearance : ParameterClearance parameter :=
    ⟨zeroFloor, zeroPositive, baseZero, oneFloor, onePositive, baseOne⟩
  let firstClearance : ParameterClearance (parameter + first) :=
    ⟨zeroFloor, zeroPositive, firstZero, oneFloor, onePositive, firstOne⟩
  let lastClearance : ParameterClearance (parameter + last) :=
    ⟨zeroFloor, zeroPositive, lastZero, oneFloor, onePositive, lastOne⟩
  have twice {value : Canonical} {floor : Rational} (lower : floor ≤ Norm.Basic.normSq value) :
      4 * floor ≤ Norm.Basic.normSq (2 * value) := by
    rw [Norm.Basic.normSq_mul, show Norm.Basic.normSq (2 : Canonical) = 4 by decide +kernel]
    exact mul_le_mul_of_nonneg_left_direct lower (by decide +kernel)
  have reflected (point : Canonical) : Norm.Basic.normSq (1 - point) = Norm.Basic.normSq (point - 1) := by
    rw [show (1 - point : Canonical) = -(point - 1) by ring1, Norm.Basic.normSq_neg]
  have zeroOffset (offset : Canonical) : 2 * parameter + 2 * offset = 2 * (parameter + offset) := by ring1
  have oneOffset (offset : Canonical) :
      2 * (1 - parameter) + (-2) * offset = 2 * (1 - (parameter + offset)) := by ring1
  have zeroPaid : Norm.Basic.normSq (mixed zeroReciprocal) ≤ zeroBound := by
    have paid := Norm.Reciprocal.affine_mixed_normSq_le (2 * parameter) 2 first last
      (mul_pos_direct (by decide +kernel) zeroPositive) (twice baseZero)
      ((twice firstZero).trans_eq (congrArg Norm.Basic.normSq (zeroOffset first).symm))
      ((twice lastZero).trans_eq (congrArg Norm.Basic.normSq (zeroOffset last).symm))
    rw [zeroOffset, zeroOffset, show Norm.Basic.normSq (2 : Canonical) = 4 by decide +kernel] at paid
    exact paid.trans_eq (by dsimp only [zeroBound, displacement]; ring1)
  have onePaid : Norm.Basic.normSq (mixed oneReciprocal) ≤ oneBound := by
    have paid := Norm.Reciprocal.affine_mixed_normSq_le (2 * (1 - parameter)) (-2) first last
      (mul_pos_direct (by decide +kernel) onePositive) (twice (baseOne.trans_eq (reflected _).symm))
      ((twice (firstOne.trans_eq (reflected _).symm)).trans_eq (congrArg Norm.Basic.normSq (oneOffset first).symm))
      ((twice (lastOne.trans_eq (reflected _).symm)).trans_eq (congrArg Norm.Basic.normSq (oneOffset last).symm))
    rw [oneOffset, oneOffset, show Norm.Basic.normSq (-2 : Canonical) = 4 by decide +kernel] at paid
    exact paid.trans_eq (by dsimp only [oneBound, displacement]; ring1)
  have combined : Norm.Basic.normSq (mixed oneReciprocal + mixed zeroReciprocal) ≤ entryBound :=
    (Norm.Bounds.normSq_add_le_two _ _).trans
      (mul_le_mul_of_nonneg_left_direct (add_le_add_direct onePaid zeroPaid) (by decide +kernel))
  have oneOnly : Norm.Basic.normSq (mixed oneReciprocal) ≤ entryBound := by
    have paid := Norm.Bounds.normSq_add_le_two (mixed oneReciprocal) 0
    rw [Basic.add_zero, Norm.Basic.normSq_zero] at paid
    exact paid.trans (mul_le_mul_of_nonneg_left_direct
      (add_le_add_direct onePaid ((Norm.Basic.normSq_nonneg _).trans zeroPaid)) (by decide +kernel))
  let difference := matrixOfFn (fun row column =>
    last * (matrix (parameter + first) row column - matrix parameter row column) -
      first * (matrix (parameter + last) row column - matrix parameter row column))
  have entries (row column : Fin 2) : Norm.Basic.normSq (difference row column) ≤ entryBound := by
    change Norm.Basic.normSq (matrixOfFn _ row column) ≤ _
    rewrite [matrixOfFn_apply, matrix_entry_reciprocals firstClearance, matrix_entry_reciprocals baseClearance,
      matrix_entry_reciprocals lastClearance]
    rcases Data.Fin.Two.finTwo_cases column with same | same
    · subst column
      exact oneOnly
    · subst column
      repeat' rewrite [ite_eq_right (by decide +kernel : (1 : Fin 2) ≠ 0)]
      rcases Data.Fin.Two.finTwo_cases row with same | same
      · subst row
        repeat' rewrite [ite_eq_left (rfl : (0 : Fin 2) = 0)]
        refine ((congrArg Norm.Basic.normSq ?_).trans (Norm.Basic.normSq_neg _)).trans_le combined
        dsimp only [mixed, zeroReciprocal, oneReciprocal]
        ring1
      · subst row
        repeat' rewrite [ite_eq_right (by decide +kernel : (1 : Fin 2) ≠ 0)]
        refine ((congrArg Norm.Basic.normSq ?_).trans (Norm.Basic.normSq_neg _)).trans_le oneOnly
        dsimp only [mixed, oneReciprocal]
        ring1
  have rows (row : Fin 2) : Norm.vector (difference row) ≤ 2 * entryBound :=
    (sumFin_le (entries row)).trans_eq (sumFin_two_constant entryBound)
  exact ((sumFin_le rows).trans_eq (sumFin_two_constant (2 * entryBound))).trans_eq (by
    dsimp only [entryBound, oneBound, zeroBound, displacement, matrixMixedDifferenceFactor]
    ring1)

end Purelib.Curves.Legendre.Periods.Jets.Connection

end
