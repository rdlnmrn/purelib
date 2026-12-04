module

public import Purelib.Curves.Legendre.Periods.Jets.Connection.Exchange
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Curves.Legendre.PicardFuchs.Clearance.Increment
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Vector.Basic
import Purelib.Tactic.Ring

/-! # Local quantitative exchange of the two actual Euler traversals -/

public section

namespace Purelib.Curves.Legendre.Periods.Jets.Connection

open Purelib.Algebra.FiniteSum.Fin (sumFin_congr sumFin_mul_left)
open Purelib.Calculus.Linear
open Purelib.Curves.Legendre.PicardFuchs.Clearance (ParameterClearance)
open Purelib.Data renaming Vector → Vec
open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Purelib.Data.Vector (map zipWith)
open Purelib.Data.Vector.Basic (map_apply zipWith_apply)
open Purelib.LinearAlgebra
open Purelib.LinearAlgebra.Gaussian
open Purelib.LinearAlgebra.Matrix (matrixOfFn)
open Purelib.LinearAlgebra.Matrix.Multiplication (matrixVector)

local notation "advance[" point ", " direction ", " values "]" =>
  Euler.step (alongMatrix point direction) 1 values

/-- An actual Gaussian scalar multiplies vector quadrance by its own quadrance. -/
private theorem vector_mul_norm (factor : Canonical) (values : Vec Canonical 2) :
    Norm.vector (map (fun value => factor * value) values) = Norm.Basic.normSq factor * Norm.vector values := by
  unfold Norm.vector
  exact (sumFin_congr (fun row =>
    (congrArg Norm.Basic.normSq (map_apply _ _ row)).trans (Norm.Basic.normSq_mul _ _))).trans
    (sumFin_mul_left _ _)

/-- The original two-row action obeys its supplied finite coefficient charge. -/
private theorem action_le (coefficients : Matrix Canonical 2) {ceiling : Rational}
    (bounded : Norm.matrix coefficients ≤ ceiling) (values : Vec Canonical 2) :
    Norm.vector (matrixVector coefficients values) ≤ 2 * ceiling * Norm.vector values := by
  have estimate := Norm.matrixVector_le coefficients values
  rw [show (((2 : Nat) : Rational)) = 2 by decide +kernel] at estimate
  exact estimate.trans (mul_le_mul_of_nonneg_right_direct
    (mul_le_mul_of_nonneg_left_direct bounded (by decide +kernel)) (Norm.vector_nonnegative _))

/-- The two pole floors and the matrix ceiling pay the two parts of the Euler exchange defect. -/
@[expose] def eulerExchangeFactor {parameter : Canonical} (clearance : ParameterClearance parameter) : Rational :=
  4 * matrixMixedDifferenceFactor clearance.zeroBound clearance.oneBound +
    16 * matrixDifferenceFactor clearance.zeroBound clearance.oneBound * matrixCeiling clearance

/-- Positive pole floors give a nonnegative exchange factor at the original cell base. -/
theorem eulerExchangeFactor_nonnegative {parameter : Canonical} (clearance : ParameterClearance parameter) :
    0 ≤ eulerExchangeFactor clearance := by
  have four : (0 : Rational) < 4 := by decide +kernel
  have zeroReciprocal := Purelib.Data.Rat.Fraction.Order.Field.inv_pos_direct
    (mul_pos_direct four clearance.zeroPositive)
  have oneReciprocal := Purelib.Data.Rat.Fraction.Order.Field.inv_pos_direct
    (mul_pos_direct four clearance.onePositive)
  have mixed : 0 ≤ matrixMixedDifferenceFactor clearance.zeroBound clearance.oneBound :=
    mul_nonneg_direct (by decide +kernel)
      ((show (0 : Rational) = 0 + 0 by decide +kernel).trans_le
        (add_le_add_direct (pow_nonneg_direct zeroReciprocal.le 3) (pow_nonneg_direct oneReciprocal.le 3)))
  have corner : 0 ≤ matrixDifferenceFactor clearance.zeroBound clearance.oneBound :=
    mul_nonneg_direct (by decide +kernel) (add_le_add_direct (sq_nonneg_direct _) (sq_nonneg_direct _))
  exact (show (0 : Rational) = 0 + 0 by decide +kernel).trans_le
    (add_le_add_direct (mul_nonneg_direct four.le mixed)
      (mul_nonneg_direct (mul_nonneg_direct (by decide +kernel) corner) (matrixCeiling_nonnegative clearance)))

/-- The quadrance error from exchanging two Euler steps is sixth order in the joint displacement scale.

Each order takes an actual first step and evaluates its own second
coefficient at the attained corner. Common positive singularity floors for
the three coefficient evaluations pay the mixed pole term and the other
corner difference. The bound retains zero and stationary displacements.
-/
theorem euler_exchange_normSq_le {parameter : Canonical} (clearance : ParameterClearance parameter)
    (first last : Canonical) (values : Vec Canonical 2)
    (firstZero : clearance.zeroBound ≤ Norm.Basic.normSq (parameter + first))
    (firstOne : clearance.oneBound ≤ Norm.Basic.normSq (parameter + first - 1))
    (lastZero : clearance.zeroBound ≤ Norm.Basic.normSq (parameter + last))
    (lastOne : clearance.oneBound ≤ Norm.Basic.normSq (parameter + last - 1)) :
    Norm.vector (zipWith (· - ·) advance[parameter + first, last, advance[parameter, first, values]]
      advance[parameter + last, first, advance[parameter, last, values]]) ≤
      eulerExchangeFactor clearance *
        (Norm.Basic.normSq first * Norm.Basic.normSq last * (Norm.Basic.normSq first + Norm.Basic.normSq last)) *
        Norm.vector values := by
  let mixedFactor := matrixMixedDifferenceFactor clearance.zeroBound clearance.oneBound
  let cornerFactor := matrixDifferenceFactor clearance.zeroBound clearance.oneBound
  let ceiling := matrixCeiling clearance
  let firstSize := Norm.Basic.normSq first
  let lastSize := Norm.Basic.normSq last
  let movement := firstSize * lastSize * (firstSize + lastSize)
  let mixed := matrixOfFn (fun row column =>
    last * (matrix (parameter + first) row column - matrix parameter row column) -
      first * (matrix (parameter + last) row column - matrix parameter row column))
  let corners := matrixOfFn (fun row column => matrix (parameter + first) row column -
    matrix (parameter + last) row column)
  let baseAction := matrixVector (matrix parameter) values
  let mixedAction := matrixVector mixed values
  let correction := map (fun value => (first * last) * value) (matrixVector corners baseAction)
  have baseCoefficient : Norm.matrix (matrix parameter) ≤ ceiling := by
    have estimate := matrix_le clearance 0
      (Norm.Basic.normSq_zero.trans_le clearance.incrementBound_positive.le)
    rw [Basic.add_zero] at estimate
    exact estimate
  have mixedCoefficient : Norm.matrix mixed ≤ mixedFactor * movement :=
    (matrix_mixed_difference_le first last clearance.zeroPositive clearance.onePositive
      clearance.zeroLower clearance.oneLower firstZero firstOne lastZero lastOne).trans_eq (by
        dsimp only [movement, firstSize, lastSize, mixedFactor]
        ring1)
  have cornerFactorNonnegative : 0 ≤ cornerFactor := by
    dsimp only [cornerFactor, matrixDifferenceFactor]
    exact mul_nonneg_direct (by decide +kernel)
      (add_le_add_direct (sq_nonneg_direct _) (sq_nonneg_direct _))
  have movementBound : Norm.Basic.normSq (first - last) ≤ 2 * (firstSize + lastSize) := by
    have estimate := Norm.Bounds.normSq_add_le_two first (-last)
    rw [Norm.Basic.normSq_neg,
      show first + -last = first - last by ring1] at estimate
    exact estimate
  have cornerCoefficient : Norm.matrix corners ≤ cornerFactor * (2 * (firstSize + lastSize)) := by
    have estimate := matrix_difference_le clearance.zeroPositive clearance.onePositive
      firstZero lastZero firstOne lastOne
    rw [show parameter + first - (parameter + last) = first - last by ring1] at estimate
    exact estimate.trans (mul_le_mul_of_nonneg_left_direct movementBound cornerFactorNonnegative)
  have firstNonnegative : 0 ≤ firstSize := Norm.Basic.normSq_nonneg first
  have lastNonnegative : 0 ≤ lastSize := Norm.Basic.normSq_nonneg last
  have widthNonnegative : 0 ≤ 2 * (firstSize + lastSize) :=
    mul_nonneg_direct (by decide +kernel)
      (add_le_add_direct firstNonnegative lastNonnegative)
  have actionCharge : 0 ≤ 2 * (cornerFactor * (2 * (firstSize + lastSize))) :=
    mul_nonneg_direct (by decide +kernel) (mul_nonneg_direct cornerFactorNonnegative widthNonnegative)
  have basePaid := action_le _ baseCoefficient values
  have mixedPaid := action_le _ mixedCoefficient values
  have correctedPaid : Norm.vector correction ≤ 8 * cornerFactor * ceiling * movement * Norm.vector values := by
    unfold correction
    rw [vector_mul_norm, Norm.Basic.normSq_mul]
    exact (mul_le_mul_of_nonneg_left_direct
      ((action_le corners cornerCoefficient baseAction).trans
        (mul_le_mul_of_nonneg_left_direct basePaid actionCharge))
      (mul_nonneg_direct firstNonnegative lastNonnegative)).trans_eq (by dsimp only [movement]; ring1)
  have same := Norm.vector_congr
    (zipWith (· - ·) advance[parameter + first, last, advance[parameter, first, values]]
      advance[parameter + last, first, advance[parameter, last, values]])
    (zipWith (· + ·) mixedAction correction) (fun row => by
      rw [zipWith_apply, zipWith_apply]
      change _ = _ + map (fun value => (first * last) * value) (matrixVector corners baseAction) row
      rw [map_apply]
      exact euler_exchange_eq parameter first last values row)
  have combined := Norm.vector_add_le_parameter 1 (by decide +kernel) mixedAction correction
  rw [show (1 : Rational) + 1 = 2 by decide +kernel, show (2 : Rational) / 1 = 2 by decide +kernel] at combined
  exact same.trans_le (combined.trans ((add_le_add_direct
      (mul_le_mul_of_nonneg_left_direct mixedPaid (by decide +kernel))
      (mul_le_mul_of_nonneg_left_direct correctedPaid (by decide +kernel))).trans_eq (by
        dsimp only [eulerExchangeFactor, movement, firstSize, lastSize, mixedFactor, cornerFactor, ceiling]
        ring1)))

end Purelib.Curves.Legendre.Periods.Jets.Connection

end
