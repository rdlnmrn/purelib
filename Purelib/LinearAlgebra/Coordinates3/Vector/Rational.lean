module

public import Purelib.LinearAlgebra.Coordinates3.Vector
public import Purelib.Data.Rat.Fraction.Field
public import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-!
# Positive Euclidean quadrance of rational spatial vectors

Quadrance is a finite sum of three rational squares. Decidable coordinate
cases give strict positivity for every nonzero displayed vector.
-/

public section

namespace Purelib.LinearAlgebra.Coordinates3.Vector.Rational

open Purelib.Data.Rat.Fraction renaming Rational → Scalar
open Purelib.Data.Rat.Fraction.Order

/-- Every rational spatial vector has nonnegative Euclidean quadrance. -/
theorem quadrance_nonneg (vector : Vector Scalar) : 0 ≤ vector.quadrance := by
  have total := Arithmetic.add_le_add_direct
    (Arithmetic.add_le_add_direct (Arithmetic.sq_nonneg_direct vector.t)
      (Arithmetic.sq_nonneg_direct vector.r)) (Arithmetic.sq_nonneg_direct vector.s)
  rewrite [_root_.zero_add, _root_.zero_add] at total
  change (0 : Scalar) ≤ vector.t * vector.t + vector.r * vector.r + vector.s * vector.s
  simpa only [pow_two] using total

/-- The squared dot product is bounded by the product of the two rational quadrances. -/
theorem dot_sq_le (left right : Vector Scalar) :
    left.dot right ^ 2 ≤ left.quadrance * right.quadrance := by
  rw [← Vector.lagrange]
  exact (_root_.add_zero _).symm.trans_le (Arithmetic.add_le_add_direct (le_refl _)
    (quadrance_nonneg (left.cross right)))

/-- Every nonzero rational spatial vector has strictly positive Euclidean quadrance. -/
theorem quadrance_pos (vector : Vector Scalar) (nonzero : vector ≠ ⟨0, 0, 0⟩) :
    0 < vector.quadrance := by
  have coordinate : vector.quadrance = vector.t ^ 2 + vector.r ^ 2 + vector.s ^ 2 := by
    unfold Vector.quadrance Vector.dot
    ring1
  rewrite [coordinate]
  by_cases firstZero : vector.t = 0
  · rewrite [firstZero, zero_pow (by decide), _root_.zero_add]
    by_cases secondZero : vector.r = 0
    · have thirdNonzero : vector.s ≠ 0 := by
        intro thirdZero
        exact nonzero (Vector.ext firstZero secondZero thirdZero)
      rewrite [secondZero, zero_pow (by decide), _root_.zero_add]
      exact Arithmetic.exact_rational_sq_pos thirdNonzero
    · exact Arithmetic.add_pos_of_pos_of_nonneg_direct
        (Arithmetic.exact_rational_sq_pos secondZero) (Arithmetic.sq_nonneg_direct vector.s)
  · exact Arithmetic.add_pos_of_pos_of_nonneg_direct
      (Arithmetic.add_pos_of_pos_of_nonneg_direct
        (Arithmetic.exact_rational_sq_pos firstZero) (Arithmetic.sq_nonneg_direct vector.r))
      (Arithmetic.sq_nonneg_direct vector.s)

end Purelib.LinearAlgebra.Coordinates3.Vector.Rational
