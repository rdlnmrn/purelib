module

public import Purelib.Approximation.Gaussian.Equivalence.Observation
import Purelib.Data.Rat.Fraction.Order.Arithmetic

/-! # Visible radius payments for retained original observations -/

public section

namespace Purelib.Approximation.Gaussian.Equivalence.Observation.Comparison

open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order

/-- A strict radius payment on one input and a weak payment on the other bound the original comparison.

Each reading uses its original state and cached radius. An independently
assembled reading can pay the bound just as a chronological request can.
-/
theorem bound_lt_of_radii {left right : CoherentNamed}
    {first : Reading left} {last : Reading right} {tail leftBudget rightBudget : Rational}
    (comparison : Comparison first last tail)
    (leftPaid : first.radius < leftBudget) (rightPaid : last.radius ≤ rightBudget) :
    comparison.bound < 16 * (leftBudget + rightBudget) + 4 * tail := by
  rw [comparison.bound_eq]
  have sum := (Arithmetic.add_lt_add_right_direct leftPaid last.radius).trans_le
    (Arithmetic.add_le_add_direct (le_refl leftBudget) rightPaid)
  exact Arithmetic.add_lt_add_right_direct
    (Arithmetic.mul_lt_mul_of_pos_left_direct (by decide +kernel) sum) _

end Purelib.Approximation.Gaussian.Equivalence.Observation.Comparison
