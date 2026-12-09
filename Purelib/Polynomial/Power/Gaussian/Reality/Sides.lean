module

public import Purelib.Polynomial.Power.Gaussian.Reality
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-!
# Strict side readings for a cubic power in a measured real-axis box

A positive cubic gap preserves the imaginary sign in the original box.
A finite squared residual smaller than the exact target's squared
imaginary coordinate certifies that sign on the same supplied sample.
-/

public section

namespace Purelib.Polynomial.Power.Gaussian.Reality

open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rational (Box)

/-- The imaginary cubic reading is its same imaginary coordinate times the measured factor. -/
theorem cubic_imaginary (point : Canonical) :
    (point ^ 3).im = point.im * (3 * point.re ^ 2 - point.im ^ 2) := by
  rewrite [pow_succ, pow_two]
  simp only [-eq_self, -iff_self, Gaussian.Basic.mul_im, Gaussian.Basic.mul_re]
  ring1

/-- A squared scalar discrepancy smaller than the positive reference square preserves strict positivity. -/
private theorem scalar_positive_of_sq_gap {sample reference : Rational} (positive : 0 < reference)
    (gap : (sample - reference) ^ 2 < reference ^ 2) : 0 < sample := by
  apply Arithmetic.lt_of_not_ge_direct
  intro nonpositive
  have difference : reference ≤ reference - sample :=
    (show reference = reference - 0 by ring1).trans_le
      (Arithmetic.sub_le_sub_left_direct nonpositive reference)
  have squared := Arithmetic.pow_le_pow_direct positive.le difference 2
  exact gap.not_ge (squared.trans_eq (by ring1))

/-- The same squared scalar discrepancy preserves strict negativity on the negative side. -/
private theorem scalar_negative_of_sq_gap {sample reference : Rational} (negative : reference < 0)
    (gap : (sample - reference) ^ 2 < reference ^ 2) : sample < 0 := by
  have opposite : 0 < -reference :=
    (show (0 : Rational) = -0 by ring1).trans_lt (Arithmetic.neg_lt_neg_direct negative)
  have negGap : (-sample - -reference) ^ 2 < (-reference) ^ 2 :=
    (show (-sample - -reference) ^ 2 = (sample - reference) ^ 2 by ring1).trans_lt
      (gap.trans_eq (by ring1))
  have sampleOpposite := scalar_positive_of_sq_gap opposite negGap
  exact (show sample = - -sample by ring1).trans_lt
    ((Arithmetic.neg_lt_neg_direct sampleOpposite).trans_eq (by ring1))

/-- A positive measured cubic gap and the original squared residual determine the sample's strict side.

The result supplies a positive real coordinate and the two strict
imaginary sign implications for the original sample. The supplied
target is its exact power parameter; the comparison retains the actual
nonzero residual of the sample instead of replacing it with an exact root.
-/
theorem cubic_sides_of_residual {box : Box} {point target : Canonical}
    (nonnegative : 0 ≤ box.xLower) (gap : 0 < cubicGap box)
    (inside : box.Contains point)
    (residual : normSq (point ^ 3 - target) < target.im ^ 2) :
    0 < point.re ∧
      (0 < target.im → 0 < point.im) ∧
      (target.im < 0 → point.im < 0) := by
  let factor := 3 * point.re ^ 2 - point.im ^ 2
  have factorPositive : 0 < factor := gap.trans_le (cubicGap_le nonnegative inside)
  have positiveReal : 0 < point.re := by
    apply Arithmetic.lt_of_not_ge_direct
    intro nonpositive
    have zero := Basic.le_antisymm point.re 0 nonpositive (nonnegative.trans inside.1)
    have factorRead : factor = -(point.im ^ 2) :=
      (congrArg (fun value : Rational => 3 * value ^ 2 - point.im ^ 2) zero).trans (by ring1)
    exact factorPositive.not_ge (factorRead.trans_le
      ((Arithmetic.neg_le_neg_direct (Arithmetic.sq_nonneg_direct point.im)).trans_eq (by ring1)))
  let difference := point ^ 3 - target
  have imRead : difference.im = (point ^ 3).im - target.im :=
    Gaussian.Basic.sub_im _ _
  have imBound : difference.im ^ 2 ≤ normSq difference :=
    (show difference.im ^ 2 = 0 + difference.im ^ 2 by ring1).trans_le
      (Arithmetic.add_le_add_direct (Arithmetic.sq_nonneg_direct difference.re) (Basic.le_refl _))
  have imGap : ((point ^ 3).im - target.im) ^ 2 < target.im ^ 2 :=
    (congrArg (fun value : Rational => value ^ 2) imRead).symm.trans_lt (imBound.trans_lt residual)
  have power : (point ^ 3).im = point.im * factor := cubic_imaginary point
  refine ⟨positiveReal, ?_, ?_⟩
  · intro positive
    have reading := scalar_positive_of_sq_gap positive imGap
    have product := (reading.trans_eq power).trans_eq (Rat.Fraction.Field.mul_comm _ _)
    exact Arithmetic.pos_of_mul_pos_right_direct product factorPositive.le
  · intro negative
    have reading := scalar_negative_of_sq_gap negative imGap
    apply Arithmetic.lt_of_not_ge_direct
    intro nonnegativeImaginary
    have nonnegativePower := Arithmetic.mul_nonneg_direct nonnegativeImaginary factorPositive.le
    exact reading.not_ge (nonnegativePower.trans_eq power.symm)

end Purelib.Polynomial.Power.Gaussian.Reality
