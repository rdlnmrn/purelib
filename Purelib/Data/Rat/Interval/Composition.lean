module

public import Purelib.Data.Rat.Interval.Basic
import Purelib.Data.Rat.Bounds.Square
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-!
# Quantitative first-order composition on retained rational intervals

True squared tangent, displacement and first-order remainder bounds compose
through the original inner map's range. The statements concern the supplied
functions and intervals; no derivative, map or interval owner is constructed,
and no monotonicity, positive width or invertibility is required.
-/

public section

namespace Purelib.Data.Rat.Interval.Composition

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Bounds

variable {domain range : Bounds} {outer outerTangent inner innerTangent : Rational → Rational}

/-- The genuine original tangent bounds multiply along the same contained parameter image. -/
theorem tangent_sq_le (inside : ∀ time, domain.Contains time → range.Contains (inner time))
    (outerBound innerBound : Rational)
    (outerPaid : ∀ time, range.Contains time → outerTangent time ^ 2 ≤ outerBound)
    (innerPaid : ∀ time, domain.Contains time → innerTangent time ^ 2 ≤ innerBound)
    {time : Rational} (contained : domain.Contains time) :
    (outerTangent (inner time) * innerTangent time) ^ 2 ≤ outerBound * innerBound := by
  have first := outerPaid (inner time) (inside time contained)
  have second := innerPaid time contained
  exact (show (outerTangent (inner time) * innerTangent time) ^ 2 =
    outerTangent (inner time) ^ 2 * innerTangent time ^ 2 by ring1).trans_le
      (Arithmetic.mul_le_mul_direct first second (Arithmetic.sq_nonneg_direct _)
        ((Arithmetic.sq_nonneg_direct _).trans first))

/-- The same two original displacement bounds multiply through their actual range inclusion. -/
theorem displacement_sq_le (inside : ∀ time, domain.Contains time → range.Contains (inner time))
    (outerBound innerBound : Rational) (outerNonnegative : 0 ≤ outerBound)
    (outerPaid : ∀ {x y}, range.Contains x → range.Contains y →
      (outer x - outer y) ^ 2 ≤ outerBound * (x - y) ^ 2)
    (innerPaid : ∀ {x y}, domain.Contains x → domain.Contains y →
      (inner x - inner y) ^ 2 ≤ innerBound * (x - y) ^ 2)
    {x y : Rational} (xInside : domain.Contains x) (yInside : domain.Contains y) :
    (outer (inner x) - outer (inner y)) ^ 2 ≤ (outerBound * innerBound) * (x - y) ^ 2 := by
  exact (outerPaid (inside x xInside) (inside y yInside)).trans
    ((Arithmetic.mul_le_mul_of_nonneg_left_direct (innerPaid xInside yInside) outerNonnegative).trans_eq
      (by ring1))

/-- Original first-order remainder and tangent bounds give the true composition remainder.

The inner displacement pays the outer quadratic remainder. The outer
tangent pays the inner remainder, and the squared sum estimate combines
these actual two residuals with the displayed explicit factor two.
-/
theorem remainder_sq_le (inside : ∀ time, domain.Contains time → range.Contains (inner time))
    (outerRemainder outerTangentBound innerDisplacement innerRemainder : Rational)
    (outerRemainderNonnegative : 0 ≤ outerRemainder)
    (outerTangentPaid : ∀ time, range.Contains time → outerTangent time ^ 2 ≤ outerTangentBound)
    (outerPaid : ∀ {x y}, range.Contains x → range.Contains y →
      (outer x - outer y - outerTangent y * (x - y)) ^ 2 ≤ outerRemainder * (x - y) ^ 4)
    (innerDisplacementPaid : ∀ {x y}, domain.Contains x → domain.Contains y →
      (inner x - inner y) ^ 2 ≤ innerDisplacement * (x - y) ^ 2)
    (innerPaid : ∀ {x y}, domain.Contains x → domain.Contains y →
      (inner x - inner y - innerTangent y * (x - y)) ^ 2 ≤ innerRemainder * (x - y) ^ 4)
    {x y : Rational} (xInside : domain.Contains x) (yInside : domain.Contains y) :
    (outer (inner x) - outer (inner y) - (outerTangent (inner y) * innerTangent y) * (x - y)) ^ 2 ≤
      (2 * (outerRemainder * innerDisplacement ^ 2 + outerTangentBound * innerRemainder)) * (x - y) ^ 4 := by
  let firstError := outer (inner x) - outer (inner y) - outerTangent (inner y) * (inner x - inner y)
  let secondError := outerTangent (inner y) * (inner x - inner y - innerTangent y * (x - y))
  have fourth := Arithmetic.pow_le_pow_direct (Arithmetic.sq_nonneg_direct (inner x - inner y))
    (innerDisplacementPaid xInside yInside) 2
  have fourthBound : (inner x - inner y) ^ 4 ≤ innerDisplacement ^ 2 * (x - y) ^ 4 := by
    exact (show (inner x - inner y) ^ 4 = ((inner x - inner y) ^ 2) ^ 2 by ring1).trans_le
      (fourth.trans_eq (by ring1))
  have firstBound : firstError ^ 2 ≤ (outerRemainder * innerDisplacement ^ 2) * (x - y) ^ 4 :=
    (outerPaid (inside x xInside) (inside y yInside)).trans
      ((Arithmetic.mul_le_mul_of_nonneg_left_direct fourthBound outerRemainderNonnegative).trans_eq (by ring1))
  have tangentBound := outerTangentPaid (inner y) (inside y yInside)
  have secondBound : secondError ^ 2 ≤ (outerTangentBound * innerRemainder) * (x - y) ^ 4 :=
    (show secondError ^ 2 = outerTangent (inner y) ^ 2 *
      (inner x - inner y - innerTangent y * (x - y)) ^ 2 by dsimp only [secondError]; ring1).trans_le
        ((Arithmetic.mul_le_mul_direct tangentBound (innerPaid xInside yInside)
          (Arithmetic.sq_nonneg_direct _) ((Arithmetic.sq_nonneg_direct _).trans tangentBound)).trans_eq (by ring1))
  have identity : outer (inner x) - outer (inner y) - (outerTangent (inner y) * innerTangent y) * (x - y) =
      firstError + secondError := by dsimp only [firstError, secondError]; ring1
  rewrite [identity]
  exact (Square.add_sq_le_two firstError secondError).trans
    ((Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.add_le_add_direct firstBound secondBound)
      (by decide : (0 : Rational) ≤ 2)).trans_eq (by ring1))

end Purelib.Data.Rat.Interval.Composition
