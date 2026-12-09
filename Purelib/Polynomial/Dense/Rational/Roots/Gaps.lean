module

public import Purelib.Polynomial.Dense.Rational.Roots.Crossing
public import Purelib.Polynomial.Dense.Rational.Roots.Removal
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Sign.Products
import Purelib.Data.Rat.Bounds.AccuracyRadius
import Purelib.Tactic.Ring

/-! One-sided signs of successive scalar events with a sign-constant residual. -/

public section

namespace Purelib.Polynomial.Dense.Rational.Roots

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order.Arithmetic
open Purelib.Data.Rat.Sign.Products (sign_power)
open Purelib.Data.Rat.Sign.Basic (sign sign_mul sign_of_neg sign_of_pos)
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)
open Purelib.Data.Rat.Bounds.AccuracyRadius (accuracyRadius accuracyRadius_pos accuracyRadius_sq_lt)

/-- With no removed coordinate in the open gap, all its linear factors preserve their signs. -/
private theorem same_in_gap {p q : CoordinatePolynomial} {rs : List Rational} (removed : Removal p rs q)
    {a b x y : Rational} (hx : a < x ∧ x < b) (hy : a < y ∧ y < b)
    (outside : ∀ r ∈ rs, r ≤ a ∨ b ≤ r) (same : sign (q.eval x) = sign (q.eval y)) :
    sign (p.eval x) = sign (p.eval y) := by
  induction removed with
  | nil => exact same
  | @cons p r rs q f rest ih =>
    have offsets : sign (x - r) = sign (y - r) := by
      rcases outside r (.head _) with left | right
      · exact (sign_of_pos (sub_pos_direct (left.trans_lt hx.1))).trans
          (sign_of_pos (sub_pos_direct (left.trans_lt hy.1))).symm
      · exact (sign_of_neg (sub_neg_direct (hx.2.trans_le right))).trans
          (sign_of_neg (sub_neg_direct (hy.2.trans_le right))).symm
    rw [f.factor x, f.factor y, sign_mul, sign_mul, sign_power, sign_power,
      offsets, ih (fun r h => outside r (.tail _ h)) same]

/-- The outgoing sign at one endpoint equals the incoming sign at the next when the open gap
has no removed root and the residual has constant sign on the open interval `(a, b)`.
Both one-sided evaluations use rational probes inside `(a, b)`. -/
theorem gap_agreement {p q : CoordinatePolynomial} {rs : List Rational} (removed : Removal p rs q)
    {a b : Rational} (proper : a < b)
    (constant : ∀ x y, a < x → x < b → a < y → y < b → sign (q.eval x) = sign (q.eval y))
    (outside : ∀ r ∈ rs, r ≤ a ∨ b ≤ r) (first : FactorAt p a) (last : FactorAt p b) :
    first.rightSign = last.leftSign := by
  let cell : Interval.Bounds := ⟨a, b, proper.le⟩
  let eps := min (accuracyRadius (first.radiusSq cell)) (accuracyRadius (last.radiusSq cell))
  let d := min ((b - a) / 2) eps
  have halfPos := Fraction.Order.Field.div_pos_direct (sub_pos_direct proper) (by decide : (0 : Rational) < 2)
  have dp : 0 < d := Fraction.Order.Basic.lt_min halfPos (Fraction.Order.Basic.lt_min
    (accuracyRadius_pos (first.radiusSq_pos cell)) (accuracyRadius_pos (last.radiusSq_pos cell)))
  have small : d < b - a := (Fraction.Order.Basic.min_le_left _ _).trans_lt
    (Fraction.Order.Field.half_lt_self (sub_pos_direct proper))
  have xgap : a < a + d ∧ a + d < b := by
    constructor
    · exact (show a = a + 0 by rw [add_zero]).trans_lt (add_lt_add_left_direct dp a)
    · exact (add_lt_add_left_direct small a).trans_eq (by ring1)
  have ygap : a < b - d ∧ b - d < b := by
    constructor
    · exact (show a = b - (b - a) by ring1).trans_lt (sub_lt_sub_left_direct small b)
    · exact (sub_lt_sub_left_direct dp b).trans_eq (by ring1)
  have xin : cell.Contains (a + d) := ⟨xgap.1.le, xgap.2.le⟩
  have yin : cell.Contains (b - d) := ⟨ygap.1.le, ygap.2.le⟩
  have leEps : d ≤ eps := Fraction.Order.Basic.min_le_right _ _
  have nearX : ((a + d) - a) ^ 2 < first.radiusSq cell := by
    rw [show a + d - a = d by ring1]
    exact (pow_le_pow_direct dp.le (leEps.trans (Fraction.Order.Basic.min_le_left _ _)) 2).trans_lt
      (accuracyRadius_sq_lt (first.radiusSq_pos cell))
  have nearY : ((b - d) - b) ^ 2 < last.radiusSq cell := by
    rw [show (b - d - b) ^ 2 = d ^ 2 by ring1]
    exact (pow_le_pow_direct dp.le (leEps.trans (Fraction.Order.Basic.min_le_right _ _)) 2).trans_lt
      (accuracyRadius_sq_lt (last.radiusSq_pos cell))
  exact (first.sign_after cell ⟨le_rfl, proper.le⟩ xin nearX xgap.1).symm.trans
    ((same_in_gap removed xgap ygap outside (constant _ _ xgap.1 xgap.2 ygap.1 ygap.2)).trans
      (last.sign_before cell ⟨proper.le, le_rfl⟩ yin nearY ygap.2))

end Purelib.Polynomial.Dense.Rational.Roots

end
