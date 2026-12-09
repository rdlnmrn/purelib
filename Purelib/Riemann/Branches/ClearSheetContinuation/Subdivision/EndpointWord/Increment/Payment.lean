module

public import Purelib.Approximation.Rational.Geometric.Search
public import Purelib.Data.Gaussian.Norm.Basic
public import Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision.EndpointWord
import Purelib.Algebra.NatCast
import Purelib.Algebra.Semiring.Normalization
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision.EndpointWord.Increment
import Purelib.Tactic.Ring

/-! # Finite increment accuracy on one retained endpoint word -/

namespace Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision.EndpointWord

open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius quarterRadius_eq_mul_pow)
open Purelib.Approximation.Rational.Geometric.Search (Selection)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order

/-- The exact squared dyadic count is the fourth power scale at that depth. -/
private theorem increment_countSquare_eq (depth : Nat) :
    (((2 ^ depth : Nat) : Rational) ^ 2) = (4 : Rational) ^ depth := by
  have castPower : ((2 ^ depth : Nat) : Rational) = (2 : Rational) ^ depth :=
    Purelib.Algebra.NatCast.pow 2 depth
  rw [castPower, pow_succ, pow_one, ← Purelib.Algebra.Semiring.Normalization.product_pow]
  exact congrArg (fun base : Rational => base ^ depth) (show (2 : Rational) * 2 = 4 by decide)

/-- The native fourth power scale is positive at every finite depth. -/
private theorem increment_countScale_positive (depth : Nat) : 0 < (4 : Rational) ^ depth :=
  Arithmetic.pow_pos_direct (by decide) depth

/-- Select a dyadic depth for the fourth-order allowance and build the original endpoint word at that depth.

The finite search pays half of the supplied positive target at the original
signed width. The returned word is materialized once at the selected
depth and retains its endpoints and ordered dyadic occurrences.
-/
public def prepareIncrementSubdivision (left right : Endpoint) (quartic : Rational)
    (nonnegative : 0 ≤ quartic) (start : Nat) (target : Rational) (positive : 0 < target) :
    (payment : Selection (quartic * ((right.parameter - left.parameter) ^ 2) ^ 2) start (target / 2)) ×
      EndpointWord payment.stage left right :=
  let payment := Selection.build _ (Arithmetic.mul_nonneg_direct nonnegative (Arithmetic.sq_nonneg_direct _))
    start (target / 2) (Field.div_pos_direct positive (by decide))
  ⟨payment, build payment.stage left right⟩

/-- Allocate half of the total target to one squared reading error on the selected word.

The count is squared because the adjacent increments telescope before
their squared norm is estimated.
-/
@[expose] public def incrementObservationAllowance (depth : Nat) (target : Rational) : Rational :=
  (target / 2) / (4 : Rational) ^ depth

/-- A positive total target gives a positive reading allowance at any selected finite depth. -/
public theorem incrementObservationAllowance_positive (depth : Nat)
    {target : Rational} (positive : 0 < target) :
    0 < incrementObservationAllowance depth target :=
  Field.div_pos_direct (Field.div_pos_direct positive (by decide)) (increment_countScale_positive depth)

set_option cleanup.letToHave false in
/-- Bound the retained endpoint increment by its quadratic term and the supplied positive accuracy target.

The same selected word is used for every edge estimate and both final
readings. Its fourth-order payment uses the original endpoint width, and
each stage comparison spends the separate count-adjusted reading allowance.
-/
public theorem increment_lt_of_paid_edges {left right : Endpoint} {start : Nat}
    {target quartic : Rational}
    (payment : Selection (quartic * ((right.parameter - left.parameter) ^ 2) ^ 2) start (target / 2))
    (word : EndpointWord payment.stage left right) (value : Fin word.val.length → Canonical)
    (quadratic : Rational)
    (localBound : ∀ index : Fin (dyadicEdges payment.stage left right).length,
      let edge := (dyadicEdges payment.stage left right).get index
      let square := (edge.right.parameter - edge.left.parameter) ^ 2
      normSq (value (word.rightIndex index) - value (word.leftIndex index)) ≤
        quadratic * square + quartic * square ^ 2 + incrementObservationAllowance payment.stage target) :
    normSq (value word.last - value word.first) <
      quadratic * (right.parameter - left.parameter) ^ 2 + target := by
  let width := (right.parameter - left.parameter) ^ 2
  let count := (((2 ^ payment.stage : Nat) : Rational) ^ 2)
  let allowance := incrementObservationAllowance payment.stage target
  have total := word.increment_le_of_edges value quadratic quartic allowance localBound
  have spatial :
      quartic * (width * quarterRadius width payment.stage) <
        target / 2 := by
    have reading :
        quartic * (width * quarterRadius width payment.stage) =
          quarterRadius (quartic * width ^ 2) payment.stage := by
      rw [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow]
      ring1
    exact reading.trans_lt (payment.later_accurate (Nat.le_refl _))
  have observations : count * allowance = target / 2 :=
    (congrArg (· * allowance) (increment_countSquare_eq payment.stage)).trans
      ((Purelib.Data.Rat.Fraction.Field.mul_comm _ _).trans
        (Purelib.Data.Rat.Fraction.Field.div_mul_cancel_of_ne _ _ (increment_countScale_positive payment.stage).ne'))
  have together := Arithmetic.add_lt_add_left_direct spatial (quadratic * width)
  have advance := Arithmetic.add_lt_add_right_direct together (target / 2)
  have halves : target / 2 + target / 2 = target :=
    (show target / 2 + target / 2 = (target / 2) * 2 by ring1).trans
      (Purelib.Data.Rat.Fraction.Field.div_mul_cancel_of_ne _ _ (by decide))
  exact total.trans_lt (by
    change quadratic * width + quartic * (width *
      quarterRadius width payment.stage) + count * allowance <
      quadratic * width + target
    rw [observations]
    exact advance.trans_eq (by rw [Purelib.Data.Rat.Fraction.Field.add_assoc, halves]))

end Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision.EndpointWord
