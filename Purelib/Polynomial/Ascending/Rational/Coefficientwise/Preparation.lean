module

public import Purelib.Polynomial.Ascending.Rational.Coefficientwise
public import Purelib.Data.Vector.Basic
public import Purelib.Data.Fin.Check
import Purelib.Data.Nat.Order
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Checked original zero-padded coefficient tables

One retained finite reading bank covers both original coefficient lists.
Checking that bank returns agreement or an actual bounded degree with unequal
cached entries. Trailing zeros preserve coefficient agreement without changing
either nominal input table.
-/

public section

namespace Purelib.Polynomial.Ascending.Rational.Coefficientwise

open Purelib.Polynomial.Ascending.Rational
open Purelib.Polynomial.Ascending.Rational.Basic (CoefficientPolynomial)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Fin (Check)
open Purelib.Data.Nat

/-- The exact finite degree extent covers both original retained coefficient lists. -/
@[expose] def extent (left right : CoefficientPolynomial) : Nat :=
  max left.coefficients.length right.coefficients.length

/-- Every degree at or beyond the original finite coefficient length has zero reading. -/
private theorem coefficient_beyond : ∀ (coefficients : List Rational) (degree : Nat),
    coefficients.length ≤ degree → Basic.coefficientCoefficients coefficients degree = 0
  | [], degree, _ => Basic.coefficientCoefficients_nil degree
  | _ :: _, 0, bound => False.elim (Nat.not_succ_le_zero _ bound)
  | _ :: remaining, degree + 1, bound => coefficient_beyond remaining degree (Nat.le_of_succ_le_succ bound)

set_option genInjectivity false in
/-- Paired original coefficient readings materialized once at their same bounded degrees. -/
structure Readings (left right : CoefficientPolynomial) where
  /-- The retained scalar pairs in original degree order. -/
  values : VectorData (Rational × Rational) (extent left right)
  /-- Every cached pair reads those same original tables at that same degree. -/
  values_eq : ∀ index, values index = (Basic.coefficient left index.val, Basic.coefficient right index.val)

constructive_injectivity Readings

namespace Readings

/-- Materialize both original zero-padded coefficient readings once in one retained finite bank. -/
@[expose] def ofPolynomials (left right : CoefficientPolynomial) : Readings left right :=
  let entries := fun index : Fin (extent left right) =>
    (Basic.coefficient left index.val, Basic.coefficient right index.val)
  ⟨vectorOfFn entries, vectorOfFn_apply entries⟩

/-- Agreement of the retained finite bank proves agreement at every original zero-padded degree. -/
theorem coefficientwise {left right : CoefficientPolynomial} (readings : Readings left right)
    (checked : ∀ index, (readings.values index).1 = (readings.values index).2) : CoefficientwiseEqual left right := by
  intro degree
  by_cases within : degree < extent left right
  · let index : Fin (extent left right) := ⟨degree, within⟩
    exact (congrArg Prod.fst (readings.values_eq index)).symm.trans
      ((checked index).trans (congrArg Prod.snd (readings.values_eq index)))
  · have outside : extent left right ≤ degree := Nat.le_of_not_gt within
    have leftBound : left.coefficients.length ≤ degree := (Order.le_max_left _ _).trans outside
    have rightBound : right.coefficients.length ≤ degree := (Order.le_max_right _ _).trans outside
    exact (coefficient_beyond left.coefficients degree leftBound).trans
      (coefficient_beyond right.coefficients degree rightBound).symm

/-- Unequal cached entries at one original bounded degree refute agreement of those same original tables. -/
theorem different {left right : CoefficientPolynomial} (readings : Readings left right)
    (index : Fin (extent left right)) (mismatch : (readings.values index).1 ≠ (readings.values index).2) :
    ¬ CoefficientwiseEqual left right := fun agreement => mismatch
  ((congrArg Prod.fst (readings.values_eq index)).trans
    ((agreement index.val).trans (congrArg Prod.snd (readings.values_eq index)).symm))

end Readings

set_option genInjectivity false in
/-- A complete finite coefficient comparison retains its exact original reading bank and success or failure witness. -/
inductive Preparation (left right : CoefficientPolynomial) where
  /-- Every original cached coefficient pair agrees. -/
  | equal (readings : Readings left right) (checked : ∀ index, (readings.values index).1 = (readings.values index).2)
  /-- One actual original bounded degree has unequal retained scalar readings. -/
  | different (readings : Readings left right) (index : Fin (extent left right))
      (mismatch : (readings.values index).1 ≠ (readings.values index).2)

constructive_injectivity Preparation

namespace Preparation

/-- The retained original comparison is the successful agreement constructor. -/
@[expose] def Accepted {left right : CoefficientPolynomial} : Preparation left right → Prop
  | .equal _ _ => True
  | .different _ _ _ => False

/-- The original finite comparison outcome has executable success decidability. -/
instance {left right : CoefficientPolynomial} (result : Preparation left right) : Decidable result.Accepted :=
  match result with
  | .equal _ _ => isTrue ⟨⟩
  | .different _ _ _ => isFalse id

/-- Successful original comparison yields coefficientwise agreement from the exact retained readings. -/
theorem agreement {left right : CoefficientPolynomial} (result : Preparation left right)
    (accepted : result.Accepted) : CoefficientwiseEqual left right := by
  cases result with
  | equal readings checked => exact readings.coefficientwise checked
  | different _ _ _ => exact False.elim accepted

end Preparation

/-- Check the same original reading bank, retaining an actual bounded coefficient mismatch on failure. -/
@[expose] def prepare (left right : CoefficientPolynomial) : Preparation left right :=
  let readings := Readings.ofPolynomials left right
  match Check.check (fun index => (readings.values index).1 = (readings.values index).2) with
  | .valid checked => .equal readings checked
  | .invalid index mismatch => .different readings index mismatch

end Purelib.Polynomial.Ascending.Rational.Coefficientwise
