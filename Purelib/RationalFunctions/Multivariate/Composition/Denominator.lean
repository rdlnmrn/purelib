module

public import Purelib.RationalFunctions.Multivariate.Composition
import Purelib.Polynomial.Multivariate.Rational.Substitution
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-! # Denominator-square floors for original rational compositions -/

namespace Purelib.Polynomial.Multivariate

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order

/-- Positive squared coordinate floors evaluate positively at every retained monomial. -/
private theorem monomial_pos {arity : Nat} (monomial : Monomial arity) (floor : Fin arity → Rational)
    (positive : ∀ index, 0 < floor index) : 0 < monomial.eval floor := by
  induction monomial with
  | nil => change (0 : Rational) < 1; decide
  | cons exponent tail ih =>
      exact Arithmetic.mul_pos_direct (Arithmetic.pow_pos_direct (positive 0) exponent)
        (ih (fun index => floor index.succ) (fun index => positive index.succ))

/-- The original monomial at positive floors bounds its squared value at the actual coordinates. -/
private theorem monomial_sq_lower {arity : Nat} (monomial : Monomial arity)
    (floor actual : Fin arity → Rational) (positive : ∀ index, 0 < floor index)
    (lower : ∀ index, floor index ≤ actual index ^ 2) :
    monomial.eval floor ≤ monomial.eval actual ^ 2 := by
  induction monomial with
  | nil => change (1 : Rational) ≤ 1 ^ 2; decide
  | cons exponent tail ih =>
      change floor 0 ^ exponent * tail.eval (fun index => floor index.succ) ≤
        (actual 0 ^ exponent * tail.eval (fun index => actual index.succ)) ^ 2
      rewrite [Fraction.Field.mul_pow_direct]
      have first := Arithmetic.pow_le_pow_direct (positive 0).le (lower 0) exponent
      rw [← pow_mul, show 2 * exponent = exponent * 2 by exact Nat.mul_comm _ _, pow_mul] at first
      exact Arithmetic.mul_le_mul_direct first
        (ih (fun index => floor index.succ) (fun index => actual index.succ)
          (fun index => positive index.succ) (fun index => lower index.succ))
        (monomial_pos tail _ (fun index => positive index.succ)).le (Arithmetic.sq_nonneg_direct _)

/-- Evaluate the exact ordered power product of original term denominators at the supplied squared floors. -/
public def Sparse.substitutionDenominatorFloor {arity : Nat} (polynomial : Sparse Rational arity)
    (floor : Fin arity → Rational) : Rational :=
  (polynomial.terms.map (fun term => term.monomial.eval floor)).foldr (fun a b : Rational => a * b) 1

/-- A finite ordered product of strictly positive readings is strictly positive. -/
private theorem product_pos {α : Type} (read : α → Rational) (positive : ∀ entry, 0 < read entry) :
    ∀ entries : List α, 0 < (entries.map read).foldr (fun a b : Rational => a * b) 1
  | [] => by change (0 : Rational) < 1; decide
  | head :: tail => Arithmetic.mul_pos_direct (positive head) (product_pos read positive tail)

/-- The denominator floor of the original substitution is positive. -/
public theorem Sparse.substitutionDenominatorFloor_pos {arity : Nat} (polynomial : Sparse Rational arity)
    (floor : Fin arity → Rational) (positive : ∀ index, 0 < floor index) :
    0 < polynomial.substitutionDenominatorFloor floor := by
  unfold Sparse.substitutionDenominatorFloor
  exact product_pos (fun (term : Term Rational arity) => term.monomial.eval floor)
    (fun term => monomial_pos term.monomial floor positive)
    polynomial.terms

/-- Bound the square of a finite ordered product using a positive lower reading at each term. -/
private theorem product_sq_lower {α : Type} (floor actual : α → Rational)
    (positive : ∀ entry, 0 < floor entry) (bound : ∀ entry, floor entry ≤ actual entry ^ 2) :
    ∀ entries : List α, (entries.map floor).foldr (fun a b : Rational => a * b) 1 ≤
      ((entries.map actual).foldr (fun a b : Rational => a * b) 1) ^ 2
  | [] => by change (1 : Rational) ≤ 1 ^ 2; decide
  | head :: tail => by
      change floor head * (tail.map floor).foldr (fun a b : Rational => a * b) 1 ≤
        (actual head * (tail.map actual).foldr (fun a b : Rational => a * b) 1) ^ 2
      rewrite [Fraction.Field.mul_pow_direct]
      exact Arithmetic.mul_le_mul_direct (bound head) (product_sq_lower floor actual positive bound tail)
        (product_pos floor positive tail).le (Arithmetic.sq_nonneg_direct _)

/-- The original substitution denominator satisfies the evaluated product of the actual squared coordinate floors. -/
public theorem Sparse.substitutionDenominatorFloor_le {arity target : Nat}
    (polynomial : Sparse Rational arity)
    (coordinates : Fin arity → RationalFunctions.Multivariate.RationalFunction target)
    (environment : Fin target → Rational) (floor : Fin arity → Rational)
    (positive : ∀ index, 0 < floor index)
    (lower : ∀ index, floor index ≤ (coordinates index).denominator.eval environment ^ 2) :
    polynomial.substitutionDenominatorFloor floor ≤
      (polynomial.substitute coordinates).denominator.eval environment ^ 2 := by
  let actual := fun index => (coordinates index).denominator.eval environment
  have reading := Sparse.substitute_denominator polynomial coordinates environment
  unfold Sparse.substitutionDenominatorFloor
  rewrite [reading]
  change (polynomial.terms.map (fun term => term.monomial.eval floor)).foldr (· * ·) 1 ≤
    ((polynomial.terms.map (fun term => term.monomial.eval actual)).foldr (· * ·) 1) ^ 2
  exact product_sq_lower (fun (term : Term Rational arity) => term.monomial.eval floor)
    (fun term => term.monomial.eval actual) (fun term => monomial_pos term.monomial floor positive)
    (fun term => monomial_sq_lower term.monomial floor actual positive lower) polynomial.terms

end Purelib.Polynomial.Multivariate

namespace Purelib.RationalFunctions.Multivariate.RationalFunction

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Polynomial.Multivariate (Sparse)

/-- The actual original rational composition denominator has a floor computed from both original polynomial factors.

The two substitution products come from the retained numerator and
denominator term lists. The remaining floor concerns the original outer
denominator reading at the actual coordinate image. -/
public def compositionDenominatorFloor {arity : Nat} (input : RationalFunction arity)
    (coordinateFloor : Fin arity → Rational) (outerFloor : Rational) : Rational :=
  input.numerator.substitutionDenominatorFloor coordinateFloor *
    input.denominator.substitutionDenominatorFloor coordinateFloor * outerFloor

/-- Positive component and exterior floors give a positive composed denominator-square floor. -/
public theorem compositionDenominatorFloor_pos {arity : Nat} (input : RationalFunction arity)
    (coordinateFloor : Fin arity → Rational) (outerFloor : Rational)
    (coordinatesPositive : ∀ index, 0 < coordinateFloor index) (outerPositive : 0 < outerFloor) :
    0 < input.compositionDenominatorFloor coordinateFloor outerFloor :=
  Arithmetic.mul_pos_direct (Arithmetic.mul_pos_direct
    (input.numerator.substitutionDenominatorFloor_pos coordinateFloor coordinatesPositive)
    (input.denominator.substitutionDenominatorFloor_pos coordinateFloor coordinatesPositive)) outerPositive

/-- The literal composition denominator square satisfies its original computed floor. -/
public theorem compositionDenominatorFloor_le {arity target : Nat} (input : RationalFunction arity)
    (coordinates : Fin arity → RationalFunction target) (environment : Fin target → Rational)
    (coordinateFloor : Fin arity → Rational) (outerFloor : Rational)
    (coordinatesDefined : ∀ index, (coordinates index).Defined environment)
    (coordinatesPositive : ∀ index, 0 < coordinateFloor index)
    (coordinatesBound : ∀ index, coordinateFloor index ≤ (coordinates index).denominator.eval environment ^ 2)
    (outerPositive : 0 < outerFloor)
    (outerBound : outerFloor ≤ input.denominator.eval (fun index => (coordinates index).eval environment) ^ 2) :
    input.compositionDenominatorFloor coordinateFloor outerFloor ≤
      (input.compose coordinates).denominator.eval environment ^ 2 := by
  let numerator := input.numerator.substitute coordinates
  let denominator := input.denominator.substitute coordinates
  let original := input.denominator.eval (fun index => (coordinates index).eval environment)
  have numeratorFloor := input.numerator.substitutionDenominatorFloor_le coordinates environment
    coordinateFloor coordinatesPositive coordinatesBound
  have denominatorFloor := input.denominator.substitutionDenominatorFloor_le coordinates environment
    coordinateFloor coordinatesPositive coordinatesBound
  have denominatorExact : denominator.numerator.eval environment =
      original * denominator.denominator.eval environment := by
    rewrite [RationalFunction.numerator_eval _ _ (input.denominator.substitute_defined _ _ coordinatesDefined),
      Sparse.substitute_eval input.denominator _ _ coordinatesDefined]
    rfl
  have product := Arithmetic.mul_le_mul_direct numeratorFloor denominatorFloor
    (input.denominator.substitutionDenominatorFloor_pos coordinateFloor coordinatesPositive).le
    (Arithmetic.sq_nonneg_direct (numerator.denominator.eval environment))
  have bound := Arithmetic.mul_le_mul_direct product outerBound outerPositive.le
    (Arithmetic.mul_nonneg_direct (Arithmetic.sq_nonneg_direct (numerator.denominator.eval environment))
      (Arithmetic.sq_nonneg_direct (denominator.denominator.eval environment)))
  refine bound.trans_eq ?_
  change _ = (Sparse.mul numerator.denominator denominator.numerator).eval environment ^ 2
  rewrite [Sparse.eval_mul, denominatorExact]
  ring1

/-- Recover a physical denominator-square floor from the exact composed quotient and its clearing factors.

The two upper bounds concern the actual original polynomial substitution
denominators. Dividing the retained lower bound by their product gives a
positive floor for the original quotient's denominator at the coordinate image.
-/
public theorem imageDenominatorFloor_le {arity target : Nat} (input : RationalFunction arity)
    (coordinates : Fin arity → RationalFunction target) (environment : Fin target → Rational)
    (defined : ∀ index, (coordinates index).Defined environment)
    {lower firstUpper lastUpper : Rational}
    (firstPositive : 0 < firstUpper) (lastPositive : 0 < lastUpper)
    (firstBound : (input.numerator.substitute coordinates).denominator.eval environment ^ 2 ≤ firstUpper)
    (lastBound : (input.denominator.substitute coordinates).denominator.eval environment ^ 2 ≤ lastUpper)
    (retained : lower ≤ (input.compose coordinates).denominator.eval environment ^ 2) :
    lower / (firstUpper * lastUpper) ≤
      input.denominator.eval (fun index => (coordinates index).eval environment) ^ 2 := by
  let physical := input.denominator.eval (fun index => (coordinates index).eval environment)
  let first := (input.numerator.substitute coordinates).denominator.eval environment
  let last := (input.denominator.substitute coordinates).denominator.eval environment
  have factors : (input.compose coordinates).denominator.eval environment = first * (physical * last) := by
    rw [input.compose_denominator coordinates environment defined]
    unfold first last physical
    rw [Sparse.substitute_denominator, Sparse.substitute_denominator]
  apply (Field.div_le_iff_pos (Arithmetic.mul_pos_direct firstPositive lastPositive)).mpr
  refine retained.trans ?_
  rw [factors]
  have both := Arithmetic.mul_le_mul_direct firstBound lastBound (Arithmetic.sq_nonneg_direct last) firstPositive.le
  calc
    (first * (physical * last)) ^ 2 = physical ^ 2 * (first ^ 2 * last ^ 2) := by ring1
    _ ≤ physical ^ 2 * (firstUpper * lastUpper) :=
      Arithmetic.mul_le_mul_of_nonneg_left_direct both (Arithmetic.sq_nonneg_direct physical)

end Purelib.RationalFunctions.Multivariate.RationalFunction
