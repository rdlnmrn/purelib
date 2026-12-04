module

public import Purelib.Polynomial.Multivariate.Evaluation
public import Purelib.Data.Rat.Interval.Basic
public import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Basic
public import Purelib.Data.Rat.Interval.Arithmetic
public import Purelib.Data.Rat.Interval.Arithmetic.Square
public import Purelib.Data.Rat.Interval.Arithmetic.Width
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Fin
import Purelib.Polynomial.Multivariate.Sparse.WeightedSum
import Purelib.Tactic.Ring
public import Purelib.Polynomial.Multivariate.Rational.CoordinateDerivative
import Purelib.Data.Rat.Fraction.Cast

/-!
# Signed enclosures of finite sparse polynomials

The enclosure follows the original coordinate order and retained coefficient
list. Squaring an interval that includes zero preserves a nonnegative lower
bound for each even power.
-/

namespace Purelib.Polynomial.Multivariate

open Purelib.Data.Rat
open Fraction (Rational)
open Interval (Bounds)
open Fraction.Order.Arithmetic (abs_nonneg_direct mul_le_mul_direct mul_le_mul_of_nonneg_left_direct
  add_le_add_direct mul_nonneg_direct)
open Interval.Arithmetic (add_magnitude_le add_width constant_magnitude constant_width mul_magnitude_le
  mul_width_le scale_magnitude_le scale_width_le square_magnitude_le square_width_le)

namespace Sparse

/-- Enclose one power of an original rational coordinate interval. -/
@[expose] public def enclosePower (bounds : Bounds) : Nat → Bounds
  | 0 => Interval.Arithmetic.constant 1
  | 1 => bounds
  | exponent + 2 => Interval.Arithmetic.mul (enclosePower bounds exponent) (bounds.square)

/-- The original coordinate's power belongs to the corresponding interval. -/
private theorem power_inside (bounds : Bounds) {point : Rational}
    (inside : bounds.Contains point) : (exponent : Nat) →
      (enclosePower bounds exponent).Contains (point ^ exponent)
  | 0 => by
    rewrite [pow_zero]
    exact ⟨Fraction.Order.Basic.le_refl _, Fraction.Order.Basic.le_refl _⟩
  | 1 => by
    rewrite [pow_one]
    exact inside
  | exponent + 2 => by
    change (Interval.Arithmetic.mul (enclosePower bounds exponent) (bounds.square)).Contains
      (point ^ (exponent + 2))
    rewrite [pow_add]
    exact Interval.Arithmetic.mul_contains _ _ (power_inside bounds inside exponent) (Bounds.square_contains inside)

/-- Multiply the original exponent factors' interval enclosures in coordinate order. -/
@[expose] public def encloseMonomial : {arity : Nat} → Monomial arity → (Fin arity → Bounds) → Bounds
  | 0, .nil, _ => Interval.Arithmetic.constant 1
  | _ + 1, .cons exponent tail, box =>
      Interval.Arithmetic.mul (enclosePower (box 0) exponent)
        (encloseMonomial tail (fun index => box index.succ))

/-- Every evaluation of the original monomial in the box is enclosed. -/
private theorem monomial_inside : {arity : Nat} → (monomial : Monomial arity) →
    (box : Fin arity → Bounds) → (point : Fin arity → Rational) →
    (∀ index, (box index).Contains (point index)) →
    (encloseMonomial monomial box).Contains (monomial.eval point)
  | 0, .nil, _, _, _ => ⟨Fraction.Order.Basic.le_refl _, Fraction.Order.Basic.le_refl _⟩
  | _ + 1, .cons exponent tail, box, point, inside =>
      Interval.Arithmetic.mul_contains _ _ (power_inside (box 0) (inside 0) exponent)
        (monomial_inside tail (fun index => box index.succ) (fun index => point index.succ)
          (fun index => inside index.succ))

/-- Sum the coefficient-weighted interval ranges in the original retained order. -/
@[expose] public def encloseWeightedTerms {arity : Nat} (ranges : Monomial arity → Bounds) :
    List (Term Rational arity) → Bounds
  | [] => Interval.Arithmetic.constant 0
  | first :: remaining =>
      Interval.Arithmetic.add (Interval.Arithmetic.scale first.coefficient (ranges first.monomial))
        (encloseWeightedTerms ranges remaining)

/-- Every weighted reading whose original factors are enclosed belongs to the computed interval. -/
private theorem weightedTerms_inside {arity : Nat} (ranges : Monomial arity → Bounds)
    (weights : Monomial arity → Rational) (inside : ∀ monomial, (ranges monomial).Contains (weights monomial)) :
    (terms : List (Term Rational arity)) →
      (encloseWeightedTerms ranges terms).Contains (Terms.weightedSum weights terms)
  | [] => ⟨Fraction.Order.Basic.le_refl _, Fraction.Order.Basic.le_refl _⟩
  | first :: remaining =>
      Interval.Arithmetic.add_contains _ _
        (Interval.Arithmetic.scale_contains first.coefficient _ (inside first.monomial))
        (weightedTerms_inside ranges weights inside remaining)

/-- Compute a signed enclosure on the supplied closed rational coordinate box.

The interval is obtained from the original polynomial's finite terms, keeping
all arithmetic and endpoints rational.
-/
@[expose] public def enclose {arity : Nat} (box : Fin arity → Bounds) (polynomial : Sparse Rational arity) : Bounds :=
  encloseWeightedTerms (fun monomial => encloseMonomial monomial box) polynomial.terms

/-- The computed interval contains the original polynomial's value at every contained rational point. -/
public theorem eval_mem_enclose {arity : Nat} (box : Fin arity → Bounds) (polynomial : Sparse Rational arity)
    (point : Fin arity → Rational) (inside : ∀ index, (box index).Contains (point index)) :
    (polynomial.enclose box).Contains (polynomial.eval point) := by
  change (polynomial.enclose box).Contains (Terms.eval point polynomial.terms)
  rewrite [Terms.eval_eq_weightedSum]
  exact weightedTerms_inside _ _ (fun monomial => monomial_inside monomial box point inside) _

/-- Factor the difference of two coordinate powers without dividing. -/
private def powerSecant (left right : Rational) : Nat → Rational
  | 0 => 0
  | exponent + 1 => left ^ exponent + right * powerSecant left right exponent

/-- The original difference of powers factors through the original coordinate difference. -/
private theorem power_factor (left right : Rational) : (exponent : Nat) →
    right ^ exponent - left ^ exponent = (right - left) * powerSecant left right exponent
  | 0 => by
    change right ^ 0 - left ^ 0 = (right - left) * 0
    rewrite [pow_zero, pow_zero]
    ring1
  | exponent + 1 => by
    change right ^ (exponent + 1) - left ^ (exponent + 1) =
      (right - left) * (left ^ exponent + right * powerSecant left right exponent)
    calc
      _ = (right - left) * left ^ exponent + right * (right ^ exponent - left ^ exponent) := by
        rewrite [pow_succ, pow_succ]
        ring1
      _ = _ := by
        rewrite [power_factor left right exponent]
        ring1

/-- The coincident secant of a power is its formal derivative. -/
private theorem powerSecant_diagonal (point : Rational) : (exponent : Nat) →
    powerSecant point point exponent = (exponent : Rational) * point ^ (exponent - 1)
  | 0 => by
    change 0 = (0 : Rational) * point ^ 0
    rewrite [zero_mul]
    rfl
  | 1 => by
    change point ^ 0 + point * 0 = (1 : Rational) * point ^ 0
    rewrite [pow_zero, mul_zero, add_zero, one_mul]
    rfl
  | exponent + 2 => by
    change point ^ (exponent + 1) + point * powerSecant point point (exponent + 1) =
      ((exponent + 1 + 1 : Nat) : Rational) * point ^ (exponent + 1)
    rewrite [powerSecant_diagonal point (exponent + 1), Fraction.Cast.natCast_add_direct (exponent + 1) 1]
    change point ^ (exponent + 1) + point * (((exponent + 1 : Nat) : Rational) * point ^ exponent) =
      (((exponent + 1 : Nat) : Rational) + 1) * point ^ (exponent + 1)
    rewrite [pow_succ point exponent]
    ring1

/-- Enclose the exact power quotient for two arguments from the original bounds. -/
private def enclosePowerSecant (bounds : Bounds) : Nat → Bounds
  | 0 => Interval.Arithmetic.constant 0
  | exponent + 1 =>
      Interval.Arithmetic.add (enclosePower bounds exponent)
        (Interval.Arithmetic.mul bounds (enclosePowerSecant bounds exponent))

/-- The quotient enclosure contains the original two-power factor. -/
private theorem powerSecant_inside (bounds : Bounds) {left right : Rational}
    (leftInside : bounds.Contains left) (rightInside : bounds.Contains right) : (exponent : Nat) →
    (enclosePowerSecant bounds exponent).Contains (powerSecant left right exponent)
  | 0 => ⟨Fraction.Order.Basic.le_refl _, Fraction.Order.Basic.le_refl _⟩
  | exponent + 1 =>
    Interval.Arithmetic.add_contains _ _ (power_inside bounds leftInside exponent)
      (Interval.Arithmetic.mul_contains _ _ rightInside (powerSecant_inside bounds leftInside rightInside exponent))

/-- Remove the selected coordinate's exponent, retaining its original value and the remaining factors. -/
private def splitPower : {arity : Nat} → Fin arity → Monomial arity → Nat × Monomial arity
  | 0, direction, _ => Fin.elim0 direction
  | _ + 1, direction, .cons exponent tail =>
      Fin.cases (exponent, .cons 0 tail) (fun index =>
        let split := splitPower index tail
        (split.1, .cons exponent split.2)) direction

/-- Evaluate an original monomial with its selected power separated from all transverse factors. -/
private theorem eval_splitPower : {arity : Nat} → (direction : Fin arity) → (monomial : Monomial arity) →
    (left right : Fin arity → Rational) → (∀ index, index ≠ direction → left index = right index) →
      monomial.eval right =
        right direction ^ (splitPower direction monomial).1 * (splitPower direction monomial).2.eval left
  | 0, direction, _, _, _, _ => Fin.elim0 direction
  | _ + 1, direction, .cons exponent tail, left, right, agree => by
    revert agree
    refine Fin.cases ?_ (fun index => ?_) direction
    · intro agree
      have same := tail.eval_congr (fun index => right index.succ) (fun index => left index.succ)
        (fun index => (agree index.succ (Purelib.Data.Fin.succ_ne_zero index)).symm)
      change right 0 ^ exponent * tail.eval (fun index => right index.succ) =
        right 0 ^ exponent * (left 0 ^ 0 * tail.eval (fun index => left index.succ))
      rewrite [same, pow_zero, one_mul]
      rfl
    · intro agree
      let leftTail := fun coordinate => left (Fin.succ coordinate)
      let rightTail := fun coordinate => right (Fin.succ coordinate)
      let split := splitPower index tail
      have same := eval_splitPower index tail leftTail rightTail (fun coordinate different =>
        agree coordinate.succ (fun equal => different (Fin.ext (Nat.succ.inj (congrArg Fin.val equal)))))
      have first := (agree 0 (Ne.symm (Purelib.Data.Fin.succ_ne_zero index))).symm
      change right 0 ^ exponent * tail.eval rightTail =
        rightTail index ^ split.1 * (left 0 ^ exponent * split.2.eval leftTail)
      rewrite [same, first]
      ring1

/-- Read the original signed coordinate difference factor on the original monomial. -/
private def secantWeight {arity : Nat} (direction : Fin arity) (left right : Fin arity → Rational)
    (monomial : Monomial arity) : Rational :=
  let split := splitPower direction monomial
  powerSecant (left direction) (right direction) split.1 * split.2.eval left

/-- The original coincident monomial secant reads its formal partial. -/
private theorem secantWeight_diagonal : {arity : Nat} → (direction : Fin arity) →
    (point : Fin arity → Rational) → (monomial : Monomial arity) →
      secantWeight direction point point monomial =
        let lowered := monomial.lowerExponent direction
        (lowered.1 : Rational) * lowered.2.eval point
  | 0, direction, _, _ => Fin.elim0 direction
  | _ + 1, direction, point, .cons exponent tail => by
    refine Fin.cases ?_ (fun index => ?_) direction
    · change powerSecant (point 0) (point 0) exponent * (point 0 ^ 0 * tail.eval _) =
        (exponent : Rational) * (point 0 ^ (exponent - 1) * tail.eval _)
      rewrite [powerSecant_diagonal, pow_zero, one_mul]
      exact mul_assoc _ _ _
    · let rest := fun coordinate => point (Fin.succ coordinate)
      let split := splitPower index tail
      let lowered := tail.lowerExponent index
      have remaining := secantWeight_diagonal index rest tail
      change powerSecant (rest index) (rest index) split.1 * split.2.eval rest =
        (lowered.1 : Rational) * lowered.2.eval rest at remaining
      change powerSecant (rest index) (rest index) split.1 *
          (point 0 ^ exponent * split.2.eval rest) =
        (lowered.1 : Rational) * (point 0 ^ exponent * lowered.2.eval rest)
      calc
        _ = point 0 ^ exponent *
            (powerSecant (rest index) (rest index) split.1 * split.2.eval rest) := by ring1
        _ = _ := by
          rewrite [remaining]
          ring1

/-- Enclose the same exact coordinate difference factor. -/
private def encloseMonomialSecant {arity : Nat} (box : Fin arity → Bounds) (direction : Fin arity)
    (monomial : Monomial arity) : Bounds :=
  let split := splitPower direction monomial
  Interval.Arithmetic.mul (enclosePowerSecant (box direction) split.1) (encloseMonomial split.2 box)

/-- The interval for the selected power and transverse factors encloses the exact secant weight. -/
private theorem secantWeight_inside {arity : Nat} (box : Fin arity → Bounds) (direction : Fin arity)
    (left right : Fin arity → Rational) (leftInside : ∀ index, (box index).Contains (left index))
    (rightInside : ∀ index, (box index).Contains (right index)) (monomial : Monomial arity) :
    (encloseMonomialSecant box direction monomial).Contains (secantWeight direction left right monomial) :=
  Interval.Arithmetic.mul_contains _ _
    (powerSecant_inside _ (leftInside direction) (rightInside direction) _)
    (monomial_inside _ box left leftInside)

/-- The original monomial difference has the computed secant weight as its factor. -/
private theorem monomial_factor {arity : Nat} (direction : Fin arity) (left right : Fin arity → Rational)
    (agree : ∀ index, index ≠ direction → left index = right index) (monomial : Monomial arity) :
    monomial.eval right - monomial.eval left = (right direction - left direction) *
      secantWeight direction left right monomial := by
  let split := splitPower direction monomial
  change _ = (right direction - left direction) *
    (powerSecant (left direction) (right direction) split.1 * split.2.eval left)
  rewrite [eval_splitPower direction monomial left right agree,
    eval_splitPower direction monomial left left (fun _ _ => rfl)]
  change right direction ^ split.1 * split.2.eval left - left direction ^ split.1 * split.2.eval left = _
  calc
    _ = (right direction ^ split.1 - left direction ^ split.1) * split.2.eval left := by ring1
    _ = _ := by
      rewrite [power_factor]
      ring1

/-- Compute a range for the exact coordinate secant factors of the original polynomial.

The same selected coordinate is varied at both endpoints. The other
coordinates are shared, so their original monomial factors are evaluated once.
-/
public def encloseSecant {arity : Nat} (box : Fin arity → Bounds) (direction : Fin arity)
    (polynomial : Sparse Rational arity) : Bounds :=
  encloseWeightedTerms (encloseMonomialSecant box direction) polynomial.terms

/-- The same secant enclosure contains the exact formal coordinate derivative.

Both secant arguments may coincide. The factor at a coincident pair is
the derivative of the original polynomial in that coordinate.
-/
public theorem derivative_mem_encloseSecant {arity : Nat} (box : Fin arity → Bounds) (direction : Fin arity)
    (polynomial : Sparse Rational arity) (point : Fin arity → Rational)
    (inside : ∀ index, (box index).Contains (point index)) :
    (polynomial.encloseSecant box direction).Contains ((polynomial.coordinateDerivative direction).eval point) := by
  rewrite [eval_coordinateDerivative, Terms.eval_eq_weightedSum]
  have exactDiagonal : Terms.weightedSum (fun monomial => monomial.eval point)
      (polynomial.terms.map (Term.coordinateDerivative direction)) =
      Terms.weightedSum (secantWeight direction point point) polynomial.terms := by
    apply Terms.weightedSum_map
    intro term
    change (term.coefficient * ((term.monomial.lowerExponent direction).1 : Rational)) *
        (term.monomial.lowerExponent direction).2.eval point =
      term.coefficient * secantWeight direction point point term.monomial
    rw [secantWeight_diagonal]
    exact mul_assoc _ _ _
  rewrite [exactDiagonal]
  exact weightedTerms_inside _ _ (secantWeight_inside box direction point point inside inside) _

/-- Two original in-box points agreeing off an axis have an exact enclosed difference factor. -/
public theorem eval_sub_eq_mul_secant {arity : Nat} (box : Fin arity → Bounds) (direction : Fin arity)
    (polynomial : Sparse Rational arity) (left right : Fin arity → Rational)
    (leftInside : ∀ index, (box index).Contains (left index))
    (rightInside : ∀ index, (box index).Contains (right index))
    (agree : ∀ index, index ≠ direction → left index = right index) :
    ∃ slope, (polynomial.encloseSecant box direction).Contains slope ∧
      polynomial.eval right - polynomial.eval left = (right direction - left direction) * slope := by
  refine ⟨polynomial.weightedSum (secantWeight direction left right), ?_, ?_⟩
  · exact weightedTerms_inside _ _ (secantWeight_inside box direction left right leftInside rightInside) _
  · change Terms.eval right polynomial.terms - Terms.eval left polynomial.terms = _
    rewrite [Terms.eval_eq_weightedSum right, Terms.eval_eq_weightedSum left, ← Terms.weightedSum_difference]
    calc
      _ = Terms.weightedSum (fun monomial => (right direction - left direction) *
          secantWeight direction left right monomial) polynomial.terms :=
        Terms.weightedSum_congr _ _ (monomial_factor direction left right agree) _
      _ = _ := Terms.weightedSum_scale _ _ _

/-- A pair of rational numbers bounds interval magnitude and width per unit of supplied input width. -/
private def Fits (interval : Bounds) (inputWidth : Rational) (budget : Rational × Rational) : Prop :=
  interval.magnitude ≤ budget.1 ∧ interval.width ≤ budget.2 * inputWidth

/-- Constants have their exact magnitude and no width growth. -/
private theorem constant_fits (value inputWidth : Rational) :
    Fits (Interval.Arithmetic.constant value) inputWidth (Fraction.abs value, 0) := by
  refine ⟨(constant_magnitude value).le, ?_⟩
  rw [constant_width, zero_mul]

/-- The output magnitude and width coefficients of the product of two interval expressions. -/
private def productBudget (left right : Rational × Rational) : Rational × Rational :=
  (left.1 * right.1, left.1 * right.2 + right.1 * left.2)

/-- Interval multiplication preserves the coefficient bounds on magnitude and width. -/
private theorem mul_fits {left right : Bounds} {inputWidth : Rational} {a b : Rational × Rational}
    (leftFits : Fits left inputWidth a) (rightFits : Fits right inputWidth b) :
    Fits (Interval.Arithmetic.mul left right) inputWidth (productBudget a b) := by
  have aNonnegative := left.magnitude_nonneg.trans leftFits.1
  have bNonnegative := right.magnitude_nonneg.trans rightFits.1
  refine ⟨(mul_magnitude_le _ _).trans
    (mul_le_mul_direct leftFits.1 rightFits.1 right.magnitude_nonneg aNonnegative), ?_⟩
  calc
    _ ≤ left.magnitude * right.width + right.magnitude * left.width := mul_width_le _ _
    _ ≤ a.1 * (b.2 * inputWidth) + b.1 * (a.2 * inputWidth) := add_le_add_direct
      (mul_le_mul_direct leftFits.1 rightFits.2 right.width_nonneg aNonnegative)
      (mul_le_mul_direct rightFits.1 leftFits.2 left.width_nonneg bNonnegative)
    _ = _ := by dsimp only [productBudget]; ring1

/-- The square has the product coefficient bound while retaining its squared interval arithmetic. -/
private theorem square_fits {interval : Bounds} {inputWidth : Rational} {budget : Rational × Rational}
    (fits : Fits interval inputWidth budget) :
    Fits interval.square inputWidth (productBudget budget budget) := by
  have nonnegative := interval.magnitude_nonneg.trans fits.1
  refine ⟨(square_magnitude_le _).trans
    (mul_le_mul_direct fits.1 fits.1 interval.magnitude_nonneg nonnegative), ?_⟩
  calc
    _ ≤ 2 * interval.magnitude * interval.width := square_width_le _
    _ = 2 * (interval.magnitude * interval.width) := mul_assoc _ _ _
    _ ≤ 2 * (budget.1 * (budget.2 * inputWidth)) :=
      mul_le_mul_of_nonneg_left_direct (mul_le_mul_direct fits.1 fits.2 interval.width_nonneg nonnegative)
        (by decide)
    _ = _ := by dsimp only [productBudget]; ring1

/-- Scaling multiplies both coefficients by the absolute value of its retained coefficient. -/
private theorem scale_fits (factor : Rational) {interval : Bounds} {inputWidth : Rational}
    {budget : Rational × Rational} (fits : Fits interval inputWidth budget) :
    Fits (Interval.Arithmetic.scale factor interval) inputWidth
      (Fraction.abs factor * budget.1, Fraction.abs factor * budget.2) := by
  have nonnegative := abs_nonneg_direct factor
  refine ⟨(scale_magnitude_le _ _).trans (mul_le_mul_of_nonneg_left_direct fits.1 nonnegative), ?_⟩
  exact ((scale_width_le _ _).trans (mul_le_mul_of_nonneg_left_direct fits.2 nonnegative)).trans_eq
    (mul_assoc _ _ _).symm

/-- Sum the magnitude and width coefficients of two interval expressions. -/
private def sumBudget (left right : Rational × Rational) : Rational × Rational :=
  (left.1 + right.1, left.2 + right.2)

/-- The sum interval obeys the sum of the original magnitude and width coefficients. -/
private theorem add_fits {left right : Bounds} {inputWidth : Rational} {a b : Rational × Rational}
    (leftFits : Fits left inputWidth a) (rightFits : Fits right inputWidth b) :
    Fits (Interval.Arithmetic.add left right) inputWidth (sumBudget a b) := by
  refine ⟨(add_magnitude_le _ _).trans (add_le_add_direct leftFits.1 rightFits.1), ?_⟩
  rw [add_width]
  exact (add_le_add_direct leftFits.2 rightFits.2).trans_eq (by dsimp only [sumBudget]; ring1)

/-- Magnitude and width coefficients of an original power enclosure. -/
private def powerBudget (radius : Rational) : Nat → Rational × Rational
  | 0 => (1, 0)
  | 1 => (radius, 1)
  | exponent + 2 => productBudget (powerBudget radius exponent) (productBudget (radius, 1) (radius, 1))

/-- The power enclosure obeys its coefficient bounds on the original input interval. -/
private theorem power_fits (interval : Bounds) {radius inputWidth : Rational}
    (inputFits : Fits interval inputWidth (radius, 1)) : (exponent : Nat) →
      Fits (enclosePower interval exponent) inputWidth (powerBudget radius exponent)
  | 0 => by
    have absOne : Fraction.abs (1 : Rational) = 1 := by decide
    have result := constant_fits 1 inputWidth
    rw [absOne] at result
    exact result
  | 1 => inputFits
  | exponent + 2 => mul_fits (power_fits interval inputFits exponent) (square_fits inputFits)

/-- Magnitude and width coefficients of an original power secant enclosure. -/
private def powerSecantBudget (radius : Rational) : Nat → Rational × Rational
  | 0 => (0, 0)
  | exponent + 1 => sumBudget (powerBudget radius exponent)
      (productBudget (radius, 1) (powerSecantBudget radius exponent))

/-- The original power secant enclosure obeys its coefficient bounds. -/
private theorem powerSecant_fits (interval : Bounds) {radius inputWidth : Rational}
    (inputFits : Fits interval inputWidth (radius, 1)) : (exponent : Nat) →
      Fits (enclosePowerSecant interval exponent) inputWidth (powerSecantBudget radius exponent)
  | 0 => by
    have absZero : Fraction.abs (0 : Rational) = 0 := by decide
    have result := constant_fits 0 inputWidth
    rw [absZero] at result
    exact result
  | exponent + 1 =>
    add_fits (power_fits interval inputFits exponent)
      (mul_fits inputFits (powerSecant_fits interval inputFits exponent))

/-- Magnitude and width coefficients of the original product of monomial powers. -/
private def monomialBudget (radius : Rational) : {arity : Nat} → Monomial arity → Rational × Rational
  | 0, .nil => (1, 0)
  | _ + 1, .cons exponent tail => productBudget (powerBudget radius exponent) (monomialBudget radius tail)

/-- The retained monomial enclosure obeys its coefficient bounds. -/
private theorem monomial_fits {radius inputWidth : Rational} : {arity : Nat} →
    (monomial : Monomial arity) → (box : Fin arity → Bounds) →
    (∀ coordinate, Fits (box coordinate) inputWidth (radius, 1)) →
    Fits (encloseMonomial monomial box) inputWidth (monomialBudget radius monomial)
  | 0, .nil, _, _ => by
    have absOne : Fraction.abs (1 : Rational) = 1 := by decide
    have result := constant_fits 1 inputWidth
    rw [absOne] at result
    exact result
  | _ + 1, .cons exponent tail, box, inputs =>
    mul_fits (power_fits (box 0) (inputs 0) exponent)
      (monomial_fits tail (fun coordinate => box coordinate.succ) (fun coordinate => inputs coordinate.succ))

/-- Magnitude and width coefficients of the original signed secant interval for one monomial. -/
private def monomialSecantBudget {arity : Nat} (radius : Rational) (direction : Fin arity)
    (monomial : Monomial arity) : Rational × Rational :=
  let split := splitPower direction monomial
  productBudget (powerSecantBudget radius split.1) (monomialBudget radius split.2)

/-- The original monomial secant interval obeys its coefficient bounds. -/
private theorem monomialSecant_fits {arity : Nat} {radius inputWidth : Rational}
    (box : Fin arity → Bounds) (direction : Fin arity)
    (inputs : ∀ coordinate, Fits (box coordinate) inputWidth (radius, 1)) (monomial : Monomial arity) :
    Fits (encloseMonomialSecant box direction monomial) inputWidth (monomialSecantBudget radius direction monomial) :=
  let split := splitPower direction monomial
  mul_fits (powerSecant_fits (box direction) (inputs direction) split.1) (monomial_fits split.2 box inputs)

/-- Accumulate the interval magnitude and width coefficients over the original weighted terms. -/
private def weightedBudget {arity : Nat} (factors : Monomial arity → Rational × Rational) :
    List (Term Rational arity) → Rational × Rational
  | [] => (0, 0)
  | first :: rest =>
    let bound := factors first.monomial
    let coefficient := Fraction.abs first.coefficient
    sumBudget (coefficient * bound.1, coefficient * bound.2) (weightedBudget factors rest)

/-- The actual interval sum obeys the coefficient bounds computed for the original weighted terms. -/
private theorem weighted_fits {arity : Nat} {inputWidth : Rational}
    {ranges : Monomial arity → Bounds} {factors : Monomial arity → Rational × Rational}
    (factorFits : ∀ monomial, Fits (ranges monomial) inputWidth (factors monomial)) :
    (terms : List (Term Rational arity)) →
    Fits (encloseWeightedTerms ranges terms) inputWidth (weightedBudget factors terms)
  | [] => by
    have absZero : Fraction.abs (0 : Rational) = 0 := by decide
    have result := constant_fits 0 inputWidth
    rw [absZero] at result
    exact result
  | first :: rest =>
    add_fits (scale_fits first.coefficient (factorFits first.monomial)) (weighted_fits factorFits rest)

/-- Compute the endpoint magnitude bound of the original polynomial interval expression.

The coefficient follows the same retained monomial products and signed
term scales as the width coefficient for the supplied coordinate radius.
-/
public def magnitudeCoefficient {arity : Nat} (radius : Rational) (polynomial : Sparse Rational arity) : Rational :=
  (weightedBudget (monomialBudget radius) polynomial.terms).1

/-- The actual polynomial enclosure magnitude respects the original term and coordinate magnitudes. -/
public theorem enclose_magnitude_le {arity : Nat} (box : Fin arity → Bounds)
    (polynomial : Sparse Rational arity) {radius inputWidth : Rational}
    (magnitudes : ∀ coordinate, (box coordinate).magnitude ≤ radius)
    (widths : ∀ coordinate, (box coordinate).width ≤ inputWidth) :
    (polynomial.enclose box).magnitude ≤ polynomial.magnitudeCoefficient radius := by
  have inputs (coordinate : Fin arity) : Fits (box coordinate) inputWidth (radius, 1) :=
    ⟨magnitudes coordinate, (widths coordinate).trans_eq (one_mul inputWidth).symm⟩
  exact (weighted_fits (fun monomial => monomial_fits monomial box inputs) polynomial.terms).1

/-- Compute a uniform linear width coefficient for the original signed polynomial enclosure.

The supplied radius bounds each input interval's endpoint magnitude. The
coefficient follows the original interval products and retained term weights.
-/
public def widthCoefficient {arity : Nat} (radius : Rational) (polynomial : Sparse Rational arity) : Rational :=
  (weightedBudget (monomialBudget radius) polynomial.terms).2

/-- Bound the actual signed enclosure's width by its computed coefficient times the input width.

The same upper bounds on coordinate widths and magnitudes are used in the
original powers, products, and weighted sum.
-/
public theorem enclose_width_le {arity : Nat} (box : Fin arity → Bounds)
    (polynomial : Sparse Rational arity) {radius inputWidth : Rational}
    (magnitudes : ∀ coordinate, (box coordinate).magnitude ≤ radius)
    (widths : ∀ coordinate, (box coordinate).width ≤ inputWidth) :
    (polynomial.enclose box).width ≤ polynomial.widthCoefficient radius * inputWidth := by
  have inputs (coordinate : Fin arity) : Fits (box coordinate) inputWidth (radius, 1) :=
    ⟨magnitudes coordinate, (widths coordinate).trans_eq (one_mul inputWidth).symm⟩
  exact (weighted_fits (fun monomial => monomial_fits monomial box inputs) polynomial.terms).2

/-- Compute a uniform linear width coefficient for the original coordinate secant interval.

The supplied radius bounds each input interval's endpoint magnitude. The
coefficient depends on the original monomials and their retained weights.
-/
public def secantWidthCoefficient {arity : Nat} (radius : Rational) (direction : Fin arity)
    (polynomial : Sparse Rational arity) : Rational :=
  (weightedBudget (monomialSecantBudget radius direction) polynomial.terms).2

/-- Each original coordinate secant width is bounded by the input width times its computed coefficient.

The same upper bound on coordinate width and endpoint magnitude applies
to the supplied intervals. The result uses the actual secant enclosure,
including its tightened powers of square intervals.
-/
public theorem encloseSecant_width_le {arity : Nat} (box : Fin arity → Bounds) (direction : Fin arity)
    (polynomial : Sparse Rational arity) {radius inputWidth : Rational}
    (magnitudes : ∀ coordinate, (box coordinate).magnitude ≤ radius)
    (widths : ∀ coordinate, (box coordinate).width ≤ inputWidth) :
    (polynomial.encloseSecant box direction).width ≤
      polynomial.secantWidthCoefficient radius direction * inputWidth := by
  have inputs : ∀ coordinate, Fits (box coordinate) inputWidth (radius, 1) := by
    intro coordinate
    exact ⟨magnitudes coordinate, (widths coordinate).trans_eq (one_mul inputWidth).symm⟩
  exact (weighted_fits (monomialSecant_fits box direction inputs) polynomial.terms).2

/-- Nonnegative source magnitude and width allowances compare componentwise. -/
private structure BudgetOrder (left right : Rational × Rational) : Prop where
  /-- The smaller magnitude is nonnegative. -/
  magnitudeNonnegative : 0 ≤ left.1
  /-- The smaller width allowance is nonnegative. -/
  widthNonnegative : 0 ≤ left.2
  /-- The magnitude allowance is ordered. -/
  magnitude : left.1 ≤ right.1
  /-- The width allowance is ordered. -/
  width : left.2 ≤ right.2

/-- Adding two original budget pairs preserves their componentwise order. -/
private theorem sumBudget_order {a b c d : Rational × Rational} (left : BudgetOrder a c) (right : BudgetOrder b d) :
    BudgetOrder (sumBudget a b) (sumBudget c d) := by
  have zeroSum : (0 : Rational) + 0 = 0 := by decide +kernel
  exact ⟨zeroSum ▸ add_le_add_direct left.magnitudeNonnegative right.magnitudeNonnegative,
    zeroSum ▸ add_le_add_direct left.widthNonnegative right.widthNonnegative,
    add_le_add_direct left.magnitude right.magnitude, add_le_add_direct left.width right.width⟩

/-- Multiplying two original interval expressions preserves the order of their nonnegative budgets. -/
private theorem productBudget_order {a b c d : Rational × Rational}
    (left : BudgetOrder a c) (right : BudgetOrder b d) :
    BudgetOrder (productBudget a b) (productBudget c d) := by
  have zeroSum : (0 : Rational) + 0 = 0 := by decide +kernel
  exact ⟨mul_nonneg_direct left.magnitudeNonnegative right.magnitudeNonnegative,
    zeroSum ▸ add_le_add_direct (mul_nonneg_direct left.magnitudeNonnegative right.widthNonnegative)
      (mul_nonneg_direct right.magnitudeNonnegative left.widthNonnegative),
    mul_le_mul_direct left.magnitude right.magnitude right.magnitudeNonnegative
      (left.magnitudeNonnegative.trans left.magnitude),
    add_le_add_direct
      (mul_le_mul_direct left.magnitude right.width right.widthNonnegative
        (left.magnitudeNonnegative.trans left.magnitude))
      (mul_le_mul_direct right.magnitude left.width left.widthNonnegative
        (right.magnitudeNonnegative.trans right.magnitude))⟩

/-- Original power budgets are nonnegative and monotone in the radius. -/
private theorem powerBudget_order {small large : Rational} (positive : 0 ≤ small) (ordered : small ≤ large) :
    (exponent : Nat) → BudgetOrder (powerBudget small exponent) (powerBudget large exponent)
  | 0 => ⟨(show (0 : Rational) ≤ 1 by decide +kernel), le_rfl, le_rfl, le_rfl⟩
  | 1 => ⟨positive, (show (0 : Rational) ≤ 1 by decide +kernel), ordered, le_rfl⟩
  | exponent + 2 =>
    let input : BudgetOrder (small, 1) (large, 1) :=
      ⟨positive, (show (0 : Rational) ≤ 1 by decide +kernel), ordered, le_rfl⟩
    productBudget_order (powerBudget_order positive ordered exponent) (productBudget_order input input)

/-- Original power secant budgets are nonnegative and monotone in the radius. -/
private theorem powerSecantBudget_order {small large : Rational} (positive : 0 ≤ small) (ordered : small ≤ large) :
    (exponent : Nat) → BudgetOrder (powerSecantBudget small exponent) (powerSecantBudget large exponent)
  | 0 => ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩
  | exponent + 1 =>
    let input : BudgetOrder (small, 1) (large, 1) :=
      ⟨positive, (show (0 : Rational) ≤ 1 by decide +kernel), ordered, le_rfl⟩
    sumBudget_order (powerBudget_order positive ordered exponent)
      (productBudget_order input (powerSecantBudget_order positive ordered exponent))

/-- Original monomial budgets are nonnegative and monotone in the radius. -/
private theorem monomialBudget_order {small large : Rational} (positive : 0 ≤ small) (ordered : small ≤ large) :
    {arity : Nat} → (monomial : Monomial arity) →
      BudgetOrder (monomialBudget small monomial) (monomialBudget large monomial)
  | 0, .nil => ⟨(show (0 : Rational) ≤ 1 by decide +kernel), le_rfl, le_rfl, le_rfl⟩
  | _ + 1, .cons exponent tail =>
    productBudget_order (powerBudget_order positive ordered exponent) (monomialBudget_order positive ordered tail)

/-- The original weighted accumulation preserves nonnegative componentwise budget order. -/
private theorem weightedBudget_order {arity : Nat} {left right : Monomial arity → Rational × Rational}
    (pointwise : ∀ monomial, BudgetOrder (left monomial) (right monomial)) : (terms : List (Term Rational arity)) →
      BudgetOrder (weightedBudget left terms) (weightedBudget right terms)
  | [] => ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩
  | term :: tail => by
    let scale := Fraction.abs term.coefficient
    have positive : 0 ≤ scale := abs_nonneg_direct _
    let low := left term.monomial
    let high := right term.monomial
    have original := pointwise term.monomial
    have scaled : BudgetOrder (scale * low.1, scale * low.2) (scale * high.1, scale * high.2) :=
      ⟨mul_nonneg_direct positive original.magnitudeNonnegative, mul_nonneg_direct positive original.widthNonnegative,
        mul_le_mul_of_nonneg_left_direct original.magnitude positive,
        mul_le_mul_of_nonneg_left_direct original.width positive⟩
    exact sumBudget_order scaled (weightedBudget_order pointwise tail)

/-- The actual original secant width coefficient is nonnegative and increases weakly with a nonnegative radius. -/
public theorem secantWidthCoefficient_order {arity : Nat} (polynomial : Sparse Rational arity)
    (direction : Fin arity) {small large : Rational} (positive : 0 ≤ small) (ordered : small ≤ large) :
    0 ≤ polynomial.secantWidthCoefficient small direction ∧
      polynomial.secantWidthCoefficient small direction ≤ polynomial.secantWidthCoefficient large direction := by
  have pointwise (monomial : Monomial arity) :
      BudgetOrder (monomialSecantBudget small direction monomial) (monomialSecantBudget large direction monomial) :=
    let split := splitPower direction monomial
    productBudget_order (powerSecantBudget_order positive ordered split.1)
      (monomialBudget_order positive ordered split.2)
  have budget := weightedBudget_order pointwise polynomial.terms
  exact ⟨budget.widthNonnegative, budget.width⟩

end Sparse

end Purelib.Polynomial.Multivariate
