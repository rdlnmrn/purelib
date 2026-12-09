module

public import Purelib.Data.Rat.Fraction
public import Purelib.Data.Rat.Interval.Basic
public import Purelib.Dynamics.Rational.OrbitBracket
public import Purelib.Polynomial.Dense.GCD
public import Purelib.Polynomial.Dense.Rational.CauchyIndex.Reduced
import Purelib.Data.Fin.Check
import Purelib.Data.Nat.Division
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-! # Periodic orbits at an isolated algebraic root -/

namespace Purelib.Dynamics.Rational.AlgebraicOrbit

open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Dynamics.Rational.Covering (iterPoly eval_iterPoly_add polyX eval_polyX)
open Purelib.Dynamics.Rational.OrbitBracket (returnPoly eval_returnPoly)
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)
open Purelib.Polynomial.Dense.Rational.Composition (compose)
open Purelib.Polynomial.Dense.Rational.Enclosure.Basic (evaluate evaluate_contains)
open Purelib.Polynomial.Dense.Rational.CauchyIndex.Reduced (reducedCauchyIndex2)

public section

/-- Interval certificates for the requested positive and negative orbit coordinates. -/
abbrev Signs (map : CoordinatePolynomial) (period : Nat) (interval : Interval.Bounds)
    (positive : Fin period → Bool) : Prop :=
  ∀ i : Fin period,
    if positive i then 0 < (evaluate (iterPoly map i.val) interval).lower
    else (evaluate (iterPoly map i.val) interval).upper < 0

set_option genInjectivity false in
/-- A strict sign itinerary for the original iterate polynomials on the selected interval. -/
structure Itinerary (map : CoordinatePolynomial) (period : Nat) (interval : Interval.Bounds) where
  /-- True selects the positive half-axis and false selects the negative half-axis. -/
  positive : Fin period → Bool
  /-- The requested signs hold throughout the original interval. -/
  signs : Signs map period interval positive

constructive_injectivity Itinerary

end

/-- Check a property only at positive proper divisor shifts of the declared period. -/
private def decideProperDivisors (period : Nat) (property : Fin (period - 1) → Prop)
    (entry : ∀ shift, Decidable (property shift)) :
    Decidable (∀ shift : Fin (period - 1), period % (shift.val + 1) = 0 → property shift) :=
  @Nat.decidableForallFin _ _ (fun shift =>
    if divisor : period % (shift.val + 1) = 0 then
      match entry shift with
      | .isTrue valid => .isTrue (fun _ => valid)
      | .isFalse invalid => .isFalse (fun universal => invalid (universal divisor))
    else .isTrue (fun exactDivisor => (divisor exactDivisor).elim))

public section

/-- A word separates every proper divisor shift by opposite signs within the word. -/
@[expose] def Separates (period : Nat) (positive : Fin period → Bool) : Prop :=
  ∀ shift : Fin (period - 1), period % (shift.val + 1) = 0 →
    ∃ first : Fin (period - (shift.val + 1)),
      positive ⟨first.val, by have := first.isLt; omega0⟩ ≠
        positive ⟨first.val + (shift.val + 1), by have := first.isLt; omega0⟩

/-- The gcd with each proper divisor return stays away from zero on the isolating interval. -/
abbrev GcdClearance (map : CoordinatePolynomial) (period : Nat) (interval : Interval.Bounds) : Prop :=
  ∀ i : Fin (period - 1), period % (i.val + 1) = 0 →
    ¬ (evaluate (GCD.gcd (returnPoly map period) (returnPoly map (i.val + 1))) interval).Contains 0

set_option genInjectivity false in
/-- Either proper-divisor gcd clearances or a separating strict sign itinerary certify minimality. -/
inductive Minimality (map : CoordinatePolynomial) (period : Nat) (interval : Interval.Bounds) :
    Option (Itinerary map period interval) → Type
  /-- Check the common polynomial factors for proper divisors of the displayed period. -/
  | gcd {word : Option (Itinerary map period interval)} (clearance : GcdClearance map period interval) :
      Minimality map period interval word
  /-- Distinct coordinate signs rule out all the proper divisor returns. -/
  | itinerary (word : Itinerary map period interval) (separates : Separates period word.positive) :
      Minimality map period interval (some word)

constructive_injectivity Minimality

set_option genInjectivity false in
/-- One exact orbit given by the unique root of a return polynomial in a rational interval.

All coordinates use the same root: coordinate `i` is represented by `P^[i](X)`.
The reduced Sturm count selects the root. A strict itinerary may additionally
record the signs of the coordinates.
-/
structure Orbit (map : CoordinatePolynomial) (period : Nat) where
  /-- The cycle has at least one coordinate. -/
  periodPos : 0 < period
  /-- The closed rational interval selecting the initial root. -/
  interval : Interval.Bounds
  /-- The defining polynomial is nonzero at the left endpoint. -/
  lowerClear : (returnPoly map period).eval interval.lower ≠ 0
  /-- The defining polynomial is nonzero at the right endpoint. -/
  upperClear : (returnPoly map period).eval interval.upper ≠ 0
  /-- The reduced Sturm count certifies exactly one root in the open interval. -/
  rootCount : reducedCauchyIndex2 (Derivative.derivative (returnPoly map period))
    (returnPoly map period) interval.lower interval.upper = 2
  /-- The optional certified strict sign word at the selected root. -/
  itinerary : Option (Itinerary map period interval)
  /-- The certificate excludes smaller periods. -/
  minimality : Minimality map period interval itinerary

constructive_injectivity Orbit

namespace Itinerary

/-- Every rational reading in the certified interval has the specified strict sign. -/
theorem coordinate_sign {map : CoordinatePolynomial} {period : Nat} {interval : Interval.Bounds}
    (word : Itinerary map period interval) (index : Fin period) {x : Rational}
    (inside : interval.Contains x) :
    if word.positive index then 0 < (iterPoly map index.val).eval x
    else (iterPoly map index.val).eval x < 0 := by
  have enclosure := evaluate_contains (iterPoly map index.val) interval inside
  have sign := word.signs index
  cases selected : word.positive index
  · rw [selected, ite_eq_right Bool.false_ne_true] at sign
    exact enclosure.2.trans_lt sign
  · rw [selected, ite_eq_left rfl] at sign
    exact sign.trans_le enclosure.1

end Itinerary

namespace Orbit

/-- The polynomial representing the indicated coordinate at this orbit's selected root. -/
@[expose] def coordinate {map : CoordinatePolynomial} {period : Nat}
    (_orbit : Orbit map period) (index : Fin period) : CoordinatePolynomial :=
  iterPoly map index.val

/-- At the selected root the first coordinate is represented by the indeterminate. -/
theorem coordinate_zero {map : CoordinatePolynomial} {period : Nat} (orbit : Orbit map period) :
    orbit.coordinate ⟨0, orbit.periodPos⟩ = polyX := rfl

/-- Advancing a coordinate substitutes its polynomial into the original map. -/
theorem coordinate_succ {map : CoordinatePolynomial} {period : Nat} (orbit : Orbit map period)
    (index : Fin period) (nextInside : index.val + 1 < period) :
    orbit.coordinate ⟨index.val + 1, nextInside⟩ = compose map (orbit.coordinate index) := rfl

/-- The last step closes at the selected root because its discrepancy is the defining polynomial. -/
theorem coordinate_return {map : CoordinatePolynomial} {period : Nat} (orbit : Orbit map period)
    (last : Fin period) (lastIndex : last.val + 1 = period) :
    compose map (orbit.coordinate last) - orbit.coordinate ⟨0, orbit.periodPos⟩ =
      returnPoly map period := by
  change iterPoly map (last.val + 1) - polyX = iterPoly map period - polyX
  rw [lastIndex]

end Orbit

end

/-- Test the finite sign word for separation at the proper divisor shifts. -/
private def decideSeparates (period : Nat) (positive : Fin period → Bool) :
    Decidable (Separates period positive) :=
  decideProperDivisors period _ (fun _ => Purelib.Data.Fin.Check.decideExists _)

/-- A root of a return polynomial visits its original value at the declared iterate. -/
private theorem returns_of_zero {map : CoordinatePolynomial} {period : Nat} {x : Rational}
    (root : (returnPoly map period).eval x = 0) : (iterPoly map period).eval x = x := by
  rw [eval_returnPoly] at root
  calc
    _ = ((iterPoly map period).eval x - x) + x := by ring1
    _ = x := by rw [root]; ring1

/-- Every multiple of a positive return time returns to the same point. -/
private theorem returns_multiple {map : CoordinatePolynomial} {period : Nat} {x : Rational}
    (returns : (iterPoly map period).eval x = x) (multiple : Nat) :
    (iterPoly map (period * multiple)).eval x = x := by
  induction multiple with
  | zero =>
      rw [Nat.mul_zero]
      exact eval_polyX x
  | succ multiple previous =>
      rw [Nat.mul_succ, eval_iterPoly_add, returns, previous]

/-- A smaller return within a finite positive range has a least witness in that same range. -/
private theorem least_return (map : CoordinatePolynomial) (x : Rational) (bound : Nat)
    (existsReturn : ∃ step : Fin bound, (iterPoly map (step.val + 1)).eval x = x) :
    ∃ step : Fin bound, (iterPoly map (step.val + 1)).eval x = x ∧
      ∀ earlier : Fin bound, earlier.val < step.val → (iterPoly map (earlier.val + 1)).eval x ≠ x := by
  induction bound with
  | zero =>
      obtain ⟨step, _⟩ := existsReturn
      exact Fin.elim0 step
  | succ bound previous =>
      let _ := Purelib.Data.Fin.Check.decideExists (fun step : Fin bound => (iterPoly map (step.val + 1)).eval x = x)
      by_cases earlierReturn : ∃ step : Fin bound, (iterPoly map (step.val + 1)).eval x = x
      · obtain ⟨step, returns, minimal⟩ := previous earlierReturn
        refine ⟨step.castSucc, returns, fun earlier strictly => ?_⟩
        exact minimal ⟨earlier.val, strictly.trans step.isLt⟩ strictly
      · obtain ⟨step, returns⟩ := existsReturn
        refine ⟨step, returns, fun earlier strictly forbidden => ?_⟩
        exact earlierReturn ⟨⟨earlier.val, by have := step.isLt; omega0⟩, forbidden⟩

/-- Proper divisor returns contradict the stored gcd or strict sign certificate. -/
private theorem proper_return_ne_zero {map : CoordinatePolynomial} {period : Nat} {interval : Interval.Bounds}
    {word : Option (Itinerary map period interval)} (minimality : Minimality map period interval word)
    (index : Fin (period - 1)) (divisor : period % (index.val + 1) = 0) {x : Rational}
    (inside : interval.Contains x) (root : (returnPoly map period).eval x = 0) :
    (returnPoly map (index.val + 1)).eval x ≠ 0 := by
  intro shorter
  cases minimality with
  | gcd clear =>
      have identity := GCD.gcd_eval_identity (returnPoly map period) (returnPoly map (index.val + 1)) x
      rw [root, shorter] at identity
      have enclosed := evaluate_contains
        (GCD.gcd (returnPoly map period) (returnPoly map (index.val + 1))) interval inside
      rw [identity, Fraction.Field.mul_zero_direct, Fraction.Field.mul_zero_direct,
        Fraction.Field.zero_add] at enclosed
      exact clear index divisor enclosed
  | itinerary word separated =>
      obtain ⟨point, mismatch⟩ := separated index divisor
      let first : Fin period := ⟨point.val, by have := point.isLt; omega0⟩
      let last : Fin period := ⟨point.val + (index.val + 1), by have := point.isLt; omega0⟩
      change word.positive first ≠ word.positive last at mismatch
      have same : (iterPoly map last.val).eval x = (iterPoly map first.val).eval x := by
        change (iterPoly map (point.val + (index.val + 1))).eval x = (iterPoly map point.val).eval x
        rw [eval_iterPoly_add, returns_of_zero shorter]
      have firstSign := word.coordinate_sign first inside
      have lastSign := word.coordinate_sign last inside
      rw [same] at lastSign
      cases a : word.positive first <;> cases b : word.positive last
      · exact mismatch (a.trans b.symm)
      · rw [a, ite_eq_right Bool.false_ne_true] at firstSign
        rw [b, ite_eq_left rfl] at lastSign
        exact (not_lt_of_ge firstSign.le) lastSign
      · rw [a, ite_eq_left rfl] at firstSign
        rw [b, ite_eq_right Bool.false_ne_true] at lastSign
        exact (not_lt_of_ge lastSign.le) firstSign
      · exact mismatch (a.trans b.symm)

public section

/-- At a root in the selected interval, every shorter positive return polynomial is nonzero.

The least shorter return would divide the declared period by finite iteration
and division with remainder. This is one of the checked proper divisor shifts.
-/
theorem Orbit.shorter_ne_zero {map : CoordinatePolynomial} {period : Nat}
    (orbit : Orbit map period) (index : Fin (period - 1)) {x : Rational}
    (inside : orbit.interval.Contains x) (root : (returnPoly map period).eval x = 0) :
    (returnPoly map (index.val + 1)).eval x ≠ 0 := by
  intro shorter
  obtain ⟨step, returns, minimal⟩ := least_return map x _ ⟨index, returns_of_zero shorter⟩
  let d := step.val + 1
  have divided := Purelib.Data.Nat.Division.mod_add_div period d
  have remainderReturns : (iterPoly map (period % d)).eval x = x := by
    calc
      _ = (iterPoly map (period % d)).eval ((iterPoly map (d * (period / d))).eval x) := by
        rw [returns_multiple returns (period / d)]
      _ = (iterPoly map (period % d + d * (period / d))).eval x :=
        (eval_iterPoly_add map (period % d) (d * (period / d)) x).symm
      _ = x := by rw [divided]; exact returns_of_zero root
  have remainderZero : period % d = 0 := by
    cases remainder : period % d with
    | zero => rfl
    | succ earlier =>
        have less := Nat.mod_lt period (Nat.zero_lt_succ step.val)
        change period % d < step.val + 1 at less
        rw [remainder] at less remainderReturns
        have strictly : earlier < step.val := Nat.lt_of_succ_lt_succ less
        exact False.elim (minimal ⟨earlier, strictly.trans step.isLt⟩ strictly remainderReturns)
  apply proper_return_ne_zero orbit.minimality step remainderZero inside root
  rw [eval_returnPoly, returns]
  ring1

set_option genInjectivity false in
/-- A failed attempt identifies the check that could not certify the proposed orbit. -/
inductive Obstruction (map : CoordinatePolynomial) (period : Nat) (interval : Interval.Bounds) where
  /-- The left endpoint is itself a root. -/
  | lowerEndpoint (equal : (returnPoly map period).eval interval.lower = 0)
  /-- The right endpoint is itself a root. -/
  | upperEndpoint (equal : (returnPoly map period).eval interval.upper = 0)
  /-- The reduced Sturm calculation does not certify one root in the open interval. -/
  | rootCount (different : reducedCauchyIndex2 (Derivative.derivative (returnPoly map period))
      (returnPoly map period) interval.lower interval.upper ≠ 2)
  /-- The computed enclosures do not certify the requested signs. -/
  | itinerary (positive : Fin period → Bool) (unclear : ¬ Signs map period interval positive)
  /-- The gcd enclosures fail to rule out every proper divisor return. -/
  | shorterReturn (unclear : ¬ GcdClearance map period interval)

constructive_injectivity Obstruction

/-- Certify an algebraic orbit on a proposed interval with an optional strict sign itinerary.

A separating itinerary supplies minimality directly. Otherwise the checker
tests the gcd enclosures for proper divisors of the displayed period.
-/
def check (map : CoordinatePolynomial) (period : Nat) (periodPos : 0 < period)
    (interval : Interval.Bounds) (requested : Option (Fin period → Bool) := none) :
    Except (Obstruction map period interval)
      {orbit : Orbit map period // orbit.interval = interval ∧ orbit.itinerary.map Itinerary.positive = requested} :=
  let defining := returnPoly map period
  if lower : defining.eval interval.lower = 0 then .error (.lowerEndpoint lower)
  else if upper : defining.eval interval.upper = 0 then .error (.upperEndpoint upper)
  else if count : reducedCauchyIndex2 (Derivative.derivative defining) defining interval.lower interval.upper = 2 then
    let withGcd (word : Option (Itinerary map period interval)) :
        Except (Obstruction map period interval)
          {orbit : Orbit map period //
            orbit.interval = interval ∧ orbit.itinerary.map Itinerary.positive = word.map Itinerary.positive} :=
      let avoidsZero (i : Fin (period - 1)) :=
        ¬ (evaluate (GCD.gcd defining (returnPoly map (i.val + 1))) interval).Contains 0
      match decideProperDivisors period avoidsZero (fun _ => inferInstance) with
      | .isTrue clear => .ok ⟨⟨periodPos, interval, lower, upper, count, word, .gcd clear⟩, rfl, rfl⟩
      | .isFalse blocked => .error (.shorterReturn blocked)
    match requested with
    | none => withGcd none
    | some positive =>
        if signs : Signs map period interval positive then
          let word : Itinerary map period interval := ⟨positive, signs⟩
          match decideSeparates period positive with
          | .isTrue separated =>
              .ok ⟨⟨periodPos, interval, lower, upper, count, some word, .itinerary word separated⟩, rfl, rfl⟩
          | .isFalse _ => withGcd (some word)
        else .error (.itinerary positive signs)
  else .error (.rootCount count)

end

end Purelib.Dynamics.Rational.AlgebraicOrbit
