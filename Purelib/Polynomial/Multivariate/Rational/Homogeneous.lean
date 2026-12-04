module

public import Purelib.RationalFunctions.Multivariate.Identity

public import Purelib.Polynomial.Multivariate.Rational.Substitution
public import Purelib.Polynomial.Multivariate.Sparse.Powers
import Purelib.Polynomial.Multivariate.Sparse.Ring
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Nat.Order

/-!
# Homogeneous substitution into original finite sparse polynomials

One degree bound clears every original monomial by the same retained source
denominator. Finite canonical polynomial identities certify the clearing
before quotient evaluation, including zero source denominators.
-/

public section

namespace Purelib.Polynomial.Multivariate

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data
open Purelib.RationalFunctions.Multivariate (RationalFunction)

namespace Monomial

/-- Sum the displayed finite original variable exponents of a monomial. -/
@[expose] def totalDegree : {arity : Nat} → Monomial arity → Nat
  | 0, .nil => 0
  | _ + 1, .cons exponent remaining => exponent + totalDegree remaining

/-- Each original displayed exponent is bounded by the sum of the same original finite exponent vector. -/
theorem exponent_le_totalDegree {arity : Nat} (monomial : Monomial arity) (index : Nat) :
    monomial.exponent index ≤ monomial.totalDegree := by
  induction monomial generalizing index with
  | nil => exact Nat.le_refl 0
  | cons first remaining ih =>
      cases index with
      | zero =>
          change first ≤ first + remaining.totalDegree
          omega0
      | succ index =>
          have bounded := ih index
          change remaining.exponent index ≤ first + remaining.totalDegree
          omega0

end Monomial

namespace Terms

/-- The maximum total degree is computed from the same original finite coefficient occurrences. -/
@[expose] def totalDegree {arity : Nat} : List (Term Rational arity) → Nat
  | [] => 0
  | first :: remaining => max first.monomial.totalDegree (totalDegree remaining)

/-- Every original listed monomial lies within its actual computed maximum total degree. -/
theorem totalDegree_member {arity : Nat} (terms : List (Term Rational arity))
    (term : Term Rational arity) (member : term ∈ terms) : term.monomial.totalDegree ≤ totalDegree terms := by
  induction terms with
  | nil => nomatch member
  | cons first remaining ih =>
      cases member with
      | head => exact Nat.Order.le_max_left _ _
      | tail _ member => exact Nat.le_trans (ih member) (Nat.Order.le_max_right _ _)

end Terms

namespace Sparse

/-- Compute the total degree from the same original finite canonical monomial occurrences. -/
@[expose] def totalDegree {arity : Nat} (polynomial : Sparse Rational arity) : Nat :=
  Terms.totalDegree polynomial.terms

end Sparse

namespace Term

/-- Substitute two retained polynomial numerators and clear this original term to the supplied common degree. -/
@[expose] def homogeneousSubstitute {arity : Nat} (term : Term Rational 2)
    (first second denominator : Sparse Rational arity) (degree : Nat) : Sparse Rational arity :=
  Sparse.constant term.coefficient * first ^ (term.monomial.exponent 0) *
    second ^ (term.monomial.exponent 1) * denominator ^ (degree - term.monomial.totalDegree)

/-- Actual common-denominator clearing gives a formal original coefficient identity before any division.

The supplied degree bounds the original monomial. Both original coordinate
quotients remain inputs, and no nonzero-denominator premise is needed for
this polynomial identity.
-/
theorem homogeneousSubstitute_identity {arity : Nat} (term : Term Rational 2)
    (coordinates : Fin 2 → RationalFunction arity) (degree : Nat)
    (bounded : term.monomial.totalDegree ≤ degree) :
    homogeneousSubstitute term
        (Sparse.mul (coordinates 0).numerator (coordinates 1).denominator)
        (Sparse.mul (coordinates 1).numerator (coordinates 0).denominator)
        (Sparse.mul (coordinates 0).denominator (coordinates 1).denominator) degree *
      (term.substitute coordinates).denominator =
      (term.substitute coordinates).numerator *
        Sparse.mul (coordinates 0).denominator (coordinates 1).denominator ^ degree := by
  cases term with
  | mk monomial coefficient =>
      cases monomial with
      | cons first remaining =>
          cases remaining with
          | cons second remaining =>
              cases remaining
              change first + second ≤ degree at bounded
              have exponents : first + second + (degree - (first + second)) = degree := by omega0
              change (Sparse.constant coefficient *
                  ((coordinates 0).numerator * (coordinates 1).denominator) ^ first *
                  ((coordinates 1).numerator * (coordinates 0).denominator) ^ second *
                  ((coordinates 0).denominator * (coordinates 1).denominator) ^
                    (degree - (first + second))) *
                  (1 * ((RationalFunction.pow (coordinates 0) first).denominator *
                    ((RationalFunction.pow (coordinates 1) second).denominator * 1))) =
                (Sparse.constant coefficient *
                  ((RationalFunction.pow (coordinates 0) first).numerator *
                    ((RationalFunction.pow (coordinates 1) second).numerator * 1))) *
                    ((coordinates 0).denominator * (coordinates 1).denominator) ^ degree
              rewrite [RationalFunction.pow_numerator, RationalFunction.pow_numerator,
                RationalFunction.pow_denominator, RationalFunction.pow_denominator,
                ← Sparse.pow_eq, ← Sparse.pow_eq, ← Sparse.pow_eq, ← Sparse.pow_eq]
              change (Sparse.constant coefficient *
                  ((coordinates 0).numerator * (coordinates 1).denominator) ^ first *
                  ((coordinates 1).numerator * (coordinates 0).denominator) ^ second *
                  ((coordinates 0).denominator * (coordinates 1).denominator) ^
                    (degree - (first + second)) *
                  (1 * ((coordinates 0).denominator ^ first * ((coordinates 1).denominator ^ second * 1)))) =
                (Sparse.constant coefficient *
                  ((coordinates 0).numerator ^ first * ((coordinates 1).numerator ^ second * 1))) *
                    ((coordinates 0).denominator * (coordinates 1).denominator) ^ degree
              calc
                _ = (Sparse.constant coefficient *
                    ((coordinates 0).numerator ^ first * (coordinates 1).numerator ^ second)) *
                    ((coordinates 0).denominator ^ (first + second + (degree - (first + second))) *
                      (coordinates 1).denominator ^ (first + second + (degree - (first + second)))) := by
                  rewrite [Sparse.mul_pow, Sparse.mul_pow, Sparse.mul_pow, pow_add, pow_add, pow_add, pow_add]
                  ring1
                _ = _ := by
                  rewrite [exponents, Sparse.mul_pow]
                  ring1

/-- A common factor in the original three inputs scales the cleared term by the full degree power. -/
private theorem homogeneousSubstitute_scale {arity : Nat} (term : Term Rational 2)
    (first second denominator factor : Sparse Rational arity) (degree : Nat)
    (bounded : term.monomial.totalDegree ≤ degree) :
    term.homogeneousSubstitute (first * factor) (second * factor) (denominator * factor) degree =
      term.homogeneousSubstitute first second denominator degree * factor ^ degree := by
  cases term with
  | mk monomial coefficient =>
    cases monomial with
    | cons a tail =>
      cases tail with
      | cons b tail =>
        cases tail
        have exponents : a + b + (degree - (a + b)) = degree := by
          change a + b ≤ degree at bounded
          omega0
        have power : factor ^ a * factor ^ b * factor ^ (degree - (a + b)) = factor ^ degree := by
          rw [← pow_add, ← pow_add, exponents]
        change Sparse.constant coefficient * (first * factor) ^ a * (second * factor) ^ b *
          (denominator * factor) ^ (degree - (a + b)) =
          Sparse.constant coefficient * first ^ a * second ^ b * denominator ^ (degree - (a + b)) *
            factor ^ degree
        rw [Sparse.mul_pow, Sparse.mul_pow, Sparse.mul_pow, ← power]
        ring1

/-- Read an original homogeneous term from the same three materialized bounded power tables. -/
@[expose] def homogeneousOfPowers {arity : Nat} (term : Term Rational 2)
    {first second denominator : Sparse Rational arity} {degree : Nat}
    (firstPowers : Sparse.Powers first degree) (secondPowers : Sparse.Powers second degree)
    (denominatorPowers : Sparse.Powers denominator degree) (bounded : term.monomial.totalDegree ≤ degree) :
    Sparse Rational arity :=
  Sparse.constant term.coefficient *
    firstPowers.values.get ⟨term.monomial.exponent 0,
      Nat.lt_succ_of_le (Nat.le_trans (term.monomial.exponent_le_totalDegree 0) bounded)⟩ *
    secondPowers.values.get ⟨term.monomial.exponent 1,
      Nat.lt_succ_of_le (Nat.le_trans (term.monomial.exponent_le_totalDegree 1) bounded)⟩ *
    denominatorPowers.values.get ⟨degree - term.monomial.totalDegree,
      Nat.lt_succ_of_le (Nat.sub_le degree _)⟩

/-- Reading cached powers preserves the exact original homogeneous sparse coefficient procedure. -/
theorem homogeneousOfPowers_eq {arity : Nat} (term : Term Rational 2)
    {first second denominator : Sparse Rational arity} {degree : Nat}
    (firstPowers : Sparse.Powers first degree) (secondPowers : Sparse.Powers second degree)
    (denominatorPowers : Sparse.Powers denominator degree) (bounded : term.monomial.totalDegree ≤ degree) :
    term.homogeneousOfPowers firstPowers secondPowers denominatorPowers bounded =
      term.homogeneousSubstitute first second denominator degree := by
  dsimp only [homogeneousOfPowers]
  rewrite [firstPowers.get_eq, secondPowers.get_eq, denominatorPowers.get_eq,
    ← Sparse.pow_eq, ← Sparse.pow_eq, ← Sparse.pow_eq]
  rfl

end Term

namespace Terms

/-- Clear every original ordered term to the same retained common denominator degree. -/
@[expose] def homogeneousSubstitute {arity : Nat} (first second denominator : Sparse Rational arity)
    (degree : Nat) : List (Term Rational 2) → Sparse Rational arity
  | [] => 0
  | term :: remaining => term.homogeneousSubstitute first second denominator degree +
      homogeneousSubstitute first second denominator degree remaining

/-- A common factor in the three inputs scales each original occurrence by the same power. -/
private theorem homogeneousSubstitute_scale {arity : Nat} (terms : List (Term Rational 2))
    (first second denominator factor : Sparse Rational arity) (degree : Nat)
    (bounded : ∀ term, term ∈ terms → term.monomial.totalDegree ≤ degree) :
    homogeneousSubstitute (first * factor) (second * factor) (denominator * factor) degree terms =
      homogeneousSubstitute first second denominator degree terms * factor ^ degree := by
  induction terms with
  | nil =>
    change (0 : Sparse Rational arity) = 0 * factor ^ degree
    ring1
  | cons term rest ih =>
    dsimp only [homogeneousSubstitute]
    rw [term.homogeneousSubstitute_scale _ _ _ _ _ (bounded term (.head _)),
      ih (fun item member => bounded item (.tail _ member))]
    ring1

/-- Whole-list homogeneous clearing certifies the same original finite quotient substitution formally. -/
theorem homogeneousSubstitute_identity {arity : Nat} (terms : List (Term Rational 2))
    (coordinates : Fin 2 → RationalFunction arity) (degree : Nat)
    (bounded : ∀ term, term ∈ terms → term.monomial.totalDegree ≤ degree) :
    homogeneousSubstitute
        (Sparse.mul (coordinates 0).numerator (coordinates 1).denominator)
        (Sparse.mul (coordinates 1).numerator (coordinates 0).denominator)
        (Sparse.mul (coordinates 0).denominator (coordinates 1).denominator) degree terms *
      (substitute coordinates terms).denominator =
      (substitute coordinates terms).numerator *
        Sparse.mul (coordinates 0).denominator (coordinates 1).denominator ^ degree := by
  induction terms with
  | nil =>
      change (0 : Sparse Rational arity) * Sparse.constant 1 = Sparse.constant 0 * _
      rewrite [Sparse.constant_zero]
      ring1
  | cons term remaining ih =>
      have first := term.homogeneousSubstitute_identity coordinates degree
        (bounded term (List.Mem.head _))
      have tail := ih (fun original member => bounded original (List.Mem.tail _ member))
      let firstCleared := term.homogeneousSubstitute
        (Sparse.mul (coordinates 0).numerator (coordinates 1).denominator)
        (Sparse.mul (coordinates 1).numerator (coordinates 0).denominator)
        (Sparse.mul (coordinates 0).denominator (coordinates 1).denominator) degree
      let tailCleared := homogeneousSubstitute
        (Sparse.mul (coordinates 0).numerator (coordinates 1).denominator)
        (Sparse.mul (coordinates 1).numerator (coordinates 0).denominator)
        (Sparse.mul (coordinates 0).denominator (coordinates 1).denominator) degree remaining
      change (firstCleared + tailCleared) *
          ((term.substitute coordinates).denominator * (substitute coordinates remaining).denominator) =
        ((term.substitute coordinates).numerator * (substitute coordinates remaining).denominator +
          (substitute coordinates remaining).numerator * (term.substitute coordinates).denominator) * _
      calc
        _ = (firstCleared * (term.substitute coordinates).denominator) *
              (substitute coordinates remaining).denominator +
            (tailCleared * (substitute coordinates remaining).denominator) *
              (term.substitute coordinates).denominator := by ring1
        _ = _ := by
          rewrite [first, tail]
          ring1

/-- Substitute the original ordered term occurrences using the same three supplied power tables. -/
@[expose] def homogeneousOfPowers {arity : Nat} {first second denominator : Sparse Rational arity} {degree : Nat}
    (firstPowers : Sparse.Powers first degree) (secondPowers : Sparse.Powers second degree)
    (denominatorPowers : Sparse.Powers denominator degree) : (terms : List (Term Rational 2)) →
    (∀ term, term ∈ terms → term.monomial.totalDegree ≤ degree) → Sparse Rational arity
  | [], _ => 0
  | term :: remaining, bounded =>
      term.homogeneousOfPowers firstPowers secondPowers denominatorPowers (bounded term (List.Mem.head _)) +
        homogeneousOfPowers firstPowers secondPowers denominatorPowers remaining
          (fun original member => bounded original (List.Mem.tail _ member))

/-- The cached whole-list procedure preserves every original homogeneous coefficient occurrence exactly. -/
theorem homogeneousOfPowers_eq {arity : Nat} (terms : List (Term Rational 2))
    {first second denominator : Sparse Rational arity} {degree : Nat}
    (firstPowers : Sparse.Powers first degree) (secondPowers : Sparse.Powers second degree)
    (denominatorPowers : Sparse.Powers denominator degree)
    (bounded : ∀ term, term ∈ terms → term.monomial.totalDegree ≤ degree) :
    homogeneousOfPowers firstPowers secondPowers denominatorPowers terms bounded =
      homogeneousSubstitute first second denominator degree terms := by
  induction terms with
  | nil => rfl
  | cons term remaining ih =>
      dsimp only [homogeneousOfPowers, homogeneousSubstitute]
      rewrite [term.homogeneousOfPowers_eq, ih]
      rfl

end Terms

namespace Sparse

/-- Clear the original canonical polynomial by one supplied source denominator and one retained degree. -/
@[expose] def homogeneousSubstitute {arity : Nat} (polynomial : Sparse Rational 2)
    (first second denominator : Sparse Rational arity) (degree : Nat) : Sparse Rational arity :=
  Terms.homogeneousSubstitute first second denominator degree polynomial.terms

/-- Use three supplied bounded power tables for the same original canonical polynomial occurrences. -/
@[expose] def homogeneousOfPowers {arity : Nat} (polynomial : Sparse Rational 2)
    {first second denominator : Sparse Rational arity} {degree : Nat}
    (firstPowers : Sparse.Powers first degree) (secondPowers : Sparse.Powers second degree)
    (denominatorPowers : Sparse.Powers denominator degree) (bounded : polynomial.totalDegree ≤ degree) :
    Sparse Rational arity :=
  Terms.homogeneousOfPowers firstPowers secondPowers denominatorPowers polynomial.terms
    (fun term member => Nat.le_trans (Terms.totalDegree_member _ term member) bounded)

/-- The cached canonical substitution has exactly the original homogeneous sparse coefficient table. -/
theorem homogeneousOfPowers_eq {arity : Nat} (polynomial : Sparse Rational 2)
    {first second denominator : Sparse Rational arity} {degree : Nat}
    (firstPowers : Sparse.Powers first degree) (secondPowers : Sparse.Powers second degree)
    (denominatorPowers : Sparse.Powers denominator degree) (bounded : polynomial.totalDegree ≤ degree) :
    polynomial.homogeneousOfPowers firstPowers secondPowers denominatorPowers bounded =
      polynomial.homogeneousSubstitute first second denominator degree :=
  Terms.homogeneousOfPowers_eq polynomial.terms firstPowers secondPowers denominatorPowers _

/-- Original canonical homogeneous clearing retains the exact formal substitution cross-product identity. -/
theorem homogeneousSubstitute_identity {arity : Nat} (polynomial : Sparse Rational 2)
    (coordinates : Fin 2 → RationalFunction arity) (degree : Nat) (bounded : polynomial.totalDegree ≤ degree) :
    homogeneousSubstitute polynomial
        (Sparse.mul (coordinates 0).numerator (coordinates 1).denominator)
        (Sparse.mul (coordinates 1).numerator (coordinates 0).denominator)
        (Sparse.mul (coordinates 0).denominator (coordinates 1).denominator) degree *
      (polynomial.substitute coordinates).denominator =
      (polynomial.substitute coordinates).numerator *
        Sparse.mul (coordinates 0).denominator (coordinates 1).denominator ^ degree :=
  Terms.homogeneousSubstitute_identity polynomial.terms coordinates degree
    (fun term member => Nat.le_trans (Terms.totalDegree_member _ term member) bounded)

/-- Evaluating an original ring power reads the same finite sparse power cache. -/
private theorem eval_ringPower {arity : Nat} (environment : Fin arity → Rational)
    (polynomial : Sparse Rational arity) (degree : Nat) :
    (polynomial ^ degree).eval environment = polynomial.eval environment ^ degree := by
  rewrite [Sparse.pow_eq]
  exact Sparse.eval_pow environment polynomial degree

/-- Homogeneous clearing evaluates to the original polynomial reading times the retained denominator power.

The supplied degree bounds the actual original coefficient list. Evaluation
requires both original coordinate domains; the formal identity itself remains
valid without that requirement.
-/
theorem homogeneousSubstitute_eval {arity : Nat} (polynomial : Sparse Rational 2)
    (coordinates : Fin 2 → RationalFunction arity) (degree : Nat) (bounded : polynomial.totalDegree ≤ degree)
    (environment : Fin arity → Rational) (defined : ∀ axis, (coordinates axis).Defined environment) :
    (homogeneousSubstitute polynomial
        (Sparse.mul (coordinates 0).numerator (coordinates 1).denominator)
        (Sparse.mul (coordinates 1).numerator (coordinates 0).denominator)
        (Sparse.mul (coordinates 0).denominator (coordinates 1).denominator) degree).eval environment =
      polynomial.eval (fun axis => (coordinates axis).eval environment) *
        (Sparse.mul (coordinates 0).denominator (coordinates 1).denominator).eval environment ^ degree := by
  have identity := congrArg (fun value : Sparse Rational arity => value.eval environment)
    (polynomial.homogeneousSubstitute_identity coordinates degree bounded)
  change (Sparse.mul (homogeneousSubstitute polynomial
        (Sparse.mul (coordinates 0).numerator (coordinates 1).denominator)
        (Sparse.mul (coordinates 1).numerator (coordinates 0).denominator)
        (Sparse.mul (coordinates 0).denominator (coordinates 1).denominator) degree)
      (polynomial.substitute coordinates).denominator).eval environment =
    (Sparse.mul (polynomial.substitute coordinates).numerator
      (Sparse.mul (coordinates 0).denominator (coordinates 1).denominator ^ degree)).eval environment at identity
  rewrite [Sparse.eval_mul, Sparse.eval_mul, eval_ringPower] at identity
  have substitutedDefined := polynomial.substitute_defined coordinates environment defined
  have substitutedEval := polynomial.substitute_eval coordinates environment defined
  apply Fraction.Field.mul_right_cancel_of_ne substitutedDefined
  calc
    _ = (polynomial.substitute coordinates).numerator.eval environment *
        (Sparse.mul (coordinates 0).denominator (coordinates 1).denominator).eval environment ^ degree := identity
    _ = ((polynomial.substitute coordinates).eval environment *
        (polynomial.substitute coordinates).denominator.eval environment) *
        (Sparse.mul (coordinates 0).denominator (coordinates 1).denominator).eval environment ^ degree :=
      congrArg (fun value => value *
        (Sparse.mul (coordinates 0).denominator (coordinates 1).denominator).eval environment ^ degree)
        (Fraction.Field.div_mul_cancel_of_ne _ _ substitutedDefined).symm
    _ = ((polynomial.substitute coordinates).eval environment *
        (Sparse.mul (coordinates 0).denominator (coordinates 1).denominator).eval environment ^ degree) *
        (polynomial.substitute coordinates).denominator.eval environment := by ring1
    _ = _ := congrArg (fun value =>
      (value * (Sparse.mul (coordinates 0).denominator (coordinates 1).denominator).eval environment ^ degree) *
        (polynomial.substitute coordinates).denominator.eval environment) substitutedEval

/-- Clear a polynomial directly by the denominator already shared by both original coordinates.

The degree bounds the same original finite coefficient table. Both
original coordinate domains remain required for the exact reading.
-/
theorem homogeneousSubstitute_eval_shared {arity : Nat} (polynomial : Sparse Rational 2)
    (coordinates : Fin 2 → RationalFunction arity)
    (same : (coordinates 0).denominator = (coordinates 1).denominator)
    (degree : Nat) (bounded : polynomial.totalDegree ≤ degree)
    (environment : Fin arity → Rational) (defined : ∀ axis, (coordinates axis).Defined environment) :
    (polynomial.homogeneousSubstitute (coordinates 0).numerator (coordinates 1).numerator
      (coordinates 0).denominator degree).eval environment =
      polynomial.eval (fun axis => (coordinates axis).eval environment) *
        (coordinates 0).denominator.eval environment ^ degree := by
  let denominator := (coordinates 0).denominator
  have nonzero : denominator.eval environment ^ degree ≠ 0 :=
    Fraction.Field.pow_ne_zero_direct _ (defined 0) degree
  have read := polynomial.homogeneousSubstitute_eval coordinates degree bounded environment defined
  have scaled := Terms.homogeneousSubstitute_scale polynomial.terms
    (coordinates 0).numerator (coordinates 1).numerator denominator denominator degree
    (fun term member => Nat.le_trans (Terms.totalDegree_member _ term member) bounded)
  change polynomial.homogeneousSubstitute (_ * denominator) (_ * denominator) (denominator * denominator) degree =
      polynomial.homogeneousSubstitute _ _ denominator degree * denominator ^ degree at scaled
  rw [← same] at read
  change (polynomial.homogeneousSubstitute (_ * denominator) (_ * denominator)
      (denominator * denominator) degree).eval environment =
    polynomial.eval (fun axis => (coordinates axis).eval environment) *
      (denominator * denominator).eval environment ^ degree at read
  rw [scaled] at read
  change (Sparse.mul (polynomial.homogeneousSubstitute _ _ denominator degree)
      (denominator ^ degree)).eval environment =
    polynomial.eval (fun axis => (coordinates axis).eval environment) *
      (Sparse.mul denominator denominator).eval environment ^ degree at read
  rw [Sparse.eval_mul, eval_ringPower, Sparse.eval_mul, Fraction.Field.mul_pow_direct] at read
  apply Fraction.Field.mul_right_cancel_of_ne nonzero
  calc
    _ = polynomial.eval (fun axis => (coordinates axis).eval environment) *
        (denominator.eval environment ^ degree * denominator.eval environment ^ degree) := read
    _ = _ := by ring1

/-- Clearing with the actual shared source denominator gives the original coefficient cross-product.

The homogeneous polynomial clearing uses one genuine coordinate denominator,
and a defined original point makes its retained power cancellable.
-/
theorem homogeneousSubstitute_identity_shared {arity : Nat} (polynomial : Sparse Rational 2)
    (coordinates : Fin 2 → RationalFunction arity)
    (same : (coordinates 0).denominator = (coordinates 1).denominator)
    (degree : Nat) (bounded : polynomial.totalDegree ≤ degree)
    (environment : Fin arity → Rational) (defined : (coordinates 0).Defined environment) :
    polynomial.homogeneousSubstitute (coordinates 0).numerator (coordinates 1).numerator
      (coordinates 0).denominator degree * (polynomial.substitute coordinates).denominator =
      (polynomial.substitute coordinates).numerator * (coordinates 0).denominator ^ degree := by
  let denominator := (coordinates 0).denominator
  let cleared := polynomial.homogeneousSubstitute (coordinates 0).numerator (coordinates 1).numerator
    denominator degree
  let original := polynomial.substitute coordinates
  have nonzero : denominator ^ degree ≠ 0 := by
    intro zero
    have read := congrArg (fun expression : Sparse Rational arity => expression.eval environment) zero
    change (denominator ^ degree).eval environment = (Sparse.zero : Sparse Rational arity).eval environment at read
    rw [eval_ringPower, Sparse.eval_zero] at read
    exact Fraction.Field.pow_ne_zero_direct _ defined _ read
  have scaled := Terms.homogeneousSubstitute_scale polynomial.terms
    (coordinates 0).numerator (coordinates 1).numerator denominator denominator degree
    (fun term member => Nat.le_trans (Terms.totalDegree_member _ term member) bounded)
  change polynomial.homogeneousSubstitute (_ * denominator) (_ * denominator) (denominator * denominator) degree =
      cleared * denominator ^ degree at scaled
  have read := polynomial.homogeneousSubstitute_identity coordinates degree bounded
  rw [← same] at read
  change polynomial.homogeneousSubstitute (_ * denominator) (_ * denominator)
      (denominator * denominator) degree * original.denominator =
    original.numerator * (denominator * denominator) ^ degree at read
  rw [scaled, Sparse.mul_pow] at read
  change cleared * original.denominator = original.numerator * denominator ^ degree
  apply Sparse.mul_right_cancel_of_ne_zero (fun _ _ => Fraction.Field.mul_ne_zero_direct) nonzero
  calc
    _ = (cleared * denominator ^ degree) * original.denominator := by ring1
    _ = original.numerator * (denominator ^ degree * denominator ^ degree) := read
    _ = _ := by ring1

end Sparse

namespace Term

/-- Each actual homogeneous term retains its coefficient as a scalar factor in every finite output reading. -/
private theorem homogeneous_weightedSum (term : Term Rational 2)
    (first second denominator : Sparse Rational 2) (degree : Nat) (weight : Monomial 2 → Rational) :
    (term.homogeneousSubstitute first second denominator degree).weightedSum weight =
      term.coefficient * (first ^ term.monomial.exponent 0 * second ^ term.monomial.exponent 1 *
        denominator ^ (degree - term.monomial.totalDegree)).weightedSum weight := by
  let polynomial := first ^ term.monomial.exponent 0 * second ^ term.monomial.exponent 1 *
    denominator ^ (degree - term.monomial.totalDegree)
  have original : term.homogeneousSubstitute first second denominator degree =
      Sparse.mul (Sparse.constant term.coefficient) polynomial := by
    dsimp only [homogeneousSubstitute, polynomial]
    change _ = Sparse.constant term.coefficient * _
    have associate (a b c d : Sparse Rational 2) : ((a * b) * c) * d = a * ((b * c) * d) := by ring1
    exact associate _ _ _ _
  rewrite [original, Sparse.weightedSum_mul, Sparse.weightedSum_constant]
  apply congrArg (fun value => term.coefficient * value)
  exact polynomial.weightedSum_congr _ _ (fun monomial => congrArg weight (Monomial.zero_add monomial))

end Term

namespace Terms

/-- Homogeneous clearing retains the original finite coefficient reading with its actual cleared monomial weights. -/
private theorem homogeneous_weightedSum (terms : List (Term Rational 2))
    (first second denominator : Sparse Rational 2) (degree : Nat) (weight : Monomial 2 → Rational) :
    (homogeneousSubstitute first second denominator degree terms).weightedSum weight =
      weightedSum (fun monomial => (first ^ monomial.exponent 0 * second ^ monomial.exponent 1 *
        denominator ^ (degree - monomial.totalDegree)).weightedSum weight) terms := by
  induction terms with
  | nil => rfl
  | cons term remaining ih =>
      change (Sparse.add (term.homogeneousSubstitute first second denominator degree)
        (homogeneousSubstitute first second denominator degree remaining)).weightedSum weight = _
      rewrite [Sparse.weightedSum_add, term.homogeneous_weightedSum, ih]
      rfl

end Terms

namespace Sparse

/-- The original homogeneous coefficient procedure retains its actual finite monomial-weight reading. -/
private theorem homogeneous_weightedSum (input : Sparse Rational 2)
    (first second denominator : Sparse Rational 2) (degree : Nat) (weight : Monomial 2 → Rational) :
    (input.homogeneousSubstitute first second denominator degree).weightedSum weight =
      input.weightedSum (fun monomial => (first ^ monomial.exponent 0 * second ^ monomial.exponent 1 *
        denominator ^ (degree - monomial.totalDegree)).weightedSum weight) :=
  Terms.homogeneous_weightedSum input.terms first second denominator degree weight

/-- Two genuinely bounded exponent vectors give the exact original product of their homogeneous monomial tables. -/
private theorem homogeneous_monomial_mul (left right : Monomial 2)
    (first second denominator : Sparse Rational 2) (leftDegree rightDegree : Nat)
    (leftBound : left.totalDegree ≤ leftDegree) (rightBound : right.totalDegree ≤ rightDegree) :
    first ^ (left.add right).exponent 0 * second ^ (left.add right).exponent 1 *
        denominator ^ (leftDegree + rightDegree - (left.add right).totalDegree) =
      (first ^ left.exponent 0 * second ^ left.exponent 1 * denominator ^ (leftDegree - left.totalDegree)) *
        (first ^ right.exponent 0 * second ^ right.exponent 1 * denominator ^ (rightDegree - right.totalDegree)) := by
  cases left with
  | cons a tail =>
      cases tail with
      | cons b tail =>
          cases tail
          cases right with
          | cons c tail =>
              cases tail with
              | cons d tail =>
                  cases tail
                  change a + b ≤ leftDegree at leftBound
                  change c + d ≤ rightDegree at rightBound
                  have padding : leftDegree + rightDegree - ((a + c) + (b + d)) =
                      (leftDegree - (a + b)) + (rightDegree - (c + d)) := by omega0
                  change first ^ (a + c) * second ^ (b + d) *
                    denominator ^ (leftDegree + rightDegree - ((a + c) + (b + d))) =
                      (first ^ a * second ^ b * denominator ^ (leftDegree - (a + b))) *
                        (first ^ c * second ^ d * denominator ^ (rightDegree - (c + d)))
                  rewrite [padding, pow_add, pow_add, pow_add]
                  have arrange (a b c d e f : Sparse Rational 2) :
                      (a * d) * (b * e) * (c * f) = (a * b * c) * (d * e * f) := by ring1
                  exact arrange _ _ _ _ _ _

/-- Homogeneous clearing preserves the original finite convolution at the sum of the two genuine degree bounds.

Every exponent and coefficient comes from the same original canonical term
lists. Finite weighted readings transport the actual normalized product;
the two supplied degree bounds justify only the displayed denominator
powers, without division or pointwise coefficient reconstruction.
-/
theorem homogeneousSubstitute_mul (left right first second denominator : Sparse Rational 2)
    (leftDegree rightDegree : Nat) (leftBound : left.totalDegree ≤ leftDegree)
    (rightBound : right.totalDegree ≤ rightDegree) :
    (Sparse.mul left right).homogeneousSubstitute first second denominator (leftDegree + rightDegree) =
      Sparse.mul (left.homogeneousSubstitute first second denominator leftDegree)
        (right.homogeneousSubstitute first second denominator rightDegree) := by
  apply ext_weightedSum
  intro weight
  rewrite [homogeneous_weightedSum, weightedSum_mul, weightedSum_mul, homogeneous_weightedSum]
  apply Terms.weightedSum_congr_on
  intro leftTerm leftMember
  let polynomial := first ^ leftTerm.monomial.exponent 0 * second ^ leftTerm.monomial.exponent 1 *
    denominator ^ (leftDegree - leftTerm.monomial.totalDegree)
  have rightReading (outer : Monomial 2) := homogeneous_weightedSum right first second denominator rightDegree
    (fun inner => weight (outer.add inner))
  have transported := polynomial.weightedSum_congr _ _ rightReading
  have swapped := Terms.weightedSum_swap
    (fun outer inner => (first ^ inner.exponent 0 * second ^ inner.exponent 1 *
      denominator ^ (rightDegree - inner.totalDegree)).weightedSum (fun last => weight (outer.add last)))
    polynomial.terms right.terms
  apply Eq.trans ?_ (transported.trans swapped).symm
  apply Terms.weightedSum_congr_on
  intro rightTerm rightMember
  rewrite [homogeneous_monomial_mul leftTerm.monomial rightTerm.monomial first second denominator
    leftDegree rightDegree (Nat.le_trans (Terms.totalDegree_member _ leftTerm leftMember) leftBound)
    (Nat.le_trans (Terms.totalDegree_member _ rightTerm rightMember) rightBound)]
  exact weightedSum_mul weight polynomial _

/-- Homogeneous clearing preserves the actual canonical coefficient addition at one shared degree. -/
theorem homogeneousSubstitute_add (left right first second denominator : Sparse Rational 2) (degree : Nat) :
    (Sparse.add left right).homogeneousSubstitute first second denominator degree =
      Sparse.add (left.homogeneousSubstitute first second denominator degree)
        (right.homogeneousSubstitute first second denominator degree) := by
  apply ext_weightedSum
  intro weight
  rewrite [homogeneous_weightedSum, weightedSum_add, weightedSum_add,
    homogeneous_weightedSum, homogeneous_weightedSum]
  rfl

/-- Homogeneous clearing preserves the same original coefficient negation. -/
theorem homogeneousSubstitute_neg (input first second denominator : Sparse Rational 2) (degree : Nat) :
    (Sparse.neg input).homogeneousSubstitute first second denominator degree =
      Sparse.neg (input.homogeneousSubstitute first second denominator degree) := by
  apply ext_weightedSum
  intro weight
  rewrite [homogeneous_weightedSum, weightedSum_neg, weightedSum_neg, homogeneous_weightedSum]
  rfl

/-- Homogeneous clearing preserves the actual canonical coefficient subtraction at one shared degree. -/
theorem homogeneousSubstitute_sub (left right first second denominator : Sparse Rational 2) (degree : Nat) :
    (Sparse.sub left right).homogeneousSubstitute first second denominator degree =
      Sparse.sub (left.homogeneousSubstitute first second denominator degree)
        (right.homogeneousSubstitute first second denominator degree) := by
  apply ext_weightedSum
  intro weight
  rewrite [homogeneous_weightedSum, weightedSum_sub, weightedSum_sub,
    homogeneous_weightedSum, homogeneous_weightedSum]
  rfl

/-- A scalar coefficient clears to that same scalar times the genuine common denominator power. -/
theorem homogeneousSubstitute_constant (value : Rational) (first second denominator : Sparse Rational 2)
    (degree : Nat) :
    (Sparse.constant value : Sparse Rational 2).homogeneousSubstitute first second denominator degree =
      Sparse.mul (Sparse.constant value) (denominator ^ degree) := by
  apply ext_weightedSum
  intro weight
  rewrite [homogeneous_weightedSum, weightedSum_constant, weightedSum_mul, weightedSum_constant]
  change value * (first ^ 0 * second ^ 0 * denominator ^ (degree - 0)).weightedSum weight = _
  rewrite [pow_zero, pow_zero, one_mul, one_mul, Nat.sub_zero]
  apply congrArg (fun scalar => value * scalar)
  exact (denominator ^ degree).weightedSum_congr _ _
    (fun monomial => (congrArg weight (Monomial.zero_add monomial)).symm)

/-- Raising the same genuine homogeneous degree adds only its retained denominator power.

Every original monomial remains within the supplied first degree bound.
Finite coefficient readings therefore identify the complete padded table,
including a zero denominator polynomial without any cancellation.
-/
theorem homogeneousSubstitute_degree_add (input first second denominator : Sparse Rational 2)
    (degree extra : Nat) (bounded : input.totalDegree ≤ degree) :
    input.homogeneousSubstitute first second denominator (degree + extra) =
      Sparse.mul (input.homogeneousSubstitute first second denominator degree) (denominator ^ extra) := by
  apply ext_weightedSum
  intro weight
  rewrite [homogeneous_weightedSum, weightedSum_mul, homogeneous_weightedSum]
  apply Terms.weightedSum_congr_on
  intro term member
  have bound := Nat.le_trans (Terms.totalDegree_member _ term member) bounded
  have power : degree + extra - term.monomial.totalDegree = (degree - term.monomial.totalDegree) + extra := by
    omega0
  rewrite [power, pow_add]
  have associate (a b c d : Sparse Rational 2) : a * b * (c * d) = (a * b * c) * d := by ring1
  rewrite [associate]
  exact weightedSum_mul weight _ _

end Sparse

namespace Sparse

/-- Actual coordinate domains witness that a retained common-denominator power is a nonzero polynomial. -/
private theorem coordinate_power_nonzero (coordinates : Fin 2 → RationalFunction 2)
    (environment : Fin 2 → Rational) (defined : ∀ index, (coordinates index).Defined environment) (degree : Nat) :
    (Sparse.mul (coordinates 0).denominator (coordinates 1).denominator ^ degree : Sparse Rational 2) ≠ 0 := by
  intro zero
  have value := congrArg (fun polynomial : Sparse Rational 2 => polynomial.eval environment) zero
  rewrite [Sparse.pow_eq, Sparse.eval_pow, Sparse.eval_mul] at value
  exact Fraction.Field.pow_ne_zero_direct _ (Fraction.Field.mul_ne_zero_direct (defined 0) (defined 1)) degree value

/-- Three genuine cleared product equations give their common guarded cross-product equation. -/
private theorem cleared_mul (a b an ad bn bd cn cd guard : Sparse Rational 2)
    (one : a * ad = an * guard) (two : b * bd = bn * guard)
    (three : (a * b) * cd = cn * (guard * guard)) :
    (cn * (ad * bd)) * (guard * guard) = ((an * bn) * cd) * (guard * guard) := by
  calc
    _ = ((a * b) * cd) * (ad * bd) := by rewrite [three]; ring1
    _ = (a * ad) * (b * bd) * cd := by ring1
    _ = (an * guard) * (bn * guard) * cd := by rewrite [one, two]; rfl
    _ = _ := by ring1

/-- Three genuine cleared sum equations give their common guarded cross-product equation. -/
private theorem cleared_add (a b an ad bn bd cn cd guard : Sparse Rational 2)
    (one : a * ad = an * guard) (two : b * bd = bn * guard)
    (three : (a + b) * cd = cn * guard) :
    (cn * (ad * bd)) * guard = ((an * bd + bn * ad) * cd) * guard := by
  calc
    _ = ((a + b) * cd) * (ad * bd) := by rewrite [three]; ring1
    _ = ((a * ad) * bd + (b * bd) * ad) * cd := by ring1
    _ = ((an * guard) * bd + (bn * guard) * ad) * cd := by rewrite [one, two]; rfl
    _ = _ := by ring1

/-- Two genuine cleared negation equations give their common guarded cross-product equation. -/
private theorem cleared_neg (a an ad cn cd guard : Sparse Rational 2)
    (one : a * ad = an * guard) (two : (-a) * cd = cn * guard) :
    (cn * ad) * guard = ((-an) * cd) * guard := by
  calc
    _ = ((-a) * cd) * ad := by rewrite [two]; ring1
    _ = -(a * ad) * cd := by ring1
    _ = -(an * guard) * cd := by rewrite [one]; rfl
    _ = _ := by ring1

/-- Literal rational substitution preserves canonical polynomial multiplication on the actual coordinate domain.

The three original substituted quotients remain unchanged. Homogeneous
coefficient identities give their common-denominator certificate; the
supplied actual coordinate domain justifies cancellation of that guard.
-/
theorem substitute_mul_identity (left right : Sparse Rational 2)
    (coordinates : Fin 2 → RationalFunction 2) (environment : Fin 2 → Rational)
    (defined : ∀ index, (coordinates index).Defined environment) :
    ((Sparse.mul left right).substitute coordinates).Identity
      (RationalFunction.mul (left.substitute coordinates) (right.substitute coordinates)) := by
  let degree := left.totalDegree + right.totalDegree + (Sparse.mul left right).totalDegree
  have leftBound : left.totalDegree ≤ degree := by dsimp only [degree]; omega0
  have rightBound : right.totalDegree ≤ degree := by dsimp only [degree]; omega0
  have productBound : (Sparse.mul left right).totalDegree ≤ degree + degree := by dsimp only [degree]; omega0
  have one := left.homogeneousSubstitute_identity coordinates degree leftBound
  have two := right.homogeneousSubstitute_identity coordinates degree rightBound
  have three := (Sparse.mul left right).homogeneousSubstitute_identity coordinates (degree + degree) productBound
  rewrite [homogeneousSubstitute_mul _ _ _ _ _ degree degree leftBound rightBound, pow_add] at three
  apply congrArg Sparse.terms
  apply Sparse.mul_right_cancel_of_ne_zero (fun _ _ => Fraction.Field.mul_ne_zero_direct)
    (coordinate_power_nonzero coordinates environment defined (degree + degree))
  rewrite [pow_add]
  exact cleared_mul _ _ _ _ _ _ _ _ _ one two three

/-- Literal rational substitution preserves canonical polynomial addition on the same actual coordinate domain. -/
theorem substitute_add_identity (left right : Sparse Rational 2)
    (coordinates : Fin 2 → RationalFunction 2) (environment : Fin 2 → Rational)
    (defined : ∀ index, (coordinates index).Defined environment) :
    ((Sparse.add left right).substitute coordinates).Identity
      (RationalFunction.add (left.substitute coordinates) (right.substitute coordinates)) := by
  let degree := left.totalDegree + right.totalDegree + (Sparse.add left right).totalDegree
  have leftBound : left.totalDegree ≤ degree := by dsimp only [degree]; omega0
  have rightBound : right.totalDegree ≤ degree := by dsimp only [degree]; omega0
  have sumBound : (Sparse.add left right).totalDegree ≤ degree := by dsimp only [degree]; omega0
  have one := left.homogeneousSubstitute_identity coordinates degree leftBound
  have two := right.homogeneousSubstitute_identity coordinates degree rightBound
  have three := (Sparse.add left right).homogeneousSubstitute_identity coordinates degree sumBound
  rewrite [homogeneousSubstitute_add] at three
  apply congrArg Sparse.terms
  apply Sparse.mul_right_cancel_of_ne_zero (fun _ _ => Fraction.Field.mul_ne_zero_direct)
    (coordinate_power_nonzero coordinates environment defined degree)
  exact cleared_add _ _ _ _ _ _ _ _ _ one two three

/-- Literal rational substitution preserves coefficient negation on the actual coordinate denominator domains. -/
theorem substitute_neg_identity (input : Sparse Rational 2)
    (coordinates : Fin 2 → RationalFunction 2) (environment : Fin 2 → Rational)
    (defined : ∀ index, (coordinates index).Defined environment) :
    ((Sparse.neg input).substitute coordinates).Identity (RationalFunction.neg (input.substitute coordinates)) := by
  let degree := input.totalDegree + (Sparse.neg input).totalDegree
  have inputBound : input.totalDegree ≤ degree := by dsimp only [degree]; omega0
  have negBound : (Sparse.neg input).totalDegree ≤ degree := by dsimp only [degree]; omega0
  have one := input.homogeneousSubstitute_identity coordinates degree inputBound
  have two := (Sparse.neg input).homogeneousSubstitute_identity coordinates degree negBound
  rewrite [homogeneousSubstitute_neg] at two
  apply congrArg Sparse.terms
  apply Sparse.mul_right_cancel_of_ne_zero (fun _ _ => Fraction.Field.mul_ne_zero_direct)
    (coordinate_power_nonzero coordinates environment defined degree)
  exact cleared_neg _ _ _ _ _ _ one two

/-- Literal rational substitution preserves a scalar coefficient on the same genuine coordinate domains. -/
theorem substitute_constant_identity (value : Rational)
    (coordinates : Fin 2 → RationalFunction 2) (environment : Fin 2 → Rational)
    (defined : ∀ index, (coordinates index).Defined environment) :
    ((Sparse.constant value : Sparse Rational 2).substitute coordinates).Identity
      (RationalFunction.constant value) := by
  let degree := (Sparse.constant value : Sparse Rational 2).totalDegree
  have actual := (Sparse.constant value : Sparse Rational 2).homogeneousSubstitute_identity coordinates degree
    (Nat.le_refl degree)
  rewrite [homogeneousSubstitute_constant] at actual
  apply congrArg Sparse.terms
  apply Sparse.mul_right_cancel_of_ne_zero (fun _ _ => Fraction.Field.mul_ne_zero_direct)
    (coordinate_power_nonzero coordinates environment defined degree)
  have associate (c g ad an : Sparse Rational 2) (original : (c * g) * ad = an * g) :
      (an * 1) * g = (c * ad) * g := by
    calc
      _ = (c * g) * ad := by rewrite [original]; ring1
      _ = _ := by ring1
  exact associate _ _ _ _ actual

end Sparse

end Purelib.Polynomial.Multivariate
