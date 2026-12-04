module

public import Purelib.Integration.Polynomial.Multivariate.CoordinatePrimitive
import Purelib.Polynomial.Multivariate.Rational.Integral
import Purelib.Polynomial.Multivariate.Composition
import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-!
# Exact moments between horizontal polynomial profiles

At each ordinate the two profiles are evaluated on the vertical axis. Their
values give the oriented horizontal endpoints. The original target polynomial
is integrated over those intervals by its first-coordinate primitive.
-/

public section

namespace Purelib.Polynomial.Multivariate

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction

namespace Term

/-- The difference of the primitive term's two endpoint readings is its original horizontal moment. -/
private theorem coordinatePrimitive_difference (start finish ordinate : Rational) (term : Term Rational 2) :
    term.coordinatePrimitive.eval (fun index => if index.val = 0 then finish else ordinate) -
      term.coordinatePrimitive.eval (fun index => if index.val = 0 then start else ordinate) =
        term.weighted (Monomial.horizontalMoment start finish ordinate) := by
  cases term with
  | mk monomial coefficient =>
    cases monomial with
    | cons first tail =>
      cases tail with
      | cons second tail =>
        cases tail
        change coefficient / ((first + 1 : Nat) : Rational) * (finish ^ (first + 1) * (ordinate ^ second * 1)) -
          coefficient / ((first + 1 : Nat) : Rational) * (start ^ (first + 1) * (ordinate ^ second * 1)) =
            coefficient * (((finish ^ (first + 1) - start ^ (first + 1)) /
              ((first + 1 : Nat) : Rational)) * ordinate ^ second)
        rewrite [Field.div_eq_mul_inv_direct, Field.div_eq_mul_inv_direct]
        ring1

end Term

namespace Sparse

/-- The primitive endpoint difference reads the same original polynomial's horizontal interval moment. -/
theorem coordinatePrimitive_horizontalIntegral (start finish ordinate : Rational) (polynomial : Sparse Rational 2) :
    polynomial.coordinatePrimitive.eval (fun index => if index.val = 0 then finish else ordinate) -
      polynomial.coordinatePrimitive.eval (fun index => if index.val = 0 then start else ordinate) =
        horizontalIntegral start finish ordinate polynomial := by
  change Terms.eval _ (polynomial.terms.map Term.coordinatePrimitive) -
    Terms.eval _ (polynomial.terms.map Term.coordinatePrimitive) =
      Terms.weightedSum (Monomial.horizontalMoment start finish ordinate) polynomial.terms
  induction polynomial.terms with
  | nil =>
    change (0 : Rational) - 0 = 0
    decide
  | cons first remaining ih =>
    change (_ + _) - (_ + _) = _ + _
    calc
      _ = (first.coordinatePrimitive.eval (fun index => if index.val = 0 then finish else ordinate) -
          first.coordinatePrimitive.eval (fun index => if index.val = 0 then start else ordinate)) +
          (Terms.eval (fun index => if index.val = 0 then finish else ordinate)
              (remaining.map Term.coordinatePrimitive) -
            Terms.eval (fun index => if index.val = 0 then start else ordinate)
              (remaining.map Term.coordinatePrimitive)) := by ring1
      _ = _ := congrArg₂ (· + ·) (first.coordinatePrimitive_difference start finish ordinate) ih

/-- Read a profile on the original vertical coordinate axis. -/
@[expose] def ordinateProfile (profile : Sparse Rational 2) (ordinate : Rational) : Rational :=
  profile.eval (fun index => if index.val = 0 then 0 else ordinate)

/-- Compose a polynomial with the original profile and second coordinate. -/
def alongOrdinate (polynomial profile : Sparse Rational 2) : Sparse Rational 2 :=
  polynomial.compose (fun index => if index.val = 0 then profile else atom 1)

/-- The composite on the vertical axis reads the polynomial at the given profile point. -/
theorem alongOrdinate_eval (polynomial profile : Sparse Rational 2) (ordinate : Rational) :
    ordinateProfile (alongOrdinate polynomial profile) ordinate =
      polynomial.eval (fun index => if index.val = 0 then profile.ordinateProfile ordinate else ordinate) := by
  unfold ordinateProfile alongOrdinate
  rewrite [eval_compose]
  apply eval_congr
  intro index
  by_cases first : index.val = 0
  · rewrite [ite_eq_left first, ite_eq_left first]
    rfl
  · rewrite [ite_eq_right first, ite_eq_right first, eval_atom]
    rfl

/-- The polynomial table of horizontal moments between the two original profiles.

At each ordinate the oriented interval runs from the first profile to the
last. The same target primitive is used for both endpoint compositions.
-/
def horizontalStripSections (first last target : Sparse Rational 2) : Sparse Rational 2 :=
  let primitive := target.coordinatePrimitive
  sub (primitive.alongOrdinate last) (primitive.alongOrdinate first)

/-- The sections read exact original horizontal interval moments at each ordinate. -/
theorem horizontalStripSections_eval (first last target : Sparse Rational 2) (ordinate : Rational) :
    (horizontalStripSections first last target).ordinateProfile ordinate =
      target.horizontalIntegral (first.ordinateProfile ordinate) (last.ordinateProfile ordinate) ordinate := by
  change (sub _ _).eval _ = _
  rewrite [eval_sub]
  change ordinateProfile (target.coordinatePrimitive.alongOrdinate last) ordinate -
    ordinateProfile (target.coordinatePrimitive.alongOrdinate first) ordinate = _
  rewrite [alongOrdinate_eval, alongOrdinate_eval]
  exact coordinatePrimitive_horizontalIntegral _ _ _ target

/-- Integrate the actual horizontal section moments over the original ordinate interval. -/
def horizontalStripMoment (bottom top : Rational) (first last target : Sparse Rational 2) : Rational :=
  (horizontalStripSections first last target).verticalIntegral bottom top 0

/-- The signed strip moment is the original last profile integral minus the first.

The original target polynomial and both profile tables determine the
integral, with degenerate sections retained.
-/
theorem horizontalStripMoment_eq (bottom top : Rational) (first last target : Sparse Rational 2) :
    horizontalStripMoment bottom top first last target =
      (target.coordinatePrimitive.alongOrdinate last).verticalIntegral bottom top 0 -
        (target.coordinatePrimitive.alongOrdinate first).verticalIntegral bottom top 0 :=
  weightedSum_sub (Monomial.verticalMoment bottom top 0) _ _

/-- Consecutive oriented strip moments add through the same intermediate physical profile. -/
theorem horizontalStripMoment_add (bottom top : Rational) (first middle last target : Sparse Rational 2) :
    horizontalStripMoment bottom top first middle target + horizontalStripMoment bottom top middle last target =
      horizontalStripMoment bottom top first last target := by
  rewrite [horizontalStripMoment_eq bottom top first middle target,
    horizontalStripMoment_eq bottom top middle last target,
    horizontalStripMoment_eq bottom top first last target]
  ring1

end Sparse

end Purelib.Polynomial.Multivariate
