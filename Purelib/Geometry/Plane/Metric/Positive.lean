module

public import Purelib.Geometry.Plane.Metric.Gram
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Basic
public import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.PositiveMul
import Purelib.Algebra.Group.Negation
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Positive rational plane metrics

Positivity is evidence about the original Gram form, rather than a copied
matrix. The completed-square identity proves positive quadrance without a
square root. Preparation identifies the actual failed principal minor.
-/

public section

namespace Purelib.Geometry.Plane.Metric.Gram

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Algebra.Field
open Purelib.Algebra.Quadratic

attribute [local instance high] Purelib.Algebra.Group.Negation.subNegZeroMonoid

/-- Both leading principal minors of the original rational Gram form are positive. -/
@[expose] def Positive (form : Gram Rational) : Prop :=
  0 < form.matrix.a ∧ 0 < form.determinant

set_option genInjectivity false in
/-- A checked positive form or the principal minor that violates positivity. -/
inductive Preparation (form : Gram Rational) where
  /-- Both original principal minors are strictly positive. -/
  | positive (evidence : form.Positive)
  /-- The first original diagonal entry fails the strict positivity condition. -/
  | nonpositiveFirst (violation : form.matrix.a ≤ 0)
  /-- The original determinant fails after the first minor has passed. -/
  | nonpositiveDeterminant (firstPositive : 0 < form.matrix.a)
      (violation : form.determinant ≤ 0)

constructive_injectivity Preparation

namespace Preparation

/-- A retained metric-preparation outcome proves a violated original principal-minor condition. -/
@[expose] def Rejected {form : Gram Rational} : Preparation form → Prop
  | .positive _ => False
  | _ => True

end Preparation

/-- Check the retained principal minors and return evidence for the actual outcome. -/
@[expose] def prepare (form : Gram Rational) : Preparation form :=
  if first : 0 < form.matrix.a then
    if determinant : 0 < form.determinant then
      .positive ⟨first, determinant⟩
    else .nonpositiveDeterminant first (Arithmetic.le_of_not_gt_direct determinant)
  else .nonpositiveFirst (Arithmetic.le_of_not_gt_direct first)

/-- Positive original minors make the metric procedure retain that same positivity certificate. -/
theorem prepare_of_positive (form : Gram Rational) (positive : form.Positive) :
    form.prepare = .positive positive := by
  unfold prepare
  rewrite [dite_eq_left positive.1, dite_eq_left positive.2]
  rfl

/-- A nonpositive first minor contradicts positivity of that original form. -/
theorem not_positive_of_first (form : Gram Rational) (violation : form.matrix.a ≤ 0) :
    ¬ form.Positive :=
  fun positive => positive.1.not_ge violation

/-- A nonpositive determinant contradicts positivity of that original form. -/
theorem not_positive_of_determinant (form : Gram Rational) (violation : form.determinant ≤ 0) :
    ¬ form.Positive :=
  fun positive => positive.2.not_ge violation

/-- Every vector has nonnegative quadrance in a positive rational Gram form. -/
theorem quadrance_nonneg (form : Gram Rational) (positive : form.Positive) (vector : Point Rational) :
    0 ≤ form.quadrance vector := by
  apply (PositiveMul.nonnegative_mul_iff_of_positive _ _ positive.1).mp
  rewrite [form.quadrance_completed_square vector]
  have sum := Arithmetic.add_le_add_direct
    (Arithmetic.sq_nonneg_direct (form.matrix.a * vector.x + form.matrix.b * vector.y))
    (Arithmetic.mul_nonneg_direct positive.2.le (Arithmetic.sq_nonneg_direct vector.y))
  rewrite [zero_add] at sum
  exact sum

/-- A nonzero vector has strictly positive quadrance in its original positive form. -/
theorem quadrance_pos (form : Gram Rational) (positive : form.Positive)
    (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) :
    0 < form.quadrance vector := by
  have productPositive : 0 < form.matrix.a * form.quadrance vector := by
    rewrite [form.quadrance_completed_square vector]
    by_cases secondZero : vector.y = 0
    · have firstNonzero : vector.x ≠ 0 := by
        intro firstZero
        exact nonzero (Point.ext firstZero secondZero)
      have squarePositive := Arithmetic.exact_rational_sq_pos
        (ExplicitField.mul_ne_zero positive.1.ne' firstNonzero)
      rewrite [secondZero, mul_zero, add_zero, zero_pow (by decide), mul_zero, add_zero]
      exact squarePositive
    · exact Arithmetic.add_pos_of_nonneg_of_pos_direct
        (Arithmetic.sq_nonneg_direct _)
        (Arithmetic.mul_pos_direct positive.2 (Arithmetic.exact_rational_sq_pos secondZero))
  exact Arithmetic.pos_of_mul_pos_right_direct productPositive positive.1.le

/-- A metric turn between nonzero vectors has positive norm in the retained parameter. -/
theorem turn_norm_pos (form : Gram Rational) (positive : form.Positive)
    (first second : Point Rational) (firstNonzero : first ≠ ⟨0, 0⟩)
    (secondNonzero : second ≠ ⟨0, 0⟩) :
    0 < (form.turn first second).norm := by
  rewrite [form.turn_norm]
  exact Arithmetic.mul_pos_direct (form.quadrance_pos positive first firstNonzero)
    (form.quadrance_pos positive second secondNonzero)

/-- The original metric turn of two nonzero directions cannot be the zero pair. -/
theorem turn_ne_zero (form : Gram Rational) (positive : form.Positive)
    (first second : Point Rational) (firstNonzero : first ≠ ⟨0, 0⟩)
    (secondNonzero : second ≠ ⟨0, 0⟩) :
    form.turn first second ≠ 0 := by
  intro zero
  have normPositive := form.turn_norm_pos positive first second firstNonzero secondNonzero
  rewrite [zero] at normPositive
  change (0 : Rational) < 0 * 0 + form.determinant * 0 * 0 at normPositive
  rewrite [mul_zero, mul_zero, add_zero] at normPositive
  exact normPositive.false

end Purelib.Geometry.Plane.Metric.Gram
