module
import Purelib.Algebra.Field.ExplicitField
import Purelib.Polynomial.Dense.Arithmetic
import Purelib.Polynomial.Dense.Basic
public import Purelib.Polynomial.Dense.Bivariate.Basic
public import Purelib.Polynomial.Dense.Leading
import Purelib.Data.List.DropWhile.Basic
import Purelib.Data.List.Map
import Purelib.Polynomial.Dense.Evaluation

open Purelib.Algebra.Field
open Purelib.Data.List.Map (length_map)

open Purelib.Polynomial

section
@[expose] public section

/-!
# Finite bivariate coordinate polynomials and determinants

Both variables are represented by finite high-to-low coefficient lists.  The
determinant is an explicit Laplace recursion over `Fin n`; it does not use a
sparse polynomial, a generic matrix determinant, or any infinite carrier.
-/

namespace Purelib.Polynomial.Dense.Bivariate.Specialization

open _root_.Purelib.Polynomial.Dense.Basic (DensePolynomial CoefficientPolynomial)

variable {K : Type*} [ExplicitField K] [DecidableEq K]

/-! ## Finite specialization and outer normalization -/

/-- Evaluate every inner coefficient, leaving a dense polynomial in the outer
variable. -/
def atInner (inner : K) (p :
  Dense.Bivariate.Basic.DenseBivariate K) : Polynomial.Dense.Basic.CoefficientPolynomial K :=
  ⟨p.coeffs.map (fun coefficient => coefficient.eval inner)⟩

omit [DecidableEq K] in
/-- Evaluating the specialized outer polynomial agrees with bivariate evaluation at the retained inner argument. -/
@[simp] theorem eval_atInner (p :
  Dense.Bivariate.Basic.DenseBivariate K) (outer inner : K) :
    (atInner inner p).eval outer = Dense.Bivariate.Basic.eval p outer inner := by
  have mapped : ∀ (coefficients : List (Polynomial.Dense.Basic.CoefficientPolynomial K))
      (accumulator : K),
      (coefficients.map (fun coefficient => coefficient.eval inner)).foldl
          (fun value coefficient => value * outer + coefficient) accumulator =
        coefficients.foldl
          (fun value coefficient => value * outer + coefficient.eval inner)
          accumulator := by
    intro coefficients accumulator
    induction coefficients generalizing accumulator with
    | nil => rfl
    | cons coefficient remaining inductionHypothesis =>
        simp only [List.map_cons, List.foldl_cons]
        exact inductionHypothesis _
  exact mapped p.coeffs 0

/-- Evaluate the outer variable, retaining a dense polynomial in the inner variable.

The scalar outer argument is multiplied into the original polynomial
coefficient accumulator at each Horner step.
-/
def atOuter (outer : K) (p : Basic.DenseBivariate K) : CoefficientPolynomial K :=
  p.coeffs.foldl (fun value coefficient => DensePolynomial.scale outer value + coefficient) 0

/-- The retained inner polynomial evaluates to the original bivariate section. -/
theorem eval_atOuter (p : Basic.DenseBivariate K) (outer inner : K) :
    (atOuter outer p).eval inner = Basic.eval p outer inner := by
  have fold (coefficients : List (CoefficientPolynomial K)) (initial : CoefficientPolynomial K) :
      (coefficients.foldl
        (fun value coefficient => DensePolynomial.scale outer value + coefficient) initial).eval inner =
      coefficients.foldl (fun (value : K) coefficient => value * outer + coefficient.eval inner)
        (initial.eval inner) := by
    induction coefficients generalizing initial with
    | nil => rfl
    | cons coefficient remaining ih =>
        simp only [List.foldl_cons]
        rewrite [ih, DensePolynomial.eval_add, DensePolynomial.eval_scale, mul_comm outer]
        rfl
  exact fold p.coeffs 0

/-- A nonzero specialized leading coefficient preserves the original outer degree.

The specialized coefficient list is the same original list mapped by
evaluation. A nonzero head makes that list already normalized, so the
actual degree is the length of the original tail.
-/
theorem atInner_leading (parameter : K) (leading : CoefficientPolynomial K)
    (remaining : List (CoefficientPolynomial K)) (nonzero : leading.eval parameter ≠ 0) :
    Dense.Leading.LeadingTerm (atInner parameter ⟨leading :: remaining⟩) remaining.length
      (leading.eval parameter) := by
  let fibre := atInner parameter ⟨leading :: remaining⟩
  have coefficients : fibre.coeffs = leading.eval parameter :: remaining.map (fun value => value.eval parameter) := rfl
  have normalized : fibre.normalize = fibre := by
    apply DensePolynomial.ext
    change fibre.coeffs.dropWhile (fun value => decide (value = 0)) = fibre.coeffs
    rewrite [coefficients]
    exact Purelib.Data.List.DropWhile.cons_of_false (fun value : K => decide (value = 0))
      (leading.eval parameter) _ (decide_eq_false nonzero)
  refine ⟨normalized, ?_, ?_, ?_⟩
  · change fibre.normalize.coeffs.isEmpty = false
    rewrite [normalized, coefficients]
    rfl
  · change fibre.normalize.coeffs.length - 1 = remaining.length
    rewrite [normalized, coefficients, List.length_cons, length_map]
    rfl
  · change fibre.normalize.coeffs.headD 0 = leading.eval parameter
    rewrite [normalized, coefficients]
    rfl

/-- The retained coefficient table has the displayed normalized leading term at a nonvanishing head.

The original head's evaluation must be nonzero. Its original slot fixes the
specialized leading coefficient, and the original slot count fixes the exact degree.
-/
theorem atInner_leading_of_head_ne_zero (family : Basic.DenseBivariate K) (parameter : K)
    (nonzero : (family.coeffs.headD 0).eval parameter ≠ 0) :
    Dense.Leading.LeadingTerm (atInner parameter family) (family.coeffs.length - 1)
      ((family.coeffs.headD 0).eval parameter) := by
  cases family with
  | mk coefficients =>
    cases coefficients with
    | nil => exact (nonzero (DensePolynomial.eval_zero parameter)).elim
    | cons head tail => exact atInner_leading parameter head tail nonzero

end Purelib.Polynomial.Dense.Bivariate.Specialization

end
