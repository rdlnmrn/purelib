module

public import Purelib.RationalFunctions.Multivariate.Reciprocal.Box
import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.RationalFunctions.Multivariate.Differential
import Purelib.Polynomial.Multivariate.Rational.Partial
import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Vector.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Bounds.Square
import Purelib.Tactic.Ring

/-!
# Whole-box bounds for retained rational arithmetic

Actual numerator, denominator and coordinate-partial squared bounds propagate
through the original rational constructors. Division additionally requires a
genuine positive numerator floor for its original divisor. Supplied result
expressions and five-entry tables retain their exact constructor equations.
-/

public section

namespace Purelib.RationalFunctions.Multivariate.RationalFunction.Reciprocal.CoefficientBounds

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Data renaming Vector → VectorData

/-- The actual constant expression has unit denominator and zero coordinate partials. -/
@[expose] def constantData (value : Rational) : VectorData Rational 5 :=
  .cons 1 (.cons 1 (.cons (value ^ 2) (.cons 0 (.cons 0 .nil))))

/-- A polynomial adoption retains unit denominator and the two genuine polynomial square budgets. -/
@[expose] def polynomialData (valueBound partialBound : Rational) : VectorData Rational 5 :=
  .cons 1 (.cons 1 (.cons valueBound (.cons partialBound (.cons 0 .nil))))

/-- Multiply the two original squared-bound tables using the finite coefficient product rule. -/
@[expose] def mulData (first last : VectorData Rational 5) : VectorData Rational 5 :=
  .cons (first.get 0 * last.get 0)
    (.cons (first.get 1 * last.get 1)
      (.cons (first.get 2 * last.get 2)
        (.cons (2 * (first.get 3 * last.get 2 + first.get 2 * last.get 3))
          (.cons (2 * (first.get 4 * last.get 1 + first.get 1 * last.get 4)) .nil))))

/-- Add the original quotient bounds using their actual cross-multiplied coefficient tables. -/
@[expose] def addData (first last : VectorData Rational 5) : VectorData Rational 5 :=
  .cons (first.get 0 * last.get 0)
    (.cons (first.get 1 * last.get 1)
      (.cons (2 * (first.get 2 * last.get 1 + last.get 2 * first.get 1))
        (.cons (2 * (2 * (first.get 3 * last.get 1 + first.get 2 * last.get 4) +
          2 * (last.get 3 * first.get 1 + last.get 2 * first.get 4)))
          (.cons (2 * (first.get 4 * last.get 1 + first.get 1 * last.get 4)) .nil))))

/-- Reciprocal bounds exchange the retained numerator/denominator budgets and use the genuine numerator floor. -/
@[expose] def invData (original : VectorData Rational 5) (lower : Rational) : VectorData Rational 5 :=
  .cons lower (.cons (original.get 2) (.cons (original.get 1)
    (.cons (original.get 4) (.cons (original.get 3) .nil))))

/-- Division combines the same original product bounds with the supplied genuine divisor numerator floor. -/
@[expose] def divData (first last : VectorData Rational 5) (lower : Rational) : VectorData Rational 5 :=
  mulData first (invData last lower)

/-- Two genuine nonnegative rational readings have a nonnegative sum. -/
private theorem sum_nonnegative {first last : Rational} (a : 0 ≤ first) (b : 0 ≤ last) :
    0 ≤ first + last := by
  calc
    0 = 0 + 0 := by decide
    _ ≤ _ := Arithmetic.add_le_add_direct a b

/-- The square of an actual product is bounded by the product of its two true square budgets. -/
private theorem product_square {first last firstBound lastBound : Rational}
    (a : first ^ 2 ≤ firstBound) (b : last ^ 2 ≤ lastBound) :
    (first * last) ^ 2 ≤ firstBound * lastBound := by
  calc
    _ = first ^ 2 * last ^ 2 := by ring1
    _ ≤ _ := Arithmetic.mul_le_mul_direct a b (Arithmetic.sq_nonneg_direct _)
      ((Arithmetic.sq_nonneg_direct _).trans a)

/-- Two actual square budgets pay the square of their sum. -/
private theorem sum_square {first last firstBound lastBound : Rational}
    (a : first ^ 2 ≤ firstBound) (b : last ^ 2 ≤ lastBound) :
    (first + last) ^ 2 ≤ 2 * (firstBound + lastBound) :=
  (Bounds.Square.add_sq_le_two first last).trans
    (Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.add_le_add_direct a b) (by decide))

/-- True coefficient and partial bounds pay the actual coordinate product-rule reading. -/
private theorem product_partial {first last firstPartial lastPartial firstBound lastBound
    firstPartialBound lastPartialBound : Rational}
    (a : first ^ 2 ≤ firstBound) (b : last ^ 2 ≤ lastBound)
    (da : firstPartial ^ 2 ≤ firstPartialBound) (db : lastPartial ^ 2 ≤ lastPartialBound) :
    (firstPartial * last + first * lastPartial) ^ 2 ≤
      2 * (firstPartialBound * lastBound + firstBound * lastPartialBound) :=
  sum_square (product_square da b) (product_square a db)

variable {box : Box} {direction : Fin 2}

/-- A supplied original constant and its retained table satisfy the genuine whole-box five-entry contract. -/
theorem constant (value : Rational) (output : RationalFunction 2)
    (output_eq : output = RationalFunction.constant value) (data : VectorData Rational 5)
    (data_eq : data = constantData value) : CoefficientBounds box output direction data := by
  cases output_eq
  cases data_eq
  refine ⟨(by change (0 : Rational) < 1; decide),
    (by change (1 : Rational) ≤ 1; decide), Arithmetic.sq_nonneg_direct _,
    (by change (0 : Rational) ≤ 0; decide), (by change (0 : Rational) ≤ 0; decide), ?_⟩
  intro point inside
  change (1 : Rational) ≤ (Sparse.constant 1).eval _ ^ 2 ∧
    (Sparse.constant 1).eval _ ^ 2 ≤ 1 ∧ (Sparse.constant value).eval _ ^ 2 ≤ value ^ 2 ∧
    ((Sparse.constant value).derivative direction).eval _ ^ 2 ≤ 0 ∧
    ((Sparse.constant 1).derivative direction).eval _ ^ 2 ≤ 0
  rewrite [Sparse.eval_constant, Sparse.eval_constant, Sparse.eval_partial_constant, Sparse.eval_partial_constant]
  exact ⟨by decide, by decide, Basic.le_refl _, by decide, by decide⟩

/-- Genuine whole-box bounds on a supplied polynomial and its actual coordinate partial bound its adoption. -/
theorem ofPolynomial (polynomial : Sparse Rational 2) (valueBound partialBound : Rational)
    (valueNonnegative : 0 ≤ valueBound) (partialNonnegative : 0 ≤ partialBound)
    (value : ∀ point : Canonical, box.Contains point →
      polynomial.eval (fun component => if component.val = 0 then point.re else point.im) ^ 2 ≤ valueBound)
    (partialBounds : ∀ point : Canonical, box.Contains point →
      (polynomial.derivative direction).eval
        (fun component => if component.val = 0 then point.re else point.im) ^ 2 ≤ partialBound)
    (output : RationalFunction 2) (output_eq : output = RationalFunction.ofPolynomial polynomial)
    (data : VectorData Rational 5) (data_eq : data = polynomialData valueBound partialBound) :
    CoefficientBounds box output direction data := by
  cases output_eq
  cases data_eq
  refine ⟨(by change (0 : Rational) < 1; decide), (by change (1 : Rational) ≤ 1; decide),
    valueNonnegative, partialNonnegative, (by change (0 : Rational) ≤ 0; decide), ?_⟩
  intro point inside
  refine ⟨?_, ?_, value point inside, partialBounds point inside, ?_⟩
  · change (1 : Rational) ≤ (Sparse.constant 1).eval _ ^ 2
    rewrite [Sparse.eval_constant]
    decide
  · change (Sparse.constant 1).eval _ ^ 2 ≤ (1 : Rational)
    rewrite [Sparse.eval_constant]
    decide
  · change ((Sparse.constant 1).derivative direction).eval _ ^ 2 ≤ (0 : Rational)
    rewrite [Sparse.eval_partial_constant]
    decide

/-- A supplied literal unit denominator transports genuine value/partial bounds to the same raw coefficient table. -/
theorem of_unit_denominator (input : RationalFunction 2)
    (unit : input.denominator = Sparse.constant 1) (valueBound partialBound : Rational)
    (valueNonnegative : 0 ≤ valueBound) (partialNonnegative : 0 ≤ partialBound)
    (valueBounds : ∀ point : Canonical, box.Contains point →
      input.eval (fun component => if component.val = 0 then point.re else point.im) ^ 2 ≤ valueBound)
    (partialBounds : ∀ point : Canonical, box.Contains point →
      (input.derivative direction).eval
        (fun component => if component.val = 0 then point.re else point.im) ^ 2 ≤ partialBound)
    (data : VectorData Rational 5) (data_eq : data = polynomialData valueBound partialBound) :
    CoefficientBounds box input direction data := by
  have original := RationalFunction.ofPolynomial_eq input unit
  apply ofPolynomial input.numerator valueBound partialBound valueNonnegative partialNonnegative
    (output_eq := original.symm) (data_eq := data_eq)
  · intro point inside
    have actual := RationalFunction.eval_ofPolynomial
      (fun component : Fin 2 => if component.val = 0 then point.re else point.im) input.numerator
    rewrite [original] at actual
    exact (congrArg (fun value : Rational => value ^ 2) actual.symm).trans_le (valueBounds point inside)
  · intro point inside
    have actual := RationalFunction.derivative_eval_ofPolynomial direction
      (fun component : Fin 2 => if component.val = 0 then point.re else point.im) input.numerator
    rewrite [original] at actual
    exact (congrArg (fun value : Rational => value ^ 2) actual.symm).trans_le (partialBounds point inside)

/-- Genuine coefficient bounds propagate through the same original quotient product and retained result table. -/
theorem mul {first last : RationalFunction 2} {firstData lastData : VectorData Rational 5}
    (a : CoefficientBounds box first direction firstData)
    (b : CoefficientBounds box last direction lastData)
    (output : RationalFunction 2) (output_eq : output = RationalFunction.mul first last)
    (data : VectorData Rational 5) (data_eq : data = mulData firstData lastData) :
    CoefficientBounds box output direction data := by
  cases output_eq
  cases data_eq
  have firstUpper := a.1.le.trans a.2.1
  have lastUpper := b.1.le.trans b.2.1
  refine ⟨Arithmetic.mul_pos_direct a.1 b.1,
    Arithmetic.mul_le_mul_direct a.2.1 b.2.1 b.1.le firstUpper,
    Arithmetic.mul_nonneg_direct a.2.2.1 b.2.2.1, ?_, ?_, ?_⟩
  · exact Arithmetic.mul_nonneg_direct (by decide)
      (sum_nonnegative (Arithmetic.mul_nonneg_direct a.2.2.2.1 b.2.2.1)
        (Arithmetic.mul_nonneg_direct a.2.2.1 b.2.2.2.1))
  · exact Arithmetic.mul_nonneg_direct (by decide)
      (sum_nonnegative (Arithmetic.mul_nonneg_direct a.2.2.2.2.1 lastUpper)
        (Arithmetic.mul_nonneg_direct firstUpper b.2.2.2.2.1))
  · intro point inside
    have x := a.2.2.2.2.2 point inside
    have y := b.2.2.2.2.2 point inside
    change firstData.get 0 * lastData.get 0 ≤
      (Sparse.mul first.denominator last.denominator).eval _ ^ 2 ∧
      (Sparse.mul first.denominator last.denominator).eval _ ^ 2 ≤ firstData.get 1 * lastData.get 1 ∧
      (Sparse.mul first.numerator last.numerator).eval _ ^ 2 ≤ firstData.get 2 * lastData.get 2 ∧
      ((Sparse.mul first.numerator last.numerator).derivative direction).eval _ ^ 2 ≤ _ ∧
      ((Sparse.mul first.denominator last.denominator).derivative direction).eval _ ^ 2 ≤ _
    rewrite [Sparse.eval_mul, Sparse.eval_mul, Sparse.eval_partial_mul, Sparse.eval_partial_mul]
    refine ⟨?_, product_square x.2.1 y.2.1, product_square x.2.2.1 y.2.2.1,
      product_partial x.2.2.1 y.2.2.1 x.2.2.2.1 y.2.2.2.1,
      product_partial x.2.1 y.2.1 x.2.2.2.2 y.2.2.2.2⟩
    calc
      _ ≤ first.denominator.eval _ ^ 2 * last.denominator.eval _ ^ 2 :=
        Arithmetic.mul_le_mul_direct x.1 y.1 b.1.le (Arithmetic.sq_nonneg_direct _)
      _ = _ := by ring1

/-- Whole-box bounds propagate through the original cross-multiplied sum, including all four partial terms. -/
theorem add {first last : RationalFunction 2} {firstData lastData : VectorData Rational 5}
    (a : CoefficientBounds box first direction firstData)
    (b : CoefficientBounds box last direction lastData)
    (output : RationalFunction 2) (output_eq : output = RationalFunction.add first last)
    (data : VectorData Rational 5) (data_eq : data = addData firstData lastData) :
    CoefficientBounds box output direction data := by
  cases output_eq
  cases data_eq
  have firstUpper := a.1.le.trans a.2.1
  have lastUpper := b.1.le.trans b.2.1
  have two : (0 : Rational) ≤ 2 := by decide
  have n1 := Arithmetic.mul_nonneg_direct a.2.2.1 lastUpper
  have n2 := Arithmetic.mul_nonneg_direct b.2.2.1 firstUpper
  have dn1 := Arithmetic.mul_nonneg_direct two
    (sum_nonnegative (Arithmetic.mul_nonneg_direct a.2.2.2.1 lastUpper)
      (Arithmetic.mul_nonneg_direct a.2.2.1 b.2.2.2.2.1))
  have dn2 := Arithmetic.mul_nonneg_direct two
    (sum_nonnegative (Arithmetic.mul_nonneg_direct b.2.2.2.1 firstUpper)
      (Arithmetic.mul_nonneg_direct b.2.2.1 a.2.2.2.2.1))
  refine ⟨Arithmetic.mul_pos_direct a.1 b.1,
    Arithmetic.mul_le_mul_direct a.2.1 b.2.1 b.1.le firstUpper,
    Arithmetic.mul_nonneg_direct two (sum_nonnegative n1 n2),
    Arithmetic.mul_nonneg_direct two (sum_nonnegative dn1 dn2), ?_, ?_⟩
  · exact Arithmetic.mul_nonneg_direct two
      (sum_nonnegative (Arithmetic.mul_nonneg_direct a.2.2.2.2.1 lastUpper)
        (Arithmetic.mul_nonneg_direct firstUpper b.2.2.2.2.1))
  · intro point inside
    have x := a.2.2.2.2.2 point inside
    have y := b.2.2.2.2.2 point inside
    change firstData.get 0 * lastData.get 0 ≤
      (Sparse.mul first.denominator last.denominator).eval _ ^ 2 ∧
      (Sparse.mul first.denominator last.denominator).eval _ ^ 2 ≤ _ ∧
      (Sparse.add (Sparse.mul first.numerator last.denominator)
        (Sparse.mul last.numerator first.denominator)).eval _ ^ 2 ≤ _ ∧
      ((Sparse.add (Sparse.mul first.numerator last.denominator)
        (Sparse.mul last.numerator first.denominator)).derivative direction).eval _ ^ 2 ≤ _ ∧
      ((Sparse.mul first.denominator last.denominator).derivative direction).eval _ ^ 2 ≤ _
    rewrite [Sparse.eval_mul, Sparse.eval_add, Sparse.eval_mul, Sparse.eval_mul,
      Sparse.eval_partial_add, Sparse.eval_partial_mul, Sparse.eval_partial_mul, Sparse.eval_partial_mul]
    refine ⟨?_, product_square x.2.1 y.2.1,
      sum_square (product_square x.2.2.1 y.2.1) (product_square y.2.2.1 x.2.1),
      sum_square (product_partial x.2.2.1 y.2.1 x.2.2.2.1 y.2.2.2.2)
        (product_partial y.2.2.1 x.2.1 y.2.2.2.1 x.2.2.2.2),
      product_partial x.2.1 y.2.1 x.2.2.2.2 y.2.2.2.2⟩
    calc
      _ ≤ first.denominator.eval _ ^ 2 * last.denominator.eval _ ^ 2 :=
        Arithmetic.mul_le_mul_direct x.1 y.1 b.1.le (Arithmetic.sq_nonneg_direct _)
      _ = _ := by ring1

/-- A genuine positive divisor-numerator floor gives actual reciprocal bounds on the same original box. -/
theorem inv {input : RationalFunction 2} {original : VectorData Rational 5}
    (bounds : CoefficientBounds box input direction original) (lower : Rational) (positive : 0 < lower)
    (floor : ∀ point : Canonical, box.Contains point →
      lower ≤ input.numerator.eval (fun component => if component.val = 0 then point.re else point.im) ^ 2)
    (output : RationalFunction 2) (output_eq : output = RationalFunction.inv input)
    (data : VectorData Rational 5) (data_eq : data = invData original lower) :
    CoefficientBounds box output direction data := by
  cases output_eq
  cases data_eq
  have corner : box.Contains ⟨box.xLower, box.yLower⟩ :=
    ⟨Basic.le_refl _, box.x_valid, Basic.le_refl _, box.y_valid⟩
  have lowerUpper := (floor _ corner).trans (bounds.2.2.2.2.2 _ corner).2.2.1
  refine ⟨positive, lowerUpper, bounds.1.le.trans bounds.2.1,
    bounds.2.2.2.2.1, bounds.2.2.2.1, ?_⟩
  intro point inside
  have actual := bounds.2.2.2.2.2 point inside
  exact ⟨floor point inside, actual.2.2.1, actual.2.1, actual.2.2.2.2, actual.2.2.2.1⟩

/-- Negating the same original numerator preserves its actual coefficient and partial square bounds. -/
theorem neg {input : RationalFunction 2} {data : VectorData Rational 5}
    (bounds : CoefficientBounds box input direction data)
    (output : RationalFunction 2) (output_eq : output = RationalFunction.neg input) :
    CoefficientBounds box output direction data := by
  cases output_eq
  refine ⟨bounds.1, bounds.2.1, bounds.2.2.1, bounds.2.2.2.1, bounds.2.2.2.2.1, ?_⟩
  intro point inside
  have actual := bounds.2.2.2.2.2 point inside
  refine ⟨actual.1, actual.2.1, ?_, ?_, actual.2.2.2.2⟩
  · change (Sparse.neg input.numerator).eval _ ^ 2 ≤ _
    rewrite [Sparse.eval_neg]
    exact (by ring1 : (-input.numerator.eval _) ^ 2 = input.numerator.eval _ ^ 2).trans_le actual.2.2.1
  · change ((Sparse.neg input.numerator).derivative direction).eval _ ^ 2 ≤ _
    rewrite [Sparse.eval_partial_neg]
    exact (by ring1 : (-(input.numerator.derivative direction).eval _) ^ 2 =
      (input.numerator.derivative direction).eval _ ^ 2).trans_le actual.2.2.2.1

/-- Genuine original quotient bounds and divisor-numerator floor pay the retained division expression. -/
theorem div {first last : RationalFunction 2} {firstData lastData : VectorData Rational 5}
    (a : CoefficientBounds box first direction firstData)
    (b : CoefficientBounds box last direction lastData) (lower : Rational) (positive : 0 < lower)
    (floor : ∀ point : Canonical, box.Contains point →
      lower ≤ last.numerator.eval (fun component => if component.val = 0 then point.re else point.im) ^ 2)
    (output : RationalFunction 2) (output_eq : output = RationalFunction.div first last)
    (data : VectorData Rational 5) (data_eq : data = divData firstData lastData lower) :
    CoefficientBounds box output direction data :=
  mul a (inv b lower positive floor (RationalFunction.inv last) rfl (invData lastData lower) rfl)
    output output_eq data data_eq

/-- A true quotient-square floor and original denominator floor derive the divisor numerator floor. -/
theorem numerator_square_lower {input : RationalFunction 2} {data : VectorData Rational 5}
    (bounds : CoefficientBounds box input direction data) (lower : Rational)
    (floor : ∀ point : Canonical, box.Contains point →
      lower ≤ input.eval (fun component => if component.val = 0 then point.re else point.im) ^ 2)
    (point : Canonical) (inside : box.Contains point) :
    lower * data.get 0 ≤
      input.numerator.eval (fun component => if component.val = 0 then point.re else point.im) ^ 2 := by
  have actual := bounds.2.2.2.2.2 point inside
  have defined := defined_of_square_lower input _ (data.get 0) bounds.1 actual.1
  calc
    _ ≤ input.eval _ ^ 2 * input.denominator.eval _ ^ 2 :=
      Arithmetic.mul_le_mul_direct (floor point inside) actual.1 bounds.1.le (Arithmetic.sq_nonneg_direct _)
    _ = (input.eval _ * input.denominator.eval _) ^ 2 := by ring1
    _ = _ := congrArg (fun value : Rational => value ^ 2) (input.numerator_eval _ defined).symm

end Purelib.RationalFunctions.Multivariate.RationalFunction.Reciprocal.CoefficientBounds
