module

import Purelib.Polynomial.Ascending.Rational.Integral.Order
import Purelib.Polynomial.Ascending.Rational.Basic
import Purelib.Polynomial.Ascending.Rational.Evaluation
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-!
# Genuine source bounds for finite polynomial integrals

A varying original quadratic supplies both coefficient bounds on every
subinterval of the original real unit interval. Signed constant sources and empty intervals exercise the same
endpoint integral without an assigned reading or a replacement primitive.
-/

namespace TestPurelib.Polynomial.IntegralOrder

open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Polynomial.Ascending.Rational

/-- The original varying coefficient table is one plus the square of its actual real parameter. -/
private def quadratic : Basic.CoefficientPolynomial := ⟨[1, 0, 1]⟩

/-- The same original coefficient table has its actual scalar quadratic reading. -/
private theorem quadratic_value (time : Rational) : Evaluation.scalarEval time quadratic = 1 + time ^ 2 := by
  change 1 + time * (0 + time * (1 + time * 0)) = _
  ring1

/-- The actual original quadratic stays between one and two throughout the same original unit interval. -/
private theorem quadratic_bounds (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    1 ≤ Evaluation.scalarEval time quadratic ∧ Evaluation.scalarEval time quadratic ≤ 2 := by
  rewrite [quadratic_value]
  constructor
  · exact (show (1 : Rational) = 1 + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct (Basic.le_refl 1) (Arithmetic.sq_nonneg_direct time))
  · have squared := Arithmetic.pow_le_pow_direct lower upper 2
    exact (Arithmetic.add_le_add_direct (Basic.le_refl 1) squared).trans_eq (by decide)

/-- Every admitted original subinterval inherits genuine lower and upper integral bounds from its coefficient. -/
example (first last : Rational) (lower : 0 ≤ first) (ordered : first ≤ last) (upper : last ≤ 1) :
    (last - first) * 1 ≤ (Integral.definiteIntegral quadratic ⟨first, 0⟩ ⟨last, 0⟩).re ∧
      (Integral.definiteIntegral quadratic ⟨first, 0⟩ ⟨last, 0⟩).re ≤ (last - first) * 2 :=
  Integral.definiteIntegral_bounds quadratic first last 1 2 ordered
    (fun time firstBound lastBound => quadratic_bounds time (lower.trans firstBound) (lastBound.trans upper))

/-- The same actual varying source has a nonnegative original real endpoint integral. -/
example (first last : Rational) (lower : 0 ≤ first) (ordered : first ≤ last) (upper : last ≤ 1) :
    0 ≤ (Integral.definiteIntegral quadratic ⟨first, 0⟩ ⟨last, 0⟩).re :=
  Integral.definiteIntegral_nonneg quadratic first last ordered
    (fun time firstBound lastBound => (by decide : (0 : Rational) ≤ 1).trans
      (quadratic_bounds time (lower.trans firstBound) (lastBound.trans upper)).1)

/-- Both bounds apply to the actual negative constant source without a positivity restriction on the coefficient. -/
example (first last constant : Rational) (ordered : first ≤ last) :
    (last - first) * constant ≤
        (Integral.definiteIntegral (Basic.constant constant) ⟨first, 0⟩ ⟨last, 0⟩).re ∧
      (Integral.definiteIntegral (Basic.constant constant) ⟨first, 0⟩ ⟨last, 0⟩).re ≤ (last - first) * constant :=
  Integral.definiteIntegral_bounds (Basic.constant constant) first last constant constant ordered (by
    intro time _ _
    rewrite [Evaluation.scalarEval_constant]
    exact ⟨Basic.le_refl _, Basic.le_refl _⟩)

/-- A zero-length original interval has both order bounds for every supplied original coefficient table. -/
example (polynomial : Basic.CoefficientPolynomial) (point lower upper : Rational)
    (bounded : lower ≤ Evaluation.scalarEval point polynomial ∧ Evaluation.scalarEval point polynomial ≤ upper) :
    (point - point) * lower ≤ (Integral.definiteIntegral polynomial ⟨point, 0⟩ ⟨point, 0⟩).re ∧
      (Integral.definiteIntegral polynomial ⟨point, 0⟩ ⟨point, 0⟩).re ≤ (point - point) * upper :=
  Integral.definiteIntegral_bounds polynomial point point lower upper (Basic.le_refl _) (by
    intro time firstBound lastBound
    have same := Basic.le_antisymm time point lastBound firstBound
    cases same
    exact bounded)

/-- The same original real-axis endpoint integral has zero imaginary part without an interval-order premise. -/
example (polynomial : Basic.CoefficientPolynomial) (first last : Rational) :
    (Integral.definiteIntegral polynomial ⟨first, 0⟩ ⟨last, 0⟩).im = 0 :=
  Integral.definiteIntegral_im polynomial first last

end TestPurelib.Polynomial.IntegralOrder
