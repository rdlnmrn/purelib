module

public import Purelib.Polynomial.Dense.Rational.CauchyIndex.Reduced
public import Purelib.Data.Rat.Interval.Basic
public import Purelib.Polynomial.Dense.Derivative
public import Purelib.Polynomial.Dense.Rational.Basic
import Purelib.Data.Rat.Fraction.Field
meta import Purelib.Elab.ConstructiveInjectivity

/-! Finite polynomial sign queries using doubled reduced Cauchy indices. -/

public section

namespace Purelib.Polynomial.Dense.Rational.CauchyIndex

open Purelib.Data.Rat (Interval)
open Purelib.Data.Rat.Fraction
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)
open Reduced (reducedCauchyIndex2)

/-- The original weighted numerator of the signed query. -/
@[expose] def signQueryNumerator (defining queried : CoordinatePolynomial) : CoordinatePolynomial :=
  Dense.Derivative.derivative defining * queried

/-- The unit weight gives the ordinary derivative numerator at every coordinate. -/
theorem derivative_eval_eq_unit_query (defining : CoordinatePolynomial) (x : Rational) :
    (Dense.Derivative.derivative defining).eval x =
      (Dense.Derivative.derivative defining).eval x * (Dense.Basic.DensePolynomial.constant 1).eval x := by
  rw [Dense.Basic.DensePolynomial.eval_constant, Field.mul_one_direct]

/-- The doubled Sturm–Tarski query for a polynomial on the original rational cut. -/
@[expose] def signQuery2 (defining queried : CoordinatePolynomial) (cut : Interval.Bounds) : Int :=
  reducedCauchyIndex2 (signQueryNumerator defining queried) defining cut.lower cut.upper

set_option genInjectivity false in
/-- The signed contribution at a cut selecting one distinct root. -/
inductive RootSign where
  /-- The query gives a negative contribution. -/
  | negative
  /-- The queried factor has zero contribution. -/
  | zero
  /-- The query gives a positive contribution. -/
  | positive
  deriving DecidableEq

constructive_injectivity RootSign

namespace RootSign

/-- The corresponding contribution to the doubled index. -/
@[expose] def doubled : RootSign → Int
  | .negative => -2
  | .zero => 0
  | .positive => 2

/-- The doubled contribution determines its sign uniquely. -/
theorem doubled_injective {first second : RootSign} (same : first.doubled = second.doubled) :
    first = second := by
  cases first <;> cases second <;> first | rfl | exact False.elim (by cases same)

/-- A certificate is attached to the original defining polynomial, queried polynomial,
and isolating cut. It retains the exact doubled root count and sign query. -/
def Certificate (defining queried : CoordinatePolynomial) (cut : Interval.Bounds)
    (sign : RootSign) : Prop :=
  reducedCauchyIndex2 (Dense.Derivative.derivative defining) defining cut.lower cut.upper = 2 ∧
    defining.eval cut.lower ≠ 0 ∧ defining.eval cut.upper ≠ 0 ∧
    signQuery2 defining queried cut = sign.doubled

namespace Certificate

/-- Construct the singleton certificate from its count, clear endpoints, and exact signed index. -/
theorem of_query {defining queried : CoordinatePolynomial} {cut : Interval.Bounds}
    {sign : RootSign}
    (isolates : reducedCauchyIndex2 (Dense.Derivative.derivative defining) defining cut.lower cut.upper = 2)
    (lowerClear : defining.eval cut.lower ≠ 0) (upperClear : defining.eval cut.upper ≠ 0)
    (query : signQuery2 defining queried cut = sign.doubled) :
    Certificate defining queried cut sign :=
  ⟨isolates, lowerClear, upperClear, query⟩

/-- Read the doubled count of the original unweighted chain. -/
theorem isolates {defining queried : CoordinatePolynomial} {cut : Interval.Bounds}
    {sign : RootSign} (certificate : Certificate defining queried cut sign) :
    reducedCauchyIndex2 (Dense.Derivative.derivative defining) defining cut.lower cut.upper = 2 :=
  certificate.1

/-- Read lower endpoint clearance of the defining polynomial. -/
theorem lowerClear {defining queried : CoordinatePolynomial} {cut : Interval.Bounds}
    {sign : RootSign} (certificate : Certificate defining queried cut sign) :
    defining.eval cut.lower ≠ 0 :=
  certificate.2.1

/-- Read upper endpoint clearance of the defining polynomial. -/
theorem upperClear {defining queried : CoordinatePolynomial} {cut : Interval.Bounds}
    {sign : RootSign} (certificate : Certificate defining queried cut sign) :
    defining.eval cut.upper ≠ 0 :=
  certificate.2.2.1

/-- Read the exact doubled signed index on the original cut. -/
theorem query_eq {defining queried : CoordinatePolynomial} {cut : Interval.Bounds}
    {sign : RootSign} (certificate : Certificate defining queried cut sign) :
    signQuery2 defining queried cut = sign.doubled :=
  certificate.2.2.2

/-- No other singleton sign can give the same retained query. -/
theorem unique {defining queried : CoordinatePolynomial} {cut : Interval.Bounds}
    {first second : RootSign} (left : Certificate defining queried cut first)
    (right : Certificate defining queried cut second) : first = second :=
  doubled_injective (left.2.2.2.symm.trans right.2.2.2)

end Certificate

/-- Read the signed contribution when the singleton count and exact query are certified.
An inconclusive result retains the computed index and its failure to be a singleton contribution. -/
def read (defining queried : CoordinatePolynomial) (cut : Interval.Bounds)
    (isolates : reducedCauchyIndex2 (Dense.Derivative.derivative defining) defining cut.lower cut.upper = 2)
    (lowerClear : defining.eval cut.lower ≠ 0) (upperClear : defining.eval cut.upper ≠ 0) :
    Except {index : Int // signQuery2 defining queried cut = index ∧ ∀ sign : RootSign, index ≠ sign.doubled}
      {sign : RootSign // Certificate defining queried cut sign} :=
  let index := signQuery2 defining queried cut
  if negative : index = -2 then .ok ⟨.negative, isolates, lowerClear, upperClear, negative⟩
  else if zero : index = 0 then .ok ⟨.zero, isolates, lowerClear, upperClear, zero⟩
  else if positive : index = 2 then .ok ⟨.positive, isolates, lowerClear, upperClear, positive⟩
  else .error ⟨index, rfl, fun
    | .negative => negative
    | .zero => zero
    | .positive => positive⟩

end RootSign

end Purelib.Polynomial.Dense.Rational.CauchyIndex

end
