module

import Purelib.Geometry.Plane.RationalForm.Line
import Purelib.Data.Vector.Basic
import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-!
# Original rational form coefficients on coordinate segments

The same retained form has coefficients `1/(2+x)` and `1/(3+y)`.
An increasing vertical segment, a descending horizontal segment and a
stationary segment adopt their actual restrictions, parameter maps and
supplied curve derivatives. Both original form domains hold throughout
each closed unit cell, and the derived rational pullbacks read the genuine
physical contractions.
-/

namespace TestPurelib.Geometry.RationalFormLines

open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Geometry.Plane
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Polynomial.Ascending.Rational
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.RationalFunctions.Curve.Canonical

/-- Retain both actual rational coefficient tables once in their original coordinate order. -/
private def forms := vectorOfFn fun direction : Fin 2 =>
  if direction.val = 0 then
    (⟨Sparse.constant 1, Sparse.add (Sparse.constant 2) (Sparse.atom 0)⟩ : RationalFunction 2)
  else ⟨Sparse.constant 1, Sparse.add (Sparse.constant 3) (Sparse.atom 1)⟩

/-- Nonnegative actual coordinates certify both original coefficient denominators. -/
private theorem forms_defined (point : Point Rational) (first : 0 ≤ point.x) (second : 0 ≤ point.y) :
    ∀ direction, (forms.get direction).Defined point.environment := by
  intro direction
  have positions : direction = 0 ∨ direction = 1 := (by decide : ∀ index : Fin 2, index = 0 ∨ index = 1) direction
  rcases positions with rfl | rfl
  · rewrite [forms, vectorOfFn_apply]
    change (Sparse.add (Sparse.constant 2) (Sparse.atom 0)).eval point.environment ≠ 0
    rewrite [Sparse.eval_add, Sparse.eval_constant, Sparse.eval_atom, Point.environment_zero]
    exact (Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide : (0 : Rational) < 2) first).ne'
  · rewrite [forms, vectorOfFn_apply]
    change (Sparse.add (Sparse.constant 3) (Sparse.atom 1)).eval point.environment ≠ 0
    rewrite [Sparse.eval_add, Sparse.eval_constant, Sparse.eval_atom, Point.environment_one]
    exact (Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide : (0 : Rational) < 3) second).ne'

/-- Retain the original first-component restriction at the actual horizontal ordinate. -/
private def horizontalRestriction := (forms.get 0).horizontal 1

/-- Retain the original second-component restriction at the actual vertical abscissa. -/
private def verticalRestriction := (forms.get 1).vertical 1

/-- The descending segment keeps its genuine original quotient derivative. -/
private def horizontal := Prepared.ofCurve (Line.segment (⟨2, 1⟩ : Canonical) ⟨0, 1⟩) 0 1

/-- The increasing vertical segment keeps its distinct original quotient derivative. -/
private def vertical := Prepared.ofCurve (Line.segment (⟨1, 0⟩ : Canonical) ⟨1, 3⟩) 0 1

/-- The stationary segment retains its genuine zero quotient tangent. -/
private def stationary := Prepared.ofCurve (Line.segment (⟨0, 1⟩ : Canonical) ⟨0, 1⟩) 0 1

/-- Cache the actual decreasing affine parameter with its signed endpoint width. -/
private def horizontalParameter := RationalPolynomial.ofPolynomial (Basic.linear 2 (0 - 2))

/-- Cache the actual increasing affine parameter with its original endpoint width. -/
private def verticalParameter := RationalPolynomial.ofPolynomial (Basic.linear 0 (3 - 0))

/-- Cache the actual constant affine parameter without imposing a nonzero width. -/
private def stationaryParameter := RationalPolynomial.ofPolynomial (Basic.linear 0 (0 - 0))

/-- Compute the descending coefficient once from the same original restriction and map. -/
private def horizontalCoefficient := horizontalRestriction.pullback horizontalParameter

/-- Compute the increasing coefficient once from its distinct original restriction and map. -/
private def verticalCoefficient := verticalRestriction.pullback verticalParameter

/-- Reuse the original horizontal restriction for the stationary coefficient. -/
private def stationaryCoefficient := horizontalRestriction.pullback stationaryParameter

/-- The descending actual segment retains both whole-cell form denominator witnesses. -/
private theorem horizontal_defined (time : Rational) (upper : time ≤ 1) :
    ∀ direction, (forms.get direction).Defined (horizontal.chartPoint time).environment := by
  rewrite [RationalForm.Line.horizontal_point]
  apply forms_defined
  · change 0 ≤ 2 + (0 - 2) * time
    have bound := Arithmetic.mul_le_mul_of_nonneg_left_direct upper (by decide : (0 : Rational) ≤ 2)
    rewrite [show (2 : Rational) * 1 = 2 by ring1] at bound
    have nonnegative := Arithmetic.sub_nonneg_direct bound
    exact (show (0 : Rational) ≤ 2 - 2 * time from nonnegative).trans_eq (by ring1)
  · change (0 : Rational) ≤ 1
    decide

/-- The increasing actual vertical segment retains both whole-cell form domains. -/
private theorem vertical_defined (time : Rational) (lower : 0 ≤ time) :
    ∀ direction, (forms.get direction).Defined (vertical.chartPoint time).environment := by
  rewrite [RationalForm.Line.vertical_point]
  apply forms_defined (first := by change (0 : Rational) ≤ 1; decide)
  change 0 ≤ 0 + (3 - 0) * time
  exact (Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 3) lower).trans_eq (by ring1)

/-- The descending rational coefficient reads its genuine physical contraction at every closed-cell point. -/
example (time : Rational) (_lower : 0 ≤ time) (upper : time ≤ 1) :
    horizontalCoefficient.Defined ⟨time, 0⟩ ∧
      horizontalCoefficient.eval ⟨time, 0⟩ =
        (⟨RationalForm.value forms (horizontal.chartPoint time) (horizontal.chartTangent time), 0⟩ : Canonical) :=
  ⟨RationalForm.Line.horizontal_defined forms 2 0 1 horizontalRestriction horizontalParameter rfl rfl
      horizontal time (horizontal_defined time upper),
    RationalForm.Line.horizontal_value forms 2 0 1 horizontalRestriction horizontalParameter rfl rfl
      horizontal time (horizontal_defined time upper)⟩

/-- The increasing rational coefficient reads the same actual vertical derivative and original form bank. -/
example (time : Rational) (lower : 0 ≤ time) (_upper : time ≤ 1) :
    verticalCoefficient.Defined ⟨time, 0⟩ ∧
      verticalCoefficient.eval ⟨time, 0⟩ =
        (⟨RationalForm.value forms (vertical.chartPoint time) (vertical.chartTangent time), 0⟩ : Canonical) :=
  ⟨RationalForm.Line.vertical_defined forms 0 3 1 verticalRestriction verticalParameter rfl rfl
      vertical time (vertical_defined time lower),
    RationalForm.Line.vertical_value forms 0 3 1 verticalRestriction verticalParameter rfl rfl
      vertical time (vertical_defined time lower)⟩

/-- A stationary segment has a genuinely zero coefficient while retaining both original form domains. -/
example (time : Rational) : stationaryCoefficient.Defined ⟨time, 0⟩ ∧
    stationaryCoefficient.eval ⟨time, 0⟩ = 0 := by
  have defined : ∀ direction, (forms.get direction).Defined (stationary.chartPoint time).environment := by
    rewrite [RationalForm.Line.horizontal_point]
    apply forms_defined
    · change (0 : Rational) ≤ 0 + (0 - 0) * time
      rewrite [show (0 : Rational) + (0 - 0) * time = 0 by ring1]
      exact Purelib.Data.Rat.Fraction.Order.Basic.le_refl 0
    · change (0 : Rational) ≤ 1
      decide
  constructor
  · exact RationalForm.Line.horizontal_defined forms 0 0 1 horizontalRestriction stationaryParameter
      rfl rfl stationary time defined
  · change (horizontalRestriction.pullback stationaryParameter).eval ⟨time, 0⟩ = 0
    rewrite [RationalForm.Line.horizontal_value forms 0 0 1 horizontalRestriction stationaryParameter
      rfl rfl stationary time defined, RationalForm.Line.horizontal_tangent]
    apply Gaussian.Basic.ext
    · dsimp only [RationalForm.value]
      rewrite [Gaussian.Basic.zero_re]
      ring1
    · exact Gaussian.Basic.zero_im.symm

end TestPurelib.Geometry.RationalFormLines
