module

public import Purelib.RationalFunctions.Multivariate.Reciprocal.Bounds
public import Purelib.Geometry.Rational.Box.Refinement
import Purelib.Geometry.Rational.Box.Basic
public import Purelib.Data.Vector.Basic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Cast
import Purelib.Tactic.Ring

/-!
# Uniform reciprocal models on an original rational box

The five retained scalar bounds are lower and upper denominator squares,
numerator square, numerator partial square and denominator partial square.
They concern every actual point of the original box. Exact model readbacks
adopt original coefficient caches; no model or integration owner is copied.
-/

public section

namespace Purelib.RationalFunctions.Multivariate.RationalFunction.Reciprocal

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Geometry.Rational (Box)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Rat.Geometric.QuarterRadius

/-- Genuine uniform squared bounds on the same original coefficient and its selected coordinate partial.

The ordered five-entry bank contains L, U, N, Ni and Di. Its lower floor
is strictly positive, and all numerator bounds are nonnegative. The final
condition quantifies over the entire original box, not sampled points.
-/
abbrev CoefficientBounds (box : Box) (input : RationalFunction 2) (direction : Fin 2)
    (data : VectorData Rational 5) : Prop :=
  0 < data.get 0 ∧ data.get 0 ≤ data.get 1 ∧ 0 ≤ data.get 2 ∧
    0 ≤ data.get 3 ∧ 0 ≤ data.get 4 ∧
      ∀ point : Canonical, box.Contains point →
        data.get 0 ≤ input.denominator.eval
          (fun component => if component.val = 0 then point.re else point.im) ^ 2 ∧
        input.denominator.eval (fun component => if component.val = 0 then point.re else point.im) ^ 2 ≤ data.get 1 ∧
        input.numerator.eval (fun component => if component.val = 0 then point.re else point.im) ^ 2 ≤ data.get 2 ∧
        (input.numerator.derivative direction).eval
          (fun component => if component.val = 0 then point.re else point.im) ^ 2 ≤ data.get 3 ∧
        (input.denominator.derivative direction).eval
          (fun component => if component.val = 0 then point.re else point.im) ^ 2 ≤ data.get 4

/-- Restrict the same actual coefficient and five numerical bounds to a genuinely contained physical box.

The original raw numerator, denominator and partial tables stay unchanged.
Only the supplied actual box containment is used; no new bound, model,
source stage or program is constructed.
-/
theorem CoefficientBounds.refines {outer inner : Box} {input : RationalFunction 2} {direction : Fin 2}
    {data : VectorData Rational 5} (bounds : CoefficientBounds outer input direction data)
    (within : inner.Refines outer) : CoefficientBounds inner input direction data :=
  ⟨bounds.1, bounds.2.1, bounds.2.2.1, bounds.2.2.2.1, bounds.2.2.2.2.1,
    fun point inside => bounds.2.2.2.2.2 point (within.contains inside)⟩

/-- Read the genuine value-residual scale from the same original five-entry bound bank. -/
@[expose] def valueScale (data : VectorData Rational 5) : Rational := data.get 2 / data.get 0

/-- Read the genuine partial-residual scale from the same original bound bank and finite contraction block.

The original natural block is embedded as its exact canonical integer
fraction, so large contraction budgets keep their binary representation.
-/
@[expose] def partialScale (data : VectorData Rational 5) : Rational :=
  let block := Geometric.Contraction.block (data.get 0) (data.get 1)
  let factor := Fraction.Cast.fromInt (Int.ofNat block)
  2 * (2 * (data.get 3 * data.get 1 + data.get 2 * data.get 4) / data.get 0 ^ 2 +
    (data.get 2 / data.get 0) * (9 * factor ^ 2) * (4 * data.get 4 / data.get 1))

/-- The direct embedding preserves the exact original natural-cast formula for the partial scale. -/
theorem partialScale_eq_original (data : VectorData Rational 5) :
    partialScale data = 2 * (2 * (data.get 3 * data.get 1 + data.get 2 * data.get 4) / data.get 0 ^ 2 +
    (data.get 2 / data.get 0) * (9 * (Geometric.Contraction.block (data.get 0) (data.get 1) : Rational) ^ 2) *
      (4 * data.get 4 / data.get 1)) := by
  dsimp only [partialScale]
  have embedding (value : Nat) : Fraction.Cast.fromInt (Int.ofNat value) = (value : Rational) :=
    (Fraction.Cast.natCast_eq_fromInt value).symm
  rw [embedding]

/-- Actual nonnegative numerator data and the positive denominator floor give a nonnegative value scale. -/
theorem valueScale_nonnegative {box : Box} {input : RationalFunction 2} {direction : Fin 2}
    {data : VectorData Rational 5} (bounds : CoefficientBounds box input direction data) :
    0 ≤ valueScale data := Field.div_nonneg_direct bounds.2.2.1 bounds.1.le

/-- Actual original bound data give a nonnegative derived partial scale. -/
theorem partialScale_nonnegative {box : Box} {input : RationalFunction 2} {direction : Fin 2}
    {data : VectorData Rational 5} (bounds : CoefficientBounds box input direction data) :
    0 ≤ partialScale data := by
  rw [partialScale_eq_original]
  have upperPositive := bounds.1.trans_le bounds.2.1
  have first := Field.div_nonneg_direct
    (Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 2)
      (Arithmetic.add_le_add_direct
        (Arithmetic.mul_nonneg_direct bounds.2.2.2.1 upperPositive.le)
        (Arithmetic.mul_nonneg_direct bounds.2.2.1 bounds.2.2.2.2.1)))
    (Arithmetic.sq_nonneg_direct (data.get 0))
  have second := Arithmetic.mul_nonneg_direct
    (Arithmetic.mul_nonneg_direct (valueScale_nonnegative bounds)
      (Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 9)
        (Arithmetic.sq_nonneg_direct (Geometric.Contraction.block (data.get 0) (data.get 1) : Rational))))
    (Field.div_nonneg_direct (Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 4)
      bounds.2.2.2.2.1) upperPositive.le)
  dsimp only [valueScale] at second
  exact Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 2)
    ((Arithmetic.add_le_add_direct first second).trans_eq (by ring1))

/-- Each supplied polynomial adopts the original retained coefficient caches at its exact finite schedule. -/
abbrev ModelReadback (input : RationalFunction 2) (data : VectorData Rational 5)
    (retainedParameter : Sparse Rational 2) (parameter_eq : retainedParameter = parameter input (data.get 1))
    (retainedNumerator : Sparse Rational 2) (numerator_eq : retainedNumerator = scaledNumerator input (data.get 1))
    (tables : Nat → Sparse Rational 2) : Prop :=
  ∀ stage, tables stage = model input (data.get 1) retainedParameter parameter_eq retainedNumerator numerator_eq
    (Geometric.Contraction.block (data.get 0) (data.get 1) * (2 * stage + 2))

variable {box : Box} {input : RationalFunction 2} {direction : Fin 2} {data : VectorData Rational 5}
variable {retainedParameter retainedNumerator : Sparse Rational 2}
variable {parameter_eq : retainedParameter = parameter input (data.get 1)}
variable {numerator_eq : retainedNumerator = scaledNumerator input (data.get 1)}
variable {tables : Nat → Sparse Rational 2}

/-- The same actual uniform bounds pay each original retained value model at every original box point. -/
theorem box_value_error_le (bounds : CoefficientBounds box input direction data)
    (original : ModelReadback input data retainedParameter parameter_eq retainedNumerator numerator_eq tables)
    (stage : Nat) (point : Canonical) (inside : box.Contains point) :
    (input.eval (fun component => if component.val = 0 then point.re else point.im) -
      (tables stage).eval (fun component => if component.val = 0 then point.re else point.im)) ^ 2 ≤
        quarterRadius (valueScale data) stage := by
  have actual := bounds.2.2.2.2.2 point inside
  rewrite [original stage]
  exact value_error_le parameter_eq numerator_eq _ (data.get 0) (data.get 2) bounds.1
    actual.1 actual.2.1 actual.2.2.1 stage

/-- The same uniform data pay the true retained partial against the actual differentiated original model. -/
theorem box_partial_error_le (bounds : CoefficientBounds box input direction data)
    (original : ModelReadback input data retainedParameter parameter_eq retainedNumerator numerator_eq tables)
    (retainedPartial : RationalFunction 2) (same : retainedPartial = input.derivative direction)
    (stage : Nat) (point : Canonical) (inside : box.Contains point) :
    (retainedPartial.eval (fun component => if component.val = 0 then point.re else point.im) -
      ((tables stage).derivative direction).eval
        (fun component => if component.val = 0 then point.re else point.im)) ^ 2 ≤
          quarterRadius (partialScale data) stage := by
  have actual := bounds.2.2.2.2.2 point inside
  rewrite [original stage, partialScale_eq_original]
  exact partial_error_le parameter_eq numerator_eq _ direction retainedPartial same
    (data.get 0) (data.get 2) (data.get 3) (data.get 4) bounds.1 actual.1 actual.2.1
      actual.2.2.1 actual.2.2.2.1 actual.2.2.2.2 stage

end Purelib.RationalFunctions.Multivariate.RationalFunction.Reciprocal
