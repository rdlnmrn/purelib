module

public import Purelib.Curves.Superelliptic.Differentials.Reciprocal.Primitive
import Purelib.Algebra.Ring.Normalization
import Purelib.Geometry.Rational.Affine
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Tactic.Ring

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian

/-! Retained oriented primitive start differences and their affine-side drift. -/

public section

namespace Purelib.Curves.Superelliptic.Curve.RowPolynomials

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Geometry.Rational
open Purelib.Polynomial
open Dense.Gaussian
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)

variable {degree : Nat.Positive.RootDegree} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve degree.value DegreeShape} {coefficients : GaussianVector curve.differentialDimension}

namespace MixedPrimitive

variable {rows : curve.RowPolynomials coefficients} {firstBox lastBox box : Box}
  {firstModel : InverseRootPolynomial.Model curve.polynomial firstBox degree}
  {lastModel : InverseRootPolynomial.Model curve.polynomial lastBox degree}
  {firstInverse lastInverse : Canonical}
  {firstInverse_eq : firstInverse = InverseRootPolynomial.Power.inverse degree}
  {lastInverse_eq : lastInverse = InverseRootPolynomial.Power.inverse degree} {firstStage lastStage : Nat}

/-- The two original primitive evaluations at the signed start and their directed difference.

Both original complete mixed primitives index the saved values. The
signed origin determines one exact anchor for the two evaluations.
-/
@[expose] def SeamOffset (first : rows.MixedPrimitive firstModel firstInverse firstInverse_eq firstStage)
    (last : rows.MixedPrimitive lastModel lastInverse lastInverse_eq lastStage) (origin : Canonical) : Type :=
  (firstValue : {value : Canonical // value = first.primitive.value.eval origin}) ×
  (lastValue : {value : Canonical // value = last.primitive.value.eval origin}) ×
    {offset : Canonical // offset = firstValue.val - lastValue.val}

/-- Evaluate each actual primitive once at this signed origin and retain the directed difference. -/
def prepareSeamOffset (first : rows.MixedPrimitive firstModel firstInverse firstInverse_eq firstStage)
    (last : rows.MixedPrimitive lastModel lastInverse lastInverse_eq lastStage) (origin : Canonical) :
    SeamOffset first last origin :=
  let firstValue := first.primitive.value.eval origin
  let lastValue := last.primitive.value.eval origin
  ⟨⟨firstValue, rfl⟩, ⟨lastValue, rfl⟩, ⟨firstValue - lastValue, rfl⟩⟩

namespace SeamOffset

variable {first : rows.MixedPrimitive firstModel firstInverse firstInverse_eq firstStage}
  {last : rows.MixedPrimitive lastModel lastInverse lastInverse_eq lastStage} {origin : Canonical}

/-- Read the cached first-minus-last difference at the original signed start. -/
@[expose] def value (offset : SeamOffset first last origin) : Canonical := offset.2.2.val

/-- The cached difference reads both original primitive evaluations at the same origin. -/
theorem value_eq (offset : SeamOffset first last origin) :
    offset.value = first.primitive.value.eval origin - last.primitive.value.eval origin :=
  offset.2.2.property.trans (congrArg₂ (fun firstValue lastValue : Canonical => firstValue - lastValue)
    offset.1.property offset.2.1.property)

/-- Translating the last primitive by the saved difference aligns their values at the chosen origin. -/
theorem at_origin (offset : SeamOffset first last origin) :
    offset.value + last.primitive.value.eval origin = first.primitive.value.eval origin :=
  (congrArg (fun value : Canonical => value + last.primitive.value.eval origin) offset.value_eq).trans
    (_root_.sub_add_cancel _ _)

/-- The corrected origin difference reads the cached anchor and both supplied primitive constants. -/
theorem translated_origin (offset : SeamOffset first last origin) (firstConstant lastConstant : Canonical) :
    (first.primitive.value.eval origin + firstConstant) - (last.primitive.value.eval origin + lastConstant) =
      offset.value + firstConstant - lastConstant :=
  have rearranged (firstValue lastValue : Canonical) :
      (firstValue + firstConstant) - (lastValue + lastConstant) =
        (firstValue - lastValue) + firstConstant - lastConstant := by ring1
  (rearranged _ _).trans
    (congrArg (fun value : Canonical => value + firstConstant - lastConstant) offset.value_eq).symm

/-- The affine increment estimate bounds drift from this same stored primitive anchor.

The zero clock reads the original signed origin. The difference uses both
fixed primitives with only the stored directed anchor added to the last.
-/
theorem drift_le (offset : SeamOffset first last origin) (direction : Canonical)
    (scale time : Fraction.Rational)
    (increment : normSq ((first.primitive.value.eval (Affine.line origin direction time) -
          first.primitive.value.eval (Affine.line origin direction 0)) -
        (last.primitive.value.eval (Affine.line origin direction time) -
          last.primitive.value.eval (Affine.line origin direction 0))) ≤ scale * (time - 0) ^ 2) :
    normSq (first.primitive.value.eval (Affine.line origin direction time) -
      (offset.value + last.primitive.value.eval (Affine.line origin direction time))) ≤ scale * time ^ 2 := by
  let point := Affine.line origin direction time
  have anchorRead := congrArg (fun anchor : Canonical =>
    normSq ((first.primitive.value.eval point - first.primitive.value.eval anchor) -
      (last.primitive.value.eval point - last.primitive.value.eval anchor))) (Affine.line_zero origin direction)
  have clockRead := congrArg (fun parameter : Fraction.Rational => scale * parameter ^ 2)
    (Algebra.Ring.Normalization.sub_zero time)
  have normalized := anchorRead.symm.trans_le (increment.trans_eq clockRead)
  have algebra (firstValue firstOrigin lastValue lastOrigin : Canonical) :
      firstValue - ((firstOrigin - lastOrigin) + lastValue) =
        (firstValue - firstOrigin) - (lastValue - lastOrigin) := by ring1
  have offsetRead := congrArg (fun value : Canonical => first.primitive.value.eval point -
    (value + last.primitive.value.eval point)) offset.value_eq
  exact (congrArg normSq (offsetRead.trans (algebra _ _ _ _))).trans_le normalized

end SeamOffset

end MixedPrimitive

end Purelib.Curves.Superelliptic.Curve.RowPolynomials
