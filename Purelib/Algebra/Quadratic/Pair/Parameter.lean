module

public import Purelib.Algebra.Quadratic.Pair.Norm
import Purelib.Algebra.Field.ExplicitField
import Purelib.Algebra.Group.Negation
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Exact changes of quadratic-pair parameter

A retained nonzero factor relates the two original parameters by its square.
The coordinate map keeps the real part and multiplies the imaginary part by
that same factor. Its algebra, inverse and norm equations are finite field
calculations; no square root or representative selection is performed.
-/

public section

namespace Purelib.Algebra.Quadratic.Pair

open Purelib.Algebra.Field (ExplicitField)

attribute [local instance high] Purelib.Algebra.Group.Negation.subNegZeroMonoid

variable {K : Type*} [ExplicitField K]

set_option genInjectivity false in
/-- A displayed nonzero factor carrying the source quadratic parameter into the target parameter. -/
structure ParameterMap (K : Type*) [ExplicitField K] (source target : K) where
  /-- The retained imaginary-coordinate factor for this exact directional map. -/
  factor : K
  /-- The original retained factor is nonzero. -/
  nonzero : factor ≠ 0
  /-- Its square relates the original source and target parameters. -/
  parameter_eq : source = factor * factor * target

constructive_injectivity ParameterMap

namespace ParameterMap

variable {source middle target : K}

/-- Equality of retained factors identifies parameter maps with the same original source and target. -/
theorem ext {first second : ParameterMap K source target} (factor_eq : first.factor = second.factor) :
    first = second := by
  cases first
  cases second
  cases factor_eq
  rfl

/-- Two retained parameter maps agree when the target and the sum of their factors are nonzero.

Their original parameter equations give equal factor squares. Cancelling
the supplied nonzero factor sum selects the same factor without square-root
search, decidable equality or a sign choice.
-/
theorem ext_of_sum_ne_zero (first second : ParameterMap K source target) (target_nonzero : target ≠ 0)
    (sum_nonzero : first.factor + second.factor ≠ 0) : first = second := by
  apply ext
  have squares := ExplicitField.eq_of_mul_eq_mul_right target_nonzero
    (first.parameter_eq.symm.trans second.parameter_eq)
  apply ExplicitField.eq_of_mul_eq_mul_right sum_nonzero
  calc
    first.factor * (first.factor + second.factor) = first.factor * first.factor + first.factor * second.factor := by
      ring1
    _ = second.factor * second.factor + first.factor * second.factor :=
      congrArg (fun value => value + first.factor * second.factor) squares
    _ = second.factor * (first.factor + second.factor) := by ring1

/-- Construct the exact parameter map from a displayed nonzero factor and its original-parameter equation. -/
@[expose] def ofFactor (factor : K) (nonzero : factor ≠ 0)
    (parameter_eq : source = factor * factor * target) : ParameterMap K source target :=
  ⟨factor, nonzero, parameter_eq⟩

/-- Transport an original parameter map through equality of its exact source parameter, retaining its factor. -/
@[expose] def castSource {newSource : K} (same : source = newSource) (original : ParameterMap K source target) :
    ParameterMap K newSource target := same ▸ original

/-- Source-parameter transport executes the same retained original factor. -/
theorem castSource_factor {newSource : K} (same : source = newSource) (original : ParameterMap K source target) :
    (castSource same original).factor = original.factor := by
  cases same
  rfl

/-- Map the original pair coordinates using the retained parameter factor. -/
@[expose] def apply (change : ParameterMap K source target) (value : Pair K source) : Pair K target :=
  ⟨value.re, change.factor * value.im⟩

/-- The parameter map carries zero to zero in the target pair ring. -/
theorem apply_zero (change : ParameterMap K source target) : change.apply 0 = 0 := by
  apply Pair.ext
  · rfl
  · exact mul_zero _

/-- The parameter map preserves the original unit pair. -/
theorem apply_one (change : ParameterMap K source target) : change.apply 1 = 1 := by
  apply Pair.ext
  · rfl
  · exact mul_zero _

/-- The retained coordinate map preserves multiplication in the two original pair rings. -/
theorem apply_mul (change : ParameterMap K source target) (left right : Pair K source) :
    change.apply (left * right) = change.apply left * change.apply right := by
  apply Pair.ext
  · change left.re * right.re - source * left.im * right.im =
      left.re * right.re - target * (change.factor * left.im) * (change.factor * right.im)
    calc
      _ = left.re * right.re - (change.factor * change.factor * target) * left.im * right.im :=
        congrArg (fun parameter => left.re * right.re - parameter * left.im * right.im) change.parameter_eq
      _ = _ := by ring1
  · change change.factor * (left.re * right.im + left.im * right.re) =
      left.re * (change.factor * right.im) + (change.factor * left.im) * right.re
    ring1

/-- The parameter map preserves original scalar rescaling of either pair. -/
theorem apply_scale (change : ParameterMap K source target) (factor : K) (value : Pair K source) :
    change.apply (Pair.scale factor value) = Pair.scale factor (change.apply value) := by
  apply Pair.ext
  · rfl
  · change change.factor * (factor * value.im) = factor * (change.factor * value.im)
    ring1

/-- Negation commutes with the retained parameter map. -/
theorem apply_neg (change : ParameterMap K source target) (value : Pair K source) :
    change.apply (-value) = -(change.apply value) := by
  apply Pair.ext
  · rfl
  · change change.factor * -value.im = -(change.factor * value.im)
    ring1

/-- Conjugation commutes with the original parameter map. -/
theorem apply_conjugate (change : ParameterMap K source target) (value : Pair K source) :
    change.apply value.conjugate = (change.apply value).conjugate := by
  apply Pair.ext
  · rfl
  · change change.factor * -value.im = -(change.factor * value.im)
    ring1

/-- The original pair norm is exactly preserved in the target parameter. -/
theorem apply_norm (change : ParameterMap K source target) (value : Pair K source) :
    (change.apply value).norm = value.norm := by
  change value.re * value.re + target * (change.factor * value.im) * (change.factor * value.im) =
    value.re * value.re + source * value.im * value.im
  calc
    _ = value.re * value.re + (change.factor * change.factor * target) * value.im * value.im := by ring1
    _ = _ := congrArg (fun parameter => value.re * value.re + parameter * value.im * value.im)
      change.parameter_eq.symm

/-- Reverse the same retained parameter map using its reciprocal factor. -/
@[expose] def inverse (change : ParameterMap K source target) : ParameterMap K target source where
  factor := change.factor⁻¹
  nonzero := ExplicitField.inv_ne_zero change.nonzero
  parameter_eq := by
    have cancel : change.factor⁻¹ * change.factor = 1 :=
      (mul_comm _ _).trans (ExplicitField.mul_inv_cancel change.factor change.nonzero)
    calc
      target = (change.factor⁻¹ * change.factor) * (change.factor⁻¹ * change.factor) * target := by
        rewrite [cancel]
        ring1
      _ = change.factor⁻¹ * change.factor⁻¹ * (change.factor * change.factor * target) := by ring1
      _ = change.factor⁻¹ * change.factor⁻¹ * source :=
        congrArg (fun parameter => change.factor⁻¹ * change.factor⁻¹ * parameter) change.parameter_eq.symm

/-- Applying the reciprocal coordinate map recovers the original source pair. -/
theorem inverse_apply (change : ParameterMap K source target) (value : Pair K source) :
    change.inverse.apply (change.apply value) = value := by
  apply Pair.ext
  · rfl
  · change change.factor⁻¹ * (change.factor * value.im) = value.im
    have cancel : change.factor⁻¹ * change.factor = 1 :=
      (mul_comm _ _).trans (ExplicitField.mul_inv_cancel change.factor change.nonzero)
    rewrite [← mul_assoc, cancel, one_mul]
    rfl

/-- Applying the original map to its reciprocal map recovers the target pair. -/
theorem apply_inverse (change : ParameterMap K source target) (value : Pair K target) :
    change.apply (change.inverse.apply value) = value := by
  apply Pair.ext
  · rfl
  · change change.factor * (change.factor⁻¹ * value.im) = value.im
    rewrite [← mul_assoc, ExplicitField.mul_inv_cancel change.factor change.nonzero, one_mul]
    rfl

/-- A nonzero original source pair stays nonzero under the retained parameter map. -/
theorem apply_nonzero (change : ParameterMap K source target) (value : Pair K source) (nonzero : value ≠ 0) :
    change.apply value ≠ 0 := by
  intro zero
  have recovered := congrArg change.inverse.apply zero
  rewrite [change.inverse_apply, change.inverse.apply_zero] at recovered
  exact nonzero recovered

/-- Compose retained parameter maps by multiplying their actual factors in source-to-target order. -/
@[expose] def compose (first : ParameterMap K source middle) (second : ParameterMap K middle target) :
    ParameterMap K source target where
  factor := second.factor * first.factor
  nonzero := ExplicitField.mul_ne_zero second.nonzero first.nonzero
  parameter_eq := by
    calc
      source = first.factor * first.factor * middle := first.parameter_eq
      _ = first.factor * first.factor * (second.factor * second.factor * target) :=
        congrArg (fun parameter => first.factor * first.factor * parameter) second.parameter_eq
      _ = _ := by ring1

/-- The composed factor gives the same pair as successive use of the two original coordinate maps. -/
theorem compose_apply (first : ParameterMap K source middle) (second : ParameterMap K middle target)
    (value : Pair K source) : (first.compose second).apply value = second.apply (first.apply value) := by
  apply Pair.ext
  · rfl
  · exact mul_assoc second.factor first.factor value.im

/-- The identity parameter map retains the original parameter and unit factor. -/
@[expose] def identity (parameter : K) (oneNonzero : (1 : K) ≠ 0) : ParameterMap K parameter parameter where
  factor := 1
  nonzero := oneNonzero
  parameter_eq := by ring1

/-- The identity map keeps both coordinates of every original pair. -/
theorem identity_apply (parameter : K) (oneNonzero : (1 : K) ≠ 0) (value : Pair K parameter) :
    (identity parameter oneNonzero).apply value = value := by
  apply Pair.ext
  · rfl
  · exact one_mul _

end ParameterMap

end Purelib.Algebra.Quadratic.Pair
