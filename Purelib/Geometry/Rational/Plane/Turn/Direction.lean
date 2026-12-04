module

public import Purelib.Algebra.Quadratic.Pair.L1
public import Purelib.Algebra.Quadratic.Pair.Norm.Positive
import Purelib.Algebra.Quadratic.Pair.Scale
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Algebra.Group.Negation
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Canonical rational directed rays

Every direction retains a pair in its original quadratic parameter, with L1
norm one. A nonzero pair is normalized by one retained positive rational
scale. Positive rescaling preserves direction, while opposite rays remain
distinct. Products in a positive parameter use the original pair algebra.
-/

public section

namespace Purelib.Geometry.Rational.Plane.Turn

open Purelib.Algebra.Quadratic
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Fraction.Order

attribute [local instance high] Purelib.Algebra.Group.Negation.subNegZeroMonoid

set_option genInjectivity false in
/-- A directed rational pair with L1 norm one in its original quadratic parameter. -/
structure Direction (parameter : Rational) where
  /-- The retained normalized pair in the original parameter. -/
  value : Pair Rational parameter
  /-- The displayed coordinates have rational L1 norm one. -/
  normalized : value.l1Norm = 1

constructive_injectivity Direction

namespace Direction

variable {parameter : Rational}

/-- Equality of the retained normalized pairs determines equality of directions. -/
@[ext] theorem ext {left right : Direction parameter} (same : left.value = right.value) : left = right := by
  cases left
  cases right
  cases same
  rfl

/-- Decide equality by the actual normalized rational coordinates, retaining the original direction records. -/
instance decidableEq : DecidableEq (Direction parameter) := fun left right =>
  match decEq left.value right.value with
  | .isTrue same => .isTrue (ext same)
  | .isFalse different => .isFalse (fun same => different (congrArg Direction.value same))

/-- A normalized direction's original pair is nonzero. -/
theorem nonzero (direction : Direction parameter) : direction.value ≠ 0 := by
  intro zero
  have unit := direction.normalized
  rewrite [zero, Pair.l1Norm_zero] at unit
  exact (by decide : (0 : Rational) ≠ 1) unit

/-- Normalize a pair with one shared reciprocal of its original L1 norm. -/
@[expose] def normalizedPair (value : Pair Rational parameter) : Pair Rational parameter :=
  let length := value.l1Norm
  let factor := length⁻¹
  Pair.scale factor value

/-- A nonzero input's normalized pair has L1 norm one. -/
theorem normalizedPair_l1Norm (value : Pair Rational parameter) (nonzero : value ≠ 0) :
    (normalizedPair value).l1Norm = 1 := by
  have positive := value.l1Norm_pos nonzero
  unfold normalizedPair
  rewrite [Pair.l1Norm_scale_of_nonneg _ (Field.inv_pos_direct positive).le]
  exact Fraction.Field.inv_mul_cancel value.l1Norm positive.ne'

/-- Normalize using an already retained L1 norm and its original-input equation. -/
@[expose] def ofL1Norm (value : Pair Rational parameter) (length : Rational) (length_eq : length = value.l1Norm)
    (nonzero : value ≠ 0) : Direction parameter :=
  ⟨Pair.scale length⁻¹ value, by
    rewrite [length_eq]
    exact normalizedPair_l1Norm value nonzero⟩

/-- Construct the canonical direction of a supplied nonzero original pair. -/
@[expose] def ofPair (value : Pair Rational parameter) (nonzero : value ≠ 0) : Direction parameter :=
  ofL1Norm value value.l1Norm rfl nonzero

/-- Equal original pairs yield equal canonical directions with their respective nonzero witnesses. -/
theorem ofPair_congr {left right : Pair Rational parameter} (leftNonzero : left ≠ 0)
    (rightNonzero : right ≠ 0) (same : left = right) : ofPair left leftNonzero = ofPair right rightNonzero := by
  cases same
  rfl

/-- Recover the original pair by its retained positive L1 scale of the canonical direction. -/
theorem ofPair_rescale (value : Pair Rational parameter) (nonzero : value ≠ 0) :
    value = Pair.scale value.l1Norm (ofPair value nonzero).value := by
  change value = Pair.scale value.l1Norm (Pair.scale value.l1Norm⁻¹ value)
  rewrite [Pair.scale_scale, Fraction.Field.mul_inv_cancel _ (value.l1Norm_pos nonzero).ne', Pair.scale_one]
  rfl

/-- Scaling a nonzero original pair by a positive rational remains nonzero. -/
theorem scale_nonzero (factor : Rational) (positive : 0 < factor)
    (value : Pair Rational parameter) (nonzero : value ≠ 0) : Pair.scale factor value ≠ 0 := by
  intro zero
  have lengthPositive := Arithmetic.mul_pos_direct positive (value.l1Norm_pos nonzero)
  rewrite [← Pair.l1Norm_scale_of_nonneg factor positive.le, zero, Pair.l1Norm_zero] at lengthPositive
  exact lengthPositive.false

/-- Every nonzero scalar rescaling of a nonzero original pair remains nonzero. -/
theorem scale_nonzero_of_ne (factor : Rational) (factorNonzero : factor ≠ 0)
    (value : Pair Rational parameter) (nonzero : value ≠ 0) : Pair.scale factor value ≠ 0 := by
  intro zero
  have lengthPositive := Arithmetic.mul_pos_direct (Bounds.Abs.abs_pos_direct factorNonzero)
    (value.l1Norm_pos nonzero)
  rewrite [← Pair.l1Norm_scale, zero, Pair.l1Norm_zero] at lengthPositive
  exact lengthPositive.false

/-- Positive rational rescaling preserves the canonical original direction. -/
theorem ofPair_scale (factor : Rational) (positive : 0 < factor)
    (value : Pair Rational parameter) (nonzero : value ≠ 0) :
    ofPair (Pair.scale factor value) (scale_nonzero factor positive value nonzero) = ofPair value nonzero := by
  have lengthPositive := value.l1Norm_pos nonzero
  have cancel : (factor * value.l1Norm)⁻¹ * factor = value.l1Norm⁻¹ := by
    apply Fraction.Field.mul_right_cancel_of_ne (c := value.l1Norm) lengthPositive.ne'
    calc
      (factor * value.l1Norm)⁻¹ * factor * value.l1Norm =
          (factor * value.l1Norm)⁻¹ * (factor * value.l1Norm) := by ring1
      _ = 1 := Fraction.Field.inv_mul_cancel _
        (Arithmetic.mul_pos_direct positive lengthPositive).ne'
      _ = value.l1Norm⁻¹ * value.l1Norm :=
        (Fraction.Field.inv_mul_cancel _ lengthPositive.ne').symm
  apply ext
  change Pair.scale (Pair.scale factor value).l1Norm⁻¹ (Pair.scale factor value) =
    Pair.scale value.l1Norm⁻¹ value
  rewrite [Pair.l1Norm_scale_of_nonneg factor positive.le, Pair.scale_scale, cancel]
  rfl

/-- Normalizing an already normalized pair preserves the original direction. -/
theorem ofPair_value (direction : Direction parameter) : ofPair direction.value direction.nonzero = direction := by
  apply ext
  change Pair.scale direction.value.l1Norm⁻¹ direction.value = direction.value
  have inverseOne : (1 : Rational)⁻¹ = 1 := by decide
  rewrite [direction.normalized, inverseOne, Pair.scale_one]
  rfl

/-- Equality of canonical directions is precisely positive rescaling of the original pairs. -/
theorem ofPair_eq_iff (left right : Pair Rational parameter) (leftNonzero : left ≠ 0) (rightNonzero : right ≠ 0) :
    ofPair left leftNonzero = ofPair right rightNonzero ↔
      ∃ factor : Rational, 0 < factor ∧ right = Pair.scale factor left := by
  constructor
  · intro same
    refine ⟨right.l1Norm * left.l1Norm⁻¹,
      Arithmetic.mul_pos_direct (right.l1Norm_pos rightNonzero)
        (Field.inv_pos_direct (left.l1Norm_pos leftNonzero)), ?_⟩
    calc
      right = Pair.scale right.l1Norm (ofPair right rightNonzero).value := ofPair_rescale right rightNonzero
      _ = Pair.scale right.l1Norm (ofPair left leftNonzero).value := congrArg
        (fun direction : Direction parameter => Pair.scale right.l1Norm direction.value) same.symm
      _ = Pair.scale (right.l1Norm * left.l1Norm⁻¹) left := Pair.scale_scale _ _ _
  · rintro ⟨factor, positive, same⟩
    cases same
    exact (ofPair_scale factor positive left leftNonzero).symm

/-- Negating a direction reverses its ray while preserving its L1 certificate. -/
@[expose] def opposite (direction : Direction parameter) : Direction parameter :=
  ⟨-direction.value, (Pair.l1Norm_neg direction.value).trans direction.normalized⟩

/-- Applying the directed half-turn reversal twice restores the original direction. -/
theorem opposite_opposite (direction : Direction parameter) : direction.opposite.opposite = direction := by
  apply ext
  change -(-direction.value) = direction.value
  exact neg_neg _

/-- Normalization commutes with negation of the original nonzero pair. -/
theorem ofPair_neg (value : Pair Rational parameter) (nonzero : value ≠ 0) :
    ofPair (-value) (fun zero => nonzero (by
      have original := congrArg Neg.neg zero
      rewrite [neg_neg, neg_zero] at original
      exact original)) = (ofPair value nonzero).opposite := by
  apply ext
  change Pair.scale (-value).l1Norm⁻¹ (-value) = -(Pair.scale value.l1Norm⁻¹ value)
  rewrite [Pair.l1Norm_neg]
  apply Pair.ext
  · change value.l1Norm⁻¹ * -value.re = -(value.l1Norm⁻¹ * value.re)
    ring1
  · change value.l1Norm⁻¹ * -value.im = -(value.l1Norm⁻¹ * value.im)
    ring1

/-- Negative original scalar rescaling reverses the canonical directed ray. -/
theorem ofPair_scale_of_neg (factor : Rational) (negative : factor < 0)
    (value : Pair Rational parameter) (nonzero : value ≠ 0) :
    ofPair (Pair.scale factor value)
      (scale_nonzero_of_ne factor (fun zero => negative.2 (zero ▸ Basic.le_refl 0)) value nonzero) =
        (ofPair value nonzero).opposite := by
  have positive := Arithmetic.neg_lt_neg_direct negative
  rewrite [neg_zero] at positive
  have identity : Pair.scale factor value = -(Pair.scale (-factor) value) := by
    apply Pair.ext <;> unfold Pair.scale <;> change factor * _ = -((-factor) * _) <;> ring1
  have normalizedNeg := ofPair_neg (Pair.scale (-factor) value) (scale_nonzero _ positive value nonzero)
  have normalizedPositive := ofPair_scale (-factor) positive value nonzero
  apply ext
  change normalizedPair (Pair.scale factor value) = -(normalizedPair value)
  rewrite [identity]
  exact congrArg Direction.value (normalizedNeg.trans (congrArg opposite normalizedPositive))

/-- The positive real ray is the multiplicative identity direction. -/
@[expose] def one : Direction parameter := ⟨1, by
  change Fraction.abs (1 : Rational) + Fraction.abs 0 = 1
  decide⟩

/-- Conjugate the retained pair to reverse its angular direction. -/
@[expose] def conjugate (direction : Direction parameter) : Direction parameter :=
  ⟨direction.value.conjugate, (Pair.l1Norm_conjugate direction.value).trans direction.normalized⟩

/-- A nonzero scalar pair retains its original nonzero scalar coordinate. -/
theorem scalar_nonzero (value : Rational) (nonzero : value ≠ 0) : (Pair.scalar value : Pair Rational parameter) ≠ 0 :=
  fun zero => nonzero (congrArg Pair.re zero)

/-- A positive original scalar pair normalizes to the positive real direction. -/
theorem ofPair_scalar (value : Rational) (positive : 0 < value) :
    ofPair (Pair.scalar value : Pair Rational parameter)
      (scalar_nonzero value (fun zero => positive.2 (zero ▸ Basic.le_refl 0))) = one := by
  apply ext
  change Pair.scale (Pair.scalar value : Pair Rational parameter).l1Norm⁻¹ (Pair.scalar value) = 1
  rewrite [Pair.l1Norm_scalar, Bounds.Abs.abs_of_nonnegative positive.le, Pair.scale_scalar,
    Fraction.Field.inv_mul_cancel value positive.ne']
  rfl

/-- Compose canonical directions using the original positive-parameter pair product. -/
@[expose] def multiply (positive : 0 < parameter) (left right : Direction parameter) : Direction parameter :=
  ofPair (left.value * right.value)
    (Pair.mul_ne_zero_of_pos_parameter positive _ _ left.nonzero right.nonzero)

/-- Canonical normalization commutes with the original positive-parameter pair product. -/
theorem ofPair_mul (positive : 0 < parameter) (left right : Pair Rational parameter)
    (leftNonzero : left ≠ 0) (rightNonzero : right ≠ 0) :
    multiply positive (ofPair left leftNonzero) (ofPair right rightNonzero) =
      ofPair (left * right) (Pair.mul_ne_zero_of_pos_parameter positive _ _ leftNonzero rightNonzero) := by
  have factorPositive := Arithmetic.mul_pos_direct (Field.inv_pos_direct (left.l1Norm_pos leftNonzero))
    (Field.inv_pos_direct (right.l1Norm_pos rightNonzero))
  have productNonzero := Pair.mul_ne_zero_of_pos_parameter positive left right leftNonzero rightNonzero
  apply ext
  change normalizedPair (Pair.scale left.l1Norm⁻¹ left * Pair.scale right.l1Norm⁻¹ right) =
    normalizedPair (left * right)
  rewrite [Pair.scale_mul_scale]
  exact congrArg Direction.value (ofPair_scale _ factorPositive (left * right) productNonzero)

/-- Composition of directions in one positive original parameter is commutative. -/
theorem multiply_comm (positive : 0 < parameter) (left right : Direction parameter) :
    multiply positive left right = multiply positive right left := by
  apply ext
  change normalizedPair (left.value * right.value) = normalizedPair (right.value * left.value)
  exact congrArg normalizedPair (mul_comm left.value right.value)

/-- Reversing the original left ray reverses the projected same-parameter product. -/
theorem multiply_opposite_left (positive : 0 < parameter) (left right : Direction parameter) :
    multiply positive left.opposite right = (multiply positive left right).opposite := by
  have productNonzero := Pair.mul_ne_zero_of_pos_parameter positive _ _ left.nonzero right.nonzero
  apply ext
  change normalizedPair ((-left.value) * right.value) = -(normalizedPair (left.value * right.value))
  rewrite [neg_mul]
  exact congrArg Direction.value (ofPair_neg (left.value * right.value) productNonzero)

/-- Composition of directions in one positive original parameter is associative. -/
theorem multiply_assoc (positive : 0 < parameter) (first middle last : Direction parameter) :
    multiply positive (multiply positive first middle) last =
      multiply positive first (multiply positive middle last) := by
  have firstProduct := Pair.mul_ne_zero_of_pos_parameter positive _ _ first.nonzero middle.nonzero
  have lastProduct := Pair.mul_ne_zero_of_pos_parameter positive _ _ middle.nonzero last.nonzero
  have left := ofPair_mul positive (first.value * middle.value) last.value firstProduct last.nonzero
  have right := ofPair_mul positive first.value (middle.value * last.value) first.nonzero lastProduct
  rewrite [ofPair_value last] at left
  rewrite [ofPair_value first] at right
  calc
    _ = ofPair ((first.value * middle.value) * last.value)
        (Pair.mul_ne_zero_of_pos_parameter positive _ _ firstProduct last.nonzero) := left
    _ = ofPair (first.value * (middle.value * last.value))
        (Pair.mul_ne_zero_of_pos_parameter positive _ _ first.nonzero lastProduct) := by
      apply ext
      exact congrArg normalizedPair (mul_assoc first.value middle.value last.value)
    _ = _ := right.symm

/-- The positive real direction is a left identity for same-parameter composition. -/
theorem one_multiply (positive : 0 < parameter) (direction : Direction parameter) :
    multiply positive one direction = direction := by
  have same := ofPair_value direction
  apply ext
  change normalizedPair (1 * direction.value) = direction.value
  rewrite [one_mul]
  exact congrArg Direction.value same

/-- The positive real direction is a right identity for same-parameter composition. -/
theorem multiply_one (positive : 0 < parameter) (direction : Direction parameter) :
    multiply positive direction one = direction :=
  (multiply_comm positive direction one).trans (one_multiply positive direction)

/-- Two positive half-turn directions project to the included positive real direction. -/
theorem opposite_one_multiply (positive : 0 < parameter) :
    multiply positive (one : Direction parameter).opposite one.opposite = one := by
  rewrite [multiply_opposite_left, one_multiply, opposite_opposite]
  rfl

/-- Composing a direction with its conjugate gives the positive real direction. -/
theorem multiply_conjugate (positive : 0 < parameter) (direction : Direction parameter) :
    multiply positive direction direction.conjugate = one := by
  apply ext
  change normalizedPair (direction.value * direction.value.conjugate) = one.value
  rewrite [Pair.product_conjugate]
  exact congrArg Direction.value (ofPair_scalar direction.value.norm (Pair.norm_pos positive _ direction.nonzero))

/-- Composing the conjugate with the original direction gives the positive real direction. -/
theorem conjugate_multiply (positive : 0 < parameter) (direction : Direction parameter) :
    multiply positive direction.conjugate direction = one :=
  (multiply_comm positive direction.conjugate direction).trans (multiply_conjugate positive direction)

/-- Cancel a common left direction from same-parameter composition. -/
theorem multiply_left_cancel (positive : 0 < parameter) (first left right : Direction parameter)
    (same : multiply positive first left = multiply positive first right) : left = right := by
  have transported := congrArg (multiply positive first.conjugate) same
  rewrite [← multiply_assoc, ← multiply_assoc, conjugate_multiply, one_multiply, one_multiply] at transported
  exact transported

/-- Cancel a common right direction from same-parameter composition. -/
theorem multiply_right_cancel (positive : 0 < parameter) (left right last : Direction parameter)
    (same : multiply positive left last = multiply positive right last) : left = right := by
  rewrite [multiply_comm positive left last, multiply_comm positive right last] at same
  exact multiply_left_cancel positive last left right same

set_option genInjectivity false in
/-- A checked original pair is zero or has its retained L1 norm and canonical direction. -/
inductive Preparation (value : Pair Rational parameter) where
  /-- The supplied original pair violates nonzero-ray admission. -/
  | zero (violation : value = 0)
  /-- The same original pair has its cached positive normalization scale and direction. -/
  | normalized (nonzero : value ≠ 0) (length : Rational) (length_eq : length = value.l1Norm)
      (positive : 0 < length) (direction : Direction parameter)
      (readback : value = Pair.scale length direction.value)

constructive_injectivity Preparation

/-- Check original coordinates and normalize with the L1 norm computed once for that input. -/
@[expose] def prepare (value : Pair Rational parameter) : Preparation value :=
  if vanishes : value.re = 0 ∧ value.im = 0 then
    .zero (Pair.ext vanishes.1 vanishes.2)
  else
    let nonzero : value ≠ 0 := fun zero => vanishes ⟨congrArg Pair.re zero, congrArg Pair.im zero⟩
    let length := value.l1Norm
    let direction := ofL1Norm value length rfl nonzero
    .normalized nonzero length rfl (value.l1Norm_pos nonzero) direction (ofPair_rescale value nonzero)

/-- The canonical normalized positive imaginary direction in the same original quadratic parameter. -/
@[expose] def imaginary : Direction parameter := ⟨⟨0, 1⟩, by
  change Fraction.abs (0 : Rational) + Fraction.abs (1 : Rational) = 1
  decide⟩

/-- The canonical positive imaginary direction conjugates to its same opposite ray. -/
theorem imaginary_conjugate : (imaginary : Direction parameter).conjugate = imaginary.opposite := by
  apply ext
  apply Pair.ext
  · change (0 : Rational) = -0
    decide
  · rfl

/-- Composing two canonical positive imaginary directions gives the same opposite original real ray. -/
theorem imaginary_multiply (positive : 0 < parameter) :
    multiply positive (imaginary : Direction parameter) imaginary = one.opposite := by
  have original := multiply_conjugate positive (imaginary : Direction parameter)
  rewrite [imaginary_conjugate, multiply_comm positive imaginary imaginary.opposite,
    multiply_opposite_left] at original
  have squared := congrArg Direction.opposite original
  rewrite [opposite_opposite] at squared
  exact squared

/-- Retain the same normalized ray coordinates at another quadratic parameter.

The L1 normalization is independent of the pair multiplication parameter.
This operation reuses the actual coordinate and normalization caches; it
asserts no multiplicative map between the two quadratic pair algebras.
-/
def withParameter {source : Rational} (direction : Direction source) (target : Rational) : Direction target :=
  ⟨⟨direction.value.re, direction.value.im⟩, direction.normalized⟩

/-- Internal proof of literal retained coordinates at the new parameter. -/
private theorem withParameter_value_proof {source : Rational} (direction : Direction source) (target : Rational) :
    (direction.withParameter target).value = ⟨direction.value.re, direction.value.im⟩ := rfl

/-- Coordinate adoption retains both original rational coordinates without another normalization. -/
theorem withParameter_value {source : Rational} (direction : Direction source) (target : Rational) :
    (direction.withParameter target).value = ⟨direction.value.re, direction.value.im⟩ :=
  withParameter_value_proof direction target

/-- Internal complete-value agreement at the original parameter. -/
private theorem withParameter_self_proof {source : Rational} (direction : Direction source) :
    direction.withParameter source = direction := by
  cases direction with
  | mk value normalized =>
    cases value
    rfl

/-- Adopting the original parameter retains the complete original normalized direction. -/
theorem withParameter_self {source : Rational} (direction : Direction source) :
    direction.withParameter source = direction := withParameter_self_proof direction

end Direction

end Purelib.Geometry.Rational.Plane.Turn
