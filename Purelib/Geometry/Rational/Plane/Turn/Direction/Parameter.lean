module

public import Purelib.Geometry.Rational.Plane.Turn.Direction.Carry
public import Purelib.Algebra.Quadratic.Pair.Parameter
import Purelib.Algebra.Quadratic.Pair.L1
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Algebra.Group.Negation
import Purelib.Tactic.Ring

/-!
# Direction transport between original quadratic parameters

The supplied parameter map acts on the retained pair and normalizes its actual
image once. Positive factors preserve the directed half-open cut and every
computed carry. Multiplication and reciprocal transport follow from the same
original pair map, without choosing roots or changing winding conventions.
-/

public section

namespace Purelib.Geometry.Rational.Plane.Turn.Direction

open Purelib.Algebra.Quadratic
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order

attribute [local instance high] Purelib.Algebra.Group.Negation.subNegZeroMonoid

variable {source middle target : Rational}

/-- Apply the original parameter map to the retained direction pair, then normalize that exact image once. -/
@[expose] def transport (change : Pair.ParameterMap Rational source target) (direction : Direction source) :
    Direction target :=
  let image := change.apply direction.value
  ofPair image (change.apply_nonzero direction.value direction.nonzero)

/-- Transport of a normalized original pair equals normalization of its actual image under the retained map. -/
theorem transport_ofPair (change : Pair.ParameterMap Rational source target)
    (value : Pair Rational source) (nonzero : value ≠ 0) :
    transport change (ofPair value nonzero) = ofPair (change.apply value) (change.apply_nonzero value nonzero) := by
  have length := value.l1Norm_pos nonzero
  apply ext
  change normalizedPair (change.apply (Pair.scale value.l1Norm⁻¹ value)) = normalizedPair (change.apply value)
  rewrite [change.apply_scale]
  exact congrArg Direction.value (ofPair_scale value.l1Norm⁻¹ (Field.inv_pos_direct length)
    (change.apply value) (change.apply_nonzero value nonzero))

/-- Reciprocal transport recovers the original normalized direction and its original parameter. -/
theorem transport_inverse (change : Pair.ParameterMap Rational source target) (direction : Direction source) :
    transport change.inverse (transport change direction) = direction := by
  have normalized := transport_ofPair change.inverse (change.apply direction.value)
    (change.apply_nonzero direction.value direction.nonzero)
  change transport change.inverse
    (ofPair (change.apply direction.value) (change.apply_nonzero direction.value direction.nonzero)) = direction
  rewrite [normalized]
  apply ext
  change normalizedPair (change.inverse.apply (change.apply direction.value)) = direction.value
  rewrite [change.inverse_apply]
  exact congrArg Direction.value (ofPair_value direction)

/-- Original transport recovers every target direction after reciprocal transport. -/
theorem transport_after_inverse (change : Pair.ParameterMap Rational source target) (direction : Direction target) :
    transport change (transport change.inverse direction) = direction := by
  have normalized := transport_ofPair change (change.inverse.apply direction.value)
    (change.inverse.apply_nonzero direction.value direction.nonzero)
  change transport change
    (ofPair (change.inverse.apply direction.value) (change.inverse.apply_nonzero direction.value direction.nonzero)) =
      direction
  rewrite [normalized]
  apply ext
  change normalizedPair (change.apply (change.inverse.apply direction.value)) = direction.value
  rewrite [change.apply_inverse]
  exact congrArg Direction.value (ofPair_value direction)

/-- Transport is injective on the actual normalized source directions. -/
theorem transport_injective (change : Pair.ParameterMap Rational source target) (left right : Direction source)
    (same : transport change left = transport change right) : left = right := by
  have recovered := congrArg (transport change.inverse) same
  rewrite [transport_inverse, transport_inverse] at recovered
  exact recovered

/-- Successive parameter transport agrees with the composed retained pair map. -/
theorem transport_compose (first : Pair.ParameterMap Rational source middle)
    (second : Pair.ParameterMap Rational middle target) (direction : Direction source) :
    transport (first.compose second) direction = transport second (transport first direction) := by
  have normalized := transport_ofPair second (first.apply direction.value)
    (first.apply_nonzero direction.value direction.nonzero)
  change transport (first.compose second) direction =
    transport second (ofPair (first.apply direction.value) (first.apply_nonzero direction.value direction.nonzero))
  rewrite [normalized]
  exact ext (congrArg normalizedPair (first.compose_apply second direction.value))

/-- Every retained parameter map preserves the included positive-real direction. -/
theorem transport_one (change : Pair.ParameterMap Rational source target) : transport change one = one := by
  apply ext
  change normalizedPair (change.apply 1) = (one : Direction target).value
  rewrite [change.apply_one]
  exact congrArg Direction.value (ofPair_value (one : Direction target))

/-- Transport preserves the original opposite ray without identifying the two directions. -/
theorem transport_opposite (change : Pair.ParameterMap Rational source target) (direction : Direction source) :
    transport change direction.opposite = (transport change direction).opposite := by
  apply ext
  change normalizedPair (change.apply (-direction.value)) = -(normalizedPair (change.apply direction.value))
  rewrite [change.apply_neg]
  exact congrArg Direction.value (ofPair_neg (change.apply direction.value)
    (change.apply_nonzero direction.value direction.nonzero))

/-- Transport respects original same-parameter direction multiplication in the supplied positive source and target. -/
theorem transport_multiply (change : Pair.ParameterMap Rational source target)
    (sourcePositive : 0 < source) (targetPositive : 0 < target) (left right : Direction source) :
    transport change (multiply sourcePositive left right) =
      multiply targetPositive (transport change left) (transport change right) := by
  have productNonzero := Pair.mul_ne_zero_of_pos_parameter sourcePositive _ _ left.nonzero right.nonzero
  calc
    _ = ofPair (change.apply (left.value * right.value))
        (change.apply_nonzero _ productNonzero) := transport_ofPair change _ productNonzero
    _ = ofPair (change.apply left.value * change.apply right.value)
        (Pair.mul_ne_zero_of_pos_parameter targetPositive _ _
          (change.apply_nonzero _ left.nonzero) (change.apply_nonzero _ right.nonzero)) :=
      ext (congrArg normalizedPair (change.apply_mul left.value right.value))
    _ = _ := (ofPair_mul targetPositive (change.apply left.value) (change.apply right.value)
      (change.apply_nonzero _ left.nonzero) (change.apply_nonzero _ right.nonzero)).symm

/-- Transport preserves conjugation in the same original positive source and target parameters. -/
theorem transport_conjugate (change : Pair.ParameterMap Rational source target)
    (sourcePositive : 0 < source) (targetPositive : 0 < target) (direction : Direction source) :
    transport change direction.conjugate = (transport change direction).conjugate := by
  apply multiply_left_cancel targetPositive (transport change direction)
  rewrite [← transport_multiply change sourcePositive targetPositive, multiply_conjugate,
    transport_one, multiply_conjugate]
  rfl

/-- A positive original parameter factor preserves a strictly positive imaginary direction coordinate. -/
theorem transport_im_pos (change : Pair.ParameterMap Rational source target) (positive : 0 < change.factor)
    (direction : Direction source) (oriented : 0 < direction.value.im) :
    0 < (transport change direction).value.im :=
  Arithmetic.mul_pos_direct
    (Field.inv_pos_direct ((change.apply direction.value).l1Norm_pos
      (change.apply_nonzero _ direction.nonzero)))
    (Arithmetic.mul_pos_direct positive oriented)

/-- A positive retained factor carries the included first half of the source cut into the target cut. -/
theorem upper_transport (change : Pair.ParameterMap Rational source target) (positive : 0 < change.factor)
    (direction : Direction source) (upper : direction.Upper) : (transport change direction).Upper := by
  have length := (change.apply direction.value).l1Norm_pos (change.apply_nonzero _ direction.nonzero)
  rcases upper with imaginary | ⟨imaginaryZero, real⟩
  · exact .inl (Arithmetic.mul_pos_direct (Field.inv_pos_direct length)
      (Arithmetic.mul_pos_direct positive imaginary))
  · refine .inr ⟨?_, Arithmetic.mul_pos_direct (Field.inv_pos_direct length) real⟩
    change (change.apply direction.value).l1Norm⁻¹ * (change.factor * direction.value.im) = 0
    rewrite [imaginaryZero, mul_zero, mul_zero]
    rfl

/-- A positive original parameter factor preserves and reflects first-half membership with the same axis endpoints. -/
theorem upper_transport_iff (change : Pair.ParameterMap Rational source target) (positive : 0 < change.factor)
    (direction : Direction source) : (transport change direction).Upper ↔ direction.Upper := by
  constructor
  · intro upper
    have recovered := upper_transport change.inverse (Field.inv_pos_direct positive) (transport change direction) upper
    rewrite [transport_inverse] at recovered
    exact recovered
  · exact upper_transport change positive direction

/-- The cross determinant after transport retains the exact positive-factor and normalization scale. -/
theorem cross_transport (change : Pair.ParameterMap Rational source target) (left right : Direction source) :
    cross (transport change left) (transport change right) =
      (change.apply left.value).l1Norm⁻¹ * (change.apply right.value).l1Norm⁻¹ * change.factor * cross left right := by
  unfold transport
  rewrite [cross_ofPair]
  unfold Pair.ParameterMap.apply cross
  ring1

/-- A positive parameter factor preserves the strict oriented determinant of the actual source rays. -/
theorem cross_pos_transport (change : Pair.ParameterMap Rational source target) (positive : 0 < change.factor)
    (left right : Direction source) (orientation : 0 < cross left right) :
    0 < cross (transport change left) (transport change right) := by
  rewrite [cross_transport]
  have leftLength := (change.apply left.value).l1Norm_pos (change.apply_nonzero _ left.nonzero)
  have rightLength := (change.apply right.value).l1Norm_pos (change.apply_nonzero _ right.nonzero)
  exact Arithmetic.mul_pos_direct (Arithmetic.mul_pos_direct
    (Arithmetic.mul_pos_direct (Field.inv_pos_direct leftLength) (Field.inv_pos_direct rightLength)) positive)
    orientation

/-- A positive retained parameter factor preserves the strict directed order at the actual cut. -/
theorem before_transport (change : Pair.ParameterMap Rational source target) (positive : 0 < change.factor)
    (left right : Direction source) (ordered : Before left right) :
    Before (transport change left) (transport change right) := by
  rcases ordered with crossing | ⟨sameHalf, orientation⟩
  · exact .inl ⟨upper_transport change positive left crossing.1,
      fun upper => crossing.2 ((upper_transport_iff change positive right).mp upper)⟩
  · refine .inr ⟨?_, cross_pos_transport change positive left right orientation⟩
    constructor
    · intro upper
      exact upper_transport change positive right (sameHalf.mp ((upper_transport_iff change positive left).mp upper))
    · intro upper
      exact upper_transport change positive left (sameHalf.mpr ((upper_transport_iff change positive right).mp upper))

/-- Positive parameter transport preserves and reflects the same strict cut comparison, including all ray cases. -/
theorem before_transport_iff (change : Pair.ParameterMap Rational source target) (positive : 0 < change.factor)
    (left right : Direction source) : Before (transport change left) (transport change right) ↔ Before left right := by
  constructor
  · intro ordered
    have recovered := before_transport change.inverse (Field.inv_pos_direct positive)
      (transport change left) (transport change right) ordered
    rewrite [transport_inverse, transport_inverse] at recovered
    exact recovered
  · exact before_transport change positive left right

/-- The actual retained product and left ray have unchanged integer branch count under positive transport. -/
theorem branchCarry_transport (change : Pair.ParameterMap Rational source target) (positive : 0 < change.factor)
    (left product : Direction source) :
    branchCarry (transport change left) (transport change product) = branchCarry left product := by
  by_cases crossing : Before product left
  · rewrite [branchCarry_of_before left product crossing,
      branchCarry_of_before _ _ ((before_transport_iff change positive product left).mpr crossing)]
    rfl
  · have noCrossing : ¬ Before (transport change product) (transport change left) :=
      fun ordered => crossing ((before_transport_iff change positive product left).mp ordered)
    rewrite [branchCarry_of_not_before _ _ noCrossing, branchCarry_of_not_before left product crossing]
    rfl

/-- Positive parameter transport preserves the computed carry of the original same-parameter direction product. -/
theorem carry_transport (change : Pair.ParameterMap Rational source target) (positive : 0 < change.factor)
    (sourcePositive : 0 < source) (targetPositive : 0 < target) (left right : Direction source) :
    carry targetPositive (transport change left) (transport change right) = carry sourcePositive left right := by
  unfold carry
  rewrite [← transport_multiply change sourcePositive targetPositive left right]
  exact branchCarry_transport change positive left (multiply sourcePositive left right)

end Purelib.Geometry.Rational.Plane.Turn.Direction
