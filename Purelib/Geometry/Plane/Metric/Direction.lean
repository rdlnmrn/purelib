module
public import Purelib.Geometry.Plane.Sector.Dissection

public import Purelib.Geometry.Plane.Metric.Positive
public import Purelib.Geometry.Rational.Plane.Turn.Direction.Order
public import Purelib.Geometry.Plane.Point.Vector
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Algebra.Group.Negation
import Purelib.Tactic.Ring

/-!
# Normalized directions in original Gram charts

Nonzero original vectors give canonical metric turns in the form's own
determinant parameter. Successive turns compose with a positive intermediate
quadrance scale. Directions from a shared original vector preserve target
orientation, giving exact cut comparisons inside its positive half plane.
-/

public section

namespace Purelib.Geometry.Plane.Metric.Gram

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Algebra.Quadratic
open Purelib.Geometry.Rational.Plane.Turn (Direction)
open Purelib.Geometry.Plane.Point.Vector (opposite scale)
open Purelib.Geometry.Plane.Point.Determinant (positionDeterminant)

attribute [local instance high] Purelib.Algebra.Group.Negation.subNegZeroMonoid

/-- Normalize the actual metric turn between two supplied nonzero original vectors. -/
@[expose] def direction (form : Gram Rational) (positive : form.Positive) (left right : Point Rational)
    (leftNonzero : left ≠ ⟨0, 0⟩) (rightNonzero : right ≠ ⟨0, 0⟩) : Direction form.determinant :=
  let turn := form.turn left right
  Direction.ofPair turn (form.turn_ne_zero positive left right leftNonzero rightNonzero)

/-- The same original nonzero vector gives the included initial direction in its positive metric. -/
theorem direction_self (form : Gram Rational) (positive : form.Positive) (vector : Point Rational)
    (nonzero : vector ≠ ⟨0, 0⟩) : form.direction positive vector vector nonzero nonzero = Direction.one := by
  have paired : form.turn vector vector = Pair.scalar (form.quadrance vector) := by
    apply Pair.ext
    · rfl
    · unfold turn Point.Determinant.positionDeterminant Pair.scalar
      ring1
  apply Direction.ext
  change Direction.normalizedPair (form.turn vector vector) = Direction.one.value
  rewrite [paired]
  exact congrArg Direction.value (Direction.ofPair_scalar _ (form.quadrance_pos positive vector nonzero))

/-- Positive independent rescalings of both rays preserve the same original metric direction. -/
theorem direction_scale (form : Gram Rational) (positive : form.Positive) (left right : Point Rational)
    (leftNonzero : left ≠ ⟨0, 0⟩) (rightNonzero : right ≠ ⟨0, 0⟩)
    {first last : Rational} (firstPositive : 0 < first) (lastPositive : 0 < last)
    (firstNonzero : scale first left ≠ ⟨0, 0⟩) (lastNonzero : scale last right ≠ ⟨0, 0⟩) :
    form.direction positive (scale first left) (scale last right) firstNonzero lastNonzero =
      form.direction positive left right leftNonzero rightNonzero := by
  have turn : form.turn (scale first left) (scale last right) = Pair.scale (first * last) (form.turn left right) := by
    apply Pair.ext <;> dsimp only [turn, pairing, positionDeterminant, scale, Pair.scale] <;> ring1
  apply Direction.ext
  change Direction.normalizedPair (form.turn (scale first left) (scale last right)) =
    Direction.normalizedPair (form.turn left right)
  rw [turn]
  exact congrArg Direction.value (Direction.ofPair_scale _ (Arithmetic.mul_pos_direct firstPositive lastPositive)
    (form.turn left right) (form.turn_ne_zero positive _ _ leftNonzero rightNonzero))

/-- The same-parameter normalized direction of successive turns is the normalized direct turn. -/
theorem direction_compose (form : Gram Rational) (positive : form.Positive) (first middle last : Point Rational)
    (firstNonzero : first ≠ ⟨0, 0⟩) (middleNonzero : middle ≠ ⟨0, 0⟩) (lastNonzero : last ≠ ⟨0, 0⟩) :
    Direction.multiply positive.2 (form.direction positive first middle firstNonzero middleNonzero)
        (form.direction positive middle last middleNonzero lastNonzero) =
      form.direction positive first last firstNonzero lastNonzero := by
  have firstTurn := form.turn_ne_zero positive first middle firstNonzero middleNonzero
  have lastTurn := form.turn_ne_zero positive middle last middleNonzero lastNonzero
  have directTurn := form.turn_ne_zero positive first last firstNonzero lastNonzero
  have normalizedProduct := Direction.ofPair_mul positive.2 (form.turn first middle) (form.turn middle last)
    firstTurn lastTurn
  have factorPositive := form.quadrance_pos positive middle middleNonzero
  have normalizedScale := Direction.ofPair_scale (form.quadrance middle) factorPositive
    (form.turn first last) directTurn
  have productNonzero := Pair.mul_ne_zero_of_pos_parameter positive.2 _ _ firstTurn lastTurn
  have scaledNonzero := Direction.scale_nonzero (form.quadrance middle) factorPositive (form.turn first last) directTurn
  have normalizedTurn := Direction.ofPair_congr productNonzero scaledNonzero (form.turn_compose first middle last)
  exact normalizedProduct.trans (normalizedTurn.trans normalizedScale)

/-- A positively oriented original pair has normalized direction strictly inside the first half plane. -/
theorem direction_im_pos (form : Gram Rational) (positive : form.Positive) (left right : Point Rational)
    (leftNonzero : left ≠ ⟨0, 0⟩) (rightNonzero : right ≠ ⟨0, 0⟩)
    (orientation : 0 < positionDeterminant left right) :
    0 < (form.direction positive left right leftNonzero rightNonzero).value.im := by
  have length := (form.turn left right).l1Norm_pos
    (form.turn_ne_zero positive left right leftNonzero rightNonzero)
  change 0 < (form.turn left right).l1Norm⁻¹ * positionDeterminant left right
  exact Arithmetic.mul_pos_direct (Field.inv_pos_direct length) orientation

/-- Directions from one original vector have the exact determinant scale of their two retained normalizations. -/
theorem direction_cross (form : Gram Rational) (positive : form.Positive) (base left right : Point Rational)
    (baseNonzero : base ≠ ⟨0, 0⟩) (leftNonzero : left ≠ ⟨0, 0⟩) (rightNonzero : right ≠ ⟨0, 0⟩) :
    Direction.cross (form.direction positive base left baseNonzero leftNonzero)
        (form.direction positive base right baseNonzero rightNonzero) =
      (form.turn base left).l1Norm⁻¹ * (form.turn base right).l1Norm⁻¹ *
        form.quadrance base * positionDeterminant left right := by
  unfold direction
  rewrite [Direction.cross_ofPair, form.turn_determinant]
  ring1

/-- Shared-source normalized directions retain strict target orientation in a positive original metric. -/
theorem direction_cross_pos (form : Gram Rational) (positive : form.Positive) (base left right : Point Rational)
    (baseNonzero : base ≠ ⟨0, 0⟩) (leftNonzero : left ≠ ⟨0, 0⟩) (rightNonzero : right ≠ ⟨0, 0⟩)
    (orientation : 0 < positionDeterminant left right) :
    0 < Direction.cross (form.direction positive base left baseNonzero leftNonzero)
      (form.direction positive base right baseNonzero rightNonzero) := by
  rewrite [form.direction_cross]
  have leftLength := (form.turn base left).l1Norm_pos (form.turn_ne_zero positive _ _ baseNonzero leftNonzero)
  have rightLength := (form.turn base right).l1Norm_pos (form.turn_ne_zero positive _ _ baseNonzero rightNonzero)
  exact Arithmetic.mul_pos_direct
    (Arithmetic.mul_pos_direct
      (Arithmetic.mul_pos_direct (Field.inv_pos_direct leftLength) (Field.inv_pos_direct rightLength))
      (form.quadrance_pos positive base baseNonzero)) orientation

/-- The normalized turn to the original opposite vector is the canonical positive half-turn direction. -/
theorem direction_opposite (form : Gram Rational) (positive : form.Positive) (vector : Point Rational)
    (nonzero : vector ≠ ⟨0, 0⟩) (oppositeNonzero : opposite vector ≠ ⟨0, 0⟩) :
    form.direction positive vector (opposite vector) nonzero oppositeNonzero = Direction.one.opposite := by
  have quadrance := form.quadrance_pos positive vector nonzero
  have scalarNonzero := Direction.scalar_nonzero (parameter := form.determinant) (form.quadrance vector) quadrance.ne'
  have normalizedNegative := Direction.ofPair_neg (Pair.scalar (form.quadrance vector)) scalarNonzero
  have normalizedScalar := Direction.ofPair_scalar (parameter := form.determinant) (form.quadrance vector) quadrance
  apply Direction.ext
  change Direction.normalizedPair (form.turn vector (opposite vector)) = Direction.one.opposite.value
  unfold opposite
  rewrite [form.turn_opposite, Pair.scalar_neg]
  exact congrArg Direction.value (normalizedNegative.trans (congrArg Direction.opposite normalizedScalar))

end Purelib.Geometry.Plane.Metric.Gram

public section

namespace Purelib.Geometry.Plane.Metric.Gram

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Algebra.Field (ExplicitField)
open Purelib.Geometry.Rational.Plane.Turn (Direction)
open Point.Determinant (positionDeterminant)

/-- The original normalized metric direction has exactly its original half-open geometric half-plane test.

Both supplied nonzero vectors and their positive Gram owner remain operands.
The original turn's positive L1 normalization preserves the strict sign and
zero boundary, so the initial and opposite axis conventions are retained.
-/
theorem direction_upper (form : Gram Rational) (positive : form.Positive) (first vector : Point Rational)
    (firstNonzero : first ≠ ⟨0, 0⟩) (vectorNonzero : vector ≠ ⟨0, 0⟩) :
    (form.direction positive first vector firstNonzero vectorNonzero).Upper ↔
      Sector.HalfTurnContains form first vector := by
  let reading := form.direction positive first vector firstNonzero vectorNonzero
  let length := (form.turn first vector).l1Norm
  have lengthPositive : 0 < length :=
    (form.turn first vector).l1Norm_pos (form.turn_ne_zero positive first vector firstNonzero vectorNonzero)
  have scaled : form.turn first vector = Pair.scale length reading.value :=
    Direction.ofPair_rescale (form.turn first vector)
      (form.turn_ne_zero positive first vector firstNonzero vectorNonzero)
  have imaginary : positionDeterminant first vector = length * reading.value.im := congrArg Pair.im scaled
  have real : form.pairing first vector = length * reading.value.re := congrArg Pair.re scaled
  change (0 < reading.value.im ∨ reading.value.im = 0 ∧ 0 < reading.value.re) ↔
    (0 < positionDeterminant first vector ∨ positionDeterminant first vector = 0 ∧
      0 < form.pairing first vector)
  rewrite [imaginary, real]
  constructor
  · intro upper
    rcases upper with strict | ⟨zero, initial⟩
    · exact .inl (Arithmetic.mul_pos_direct lengthPositive strict)
    · refine .inr ⟨?_, Arithmetic.mul_pos_direct lengthPositive initial⟩
      rewrite [zero, mul_zero]
      rfl
  · intro halfPlane
    rcases halfPlane with strict | ⟨zero, initial⟩
    · exact .inl (Arithmetic.pos_of_mul_pos_right_direct strict lengthPositive.le)
    · exact .inr ⟨ExplicitField.eq_zero_of_mul_eq_zero_left lengthPositive.ne' zero,
        Arithmetic.pos_of_mul_pos_right_direct initial lengthPositive.le⟩

/-- Reversing the original first metric ray gives the opposite of its same original normalized direction.

The actual bilinear turn negates before normalization. Both independent
nonzero ray witnesses are retained; no lifted turn or winding is inferred.
-/
theorem direction_opposite_left (form : Gram Rational) (positive : form.Positive) (first vector : Point Rational)
    (firstNonzero : first ≠ ⟨0, 0⟩) (oppositeNonzero : Point.Vector.opposite first ≠ ⟨0, 0⟩)
    (vectorNonzero : vector ≠ ⟨0, 0⟩) :
    form.direction positive (Point.Vector.opposite first) vector oppositeNonzero vectorNonzero =
      (form.direction positive first vector firstNonzero vectorNonzero).opposite := by
  have actual : form.turn (Point.Vector.opposite first) vector =
      Pair.scale (-1) (form.turn first vector) := by
    apply Pair.ext <;>
      dsimp only [turn, pairing, positionDeterminant, Point.Vector.opposite, Pair.scale] <;> ring1
  have firstTurn := form.turn_ne_zero positive first vector firstNonzero vectorNonzero
  have oppositeTurn := form.turn_ne_zero positive (Point.Vector.opposite first) vector oppositeNonzero vectorNonzero
  have scaledTurn := Direction.scale_nonzero_of_ne (-1) (by decide) (form.turn first vector) firstTurn
  have reversed := Direction.ofPair_scale_of_neg (-1) (by decide) (form.turn first vector) firstTurn
  exact (Direction.ofPair_congr oppositeTurn scaledTurn actual).trans reversed

end Purelib.Geometry.Plane.Metric.Gram

end
