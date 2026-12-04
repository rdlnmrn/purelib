module

public import Purelib.Geometry.Triangles.Metric
public import Purelib.Geometry.Rational.Plane.Turn.Direction
public import Purelib.Geometry.Plane.Metric.Direction
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic

/-!
# Canonical directions of retained metric corners

The normalization consumes the original corner's cached turn. Its pair
parameter remains the determinant of that same Gram form, and readback
recovers the retained turn by its positive rational L1 scale.
-/

public section

namespace Purelib.Geometry.Triangles.Metric.Corner

open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Geometry.Rational.Plane.Turn (Direction)
open Purelib.Algebra.Quadratic
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point.Vector (displacement)
open Purelib.Geometry.Plane.Point.Determinant (positionDeterminant)
open Purelib.Data.Rat.Fraction.Order

variable {form : Gram Rational} {a b c : Point Rational}

/-- The retained corner's positive orientation proves that both of its actual cached vectors are nonzero. -/
theorem vectors_nonzero (corner : Corner form a b c) : corner.left ≠ ⟨0, 0⟩ ∧ corner.right ≠ ⟨0, 0⟩ := by
  have orientation := corner.oriented
  rewrite [corner.turn_readback] at orientation
  change 0 < positionDeterminant (displacement a b) (displacement a c) at orientation
  have original := corner_vectors_nonzero a b c orientation
  constructor
  · rewrite [corner.left_eq]
    exact original.1
  · rewrite [corner.right_eq]
    exact original.2

/-- Normalize the original cached metric turn in its retained Gram determinant parameter. -/
@[expose] def direction (corner : Corner form a b c) : Direction form.determinant :=
  Direction.ofPair corner.turn corner.turn_ne_zero

/-- The original cached metric turn is a positive rational scale of its canonical direction. -/
theorem direction_readback (corner : Corner form a b c) :
    corner.turn = Pair.scale corner.turn.l1Norm corner.direction.value :=
  Direction.ofPair_rescale corner.turn corner.turn_ne_zero

/-- The normalization scale of the original retained corner is strictly positive. -/
theorem direction_scale_pos (corner : Corner form a b c) : 0 < corner.turn.l1Norm :=
  corner.turn.l1Norm_pos corner.turn_ne_zero

/-- The retained corner direction agrees with the original metric turn on those same cached vectors. -/
theorem direction_eq (positive : form.Positive) (corner : Corner form a b c) :
    corner.direction = form.direction positive corner.left corner.right
      corner.vectors_nonzero.1 corner.vectors_nonzero.2 :=
  Direction.ext (congrArg Direction.normalizedPair corner.turn_eq)

/-- The actual positive original corner retains its strictly positive imaginary coordinate after normalization. -/
theorem direction_im_pos (corner : Corner form a b c) : 0 < corner.direction.value.im :=
  Arithmetic.mul_pos_direct (Field.inv_pos_direct corner.direction_scale_pos) corner.oriented

end Purelib.Geometry.Triangles.Metric.Corner

namespace Purelib.Geometry.Triangles.Metric.Dissection

open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Rational.Plane.Turn (Direction)
open Purelib.Data.Rat.Fraction (Rational)

variable {form : Gram Rational} {a b c : Point Rational}

/-- Every selected original outgoing edge vector is nonzero by its cached corner orientation. -/
theorem edgeVectorAt_nonzero (value : Dissection form a b c) (position : Fin 3) :
    value.edgeVectorAt position ≠ ⟨0, 0⟩ := by
  unfold edgeVectorAt
  split
  · exact value.first.vectors_nonzero.1
  · split
    · exact value.second.vectors_nonzero.1
    · exact value.third.vectors_nonzero.1

/-- Every selected original incoming ray is nonzero by that same cached corner orientation. -/
theorem rightVectorAt_nonzero (value : Dissection form a b c) (position : Fin 3) :
    value.rightVectorAt position ≠ ⟨0, 0⟩ := by
  unfold rightVectorAt
  split
  · exact value.first.vectors_nonzero.2
  · split
    · exact value.second.vectors_nonzero.2
    · exact value.third.vectors_nonzero.2

/-- Every original cyclic dissection corner has positive area between its same cached outgoing and incoming rays.

The selected original corner's orientation and retained turn readback
supply the determinant directly; no normalized direction or candidate turn
is an input.
-/
theorem edge_orientation (value : Dissection form a b c) (position : Fin 3) :
    0 < Point.Determinant.positionDeterminant (value.edgeVectorAt position) (value.rightVectorAt position) := by
  change 0 < (form.turn (value.edgeVectorAt position) (value.rightVectorAt position)).im
  rewrite [← value.turnAt_eq position]
  unfold turnAt
  split
  · exact value.first.oriented
  · split
    · exact value.second.oriented
    · exact value.third.oriented

/-- Read the canonical direction of the same retained cyclic corner cache. -/
@[expose] def directionAt (value : Dissection form a b c) (position : Fin 3) : Direction form.determinant :=
  Direction.ofPair (value.turnAt position) (value.turnAt_nonzero position)

/-- The selected cached direction is the original metric direction between the same two retained corner rays. -/
theorem directionAt_eq (value : Dissection form a b c) (positive : form.Positive) (position : Fin 3) :
    value.directionAt position = form.direction positive (value.edgeVectorAt position) (value.rightVectorAt position)
      (value.edgeVectorAt_nonzero position) (value.rightVectorAt_nonzero position) :=
  Direction.ext (congrArg Direction.normalizedPair (value.turnAt_eq position))

/-- The direction at position zero is the original first corner direction. -/
theorem directionAt_first (value : Dissection form a b c) : value.directionAt 0 = value.first.direction := rfl

/-- The direction at position one is the original second corner direction. -/
theorem directionAt_second (value : Dissection form a b c) : value.directionAt 1 = value.second.direction := rfl

/-- The direction at position two is the original third corner direction. -/
theorem directionAt_third (value : Dissection form a b c) : value.directionAt 2 = value.third.direction := rfl

/-- Every actual selected cyclic corner retains its positive imaginary direction coordinate. -/
theorem directionAt_im_pos (value : Dissection form a b c) (position : Fin 3) :
    0 < (value.directionAt position).value.im := by
  unfold directionAt turnAt
  split
  · exact value.first.direction_im_pos
  · split
    · exact value.second.direction_im_pos
    · exact value.third.direction_im_pos

end Purelib.Geometry.Triangles.Metric.Dissection
