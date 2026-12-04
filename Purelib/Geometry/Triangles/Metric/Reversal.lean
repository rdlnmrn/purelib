module

public import Purelib.Geometry.Triangles.Metric.Lifted
public import Purelib.Geometry.Plane.Metric.Reflection
public import Purelib.Data.Vector.Basic
import Purelib.Algebra.Group.Negation
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Signed reversal of original metric triangles

Reversing the cyclic vertex order conjugates each actual corner pair and
inverts its signed lift. It does not produce a positively oriented corner.
Reflecting the chart at the same time restores positive orientation while
preserving the original corner pairs and their retained parameter.
-/

public section

namespace Purelib.Geometry.Triangles.Metric

open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Geometry.Plane.Metric
open Purelib.Geometry.Plane.Point.Vector (displacement transform opposite)
open Purelib.Geometry.Plane.Point.Determinant (positionDeterminant)
open Purelib.Geometry.Rational.Plane.Turn (Direction Lifted)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)

attribute [local instance high] Purelib.Algebra.Group.Negation.subNegZeroMonoid

variable {form : Gram Rational} {a b c : Point Rational}

/-- Swapping the two original non-base vertices reverses the actual oriented area. -/
theorem determinant_reverse (a b c : Point Rational) :
    positionDeterminant (displacement a c) (displacement a b) =
      -positionDeterminant (displacement a b) (displacement a c) := by
  unfold positionDeterminant
  ring1

/-- Reversing the original corner's two incident vertices conjugates its actual metric pair. -/
theorem corner_reverse (form : Gram Rational) (a b c : Point Rational) :
    corner form a c b = (corner form a b c).conjugate := form.turn_reverse _ _

namespace Corner

/-- Read the actual reversed corner pair from the retained original turn cache. -/
theorem reversed_turn (value : Corner form a b c) : corner form a c b = value.turn.conjugate :=
  (corner_reverse form a b c).trans (congrArg Pair.conjugate value.turn_readback.symm)

/-- Swapping an admitted corner's original incident vertices violates positive orientation. -/
theorem reversed_not_positive (value : Corner form a b c) (reversed : Corner form a c b) : False := by
  have opposite := reversed.oriented
  rewrite [reversed.turn_readback, value.reversed_turn] at opposite
  change 0 < -value.turn.im at opposite
  have negative := Purelib.Data.Rat.Fraction.Order.Arithmetic.neg_lt_neg_direct value.oriented
  rewrite [neg_zero] at negative
  exact negative.not_gt opposite

/-- Read the actual signed inverse of an original corner lift, preserving its original positive parameter. -/
@[expose] def reversedLifted (positive : form.Positive) (value : Corner form a b c) : Lifted form.determinant :=
  (value.lifted positive).inverse

/-- The reversed signed lift projects to the conjugate of the same original normalized direction. -/
theorem reversedLifted_direction (positive : form.Positive) (value : Corner form a b c) :
    (value.reversedLifted positive).direction = value.direction.conjugate := rfl

/-- The actual reversed corner reads back from its signed inverse with the same original normalization factor. -/
theorem reversedLifted_readback (positive : form.Positive) (value : Corner form a b c) :
    corner form a c b = Pair.scale value.turn.l1Norm (value.reversedLifted positive).direction.value := by
  apply value.reversed_turn.trans
  apply (congrArg Pair.conjugate value.direction_readback).trans
  apply Pair.ext
  · rfl
  · change -(value.turn.l1Norm * value.direction.value.im) =
      value.turn.l1Norm * (-value.direction.value.im)
    ring1

/-- Reflection with vertex-order reversal adopts the same original turn and maps the swapped original vector caches. -/
@[expose] def reflectedReverse (value : Corner form a b c) :
    Corner form.reflected (transform Reflection.map.matrix a)
      (transform Reflection.map.matrix c) (transform Reflection.map.matrix b) :=
  let left := transform Reflection.map.matrix value.right
  let right := transform Reflection.map.matrix value.left
  { left
    left_eq := (congrArg (transform Reflection.map.matrix) value.right_eq).trans
      (Point.Vector.transform_displacement Reflection.map.matrix a c).symm
    right
    right_eq := (congrArg (transform Reflection.map.matrix) value.left_eq).trans
      (Point.Vector.transform_displacement Reflection.map.matrix a b).symm
    turn := value.turn
    turn_eq := value.turn_eq.trans (form.reflected_turn_reverse value.left value.right).symm
    oriented := value.oriented }

/-- The admitted reflected reversal consumes the exact original corner-pair cache. -/
theorem reflectedReverse_turn (value : Corner form a b c) : value.reflectedReverse.turn = value.turn := rfl

/-- The admitted reflected reversal retains the original normalized corner direction. -/
theorem reflectedReverse_direction (value : Corner form a b c) :
    value.reflectedReverse.direction = value.direction := rfl

/-- The admitted reflected reversal preserves the actual original positive lifted corner. -/
theorem reflectedReverse_lifted (positive : form.Positive) (value : Corner form a b c) :
    value.reflectedReverse.lifted (form.reflected_positive positive) = value.lifted positive := rfl

end Corner

namespace Dissection

/-- The reversed cyclic corner positions follow the original vertex occurrences in order zero, two, one. -/
@[expose] def reversedCorner (position : Fin 3) : Fin 3 :=
  if position.val = 0 then 0 else if position.val = 1 then 2 else 1

/-- The reversed outgoing edges follow the original opposite edge occurrences in order two, one, zero. -/
@[expose] def reversedEdge (position : Fin 3) : Fin 3 :=
  if position.val = 0 then 2 else if position.val = 1 then 1 else 0

/-- Each retained three-corner position is one of the three original occurrences. -/
private theorem position_cases (position : Fin 3) : position = 0 ∨ position = 1 ∨ position = 2 := by
  by_cases first : position.val = 0
  · exact .inl (Fin.ext first)
  · by_cases second : position.val = 1
    · exact .inr (.inl (Fin.ext second))
    · have bound := position.isLt
      exact .inr (.inr (Fin.ext (by omega0)))

/-- The next cyclic triangle presentation starts at the original second corner. -/
@[expose] def cycledCorner (position : Fin 3) : Fin 3 :=
  if position.val = 0 then 1 else if position.val = 1 then 2 else 0

/-- Cyclically relabel the original triangle while adopting its exact original corner caches. -/
@[expose] def cycle (positive : form.Positive) (value : Dissection form a b c) : Dissection form b c a :=
  let first := value.second
  let second := value.third
  let third := value.first
  { first, second, third
    partition := by
      have orientation := first.oriented
      rewrite [first.turn_readback] at orientation
      change 0 < positionDeterminant (displacement b c) (displacement b a) at orientation
      intro vector
      rewrite [first.left_eq, first.right_eq, second.left_eq, second.right_eq, third.left_eq, third.right_eq]
      exact corner_partition form positive b c a vector orientation }

/-- Every cyclically relabeled original corner reads the same retained pair at its new occurrence position. -/
theorem cycle_turnAt (positive : form.Positive) (value : Dissection form a b c) (position : Fin 3) :
    (value.cycle positive).turnAt position = value.turnAt (cycledCorner position) := by
  rcases position_cases position with first | second | third
  · cases first; rfl
  · cases second; rfl
  · cases third; rfl

/-- Every cyclically relabeled direction reads the same normalized original corner occurrence. -/
theorem cycle_directionAt (positive : form.Positive) (value : Dissection form a b c) (position : Fin 3) :
    (value.cycle positive).directionAt position = value.directionAt (cycledCorner position) := by
  rcases position_cases position with first | second | third
  · cases first; rfl
  · cases second; rfl
  · cases third; rfl

/-- The cyclically relabeled outgoing edge reads the same retained original edge at its new occurrence position. -/
theorem cycle_edgeVectorAt (positive : form.Positive) (value : Dissection form a b c) (position : Fin 3) :
    (value.cycle positive).edgeVectorAt position = value.edgeVectorAt (cycledCorner position) := by
  rcases position_cases position with first | second | third
  · cases first; rfl
  · cases second; rfl
  · cases third; rfl

/-- Cyclic relabeling preserves the actual original positive lifted triangle sum. -/
theorem cycle_liftedSum (positive : form.Positive) (value : Dissection form a b c) :
    (value.cycle positive).liftedSum positive = value.liftedSum positive := by
  unfold liftedSum
  change Lifted.compose (Lifted.compose (value.second.lifted positive) (value.third.lifted positive))
    (value.first.lifted positive) = _
  rewrite [Lifted.compose_comm (Lifted.compose (value.second.lifted positive) (value.third.lifted positive))
    (value.first.lifted positive), ← Lifted.compose_assoc]
  rfl

/-- Reversing the original cyclic corner positions twice recovers the same original occurrence. -/
theorem reversedCorner_involution (position : Fin 3) : reversedCorner (reversedCorner position) = position := by
  rcases position_cases position with first | second | third
  · cases first; rfl
  · cases second; rfl
  · cases third; rfl

/-- Reversing the original boundary-edge positions twice recovers the same original edge occurrence. -/
theorem reversedEdge_involution (position : Fin 3) : reversedEdge (reversedEdge position) = position := by
  rcases position_cases position with first | second | third
  · cases first; rfl
  · cases second; rfl
  · cases third; rfl

/-- Reflection and vertex-order reversal retain all three original corner caches in reversed cyclic order. -/
@[expose] def reflectedReverse (positive : form.Positive) (value : Dissection form a b c) :
    Dissection form.reflected (transform Reflection.map.matrix a)
      (transform Reflection.map.matrix c) (transform Reflection.map.matrix b) :=
  let first := value.first.reflectedReverse
  let second := value.third.reflectedReverse
  let third := value.second.reflectedReverse
  { first, second, third
    partition := by
      have orientation := first.oriented
      rewrite [first.turn_readback] at orientation
      change 0 < positionDeterminant (displacement (transform Reflection.map.matrix a)
        (transform Reflection.map.matrix c)) (displacement (transform Reflection.map.matrix a)
          (transform Reflection.map.matrix b)) at orientation
      intro vector
      rewrite [first.left_eq, first.right_eq, second.left_eq, second.right_eq, third.left_eq, third.right_eq]
      exact corner_partition form.reflected (form.reflected_positive positive) _ _ _ vector orientation }

/-- The admitted reflected reversal keeps the original first actual corner-pair cache. -/
theorem reflectedReverse_first (positive : form.Positive) (value : Dissection form a b c) :
    (value.reflectedReverse positive).first.turn = value.first.turn := rfl

/-- The admitted reflected reversal's second turn is the same original third-corner cache. -/
theorem reflectedReverse_second (positive : form.Positive) (value : Dissection form a b c) :
    (value.reflectedReverse positive).second.turn = value.third.turn := rfl

/-- The admitted reflected reversal's third turn is the same original second-corner cache. -/
theorem reflectedReverse_third (positive : form.Positive) (value : Dissection form a b c) :
    (value.reflectedReverse positive).third.turn = value.second.turn := rfl

/-- Every admitted reflected corner reads the exact original pair at its retained reversed occurrence. -/
theorem reflectedReverse_turnAt (positive : form.Positive) (value : Dissection form a b c) (position : Fin 3) :
    (value.reflectedReverse positive).turnAt position = value.turnAt (reversedCorner position) := by
  rcases position_cases position with first | second | third
  · cases first; rfl
  · cases second; rfl
  · cases third; rfl

/-- Every admitted reflected direction reads the same original normalized corner at its retained reversed occurrence. -/
theorem reflectedReverse_directionAt (positive : form.Positive) (value : Dissection form a b c) (position : Fin 3) :
    (value.reflectedReverse positive).directionAt position = value.directionAt (reversedCorner position) := by
  rcases position_cases position with first | second | third
  · cases first; rfl
  · cases second; rfl
  · cases third; rfl

/-- Each admitted reversed outgoing edge is the actual reflected opposite of its retained original edge occurrence. -/
theorem reflectedReverse_edgeVectorAt (positive : form.Positive) (value : Dissection form a b c)
    (position : Fin 3) :
    (value.reflectedReverse positive).edgeVectorAt position =
      opposite (transform Reflection.map.matrix (value.edgeVectorAt (reversedEdge position))) := by
  rcases position_cases position with first | second | third
  · cases first
    change transform Reflection.map.matrix value.first.right =
      opposite (transform Reflection.map.matrix value.third.left)
    exact (congrArg (transform Reflection.map.matrix) value.seams.1.symm).trans
      (Point.Vector.transform_opposite _ _)
  · cases second
    change transform Reflection.map.matrix value.third.right =
      opposite (transform Reflection.map.matrix value.second.left)
    have incoming := congrArg opposite value.seams.2.1
    rewrite [Point.Vector.opposite_opposite] at incoming
    exact (congrArg (transform Reflection.map.matrix) incoming).trans (Point.Vector.transform_opposite _ _)
  · cases third
    change transform Reflection.map.matrix value.second.right =
      opposite (transform Reflection.map.matrix value.first.left)
    exact (congrArg (transform Reflection.map.matrix) value.seams.2.2).trans
      (Point.Vector.transform_opposite _ _)

/-- The admitted reflected reversal preserves the original actual lifted triangle sum. -/
theorem reflectedReverse_liftedSum (positive : form.Positive) (value : Dissection form a b c) :
    (value.reflectedReverse positive).liftedSum (form.reflected_positive positive) = value.liftedSum positive := by
  unfold liftedSum
  change Lifted.compose (Lifted.compose (value.first.lifted positive) (value.third.lifted positive))
    (value.second.lifted positive) =
      Lifted.compose (Lifted.compose (value.first.lifted positive) (value.second.lifted positive))
        (value.third.lifted positive)
  rewrite [Lifted.compose_assoc, Lifted.compose_comm (value.third.lifted positive) (value.second.lifted positive),
    ← Lifted.compose_assoc]
  rfl

set_option genInjectivity false in
/-- A signed reversed triangle view retaining its original dissection and adopted original direction caches.

The reversed word is the original vertex order zero, two, one. Its cached
signed lifts are actual inverses; the positive-only corner records remain
with the unchanged original dissection rather than being relabeled as valid.
-/
structure Reversal (form : Gram Rational) (positive : form.Positive) (a b c : Point Rational) where
  /-- The complete original three-corner owner and its half-open partition. -/
  original : Dissection form a b c
  /-- The adopted original direction cache, before any reversed occurrence selection. -/
  directions : VectorData (Direction form.determinant) 3
  /-- The retained cache reads each same original actual corner. -/
  direction_eq : ∀ position, directions position = original.directionAt position
  /-- The actual signed reversed lifts, computed once in reversed cyclic order. -/
  lifts : VectorData (Lifted form.determinant) 3
  /-- Every signed lift is the inverse of the same original selected cached positive corner. -/
  lift_eq : ∀ position, lifts position =
    (Lifted.positiveTurn positive.2 (directions (reversedCorner position))).inverse

constructive_injectivity Reversal

namespace Reversal

/-- Adopt the original dissection and exact original direction cache before computing its signed inverses. -/
@[expose] def ofDirections (positive : form.Positive) (original : Dissection form a b c)
    (directions : VectorData (Direction form.determinant) 3)
    (direction_eq : ∀ position, directions position = original.directionAt position) : Reversal form positive a b c :=
  let lifts := vectorOfFn (fun position =>
    (Lifted.positiveTurn positive.2 (directions (reversedCorner position))).inverse)
  ⟨original, directions, direction_eq, lifts, vectorOfFn_apply _⟩

/-- Construct a signed reversal by materializing each original dissection direction once and adopting that cache. -/
@[expose] def ofDissection (positive : form.Positive) (original : Dissection form a b c) :
    Reversal form positive a b c :=
  let directions := vectorOfFn original.directionAt
  ofDirections positive original directions (vectorOfFn_apply original.directionAt)

/-- The actual raw corner pair at its reversed original cyclic occurrence is read from the same original cache. -/
@[expose] def turnAt {positive : form.Positive} (value : Reversal form positive a b c) (position : Fin 3) :
    Pair Rational form.determinant := (value.original.turnAt (reversedCorner position)).conjugate

/-- Each signed reversed lift reads the actual original reversed pair with the unchanged positive L1 factor. -/
theorem lift_readback {positive : form.Positive} (value : Reversal form positive a b c) (position : Fin 3) :
    value.turnAt position = Pair.scale (value.original.turnAt (reversedCorner position)).l1Norm
      (value.lifts position).direction.value := by
  have readback := Direction.ofPair_rescale (value.original.turnAt (reversedCorner position))
    (value.original.turnAt_nonzero (reversedCorner position))
  change value.original.turnAt (reversedCorner position) =
    Pair.scale (value.original.turnAt (reversedCorner position)).l1Norm
      (value.original.directionAt (reversedCorner position)).value at readback
  rewrite [← value.direction_eq (reversedCorner position)] at readback
  rewrite [value.lift_eq position]
  change (value.original.turnAt (reversedCorner position)).conjugate =
    Pair.scale (value.original.turnAt (reversedCorner position)).l1Norm
      (value.directions (reversedCorner position)).value.conjugate
  apply (congrArg Pair.conjugate readback).trans
  apply Pair.ext
  · rfl
  · change -((value.original.turnAt (reversedCorner position)).l1Norm *
      (value.directions (reversedCorner position)).value.im) =
        (value.original.turnAt (reversedCorner position)).l1Norm *
          (-(value.directions (reversedCorner position)).value.im)
    ring1

/-- The actual reversed first vertex reads the conjugate of the original first corner. -/
theorem turnAt_first {positive : form.Positive} (value : Reversal form positive a b c) :
    value.turnAt 0 = corner form a c b := value.original.first.reversed_turn.symm

/-- The actual reversed second vertex reads the conjugate of the original third corner. -/
theorem turnAt_second {positive : form.Positive} (value : Reversal form positive a b c) :
    value.turnAt 1 = corner form c b a := value.original.third.reversed_turn.symm

/-- The actual reversed third vertex reads the conjugate of the original second corner. -/
theorem turnAt_third {positive : form.Positive} (value : Reversal form positive a b c) :
    value.turnAt 2 = corner form b a c := value.original.second.reversed_turn.symm

/-- Compose the actual cached signed lifts along the reversed original cyclic word. -/
@[expose] def liftedSum {positive : form.Positive} (value : Reversal form positive a b c) : Lifted form.determinant :=
  Lifted.compose (Lifted.compose (value.lifts 0) (value.lifts 1)) (value.lifts 2)

/-- The signed reversed sum is the actual inverse of the same original triangle's lifted sum. -/
theorem liftedSum_inverse {positive : form.Positive} (value : Reversal form positive a b c) :
    value.liftedSum = (value.original.liftedSum positive).inverse := by
  dsimp only [liftedSum]
  rewrite [value.lift_eq 0, value.lift_eq 1, value.lift_eq 2]
  change Lifted.compose
      (Lifted.compose (Lifted.positiveTurn positive.2 (value.directions 0)).inverse
        (Lifted.positiveTurn positive.2 (value.directions 2)).inverse)
      (Lifted.positiveTurn positive.2 (value.directions 1)).inverse = _
  rewrite [value.direction_eq 0, value.direction_eq 2, value.direction_eq 1,
    directionAt_first, directionAt_third, directionAt_second]
  change Lifted.compose
      (Lifted.compose (value.original.first.lifted positive).inverse (value.original.third.lifted positive).inverse)
      (value.original.second.lifted positive).inverse = _
  rewrite [Lifted.compose_assoc,
    Lifted.compose_comm (value.original.third.lifted positive).inverse (value.original.second.lifted positive).inverse,
    ← Lifted.compose_assoc]
  unfold Dissection.liftedSum
  rewrite [Lifted.inverse_compose_eq, Lifted.inverse_compose_eq]
  rfl

/-- Reversing the actual original triangle gives the signed negative half turn, including its inverse winding. -/
theorem liftedSum_eq_negative_halfTurn {positive : form.Positive} (value : Reversal form positive a b c) :
    value.liftedSum = (Lifted.halfTurn positive.2).inverse := by
  rewrite [value.liftedSum_inverse, value.original.liftedSum_eq_halfTurn positive]
  rfl

end Reversal

end Dissection

end Purelib.Geometry.Triangles.Metric
