module

public import Purelib.Geometry.Plane.Metric.Direction
public import Purelib.Geometry.Rational.Plane.Turn.Lifted

/-!
# Lifted dissection of original metric sectors

An internal ray between the actual bounding rays splits a positive sector.
The projected composition follows the same intermediate vector, and its
strict position proves that the half-open branch carry is zero.
-/

public section

namespace Purelib.Geometry.Plane.Metric.Gram

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational.Plane.Turn (Direction Lifted)
open Point.Determinant (positionDeterminant)
open Point.Vector (opposite)

/-- An actual intermediate vector on the positive side of an original ray splits its positive metric half turn.

The normalized product terminates at the opposite original ray. Positive
orientation places the intermediate direction before that opposite ray,
so the computed half-open branch carry is zero.
-/
theorem positiveTurn_half (form : Gram Rational) (positive : form.Positive) (first middle : Point Rational)
    (firstNonzero : first ≠ ⟨0, 0⟩) (middleNonzero : middle ≠ ⟨0, 0⟩)
    (oppositeNonzero : opposite first ≠ ⟨0, 0⟩)
    (oriented : 0 < positionDeterminant first middle) :
    Lifted.compose
      (Lifted.positiveTurn positive.2 (form.direction positive first middle firstNonzero middleNonzero))
      (Lifted.positiveTurn positive.2
        (form.direction positive middle (opposite first) middleNonzero oppositeNonzero)) =
      Lifted.halfTurn positive.2 := by
  let initial := form.direction positive first middle firstNonzero middleNonzero
  let remaining := form.direction positive middle (opposite first) middleNonzero oppositeNonzero
  have product : Direction.multiply positive.2 initial remaining = Direction.one.opposite :=
    (form.direction_compose positive first middle (opposite first) firstNonzero middleNonzero oppositeNonzero).trans
      (form.direction_opposite positive first firstNonzero oppositeNonzero)
  have ordered : Direction.Before initial Direction.one.opposite := .inl
    ⟨.inl (form.direction_im_pos positive first middle firstNonzero middleNonzero oriented),
      Direction.not_upper_opposite_one⟩
  have carry : Direction.carry positive.2 initial remaining = 0 := by
    dsimp only [Direction.carry]
    rewrite [product]
    exact Direction.branchCarry_of_not_before initial Direction.one.opposite
      (Direction.before_asymm initial Direction.one.opposite ordered)
  apply Lifted.ext
  · exact product
  · change 0 + 0 + Direction.carry positive.2 initial remaining = 0
    rewrite [carry]
    rfl

/-- The four actual positive metric turns of two oriented rays and their opposites retain one complete turn.

Each pair of successive turns follows its original intermediate vector and
ends at the actual opposite ray. The two derived half turns compose with
their genuine integer carry to one full turn in the same Gram parameter.
-/
theorem positiveTurn_antipodal (form : Gram Rational) (positive : form.Positive) (first middle : Point Rational)
    (firstNonzero : first ≠ ⟨0, 0⟩) (middleNonzero : middle ≠ ⟨0, 0⟩)
    (firstOppositeNonzero : opposite first ≠ ⟨0, 0⟩) (middleOppositeNonzero : opposite middle ≠ ⟨0, 0⟩)
    (oriented : 0 < positionDeterminant first middle) :
    Lifted.compose
      (Lifted.compose
        (Lifted.positiveTurn positive.2 (form.direction positive first middle firstNonzero middleNonzero))
        (Lifted.positiveTurn positive.2
          (form.direction positive middle (opposite first) middleNonzero firstOppositeNonzero)))
      (Lifted.compose
        (Lifted.positiveTurn positive.2
          (form.direction positive (opposite first) (opposite middle) firstOppositeNonzero middleOppositeNonzero))
        (Lifted.positiveTurn positive.2
          (form.direction positive (opposite middle) first middleOppositeNonzero firstNonzero))) =
      Lifted.fullTurn positive.2 := by
  have oppositeOrientation : 0 < positionDeterminant (opposite first) (opposite middle) := by
    rewrite [Point.Vector.determinant_opposite]
    exact oriented
  have twiceNonzero : opposite (opposite first) ≠ ⟨0, 0⟩ := by
    rewrite [Point.Vector.opposite_opposite]
    exact firstNonzero
  have second := form.positiveTurn_half positive (opposite first) (opposite middle)
    firstOppositeNonzero middleOppositeNonzero twiceNonzero oppositeOrientation
  have closing : form.direction positive (opposite middle) (opposite (opposite first))
      middleOppositeNonzero twiceNonzero =
        form.direction positive (opposite middle) first middleOppositeNonzero firstNonzero := by
    apply Direction.ext
    exact congrArg (fun vector : Point Rational => Direction.normalizedPair (form.turn (opposite middle) vector))
      (Point.Vector.opposite_opposite first)
  rewrite [closing] at second
  rewrite [form.positiveTurn_half positive first middle firstNonzero middleNonzero firstOppositeNonzero oriented,
    second, Lifted.halfTurn_compose]
  rfl

/-- Splitting a positive metric sector at an internal original ray preserves its lifted turn.

All three determinants are strictly positive, so the intermediate direction
lies before the original terminal direction inside the same half plane.
The actual normalized product therefore has no complete-turn carry.
-/
theorem positiveTurn_split (form : Gram Rational) (positive : form.Positive)
    (first middle last : Point Rational)
    (firstNonzero : first ≠ ⟨0, 0⟩) (middleNonzero : middle ≠ ⟨0, 0⟩)
    (lastNonzero : last ≠ ⟨0, 0⟩)
    (firstMiddle : 0 < positionDeterminant first middle)
    (middleLast : 0 < positionDeterminant middle last)
    (firstLast : 0 < positionDeterminant first last) :
    Lifted.compose
        (Lifted.positiveTurn positive.2 (form.direction positive first middle firstNonzero middleNonzero))
        (Lifted.positiveTurn positive.2 (form.direction positive middle last middleNonzero lastNonzero)) =
      Lifted.positiveTurn positive.2 (form.direction positive first last firstNonzero lastNonzero) := by
  let initial := form.direction positive first middle firstNonzero middleNonzero
  let terminal := form.direction positive first last firstNonzero lastNonzero
  let remaining := form.direction positive middle last middleNonzero lastNonzero
  have initialUpper : initial.Upper := .inl
    (form.direction_im_pos positive first middle firstNonzero middleNonzero firstMiddle)
  have terminalUpper : terminal.Upper := .inl
    (form.direction_im_pos positive first last firstNonzero lastNonzero firstLast)
  have ordered : Direction.Before initial terminal := .inr
    ⟨⟨fun _ => terminalUpper, fun _ => initialUpper⟩,
      form.direction_cross_pos positive first middle last firstNonzero middleNonzero lastNonzero middleLast⟩
  have product : Direction.multiply positive.2 initial remaining = terminal :=
    form.direction_compose positive first middle last firstNonzero middleNonzero lastNonzero
  have carry : Direction.carry positive.2 initial remaining = 0 := by
    unfold Direction.carry
    rewrite [product]
    exact Direction.branchCarry_of_not_before initial terminal
      (Direction.before_asymm initial terminal ordered)
  apply Lifted.ext
  · exact product
  · change 0 + 0 + Direction.carry positive.2 initial remaining = 0
    rewrite [carry]
    rfl

end Purelib.Geometry.Plane.Metric.Gram
