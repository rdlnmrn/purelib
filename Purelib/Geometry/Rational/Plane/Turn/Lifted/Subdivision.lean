module

public import Purelib.Geometry.Rational.Plane.Turn.Lifted
import Purelib.Geometry.Rational.Plane.Turn.Direction.Orientation
import Purelib.Tactic.Ring

/-! # Original lifted sectors before the half-turn cut -/

namespace Purelib.Geometry.Rational.Plane.Turn.Lifted

open Purelib.Data.Rat.Fraction (Rational)

variable {parameter : Rational}

/-- A genuine interior ray splits a strictly positive sector without introducing a complete turn.

All three determinants are strictly positive. The two relative directions
and the joined direction lie on the positive side of the half-turn cut.
Their actual product is the joined direction and preserves its winding.
-/
public theorem subdivide_sector (positive : 0 < parameter)
    (first between last : Direction parameter)
    (left : 0 < Direction.cross first between) (right : 0 < Direction.cross between last)
    (whole : 0 < Direction.cross first last) :
    compose (positiveTurn positive (Direction.multiply positive first.conjugate between))
      (positiveTurn positive (Direction.multiply positive between.conjugate last)) =
      positiveTurn positive (Direction.multiply positive first.conjugate last) := by
  let a := Direction.multiply positive first.conjugate between
  let b := Direction.multiply positive between.conjugate last
  let c := Direction.multiply positive first.conjugate last
  have projected : Direction.multiply positive a b = c := by
    dsimp only [a, b, c]
    rw [Direction.multiply_assoc, ← Direction.multiply_assoc positive between between.conjugate,
      Direction.multiply_conjugate, Direction.one_multiply]
  have ordered : 0 < Direction.cross a c :=
    (Direction.cross_multiply_pos_iff positive first.conjugate between last).mpr right
  have upper (ray : Direction parameter) (cross : 0 < Direction.cross first ray) :
      (Direction.multiply positive first.conjugate ray).Upper := by
    have rotated := (Direction.cross_multiply_pos_iff positive first.conjugate first ray).mpr cross
    rw [Direction.conjugate_multiply] at rotated
    let relative := Direction.multiply positive first.conjugate ray
    change 0 < 1 * relative.value.im - 0 * relative.value.re at rotated
    exact .inl (rotated.trans_eq (by ring1))
  have before : Direction.Before a c :=
    .inr ⟨⟨fun _ => upper last whole, fun _ => upper between left⟩, ordered⟩
  have carry : Direction.carry positive a b = 0 :=
    (Direction.carry_of_product positive a b c projected.symm).trans
      (Direction.branchCarry_of_not_before a c (Direction.before_asymm _ _ before))
  let firstTurn := compose (positiveTurn positive a) (positiveTurn positive b)
  let lastTurn := positiveTurn positive c
  have winding : firstTurn.winding = lastTurn.winding := by
    change 0 + 0 + Direction.carry positive a b = 0
    rw [carry]
    rfl
  exact @ext parameter firstTurn lastTurn projected winding

end Purelib.Geometry.Rational.Plane.Turn.Lifted
