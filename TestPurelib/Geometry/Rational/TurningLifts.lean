module

import Purelib.Geometry.Rational.Plane.Turn.Lifted.Order
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Basic

/-!
# Signed rational turning regressions

Axis endpoints, antipodal triples, repeated directions and crossing the
positive-real cut exercise the actual computed carry. Signed quarter turns
and complete turns retain negative and multiple windings even when projected
directions coincide. Translated comparisons include a branch-count change.
-/

namespace TestPurelib.Geometry.Rational.TurningLifts

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Algebra.Quadratic
open Purelib.Geometry.Rational.Plane.Turn (Direction Lifted)

/-- The positive imaginary-axis ray in its original parameter two. -/
private def quarterDirection : Direction (2 : Rational) := Direction.ofPair ⟨0, 1⟩ (by
  intro zero
  exact (by decide : (1 : Rational) ≠ 0) (congrArg Pair.im zero))

/-- The canonical positive quarter turn in the same original parameter. -/
private def quarter : Lifted (2 : Rational) := Lifted.positiveTurn (by decide) quarterDirection

/-- A cyclic triple with an antipodal first and last ray retains positive orientation. -/
theorem antipodal_cyclic : Direction.Cyclic Direction.one quarterDirection Direction.one.opposite := by decide

/-- The first, fourth and second axes have the reverse cyclic orientation. -/
theorem axes_reverse : ¬ Direction.Cyclic Direction.one quarterDirection.conjugate quarterDirection := by decide

/-- Repeated original rays have no positive cyclic orientation. -/
theorem repeated_cyclic : ¬ Direction.Cyclic quarterDirection quarterDirection Direction.one := by decide

/-- Antipodal endpoints still have the positive signed cyclic index. -/
theorem antipodal_index : Direction.orientationIndex Direction.one quarterDirection Direction.one.opposite = 1 :=
  Direction.orientationIndex_of_cyclic _ _ _ antipodal_cyclic

/-- A quarter turn followed by its conjugate crosses the cut exactly once. -/
theorem conjugate_carry : Direction.carry (by decide) quarterDirection quarterDirection.conjugate = 1 := by decide

/-- Two positive quarter turns reach the negative real ray without crossing the positive-real cut. -/
theorem quarter_carry : Direction.carry (by decide) quarterDirection quarterDirection = 0 := by decide

/-- The included initial ray contributes no carry on either side. -/
theorem initial_carries : Direction.carry (by decide) Direction.one quarterDirection = 0 ∧
    Direction.carry (by decide) quarterDirection Direction.one = 0 := by
  constructor
  · exact Direction.carry_one_left (by decide) quarterDirection
  · exact Direction.carry_one_right (by decide) quarterDirection

/-- Two canonical quarter turns compose to the actual retained half turn. -/
theorem two_quarters : Lifted.compose quarter quarter = Lifted.halfTurn (by decide) := by
  apply Lifted.ext
  · apply Direction.ext
    apply Pair.ext <;> decide
  · decide

/-- Four quarter turns retain one full winding at their included positive-real endpoint. -/
theorem four_quarters : Lifted.multiple quarter 4 = Lifted.fullTurn (by decide) := by
  have half : Lifted.naturalMultiple quarter 2 = Lifted.halfTurn (by decide) :=
    (Lifted.naturalMultiple_add quarter 1 1).trans
      ((congrArg₂ Lifted.compose (Lifted.naturalMultiple_one quarter)
        (Lifted.naturalMultiple_one quarter)).trans two_quarters)
  change Lifted.naturalMultiple quarter (2 + 2) = _
  rewrite [Lifted.naturalMultiple_add, half]
  exact Lifted.halfTurn_compose (by decide)

/-- Reversing the canonical quarter turn retains winding minus one and the fourth-axis direction. -/
theorem reversed_quarter : quarter.inverse.direction = quarterDirection.conjugate ∧ quarter.inverse.winding = -1 := by
  constructor
  · rfl
  · decide

/-- Thirteen quarter turns retain three full windings and the original quarter direction. -/
theorem thirteen_quarters :
    (Lifted.multiple quarter 13).direction = quarterDirection ∧ (Lifted.multiple quarter 13).winding = 3 := by
  have four : Lifted.naturalMultiple quarter 4 = Lifted.fullTurn (by decide) := four_quarters
  have eight := Lifted.naturalMultiple_add quarter 4 4
  rewrite [four] at eight
  change Lifted.naturalMultiple quarter 8 =
    Lifted.compose (Lifted.integerTurns (by decide) 1) (Lifted.integerTurns (by decide) 1) at eight
  rewrite [Lifted.integerTurns_compose (by decide : (0 : Rational) < 2) 1 1] at eight
  change Lifted.naturalMultiple quarter 8 = Lifted.integerTurns (by decide) 2 at eight
  have twelve := Lifted.naturalMultiple_add quarter 8 4
  rewrite [eight, four] at twelve
  change Lifted.naturalMultiple quarter 12 =
    Lifted.compose (Lifted.integerTurns (by decide) 2) (Lifted.integerTurns (by decide) 1) at twelve
  rewrite [Lifted.integerTurns_compose (by decide : (0 : Rational) < 2) 2 1] at twelve
  change Lifted.naturalMultiple quarter 12 = Lifted.integerTurns (by decide) 3 at twelve
  have thirteen := Lifted.naturalMultiple_add quarter 12 1
  rewrite [twelve, Lifted.naturalMultiple_one] at thirteen
  change (Lifted.naturalMultiple quarter 13).direction = quarterDirection ∧
    (Lifted.naturalMultiple quarter 13).winding = 3
  rewrite [thirteen]
  constructor
  · exact Direction.one_multiply (by decide) quarterDirection
  · change 3 + 0 + Direction.carry (by decide) Direction.one quarterDirection = 3
    rewrite [Direction.carry_one_left]
    rfl

/-- Five negative quarter turns retain minus two windings and the fourth-axis direction. -/
theorem negative_five_quarters : (Lifted.multiple quarter (-5)).direction = quarterDirection.conjugate ∧
    (Lifted.multiple quarter (-5)).winding = -2 := by
  have five := Lifted.naturalMultiple_add quarter 4 1
  have four : Lifted.naturalMultiple quarter 4 = Lifted.fullTurn (by decide) := four_quarters
  rewrite [four, Lifted.naturalMultiple_one] at five
  change (Lifted.naturalMultiple quarter 5).inverse.direction = quarterDirection.conjugate ∧
    (Lifted.naturalMultiple quarter 5).inverse.winding = -2
  rewrite [five]
  constructor
  · apply Direction.ext
    apply Pair.ext <;> decide
  · decide

/-- Seven negative full turns precede zero despite having the same direction projection. -/
theorem negative_complete_order :
    Lifted.Before (Lifted.integerTurns (by decide : (0 : Rational) < 2) (-7)) (Lifted.zero (by decide)) := by decide

/-- The positive full turn strictly follows zero in the signed carrier. -/
theorem positive_complete_order :
    Lifted.Before (Lifted.zero (by decide : (0 : Rational) < 2)) (Lifted.fullTurn (by decide)) := by decide

/-- Rotation of the first and fourth axes changes their branch counts while preserving lifted order. -/
theorem translated_across_cut : Lifted.Before
    (Lifted.compose quarter (Lifted.zero (by decide)))
    (Lifted.compose quarter (Lifted.positiveTurn (by decide) quarterDirection.conjugate)) := by
  apply Lifted.before_compose_left
  exact .inr ⟨rfl, by decide⟩

/-- Different adjacent winding counts can become equal after rotation and still retain strict direction order. -/
theorem adjacent_winding_order : Lifted.Before
    (Lifted.compose quarter (Lifted.positiveTurn (by decide) quarterDirection.conjugate))
    (Lifted.compose quarter (Lifted.fullTurn (by decide))) := by
  apply Lifted.before_compose_left
  exact .inl (by decide)

/-- In the adjacent-winding comparison, the two actual products have the same retained winding. -/
theorem adjacent_windings_equal :
    (Lifted.compose quarter (Lifted.positiveTurn (by decide) quarterDirection.conjugate)).winding =
      (Lifted.compose quarter (Lifted.fullTurn (by decide))).winding := by decide

end TestPurelib.Geometry.Rational.TurningLifts
