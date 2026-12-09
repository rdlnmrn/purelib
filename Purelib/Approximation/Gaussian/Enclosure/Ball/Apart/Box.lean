module

public import Purelib.Approximation.Gaussian.Enclosure.Ball.Box
public import Purelib.Approximation.Gaussian.Enclosure.Ball.Apart
public import Purelib.Geometry.Rational.Box.Outside.Preparation
import Purelib.Data.Gaussian.Norm.Separation
import Purelib.Data.Rat.Fraction.Order.Field

/-! Whole-ball separation inherited from a containing rational box. -/

public section
namespace Purelib.Approximation.Gaussian.Enclosure.Ball

open Purelib.Data.Gaussian
open Purelib.Data.Rat
open Purelib.Geometry.Rational (Box)

namespace Apart

/-- A narrow child box inherits a whole-ball norm floor from any containing box.

Only the child's diagonal pays for ball points outside the box. The parent may have any diameter. -/
@[expose] def ofBoxFloor {outer inner : Box} (refines : inner.Refines outer) {margin : Fraction.Rational}
    (positive : 0 < margin) (small : inner.diagonalSq ≤ margin)
    (floor : ∀ {z}, outer.Contains z → 4 * margin ≤ Norm.Basic.normSq z) : Apart (ofBox inner) where
  lowerSq := margin
  positive := positive
  lower := by
    intro z inside
    apply Norm.Bounds.lower_of_close (floor (refines.contains inner.contains_anchor))
    rw [Norm.Bounds.normSq_sub_symm inner.anchor z]
    exact inside.trans small

/-- A cached outside-side gap certifies the ball of each sufficiently fine retained subbox. -/
def ofSeparatedBox {outer inner : Box} (gap : Box.OutsideSide.Prepared outer 0) (refines : inner.Refines outer)
    (small : inner.diagonalSq ≤ gap.margin / 4) : Apart (ofBox inner) :=
  ofBoxFloor refines (Fraction.Order.Field.div_pos_direct gap.positive (by decide)) small (by
    intro z inside
    have floor := gap.lower inside
    rw [Purelib.Data.Gaussian.Basic.sub_zero] at floor
    exact (mul_comm _ _).trans_le ((Fraction.Field.div_mul_cancel_of_ne gap.margin 4 (by decide)).trans_le floor))

/-- The child ball retains one quarter of the same cached squared coordinate margin. -/
theorem ofSeparatedBox_lowerSq {outer inner : Box} (gap : Box.OutsideSide.Prepared outer 0)
    (refines : inner.Refines outer) (small : inner.diagonalSq ≤ gap.margin / 4) :
    (ofSeparatedBox gap refines small).lowerSq = gap.margin / 4 := by
  unfold ofSeparatedBox
  rfl

end Apart
end Purelib.Approximation.Gaussian.Enclosure.Ball
