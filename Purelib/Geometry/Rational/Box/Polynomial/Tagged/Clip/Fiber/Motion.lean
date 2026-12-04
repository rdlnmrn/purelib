module

public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.Fiber.Secants
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # Motion of two original rational observations near the same implicit graph -/

namespace Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.FiberRanges

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs
open Purelib.Geometry.Rational.Box.Boundary.Curve (Axis)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Multivariate (Sparse)

variable {model : Sparse Rational 2} {box : Box} {axis : Axis}
variable (saved : FiberRanges model box axis)

/-- Each physical tag retains both actual projections onto its rectangular coordinate spans. -/
private theorem axisInside (axis : Axis) {point : Canonical} (inside : box.Contains point) :
    (axisSpan axis box).Contains (axis.read point) := by
  cases axis with
  | x => exact ⟨inside.1, inside.2.1⟩
  | y => exact ⟨inside.2.2.1, inside.2.2.2⟩

/-- The actual point is reconstructed from its original two coordinate projections. -/
private theorem reassemble (axis : Axis) (point : Canonical) :
    fiberPoint axis (axis.other.read point) (axis.read point) = point := by
  cases point
  cases axis <;> rfl

/-- The exchanged pivot and clock descriptions give the same physical rectangular point. -/
private theorem exchange (axis : Axis) (clock pivot : Rational) :
    fiberPoint axis clock pivot = fiberPoint axis.other pivot clock := by
  cases axis <;> rfl

/-- Reapplying the other-coordinate selection recovers the original coordinate. -/
private theorem otherOther (axis : Axis) : axis.other.other = axis := by
  cases axis <;> rfl

/-- Absolute polynomial variation ignores the chosen orientation of the reading. -/
private theorem abs_oriented_diff (rising : Bool) (first last : Rational) :
    Fraction.abs (orientedValue rising last - orientedValue rising first) = Fraction.abs (last - first) := by
  cases rising with
  | false =>
    change Fraction.abs (-last - -first) = _
    rw [show -last - -first = first - last by ring1, abs_sub_comm_direct]
  | true => rfl

/-- The actual signed pivot floor bounds motion along either direction of one unchanged original fiber. -/
private theorem pivotMotion (rising : Bool) {clock first last : Rational}
    (across : (axisSpan axis.other box).Contains clock)
    (firstInside : (axisSpan axis box).Contains first) (lastInside : (axisSpan axis box).Contains last) :
    Fraction.abs (last - first) * (orientedRange rising saved.secants).lower ≤
      Fraction.abs (clipValue model (fiberPoint axis clock last) - clipValue model (fiberPoint axis clock first)) := by
  let margin := (orientedRange rising saved.secants).lower
  let value := fun pivot => clipValue model (fiberPoint axis clock pivot)
  have increasing {left right : Rational} (le : left ≤ right) (a : (axisSpan axis box).Contains left)
      (b : (axisSpan axis box).Contains right) :
      Fraction.abs (right - left) * margin ≤ Fraction.abs (value right - value left) := by
    rw [abs_of_nonnegative (Arithmetic.sub_nonneg_direct le), ← abs_oriented_diff rising]
    exact (saved.oriented_growth rising across a b le).trans (Basic.le_max_left _ _)
  rcases Basic.le_total first last with forward | reverse
  · exact increasing forward firstInside lastInside
  · rw [abs_sub_comm_direct last first, abs_sub_comm_direct (value last) (value first)]
    exact increasing reverse lastInside firstInside

/-- Two exact points on the original rectangle have pivot motion controlled by their residuals and transverse gap.

The admitted uniform signed pivot floor divides the two original level
residuals and the transverse secant allowance. No existence of an exact
rational root or relation between two returned brackets is needed.
-/
public theorem coordinateMotion_le (rising : Bool) (positive : 0 < (orientedRange rising saved.secants).lower)
    {first last : Canonical} (firstInside : box.Contains first) (lastInside : box.Contains last) :
    Fraction.abs (axis.read last - axis.read first) ≤
      (Fraction.abs (clipValue model first) + Fraction.abs (clipValue model last) +
        Fraction.abs (axis.other.read last - axis.other.read first) *
          (FiberRanges.ofBox model box axis.other).secants.magnitude) /
        (orientedRange rising saved.secants).lower := by
  let u := axis.read first
  let v := axis.read last
  let s := axis.other.read first
  let t := axis.other.read last
  let middle := fiberPoint axis s v
  let across := FiberRanges.ofBox model box axis.other
  have pivot := pivotMotion saved rising (axisInside axis.other firstInside) (axisInside axis firstInside)
    (axisInside axis lastInside)
  rw [reassemble axis first] at pivot
  have transverse : (axisSpan axis.other.other box).Contains v := by
    rw [otherOther]
    exact axisInside axis lastInside
  have cross := across.variation_le transverse (axisInside axis.other firstInside) (axisInside axis.other lastInside)
  have middleRead : fiberPoint axis.other v s = middle := (exchange axis s v).symm
  have lastRead : fiberPoint axis.other v t = last := (exchange axis t v).symm.trans (reassemble axis last)
  rw [middleRead, lastRead] at cross
  apply (Field.le_div_iff_pos positive).mpr
  apply pivot.trans
  let a := clipValue model first
  let b := clipValue model last
  let c := clipValue model middle
  change Fraction.abs (c - a) ≤ Fraction.abs a + Fraction.abs b + Fraction.abs (t - s) * across.secants.magnitude
  rw [show c - a = (b + -a) + (c - b) by ring1]
  apply (abs_add_le_direct _ _).trans
  have ends := abs_add_le_direct b (-a)
  rw [abs_neg_direct] at ends
  have same := (abs_sub_comm_direct c b).trans_le cross
  exact (Arithmetic.add_le_add_direct ends same).trans_eq (by ring1)

end Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.FiberRanges
