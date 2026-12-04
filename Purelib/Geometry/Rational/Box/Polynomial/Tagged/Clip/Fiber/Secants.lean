module

public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.Fiber
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Interval.Arithmetic.Width
import Purelib.Tactic.Ring

/-! # Quantitative original polynomial fiber differences -/

namespace Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.FiberRanges

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs (abs_mul_direct)
open Purelib.Geometry.Rational.Box.Boundary.Curve (Axis)
open Purelib.Polynomial.Multivariate (Sparse)

variable {model : Sparse Rational 2} {box : Box} {axis : Axis} (saved : FiberRanges model box axis)

/-- The signed original fiber difference scales the same signed secant. -/
private theorem signedDifference (rising : Bool) (left right gap coefficient : Rational)
    (actual : right - left = gap * coefficient) :
    orientedValue rising right - orientedValue rising left = gap * orientedValue rising coefficient := by
  cases rising
  · change -right - (-left) = gap * (-coefficient)
    calc
      _ = -(right - left) := by ring1
      _ = _ := by rw [actual]; ring1
  · exact actual

/-- The retained signed pivot floor bounds growth along every ordered original fiber segment. -/
public theorem oriented_growth (rising : Bool) {clock first last : Rational}
    (clockInside : (axisSpan axis.other box).Contains clock)
    (firstInside : (axisSpan axis box).Contains first) (lastInside : (axisSpan axis box).Contains last)
    (ordered : first ≤ last) :
    (last - first) * (orientedRange rising saved.secants).lower ≤
      fiberValue model axis rising clock last - fiberValue model axis rising clock first := by
  obtain ⟨slope, member, observed⟩ := saved.factor clockInside firstInside lastInside
  unfold fiberValue
  rw [signedDifference rising _ _ _ _ observed]
  exact Arithmetic.mul_le_mul_of_nonneg_left_direct (orientedRange_contains rising member).1
    (Arithmetic.sub_nonneg_direct ordered)

/-- The original secant magnitude pays variation for any two positions of the same fiber. -/
public theorem variation_le {clock first last : Rational}
    (clockInside : (axisSpan axis.other box).Contains clock)
    (firstInside : (axisSpan axis box).Contains first) (lastInside : (axisSpan axis box).Contains last) :
    Fraction.abs
      (clipValue model (fiberPoint axis clock last) - clipValue model (fiberPoint axis clock first)) ≤
      Fraction.abs (last - first) * saved.secants.magnitude := by
  obtain ⟨slope, member, observed⟩ := saved.factor clockInside firstInside lastInside
  rw [observed, abs_mul_direct]
  exact Arithmetic.mul_le_mul_of_nonneg_left_direct (saved.secants.abs_le_magnitude member)
    (Arithmetic.abs_nonneg_direct _)

end Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.FiberRanges
