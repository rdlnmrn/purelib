module
import Purelib.Data.Rat.Interval.ConvexCombination
public import Purelib.Geometry.Rational.Box.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Cast
public import Purelib.Geometry.Rational.Affine
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Tactic.Ring

open Purelib

open Purelib.Data.Rat

open Purelib.Geometry

open Purelib.Geometry.Rational

section
@[expose] public section

/-! Finite affine segments between two points of a rational rectangle. -/

namespace Purelib.Geometry.Rational.Box

open Fraction.Order

/-- Every affine segment point with parameter between zero and one stays inside a box containing both endpoints. -/
theorem contains_line {box : Rational.Box} {start
  finish : Data.Gaussian.Basic.Canonical}
    (startInside : box.Contains start) (finishInside : box.Contains finish)
    {parameter : Fraction.Rational} (inside : 0 ≤ parameter ∧ parameter ≤ 1) :
    box.Contains (Affine.line start (finish - start) parameter) := by
  have horizontal := Rational.Box.coordinate_between ⟨startInside.1, startInside.2.1⟩
    ⟨finishInside.1, finishInside.2.1⟩ inside
  have vertical := Rational.Box.coordinate_between startInside.2.2 finishInside.2.2 inside
  have realEq : (Affine.line start (finish - start) parameter).re =
      start.re + parameter * (finish.re - start.re) := by
    simp only [Affine.line, Data.Gaussian.Basic.add_re, Data.Gaussian.Basic.mul_re, Data.Gaussian.Basic.sub_re,
      Data.Gaussian.Basic.sub_im,
      Data.Gaussian.Cast.ofCoordinate_re, Data.Gaussian.Cast.ofCoordinate_im]
    ring1
  have imagEq : (Affine.line start (finish - start) parameter).im =
      start.im + parameter * (finish.im - start.im) := by
    simp only [Affine.line, Data.Gaussian.Basic.add_im, Data.Gaussian.Basic.mul_im, Data.Gaussian.Basic.sub_re,
      Data.Gaussian.Basic.sub_im,
      Data.Gaussian.Cast.ofCoordinate_re, Data.Gaussian.Cast.ofCoordinate_im]
    ring1
  unfold Box.Contains
  rw [realEq, imagEq]
  exact ⟨horizontal.1, horizontal.2, vertical.1, vertical.2⟩

/-- The closed coordinate hull of two original Gaussian endpoints.

Each coordinate retains the minimum and maximum of the same two endpoint
readings. Degenerate horizontal, vertical and stationary segments use the
same box construction.
-/
def segmentHull (first last : Data.Gaussian.Basic.Canonical) : Rational.Box where
  xLower := min first.re last.re
  xUpper := max first.re last.re
  yLower := min first.im last.im
  yUpper := max first.im last.im
  x_valid := Fraction.Order.Basic.le_trans _ _ _
    (Fraction.Order.Basic.min_le_left _ _) (Fraction.Order.Basic.le_max_left _ _)
  y_valid := Fraction.Order.Basic.le_trans _ _ _
    (Fraction.Order.Basic.min_le_left _ _) (Fraction.Order.Basic.le_max_left _ _)

/-- Both original endpoint readings belong to their same closed coordinate hull. -/
theorem segmentHull_endpoints (first last : Data.Gaussian.Basic.Canonical) :
    (segmentHull first last).Contains first ∧ (segmentHull first last).Contains last :=
  ⟨⟨Fraction.Order.Basic.min_le_left _ _, Fraction.Order.Basic.le_max_left _ _,
      Fraction.Order.Basic.min_le_left _ _, Fraction.Order.Basic.le_max_left _ _⟩,
    ⟨Fraction.Order.Basic.min_le_right _ _, Fraction.Order.Basic.le_max_right _ _,
      Fraction.Order.Basic.min_le_right _ _, Fraction.Order.Basic.le_max_right _ _⟩⟩

/-- Every unit affine parameter stays in the same original endpoints' closed coordinate hull. -/
theorem segmentHull_contains_line (first last : Data.Gaussian.Basic.Canonical)
    {time : Fraction.Rational} (unit : 0 ≤ time ∧ time ≤ 1) :
    (segmentHull first last).Contains (Affine.line first (last - first) time) :=
  contains_line (segmentHull_endpoints first last).1 (segmentHull_endpoints first last).2 unit

/-- Reversing the two original endpoints preserves their complete closed coordinate hull. -/
theorem segmentHull_swap (first last : Data.Gaussian.Basic.Canonical) :
    segmentHull last first = segmentHull first last := by
  have swapMin (left right : Fraction.Rational) : min left right = min right left :=
    Basic.le_antisymm _ _
      (Basic.le_min (Basic.min_le_right _ _) (Basic.min_le_left _ _))
      (Basic.le_min (Basic.min_le_right _ _) (Basic.min_le_left _ _))
  exact Box.ext (swapMin _ _) (Basic.max_comm _ _)
    (swapMin _ _) (Basic.max_comm _ _)

/-- A point in a positively ordered horizontal hull has that height and lies between its real endpoints. -/
theorem segmentHull_horizontal_bounds {first last point : Data.Gaussian.Basic.Canonical}
    (horizontal : first.im = last.im) (ordered : first.re ≤ last.re)
    (inside : (segmentHull first last).Contains point) :
    first.re ≤ point.re ∧ point.re ≤ last.re ∧ point.im = first.im := by
  change min first.re last.re ≤ point.re ∧ point.re ≤ max first.re last.re ∧
    min first.im last.im ≤ point.im ∧ point.im ≤ max first.im last.im at inside
  rewrite [Basic.min_eq_left ordered, Basic.max_eq_right ordered,
    ← horizontal, Basic.min_eq_left (Basic.le_refl first.im),
    Basic.max_self] at inside
  exact ⟨inside.1, inside.2.1, Basic.le_antisymm _ _ inside.2.2.2 inside.2.2.1⟩

/-- A point in a positively ordered vertical hull has that real coordinate and lies between its heights. -/
theorem segmentHull_vertical_bounds {first last point : Data.Gaussian.Basic.Canonical}
    (vertical : first.re = last.re) (ordered : first.im ≤ last.im)
    (inside : (segmentHull first last).Contains point) :
    first.im ≤ point.im ∧ point.im ≤ last.im ∧ point.re = first.re := by
  change min first.re last.re ≤ point.re ∧ point.re ≤ max first.re last.re ∧
    min first.im last.im ≤ point.im ∧ point.im ≤ max first.im last.im at inside
  rewrite [Basic.min_eq_left ordered, Basic.max_eq_right ordered,
    ← vertical, Basic.min_eq_left (Basic.le_refl first.re),
    Basic.max_self] at inside
  exact ⟨inside.2.2.1, inside.2.2.2, Basic.le_antisymm _ _ inside.2.1 inside.1⟩

end Purelib.Geometry.Rational.Box

end
