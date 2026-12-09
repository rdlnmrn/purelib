module
import Purelib.Integration.Partition.Interval.Reading.Split

public import Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Boundary.Corner
import Purelib.Geometry.Plane.Metric.Turning.AffineClock
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # Retain the two exact cap directions on the original bottom connector -/

namespace Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Cap

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point.Affine (affineCombination)
open Purelib.Geometry.Surfaces.Implicit.Graph (polynomialMetric)
open Purelib.Integration.Partition renaming Interval → Clock
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature span)

/-- The parameter at which the original bottom connector crosses the upward cap ray. -/
@[expose] public def cutTime (x : Rational) : Rational := (1 + x / 2)⁻¹

/-- The common original cap ray has ordinate bounded away from zero. -/
public theorem cutTime_bounds {x : Rational} (inside : unit.Contains x) :
    (2 / 3 : Rational) ≤ cutTime x ∧ cutTime x ≤ 1 := by
  have two : (0 : Rational) < 2 := by decide +kernel
  have nonnegative := Field.div_nonneg_direct inside.1 two.le
  have upper : x / 2 ≤ 1 / 2 := (Field.div_le_iff_pos two).mpr
    (inside.2.trans_eq (show (1 : Rational) = (1 / 2) * 2 by decide +kernel))
  have low : (1 : Rational) ≤ 1 + x / 2 :=
    (show (1 : Rational) = 1 + 0 by decide +kernel).trans_le
      (Arithmetic.add_le_add_direct le_rfl nonnegative)
  have high : 1 + x / 2 ≤ 3 / 2 :=
    (Arithmetic.add_le_add_direct le_rfl upper).trans_eq (by decide +kernel)
  have positive := (show (0 : Rational) < 1 by decide +kernel).trans_le low
  exact ⟨(show (2 / 3 : Rational) = (3 / 2 : Rational)⁻¹ by decide +kernel).trans_le
    (Field.inv_le_inv_of_pos_direct positive high),
    (Field.inv_le_inv_of_pos_direct (by decide +kernel : (0 : Rational) < 1) low).trans_eq
      (by decide +kernel)⟩

/-- A vertical parameter ray on the actual positive cap direction. -/
@[expose] public def ray (x : Rational) : Point Rational := ⟨0, cutTime x⟩

/-- The common positive cap ray is the exact cut point of the original bottom connector. -/
public theorem ray_eq_connector {x : Rational} (inside : unit.Contains x) :
    affineCombination (1 - cutTime x) bottomRay (cutTime x) (levelRay ⟨x, 0⟩) = ray x := by
  have positive : 0 < 1 + x / 2 := (show (0 : Rational) < 1 by decide +kernel).trans_le
    ((show (1 : Rational) = 1 + 0 by decide +kernel).trans_le
      (Arithmetic.add_le_add_direct le_rfl (Field.div_nonneg_direct inside.1 (by decide +kernel : (0 : Rational) ≤ 2))))
  have split : cutTime x * (1 + x / 2) = 1 :=
    (Fraction.Field.mul_comm _ _).trans (Fraction.Field.mul_inv_cancel _ positive.ne')
  refine Point.ext ?_ ?_
  · dsimp only [affineCombination, ray, bottomRay, levelRay]
    calc
      _ = 1 - cutTime x * (1 + x / 2) := by ring1
      _ = _ := by rw [split]; decide +kernel
  · dsimp only [affineCombination, ray, bottomRay, levelRay]
    ring1

/-- The lower cap turn at the original bottom endpoint. -/
@[expose] public def lowerCorner (grid clock : Quadrature) (x : Rational) : Rational :=
  (bottomForm x).affineCornerReading grid clock bottomRay (ray x)

/-- The upper cap turn at the original level-arc endpoint with its own actual induced metric. -/
@[expose] public def upperCorner (grid clock : Quadrature) (x y : Rational) : Rational :=
  ((polynomialMetric height).formAt ⟨x, y⟩).affineCornerReading grid clock (ray x) (levelRay ⟨x, y⟩)

/-- The retained upper reading uses its original induced form and both original directed rays. -/
public theorem upperCorner_eq (grid clock : Quadrature) (x y : Rational) :
    upperCorner grid clock x y =
      ((polynomialMetric height).formAt ⟨x, y⟩).affineCornerReading grid clock (ray x) (levelRay ⟨x, y⟩) := by
  unfold upperCorner
  rfl

/-- Two tagged reads of the collapsed cap are exact subclock reads of the same original metric corner.

The middle ray is the actual cap direction, with the rational positive
representative selected at the exact chord crossing. This identity uses
the original cap and bottom clocks rather than comparing different rays.
-/
public theorem collapsedCorners_sub_le (grid whole first last : Quadrature) {x : Rational}
    (inside : unit.Contains x) :
    Fraction.abs (lowerCorner grid first x + upperCorner grid last x 0 - cornerReading grid whole x) ≤
      (cornerClockRate *
        ((1 / 2 : Rational) ^ whole.depth +
          max ((1 / 2 : Rational) ^ first.depth) ((1 / 2 : Rational) ^ last.depth))) * (1 / 4) := by
  let cut := cutTime x
  let f := bottomForm x
  let source := weightedCorner grid x
  let d := grid.fullTurnDenominator
  have cutNonnegative : (0 : Rational) ≤ cut :=
    (show (0 : Rational) ≤ 2 / 3 by decide +kernel).trans (cutTime_bounds inside).1
  have cutLe : cut ≤ 1 := (cutTime_bounds inside).2
  have located : span.Contains cut := ⟨cutNonnegative, cutLe⟩
  let early : Interval.Bounds := ⟨0, cut, cutNonnegative⟩
  let late : Interval.Bounds := ⟨cut, 1, cutLe⟩
  have atZero : affineCombination (1 - 0) bottomRay 0 (levelRay ⟨x, 0⟩) = bottomRay := by
    apply Point.ext <;> dsimp only [affineCombination] <;> ring1
  have atOne : affineCombination (1 - 1) bottomRay 1 (levelRay ⟨x, 0⟩) = levelRay ⟨x, 0⟩ := by
    apply Point.ext <;> dsimp only [affineCombination] <;> ring1
  have low := f.affineCornerReading_restrict grid first bottomRay (levelRay ⟨x, 0⟩) cutNonnegative
  have high := f.affineCornerReading_restrict grid last bottomRay (levelRay ⟨x, 0⟩) cutLe
  dsimp only at low high
  rw [atZero, ray_eq_connector inside] at low
  rw [ray_eq_connector inside, atOne] at high
  have lowerRead : lowerCorner grid first x = Clock.taggedReading (Clock.dyadic early first.depth) source / d := by
    rw [lowerCorner, low]
    apply congrArg (fun numerator : Rational => numerator / d)
    exact Clock.taggedReading_congr _ (fun cell _ => (weightedCorner_eq grid x cell.start).symm)
  have upperRead : upperCorner grid last x 0 = Clock.taggedReading (Clock.dyadic late last.depth) source / d := by
    change f.affineCornerReading grid last (ray x) (levelRay ⟨x, 0⟩) = _
    rw [high]
    apply congrArg (fun numerator : Rational => numerator / d)
    exact Clock.taggedReading_congr _ (fun cell _ => (weightedCorner_eq grid x cell.start).symm)
  have paid := Clock.taggedReading_split_error span located whole.depth first.depth last.depth source
    cornerClockRate cornerClockRate_nonnegative (fun _ _ a b => weightedCorner_clock_sub_le grid inside a b)
  have unitWidth : span.width = 1 := by decide +kernel
  rw [unitWidth, Fraction.Field.one_mul, Fraction.Field.one_mul] at paid
  rw [lowerRead, upperRead, cornerReading_eq_weighted, whole.cells_eq]
  let a := Clock.taggedReading (Clock.dyadic early first.depth) source
  let b := Clock.taggedReading (Clock.dyadic late last.depth) source
  let c := Clock.taggedReading (Clock.dyadic span whole.depth) source
  have regroup (u v w : Rational) :
      u / d + v / d - w / d = (u + v - w) * d⁻¹ := by
    rw [Fraction.Field.div_eq_mul_inv_direct u, Fraction.Field.div_eq_mul_inv_direct v,
      Fraction.Field.div_eq_mul_inv_direct w]
    ring1
  change Fraction.abs (a / d + b / d - c / d) ≤ _
  have four : (0 : Rational) < 4 := by decide +kernel
  have inversePos := Field.inv_pos_direct (four.trans_le grid.four_le_fullTurnDenominator)
  have ceiling : d⁻¹ ≤ 1 / 4 :=
    (Field.inv_le_inv_of_pos_direct four grid.four_le_fullTurnDenominator).trans_eq (by decide +kernel)
  rw [regroup, abs_mul_direct, abs_of_nonnegative inversePos.le]
  exact Arithmetic.mul_le_mul_direct paid ceiling inversePos.le ((Arithmetic.abs_nonneg_direct _).trans paid)

end Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Cap
