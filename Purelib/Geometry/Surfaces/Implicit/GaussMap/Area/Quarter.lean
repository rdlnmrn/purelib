module

public import Purelib.Geometry.Surfaces.Implicit.Curvature.Period.GaussMap.Projective
public import Purelib.Geometry.Rational.Box.Content
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Interval.Arithmetic.Width
import Purelib.Geometry.Rational.Box.Dimensions
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Integration.Partition.Interval.Reading
import Purelib.Tactic.Ring

/-! # Quantitative projective target area on the original quarter tags -/

namespace Purelib.Geometry.Surfaces.Implicit.GaussMap

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Data.Rat.Bounds.Abs (abs_add_le_direct abs_mul_direct abs_of_nonnegative abs_sub_comm_direct)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.Content (boxContent boxContent_nonneg)
open Purelib.Integration.Partition renaming Interval → Cell
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond

/-- Read the original projective area on exactly the supplied rational quarter tags. -/
public abbrev projectiveQuarterArea (grid : QuarterPeriod.Quadrature) (point : Point Rational) : Rational :=
  Cell.taggedReading grid.cells (projectiveAreaSlice point)

/-- The positive projective area has a common rational upper bound on every original retained grid. -/
public theorem projectiveQuarterArea_bounds (grid : QuarterPeriod.Quadrature) (point : Point Rational) :
    0 ≤ projectiveQuarterArea grid point ∧ projectiveQuarterArea grid point ≤ 2 := by
  have paid := grid.chain.taggedReading_bounds grid.ordered (projectiveAreaSlice point)
    (fun cell _ => ⟨(projectiveAreaSlice_bounds point cell.start).1.le,
      (projectiveAreaSlice_bounds point cell.start).2⟩)
  rw [show (1 : Rational) - 0 = 1 by decide +kernel, Fraction.Field.one_mul, Fraction.Field.one_mul] at paid
  exact paid

/-- Two target quadrances have this uniform variation rate on every original quarter time. -/
public def projectiveAreaVariation (first last : Point Rational) : Rational :=
  4 * (1 + projectiveQuadrance first + projectiveQuadrance last) *
    Fraction.abs (projectiveQuadrance first - projectiveQuadrance last)

/-- The exact projective area varies by its rational quadrances on the original parameter interval. -/
public theorem abs_projectiveAreaSlice_sub_le (first last : Point Rational) {time : Rational}
    (nonnegative : 0 ≤ time) (atMostOne : time ≤ 1) :
    Fraction.abs (projectiveAreaSlice first time - projectiveAreaSlice last time) ≤
      projectiveAreaVariation first last := by
  let a := projectiveQuadrance first
  let b := projectiveQuadrance last
  let u := a * QuarterPeriod.norm a time
  let v := b * QuarterPeriod.norm b time
  have uFloor := half_le_projectiveDenominator first time
  have vFloor := half_le_projectiveDenominator last time
  have halfPos : (0 : Rational) < 1 / 2 := by decide +kernel
  have uPos := halfPos.trans_le uFloor
  have vPos := halfPos.trans_le vFloor
  have uInvBound := (Field.inv_le_inv_of_pos_direct halfPos uFloor).trans_eq
    (show ((1 / 2 : Rational)⁻¹) = 2 by decide +kernel)
  have vInvBound := (Field.inv_le_inv_of_pos_direct halfPos vFloor).trans_eq
    (show ((1 / 2 : Rational)⁻¹) = 2 by decide +kernel)
  have left : 0 ≤ 1 - time := Arithmetic.sub_nonneg_direct atMostOne
  have right : 1 - time ≤ 1 := (Arithmetic.sub_le_sub_left_direct nonnegative 1).trans_eq (by ring1)
  have oneSq : (1 : Rational) ^ 2 = 1 := by decide +kernel
  have aNonneg := (by decide +kernel : (0 : Rational) ≤ 1).trans (one_le_projectiveQuadrance first)
  have bNonneg := (by decide +kernel : (0 : Rational) ≤ 1).trans (one_le_projectiveQuadrance last)
  let factor := (1 - time) ^ 2 + (a + b) * time ^ 2
  have sumNonneg : 0 ≤ a + b := (show (0 : Rational) = 0 + 0 by ring1).trans_le
    (Arithmetic.add_le_add_direct aNonneg bNonneg)
  have factorNonneg : 0 ≤ factor := (show (0 : Rational) = 0 + 0 by ring1).trans_le
    (Arithmetic.add_le_add_direct (Arithmetic.sq_nonneg_direct _)
      (Arithmetic.mul_nonneg_direct sumNonneg (Arithmetic.sq_nonneg_direct _)))
  have leftSq := (Arithmetic.pow_le_pow_direct left right 2).trans_eq oneSq
  have rightSq := (Arithmetic.pow_le_pow_direct nonnegative atMostOne 2).trans_eq oneSq
  have weightedSquare : (a + b) * time ^ 2 ≤ a + b :=
    (Arithmetic.mul_le_mul_of_nonneg_left_direct rightSq sumNonneg).trans_eq (Fraction.Field.mul_one_direct _)
  have factorBound : factor ≤ 1 + a + b :=
    (Arithmetic.add_le_add_direct leftSq weightedSquare).trans_eq (by ring1)
  have denominator : v - u = (b - a) * factor := by
    dsimp only [v, u, factor, QuarterPeriod.norm]
    ring1
  have reciprocal : u⁻¹ - v⁻¹ = (v - u) * (u⁻¹ * v⁻¹) := by
    calc
      _ = u⁻¹ * (v * v⁻¹) - v⁻¹ * (u * u⁻¹) := by
        rw [Fraction.Field.mul_inv_cancel v vPos.ne', Fraction.Field.mul_inv_cancel u uPos.ne',
          Fraction.Field.mul_one_direct, Fraction.Field.mul_one_direct]
      _ = _ := by ring1
  rw [projectiveAreaSlice_eq_denominator, projectiveAreaSlice_eq_denominator]
  change Fraction.abs (1 / u - 1 / v) ≤ projectiveAreaVariation first last
  rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct,
    Fraction.Field.one_mul, Fraction.Field.one_mul, reciprocal, denominator, abs_mul_direct, abs_mul_direct,
    abs_sub_comm_direct b a, Purelib.Data.Rat.Bounds.Abs.abs_of_nonnegative factorNonneg,
    Purelib.Data.Rat.Bounds.Abs.abs_of_nonnegative
      (Arithmetic.mul_nonneg_direct (Field.inv_pos_direct uPos).le (Field.inv_pos_direct vPos).le)]
  have firstPaid := Arithmetic.mul_le_mul_of_nonneg_left_direct factorBound (Arithmetic.abs_nonneg_direct (a - b))
  have pairPaid := Arithmetic.mul_le_mul_direct uInvBound vInvBound (Field.inv_pos_direct vPos).le
    (by decide +kernel : (0 : Rational) ≤ 2)
  exact (Arithmetic.mul_le_mul_direct firstPaid pairPaid
    (Arithmetic.mul_nonneg_direct (Field.inv_pos_direct uPos).le (Field.inv_pos_direct vPos).le)
    (Arithmetic.mul_nonneg_direct (Arithmetic.abs_nonneg_direct _)
      (factorNonneg.trans factorBound))).trans_eq (by unfold projectiveAreaVariation; dsimp only [a, b]; ring1)

/-- The same finite quarter tags preserve the variation allowance between the two actual target points. -/
public theorem abs_projectiveQuarterArea_sub_le (grid : QuarterPeriod.Quadrature) (first last : Point Rational) :
    Fraction.abs (projectiveQuarterArea grid first - projectiveQuarterArea grid last) ≤
      projectiveAreaVariation first last := by
  have paid := grid.chain.weightedReading_sub_le grid.ordered
    (fun cell => projectiveAreaSlice first cell.start) (fun cell => projectiveAreaSlice last cell.start) (by
      intro cell belongs
      have inside := (grid.contained belongs).1
      exact abs_projectiveAreaSlice_sub_le first last inside.1 inside.2)
  rw [show (1 : Rational) - 0 = 1 by decide +kernel, Fraction.Field.one_mul] at paid
  exact paid

/-- A discarded target rectangle's original area contribution costs at most twice its exact content. -/
public theorem abs_projectiveQuarterArea_mul_content_le (grid : QuarterPeriod.Quadrature) (cell : Box)
    (point : Point Rational) :
    Fraction.abs (boxContent cell * projectiveQuarterArea grid point) ≤ 2 * boxContent cell := by
  have bounds := projectiveQuarterArea_bounds grid point
  rw [Purelib.Data.Rat.Bounds.Abs.abs_of_nonnegative
    (Arithmetic.mul_nonneg_direct (boxContent_nonneg cell) bounds.1)]
  exact (Arithmetic.mul_le_mul_of_nonneg_left_direct bounds.2 (boxContent_nonneg cell)).trans_eq (by ring1)

/-- The original target reading on a finite bank of omitted boundary rectangles. -/
public def boundaryQuarter (grid : QuarterPeriod.Quadrature) (cells : List Box)
    (tag : Box → Point Rational) : Rational :=
  (cells.map fun cell => boxContent cell * projectiveQuarterArea grid (tag cell)).sum

/-- The omitted boundary bank costs at most twice the sum of its actual rectangle contents. -/
public theorem abs_boundaryQuarter_le (grid : QuarterPeriod.Quadrature) (cells : List Box)
    (tag : Box → Point Rational) :
    Fraction.abs (boundaryQuarter grid cells tag) ≤ 2 * (cells.map boxContent).sum := by
  induction cells with
  | nil =>
    change Fraction.abs (0 : Rational) ≤ 2 * 0
    rw [Purelib.Data.Rat.Bounds.Abs.abs_of_nonnegative (le_rfl : (0 : Rational) ≤ 0),
      Fraction.Field.mul_zero_direct]
  | cons cell tail before =>
    change Fraction.abs (boxContent cell * projectiveQuarterArea grid (tag cell) +
      boundaryQuarter grid tail tag) ≤ 2 * (boxContent cell + (tail.map boxContent).sum)
    exact ((abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct
      (abs_projectiveQuarterArea_mul_content_le grid cell (tag cell)) before)).trans_eq (by ring1)

private theorem square_le_one {x : Rational} (bounded : Fraction.abs x ≤ 1) : x ^ 2 ≤ 1 := by
  rw [← abs_of_nonnegative (Arithmetic.sq_nonneg_direct x), show x ^ 2 = x * x by ring1, abs_mul_direct]
  exact (Arithmetic.mul_le_mul_direct bounded bounded (Arithmetic.abs_nonneg_direct x)
    (by decide +kernel)).trans_eq (by ring1)

private theorem quadrance_le_three {p : Point Rational} (x : Fraction.abs p.x ≤ 1)
    (y : Fraction.abs p.y ≤ 1) : projectiveQuadrance p ≤ 3 := by
  rw [projectiveQuadrance_eq]
  have first : (1 : Rational) ≤ 1 := le_rfl
  exact (Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct first (square_le_one x))
    (square_le_one y)).trans_eq (by ring1)

private theorem abs_square_sub_le {first last width : Rational}
    (left : Fraction.abs first ≤ 1) (right : Fraction.abs last ≤ 1)
    (near : Fraction.abs (first - last) ≤ width) :
    Fraction.abs (first ^ 2 - last ^ 2) ≤ 2 * width := by
  rw [show first ^ 2 - last ^ 2 = (first - last) * (first + last) by ring1, abs_mul_direct]
  have total := (abs_add_le_direct first last).trans
    ((Arithmetic.add_le_add_direct left right).trans_eq (by ring1 : (1 : Rational) + 1 = 2))
  exact (Arithmetic.mul_le_mul_direct near total (Arithmetic.abs_nonneg_direct (first + last))
    ((Arithmetic.abs_nonneg_direct _).trans near)).trans_eq (by ring1)

private theorem quadrance_shift_le (cell : Box) {p q : Point Rational}
    (pin : cell.Contains ⟨p.x, p.y⟩) (qin : cell.Contains ⟨q.x, q.y⟩)
    (px : Fraction.abs p.x ≤ 1) (py : Fraction.abs p.y ≤ 1)
    (qx : Fraction.abs q.x ≤ 1) (qy : Fraction.abs q.y ≤ 1) :
    Fraction.abs (projectiveQuadrance p - projectiveQuadrance q) ≤ 2 * (cell.widthX + cell.widthY) := by
  let horizontal : Interval.Bounds := ⟨cell.xLower, cell.xUpper, cell.x_valid⟩
  let vertical : Interval.Bounds := ⟨cell.yLower, cell.yUpper, cell.y_valid⟩
  have x : Fraction.abs (p.x - q.x) ≤ cell.widthX :=
    Interval.Bounds.abs_sub_le_width (interval := horizontal) ⟨pin.1, pin.2.1⟩ ⟨qin.1, qin.2.1⟩
  have y : Fraction.abs (p.y - q.y) ≤ cell.widthY :=
    Interval.Bounds.abs_sub_le_width (interval := vertical) pin.2.2 qin.2.2
  rw [projectiveQuadrance_eq, projectiveQuadrance_eq,
    show 1 + p.x ^ 2 + p.y ^ 2 - (1 + q.x ^ 2 + q.y ^ 2) =
      (p.x ^ 2 - q.x ^ 2) + (p.y ^ 2 - q.y ^ 2) by ring1]
  exact ((abs_add_le_direct _ _).trans
    (Arithmetic.add_le_add_direct (abs_square_sub_le px qx x) (abs_square_sub_le py qy y))).trans_eq (by ring1)

/-- Two actual tags in one bounded chart rectangle give nearby finite projective quarter readings.

Both readings use the same quarter grid. The allowance tends to zero with
the side lengths of the original rectangle, independently of the tags.
-/
public theorem abs_projectiveQuarterArea_retag_le (grid : QuarterPeriod.Quadrature) (cell : Box) {p q : Point Rational}
    (pin : cell.Contains ⟨p.x, p.y⟩) (qin : cell.Contains ⟨q.x, q.y⟩)
    (px : Fraction.abs p.x ≤ 1) (py : Fraction.abs p.y ≤ 1)
    (qx : Fraction.abs q.x ≤ 1) (qy : Fraction.abs q.y ≤ 1) :
    Fraction.abs (projectiveQuarterArea grid p - projectiveQuarterArea grid q) ≤ 56 * (cell.widthX + cell.widthY) := by
  apply (abs_projectiveQuarterArea_sub_le grid p q).trans
  unfold projectiveAreaVariation
  have magnitude : 4 * (1 + projectiveQuadrance p + projectiveQuadrance q) ≤ (28 : Rational) :=
    (Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Arithmetic.add_le_add_direct
        (Arithmetic.add_le_add_direct (show (1 : Rational) ≤ 1 from le_rfl) (quadrance_le_three px py))
        (quadrance_le_three qx qy))
      (by decide +kernel : (0 : Rational) ≤ 4)).trans_eq (by ring1)
  exact (Arithmetic.mul_le_mul_direct magnitude (quadrance_shift_le cell pin qin px py qx qy)
    (Arithmetic.abs_nonneg_direct _) (by decide +kernel)).trans_eq (by ring1)

end Purelib.Geometry.Surfaces.Implicit.GaussMap
