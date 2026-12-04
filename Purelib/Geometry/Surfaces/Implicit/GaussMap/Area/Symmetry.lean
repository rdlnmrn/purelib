module

public import Purelib.Geometry.Surfaces.Implicit.GaussMap.Area.Primitive
-- Identify the existing positive-square reading with its actual nested low-tag folds.
public import Purelib.Integration.Partition.Interval.Reading.Reversal
import Purelib.Data.List.Rat.Linear
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Reflecting the actual projective square's dyadic readings -/

namespace Purelib.Geometry.Surfaces.Implicit.GaussMap

open Purelib.Data.Rat
open Purelib.Data.List.Rat.Linear (sum_congr sum_zero)
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs (abs_add_le_direct abs_mul_direct abs_of_nonnegative)
open Interval (Bounds)
open Interval.Bisection (rightHalf)
open Purelib.Integration.Partition renaming Interval → Cell
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond
open QuarterPeriod (Quadrature span)

/-- Negating the original first projective coordinate leaves the retained auxiliary reading unchanged. -/
private theorem quarter_even_first (quarter : Quadrature) (x y : Rational) :
    projectiveQuarterArea quarter ⟨-x, y⟩ = projectiveQuarterArea quarter ⟨x, y⟩ := by
  apply Cell.taggedReading_congr
  intro tag _
  have same : projectiveQuadrance ⟨-x, y⟩ = projectiveQuadrance ⟨x, y⟩ := by
    rw [projectiveQuadrance_eq, projectiveQuadrance_eq]
    ring1
  rw [projectiveAreaSlice_eq_kernel, projectiveAreaSlice_eq_kernel, same]

/-- Negating the original second projective coordinate leaves the retained auxiliary reading unchanged. -/
private theorem quarter_even_second (quarter : Quadrature) (x y : Rational) :
    projectiveQuarterArea quarter ⟨x, -y⟩ = projectiveQuarterArea quarter ⟨x, y⟩ := by
  apply Cell.taggedReading_congr
  intro tag _
  have same : projectiveQuadrance ⟨x, -y⟩ = projectiveQuadrance ⟨x, y⟩ := by
    rw [projectiveQuadrance_eq, projectiveQuadrance_eq]
    ring1
  rw [projectiveAreaSlice_eq_kernel, projectiveAreaSlice_eq_kernel, same]

/-- The positive half of the original signed unit span is the existing quarter span. -/
private theorem rightHalf_eq_span (original : Bounds) (lower : original.lower = -1) (upper : original.upper = 1) :
    rightHalf original = span := by
  obtain ⟨first, last, ordered⟩ := original
  change first = -1 at lower
  change last = 1 at upper
  cases lower
  cases upper
  exact (by decide +kernel : rightHalf ⟨-1, 1, by decide +kernel⟩ = span)

/-- Two nonnegative readings bounded by two differ in absolute value by at most two. -/
private theorem abs_sub_le_two {first last : Rational} (a : 0 ≤ first ∧ first ≤ 2) (b : 0 ≤ last ∧ last ≤ 2) :
    Fraction.abs (first - last) ≤ 2 := by
  change max (first - last) (-(first - last)) ≤ 2
  have reverse : -(first - last) = last - first := by ring1
  rw [reverse]
  exact Basic.max_le (((Arithmetic.sub_le_sub_left_direct b.1 first).trans_eq (by ring1)).trans a.2)
    (((Arithmetic.sub_le_sub_left_direct a.1 last).trans_eq (by ring1)).trans b.2)

/-- Reflection of one bounded even column costs only the exact pair of endpoint readings. -/
private theorem abs_full_sub_double_le (original : Bounds) (lower : original.lower = -1) (upper : original.upper = 1)
    (depth : Nat) (read : Rational → Rational) (even : ∀ t, read (-t) = read t)
    (bounded : ∀ t, 0 ≤ read t ∧ read t ≤ 2) :
    Fraction.abs (Cell.taggedReading (Cell.dyadic original (depth + 1)) read -
      2 * Cell.taggedReading (Cell.dyadic span depth) read) ≤ 2 * (1 / 2 : Rational) ^ depth := by
  have reflected : ∀ t, read (original.lower + original.upper - t) = read t := by
    intro t
    rw [lower, upper, show (-1 : Rational) + 1 - t = -t by ring1, even]
  have exactDifference := Cell.taggedReading_even_sub_double_eq original depth read reflected
  rw [rightHalf_eq_span original lower upper, upper, show span.width = 1 by decide +kernel,
    Fraction.Field.one_mul] at exactDifference
  have width : 0 ≤ (1 / 2 : Rational) ^ depth := Arithmetic.pow_nonneg_direct (by decide +kernel) _
  rw [exactDifference, abs_mul_direct, abs_of_nonnegative width]
  exact (Arithmetic.mul_le_mul_of_nonneg_left_direct (abs_sub_le_two (bounded 1) (bounded 0)) width).trans_eq
    (by ring1)

/-- A constant scalar doubles the actual lower-tag fold with its same retained weights. -/
private theorem taggedReading_double (cells : List Cell) (read : Rational → Rational) :
    Cell.taggedReading cells (fun t => 2 * read t) = 2 * Cell.taggedReading cells read := by
  have zeros : Cell.taggedReading cells (fun _ => 0) = 0 := by
    unfold Cell.taggedReading
    exact (sum_congr _ _ cells (fun _ _ => Fraction.Field.mul_zero_direct _)).trans
      (sum_zero cells)
  calc
    _ = Cell.taggedReading cells (fun t => 2 * read t + 0) :=
      Cell.taggedReading_congr _ (fun _ _ => by ring1)
    _ = _ := by rw [Cell.taggedReading_linear, zeros]; ring1

/-- The actual doubly tagged signed square differs from four positive quarter readings by a shrinking rational amount.

Both signed axes have endpoints minus one and one. Their full dyadic
depth is one larger than the positive square's depth, so corresponding
original cells have the same widths. The auxiliary quarter grid is kept
fixed, and each reflected finish-tag correction pays only its actual
endpoints. This also applies to the depth-zero positive square.
-/
public theorem abs_projectiveSignedSquareArea_sub_four_unit_le (horizontal vertical : Bounds)
    (left : horizontal.lower = -1) (right : horizontal.upper = 1)
    (bottom : vertical.lower = -1) (top : vertical.upper = 1) (depth : Nat) (quarter : Quadrature) :
    Fraction.abs (Cell.taggedReading (Cell.dyadic horizontal (depth + 1)) (fun x =>
      Cell.taggedReading (Cell.dyadic vertical (depth + 1)) (fun y => projectiveQuarterArea quarter ⟨x, y⟩)) -
      4 * projectiveUnitSquareArea (Quadrature.build depth) (Quadrature.build depth) quarter) ≤
        8 * (1 / 2 : Rational) ^ depth := by
  let full := Cell.dyadic horizontal (depth + 1)
  let positive := Cell.dyadic span depth
  let column := fun x => Cell.taggedReading (Cell.dyadic vertical (depth + 1))
    (fun y => projectiveQuarterArea quarter ⟨x, y⟩)
  let unit := fun x => Cell.taggedReading positive (fun y => projectiveQuarterArea quarter ⟨x, y⟩)
  let width := (1 / 2 : Rational) ^ depth
  have columns (x : Rational) : Fraction.abs (column x - 2 * unit x) ≤ 2 * width :=
    abs_full_sub_double_le vertical bottom top depth (fun y => projectiveQuarterArea quarter ⟨x, y⟩)
      (quarter_even_second quarter x) (fun y => projectiveQuarterArea_bounds quarter ⟨x, y⟩)
  have horizontalWidth : horizontal.upper - horizontal.lower = 2 := by rw [left, right]; decide +kernel
  have transfer := (Cell.dyadic_chain horizontal (depth + 1)).weightedReading_sub_le
    (Cell.dyadic_ordered horizontal (depth + 1)) (fun cell => column cell.start)
    (fun cell => 2 * unit cell.start) (fun cell _ => columns cell.start)
  change Fraction.abs (Cell.taggedReading full column - Cell.taggedReading full (fun x => 2 * unit x)) ≤
    (horizontal.upper - horizontal.lower) * (2 * width) at transfer
  rw [taggedReading_double, horizontalWidth] at transfer
  have even (x : Rational) : unit (-x) = unit x :=
    Cell.taggedReading_congr _ (fun cell _ => quarter_even_first quarter x cell.start)
  have bounded (x : Rational) : 0 ≤ unit x ∧ unit x ≤ 2 := by
    have paid := (Cell.dyadic_chain span depth).taggedReading_bounds (Cell.dyadic_ordered span depth)
      (fun y => projectiveQuarterArea quarter ⟨x, y⟩) (fun cell _ =>
        projectiveQuarterArea_bounds quarter ⟨x, cell.start⟩)
    rw [show span.upper - span.lower = 1 by decide +kernel, Fraction.Field.one_mul, Fraction.Field.one_mul] at paid
    exact paid
  have outer := abs_full_sub_double_le horizontal left right depth unit even bounded
  have scale : Fraction.abs (2 * (Cell.taggedReading full unit - 2 * Cell.taggedReading positive unit)) ≤
      2 * (2 * width) := by
    rw [abs_mul_direct, show Fraction.abs (2 : Rational) = 2 by decide +kernel]
    exact Arithmetic.mul_le_mul_of_nonneg_left_direct outer (by decide +kernel)
  unfold projectiveUnitSquareArea
  rw [(Quadrature.build depth).cells_eq, Quadrature.build_depth]
  change Fraction.abs (Cell.taggedReading full column - 4 * Cell.taggedReading positive unit) ≤ 8 * width
  rw [show Cell.taggedReading full column - 4 * Cell.taggedReading positive unit =
    (Cell.taggedReading full column - 2 * Cell.taggedReading full unit) +
    2 * (Cell.taggedReading full unit - 2 * Cell.taggedReading positive unit) by ring1]
  exact ((abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct transfer scale)).trans_eq (by ring1)

end Purelib.Geometry.Surfaces.Implicit.GaussMap
