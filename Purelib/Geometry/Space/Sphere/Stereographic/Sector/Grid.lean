module

meta import Purelib.Elab.ConstructiveInjectivity

public import Purelib.Geometry.Space.Sphere.Stereographic.Sector
public import Purelib.Approximation.Rational.Grid.Unit
import Purelib.Data.List.Flatten
import Purelib.Data.List.Filter
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.OfFn.Nodup
import Purelib.Data.List.Map
import Purelib.Data.List.Nodup
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Data.Rat.Fraction.Cast
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
public import Purelib.Data.Rat.Grid.Index
import Purelib.Tactic.Ring

/-!
# Original sector square grids

The bounded pair of indices selects the actual closed square in the positive
unit quadrant. Quarter rotations retain those same original squares in the
other closed quadrants. Circle candidates use exact integer endpoint squares.
-/

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic.Sector.Grid

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Approximation.Rational.Grid
open Purelib.Data.List
open Purelib.Data.Rat
open Purelib.Data.Rat.Grid.Index
open Fraction.Order

/-- The actual horizontal and vertical indices of a square in an `n` by `n` grid. -/
abbrev Index (n : Nat) := Fin n × Fin n

/-- The lower endpoint of one coordinate of the original square. -/
@[expose] def lower {n : Nat} (index : Fin n) : Rational :=
  Unit.node n index.castSucc

/-- The upper endpoint of one coordinate of the original square. -/
@[expose] def upper {n : Nat} (index : Fin n) : Rational :=
  Unit.node n index.succ

/-- Membership in an actual closed square, expressed in the original positive coordinates. -/
@[expose] def Contains {n : Nat} (index : Index n) (point : Point Rational) : Prop :=
  lower index.1 ≤ point.x ∧ point.x ≤ upper index.1 ∧
    lower index.2 ≤ point.y ∧ point.y ≤ upper index.2

/-- Decide the four original rational endpoint comparisons. -/
instance containsDecidable {n : Nat} (index : Index n) (point : Point Rational) :
    Decidable (Contains index point) := inferInstanceAs (Decidable (_ ∧ _))

/-- Membership in the same closed square after the original quarter rotation. -/
@[expose] def QuadrantContains {n : Nat} (quarter : Quadrant) (index : Index n)
    (point : Point Rational) : Prop :=
  Contains index (Quadrant.unrotate quarter point)

/-- Decide membership using the same original inverse quarter rotation. -/
instance quadrantContainsDecidable {n : Nat} (quarter : Quadrant) (index : Index n)
    (point : Point Rational) : Decidable (QuadrantContains quarter index point) :=
  inferInstanceAs (Decidable (Contains index (Quadrant.unrotate quarter point)))

/-- The squared side length of each original square. -/
@[expose] def area (n : Nat) : Rational := (1 / (n : Rational)) * (1 / (n : Rational))

/-- The conservative circle candidate tests both actual integer endpoint squares.

Equality is retained at both endpoints, including tangencies and shared grid
edges. The two comparisons are executable natural-number comparisons.
-/
@[expose] def Crossing {n : Nat} (index : Index n) : Prop :=
  index.1.val * index.1.val + index.2.val * index.2.val ≤ n * n ∧
    n * n ≤ (index.1.val + 1) * (index.1.val + 1) + (index.2.val + 1) * (index.2.val + 1)

/-- Decide the exact two endpoint-square comparisons. -/
instance crossingDecidable {n : Nat} (index : Index n) : Decidable (Crossing index) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Enumerate all actual square indices in row-major order. -/
@[expose] def squares (n : Nat) : List (Index n) :=
  (List.ofFn fun i : Fin n => List.ofFn fun j : Fin n => (i, j)).flatten

/-- Retain the original row-major square indices selected by the crossing test. -/
@[expose] def crossings (n : Nat) : List (Index n) :=
  (squares n).filter fun index => decide (Crossing index)

/-- The candidate area is the number of retained squares times their actual square area. -/
@[expose] def crossingArea (n : Nat) : Rational :=
  ((crossings n).length : Rational) * area n

/-- A square in either original coordinate-axis strip has a zero lower index. -/
@[expose] def AxisStrip {n : Nat} (index : Index n) : Prop :=
  index.1.val = 0 ∨ index.2.val = 0

/-- Decide the two original coordinate-axis strip comparisons. -/
instance axisStripDecidable {n : Nat} (index : Index n) : Decidable (AxisStrip index) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- Retain the original square indices in the two closed coordinate-axis strips. -/
@[expose] def axisSquares (n : Nat) : List (Index n) :=
  (squares n).filter fun index => decide (AxisStrip index)

/-- The total area of the separately retained original axis-strip squares. -/
@[expose] def axisArea (n : Nat) : Rational :=
  ((axisSquares n).length : Rational) * area n

/-- Every original bounded square index occurs in the ordered table. -/
theorem squares_complete {n : Nat} (index : Index n) : index ∈ squares n := by
  cases index with
  | mk first second =>
      exact mem_flatten_of_mem (OfFn.Basic.mem_ofFn.mpr ⟨first, rfl⟩)
        (OfFn.Basic.mem_ofFn.mpr ⟨second, rfl⟩)

/-- The ordered table contains exactly the n by n square occurrences. -/
theorem squares_length (n : Nat) : (squares n).length = n * n :=
  Flatten.length_flatten_ofFn (fun i j => (i, j))

/-- The filtered table retains exactly the candidate square indices. -/
theorem mem_crossings {n : Nat} (index : Index n) : index ∈ crossings n ↔ Crossing index := by
  constructor
  · intro member
    exact of_decide_eq_true (Filter.mem_filter.mp member).2
  · intro crossing
    exact Filter.mem_filter.mpr ⟨squares_complete index, decide_eq_true crossing⟩

/-- Consecutive endpoints differ by the same original unit-grid mesh. -/
theorem width {n : Nat} (index : Fin n) :
    upper index - lower index = (1 : Rational) / (n : Rational) := by
  unfold upper lower Unit.node
  rewrite [Fraction.Arithmetic.normalizedDiv_eq,
    Fraction.Arithmetic.normalizedDiv_eq]
  change ((index.val + 1 : Nat) : Rational) / (n : Rational) -
    (index.val : Rational) / (n : Rational) = _
  rewrite [Fraction.Cast.natCast_add_direct, Nat.cast_one]
  simp only [Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- The product of the actual coordinate widths is the retained square area. -/
theorem area_eq_widths {n : Nat} (index : Index n) :
    (upper index.1 - lower index.1) * (upper index.2 - lower index.2) = area n := by
  rewrite [width index.1, width index.2]
  rfl

/-- The lower endpoint is the same original natural index times the mesh. -/
theorem lower_eq_mesh {n : Nat} (index : Fin n) :
    lower index = (index.val : Rational) * ((1 : Rational) / (n : Rational)) := by
  unfold lower Unit.node
  rewrite [Fraction.Arithmetic.normalizedDiv_eq]
  change (index.val : Rational) / (n : Rational) = _
  simp only [Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- The upper endpoint is the successor original natural index times the mesh. -/
theorem upper_eq_mesh {n : Nat} (index : Fin n) :
    upper index = ((index.val + 1 : Nat) : Rational) * ((1 : Rational) / (n : Rational)) := by
  unfold upper Unit.node
  rewrite [Fraction.Arithmetic.normalizedDiv_eq]
  change ((index.val + 1 : Nat) : Rational) / (n : Rational) = _
  simp only [Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- Select an original bounded unit-grid interval for a rational coordinate.

The finite scan handles the first intervals, and the last interval handles
the remaining endpoint strip. Both choices retain the original grid index.
-/
@[expose] def coordinate : (n : Nat) → 0 < n → Rational → Fin n
  | 0, positive, _ => False.elim (Nat.not_lt_zero 0 positive)
  | n + 1, _, value =>
      if value ≤ (n : Rational) * ((1 : Rational) / ((n + 1 : Nat) : Rational)) then
        coordinateIndex 0 (1 / ((n + 1 : Nat) : Rational)) value n
      else Fin.last n

/-- The selected original unit-grid interval contains every coordinate in the closed unit interval. -/
theorem coordinate_contains {n : Nat} (positive : 0 < n) (value : Rational)
    (inside : 0 ≤ value ∧ value ≤ 1) :
    lower (coordinate n positive value) ≤ value ∧ value ≤ upper (coordinate n positive value) := by
  cases n with
  | zero => exact False.elim (Nat.not_lt_zero 0 positive)
  | succ n =>
      have meshPositive : (0 : Rational) < 1 / ((n + 1 : Nat) : Rational) :=
        Field.div_pos_direct (by decide) (Fraction.Cast.Order.natCast_pos_direct positive)
      by_cases beforeLast : value ≤ (n : Rational) * ((1 : Rational) / ((n + 1 : Nat) : Rational))
      · have scan := coordinateIndex_mem meshPositive n inside.1 (by
          calc
            value ≤ (n : Rational) * ((1 : Rational) / ((n + 1 : Nat) : Rational)) := beforeLast
            _ = 0 + (n : Rational) * ((1 : Rational) / ((n + 1 : Nat) : Rational)) := by ring1)
        change lower (if value ≤ (n : Rational) * (1 / ((n + 1 : Nat) : Rational)) then
            coordinateIndex 0 (1 / ((n + 1 : Nat) : Rational)) value n
          else Fin.last n) ≤ value ∧ value ≤
          upper (if value ≤ (n : Rational) * (1 / ((n + 1 : Nat) : Rational)) then
            coordinateIndex 0 (1 / ((n + 1 : Nat) : Rational)) value n
          else Fin.last n)
        rewrite [ite_eq_left beforeLast]
        constructor
        · calc
            _ = 0 + ((coordinateIndex 0
                (1 / ((n + 1 : Nat) : Rational)) value n).val : Rational) *
                  (1 / ((n + 1 : Nat) : Rational)) := by
                    rewrite [lower_eq_mesh]
                    ring1
            _ ≤ value := scan.1
        · calc
            value ≤ 0 + (((coordinateIndex 0
                (1 / ((n + 1 : Nat) : Rational)) value n).val : Nat) + 1) *
                  (1 / ((n + 1 : Nat) : Rational)) := scan.2
            _ = _ := by
              rewrite [upper_eq_mesh, Fraction.Cast.natCast_add_direct
                (coordinateIndex 0 (1 / ((n + 1 : Nat) : Rational)) value n).val 1, Nat.cast_one]
              ring1
      · change lower (if value ≤ (n : Rational) * (1 / ((n + 1 : Nat) : Rational)) then
            coordinateIndex 0 (1 / ((n + 1 : Nat) : Rational)) value n
          else Fin.last n) ≤ value ∧ value ≤
          upper (if value ≤ (n : Rational) * (1 / ((n + 1 : Nat) : Rational)) then
            coordinateIndex 0 (1 / ((n + 1 : Nat) : Rational)) value n
          else Fin.last n)
        rewrite [ite_eq_right beforeLast]
        constructor
        · calc
            lower (Fin.last n) = (n : Rational) * (1 / ((n + 1 : Nat) : Rational)) := by
              rewrite [lower_eq_mesh]
              rfl
            _ ≤ value := (Arithmetic.lt_of_not_ge_direct beforeLast).le
        · have last : upper (Fin.last n) = 1 := Unit.node_one positive (Fin.last n).succ rfl
          exact inside.2.trans_eq last.symm

/-- Select the pair of original square indices for a point of the closed unit square. -/
@[expose] def squareContaining {n : Nat} (positive : 0 < n) (point : Point Rational) : Index n :=
  (coordinate n positive point.x, coordinate n positive point.y)

/-- The selected original square contains every point of the closed unit square. -/
theorem squareContaining_contains {n : Nat} (positive : 0 < n) (point : Point Rational)
    (first : 0 ≤ point.x ∧ point.x ≤ 1) (second : 0 ≤ point.y ∧ point.y ≤ 1) :
    Contains (squareContaining positive point) point :=
  ⟨(coordinate_contains positive point.x first).1, (coordinate_contains positive point.x first).2,
    (coordinate_contains positive point.y second).1, (coordinate_contains positive point.y second).2⟩

/-- Select a square using the original inverse quarter rotation of the supplied point. -/
@[expose] def quadrantSquareContaining {n : Nat} (positive : 0 < n) (quarter : Quadrant)
    (point : Point Rational) : Index n := squareContaining positive (Quadrant.unrotate quarter point)

/-- The selected quadrant square contains the original point when its rotated coordinates lie in the unit square. -/
theorem quadrantSquareContaining_contains {n : Nat} (positive : 0 < n) (quarter : Quadrant)
    (point : Point Rational)
    (first : 0 ≤ (Quadrant.unrotate quarter point).x ∧ (Quadrant.unrotate quarter point).x ≤ 1)
    (second : 0 ≤ (Quadrant.unrotate quarter point).y ∧ (Quadrant.unrotate quarter point).y ≤ 1) :
    QuadrantContains quarter (quadrantSquareContaining positive quarter point) point :=
  squareContaining_contains positive (Quadrant.unrotate quarter point) first second

/-- Each positive grid square belongs to its original closed quadrant. -/
theorem quadrant_of_square {n : Nat} (positive : 0 < n) (quarter : Quadrant)
    (index : Index n) (point : Point Rational) (inside : QuadrantContains quarter index point) :
    Quadrant.Contains quarter point := by
  have first := (Unit.node_bounds positive index.1.castSucc).1
  have second := (Unit.node_bounds positive index.2.castSucc).1
  exact ⟨first.trans inside.1, second.trans inside.2.2.1⟩

/-- A disk point in a rotated grid square belongs to the same original sector. -/
theorem sector_of_square {n : Nat} (positive : 0 < n) (quarter : Quadrant)
    (index : Index n) (point : Point Rational) (inside : QuadrantContains quarter index point)
    (disk : InDisk point) : Sector.Contains quarter point :=
  ⟨disk, quadrant_of_square positive quarter index point inside⟩

/-- Scaling a point in an original grid square places both coordinates between its integer endpoints. -/
private theorem scaled_bounds {n : Nat} (positive : 0 < n) (index : Index n)
    (point : Point Rational) (inside : Contains index point) :
    (index.1.val : Rational) ≤ point.x * (n : Rational) ∧
      point.x * (n : Rational) ≤ ((index.1.val + 1 : Nat) : Rational) ∧
      (index.2.val : Rational) ≤ point.y * (n : Rational) ∧
      point.y * (n : Rational) ≤ ((index.2.val + 1 : Nat) : Rational) := by
  have positiveR := Fraction.Cast.Order.natCast_pos_direct positive
  have firstLower := Arithmetic.mul_le_mul_of_nonneg_right_direct
    inside.1 positiveR.le
  have firstUpper := Arithmetic.mul_le_mul_of_nonneg_right_direct
    inside.2.1 positiveR.le
  have secondLower := Arithmetic.mul_le_mul_of_nonneg_right_direct
    inside.2.2.1 positiveR.le
  have secondUpper := Arithmetic.mul_le_mul_of_nonneg_right_direct
    inside.2.2.2 positiveR.le
  change Unit.node n index.1.castSucc * (n : Rational) ≤ _ at firstLower
  change _ ≤ Unit.node n index.1.succ * (n : Rational) at firstUpper
  change Unit.node n index.2.castSucc * (n : Rational) ≤ _ at secondLower
  change _ ≤ Unit.node n index.2.succ * (n : Rational) at secondUpper
  rewrite [Unit.node_scaled positive index.1.castSucc] at firstLower
  rewrite [Unit.node_scaled positive index.1.succ] at firstUpper
  rewrite [Unit.node_scaled positive index.2.castSucc] at secondLower
  rewrite [Unit.node_scaled positive index.2.succ] at secondUpper
  exact ⟨firstLower, firstUpper, secondLower, secondUpper⟩

/-- The scaled original squared radius lies between the square's two integer corner readings. -/
private theorem radius_bounds {n : Nat} (positive : 0 < n) (index : Index n)
    (point : Point Rational) (inside : Contains index point) :
    ((index.1.val * index.1.val + index.2.val * index.2.val : Nat) : Rational) ≤
      (point.x * point.x + point.y * point.y) * ((n : Rational) * (n : Rational)) ∧
    (point.x * point.x + point.y * point.y) * ((n : Rational) * (n : Rational)) ≤
      (((index.1.val + 1) * (index.1.val + 1) +
        (index.2.val + 1) * (index.2.val + 1) : Nat) : Rational) := by
  let bounds := scaled_bounds positive index point inside
  have firstZero : (0 : Rational) ≤ (index.1.val : Rational) :=
    Fraction.Cast.Order.natCast_le_direct (Nat.zero_le index.1.val)
  have secondZero : (0 : Rational) ≤ (index.2.val : Rational) :=
    Fraction.Cast.Order.natCast_le_direct (Nat.zero_le index.2.val)
  have firstScaled := firstZero.trans bounds.1
  have secondScaled := secondZero.trans bounds.2.2.1
  have firstUpper := firstScaled.trans bounds.2.1
  have secondUpper := secondScaled.trans bounds.2.2.2
  have firstLowSquare := Arithmetic.mul_le_mul_direct
    bounds.1 bounds.1 firstZero firstScaled
  have secondLowSquare := Arithmetic.mul_le_mul_direct
    bounds.2.2.1 bounds.2.2.1 secondZero secondScaled
  have firstHighSquare := Arithmetic.mul_le_mul_direct
    bounds.2.1 bounds.2.1 firstScaled firstUpper
  have secondHighSquare := Arithmetic.mul_le_mul_direct
    bounds.2.2.2 bounds.2.2.2 secondScaled secondUpper
  constructor
  · calc
      _ = (index.1.val : Rational) * index.1.val + (index.2.val : Rational) * index.2.val := by
        rewrite [Fraction.Cast.natCast_add_direct,
          Fraction.Cast.natCast_mul_direct,
          Fraction.Cast.natCast_mul_direct]
        rfl
      _ ≤ (point.x * (n : Rational)) * (point.x * (n : Rational)) +
          (point.y * (n : Rational)) * (point.y * (n : Rational)) :=
        Arithmetic.add_le_add_direct firstLowSquare secondLowSquare
      _ = _ := by ring1
  · calc
      _ = (point.x * (n : Rational)) * (point.x * (n : Rational)) +
          (point.y * (n : Rational)) * (point.y * (n : Rational)) := by ring1
      _ ≤ (((index.1.val + 1 : Nat) : Rational) * ((index.1.val + 1 : Nat) : Rational) +
          ((index.2.val + 1 : Nat) : Rational) * ((index.2.val + 1 : Nat) : Rational)) :=
        Arithmetic.add_le_add_direct firstHighSquare secondHighSquare
      _ = _ := by
        rewrite [Fraction.Cast.natCast_add_direct
          ((index.1.val + 1) * (index.1.val + 1))
          ((index.2.val + 1) * (index.2.val + 1)),
          Fraction.Cast.natCast_mul_direct (index.1.val + 1) (index.1.val + 1),
          Fraction.Cast.natCast_mul_direct (index.2.val + 1) (index.2.val + 1)]
        rfl

/-- A square containing an original disk point and an original non-disk point is retained. -/
theorem crossing_of_mixed {n : Nat} (positive : 0 < n) (index : Index n)
    (insidePoint outsidePoint : Point Rational)
    (insideSquare : Contains index insidePoint) (outsideSquare : Contains index outsidePoint)
    (disk : InDisk insidePoint) (outside : ¬ InDisk outsidePoint) : Crossing index := by
  have denominatorPositive := Fraction.Cast.Order.natCast_pos_direct positive
  have factorNonnegative := Arithmetic.mul_nonneg_direct
    denominatorPositive.le denominatorPositive.le
  have diskBound := disk
  change radiusSquared.eval (Point.environment insidePoint) ≤ 1 at diskBound
  rewrite [radiusSquared_eval] at diskBound
  have outsideBound := outside
  change ¬ radiusSquared.eval (Point.environment outsidePoint) ≤ 1 at outsideBound
  rewrite [radiusSquared_eval] at outsideBound
  have scaledInside := Arithmetic.mul_le_mul_of_nonneg_right_direct
    diskBound factorNonnegative
  have scaledOutside := Arithmetic.mul_le_mul_of_nonneg_right_direct
    (Arithmetic.lt_of_not_ge_direct outsideBound).le factorNonnegative
  constructor
  · apply Fraction.Cast.Order.natCast_le_iff_direct.mp
    calc
      _ ≤ (insidePoint.x * insidePoint.x + insidePoint.y * insidePoint.y) *
          ((n : Rational) * (n : Rational)) := (radius_bounds positive index insidePoint insideSquare).1
      _ ≤ (1 : Rational) * ((n : Rational) * (n : Rational)) := scaledInside
      _ = ((n * n : Nat) : Rational) := by
        rewrite [Fraction.Cast.natCast_mul_direct]
        ring1
  · apply Fraction.Cast.Order.natCast_le_iff_direct.mp
    calc
      ((n * n : Nat) : Rational) = (1 : Rational) * ((n : Rational) * (n : Rational)) := by
        rewrite [Fraction.Cast.natCast_mul_direct]
        ring1
      _ ≤ (outsidePoint.x * outsidePoint.x + outsidePoint.y * outsidePoint.y) *
          ((n : Rational) * (n : Rational)) := scaledOutside
      _ ≤ _ := (radius_bounds positive index outsidePoint outsideSquare).2

/-- The original inverse quarter rotation preserves disk membership. -/
theorem inDisk_unrotate (quarter : Quadrant) (point : Point Rational) :
    InDisk (Quadrant.unrotate quarter point) ↔ InDisk point := by
  change radiusSquared.eval (Point.environment (Quadrant.unrotate quarter point)) ≤ 1 ↔
    radiusSquared.eval (Point.environment point) ≤ 1
  rewrite [radiusSquared_eval, radiusSquared_eval, Quadrant.unrotate_radius]
  exact Iff.rfl

/-- The same mixed-square coverage holds after each original quarter rotation. -/
theorem quadrant_crossing_of_mixed {n : Nat} (positive : 0 < n) (quarter : Quadrant)
    (index : Index n) (insidePoint outsidePoint : Point Rational)
    (insideSquare : QuadrantContains quarter index insidePoint)
    (outsideSquare : QuadrantContains quarter index outsidePoint)
    (disk : InDisk insidePoint) (outside : ¬ InDisk outsidePoint) : Crossing index :=
  crossing_of_mixed positive index (Quadrant.unrotate quarter insidePoint)
    (Quadrant.unrotate quarter outsidePoint) insideSquare outsideSquare
    ((inDisk_unrotate quarter insidePoint).mpr disk)
    (fun rotated => outside ((inDisk_unrotate quarter outsidePoint).mp rotated))

/-- Every original closed grid square containing a unit-circle point is a crossing.

The endpoint inequalities include equalities, so a point on a shared edge or
corner is covered in every square that contains it.
-/
theorem quadrant_crossing_of_circle {n : Nat} (positive : 0 < n) (quarter : Quadrant)
    (index : Index n) (point : Point Rational)
    (inside : QuadrantContains quarter index point)
    (circle : point.x * point.x + point.y * point.y = 1) : Crossing index := by
  have radius := radius_bounds positive index (Quadrant.unrotate quarter point) inside
  rewrite [Quadrant.unrotate_radius, circle] at radius
  constructor
  · apply Fraction.Cast.Order.natCast_le_iff_direct.mp
    calc
      _ ≤ (1 : Rational) * ((n : Rational) * (n : Rational)) := radius.1
      _ = ((n * n : Nat) : Rational) := by
        rewrite [Fraction.Cast.natCast_mul_direct]
        ring1
  · apply Fraction.Cast.Order.natCast_le_iff_direct.mp
    calc
      ((n * n : Nat) : Rational) = (1 : Rational) * ((n : Rational) * (n : Rational)) := by
        rewrite [Fraction.Cast.natCast_mul_direct]
        ring1
      _ ≤ _ := radius.2

/-- The intermediate lower-right integer corner reading. -/
private def corner {n : Nat} (index : Index n) : Nat :=
  (index.1.val + 1) * (index.1.val + 1) + index.2.val * index.2.val

/-- Strict natural comparison makes the corresponding natural square strictly larger. -/
private theorem square_lt_square {first second : Nat} (less : first < second) :
    first * first < second * second := by
  have positive : 0 < second := Nat.lt_of_le_of_lt (Nat.zero_le first) less
  have firstStep := Nat.mul_le_mul_left first (Nat.le_of_lt less)
  have secondStep := Nat.mul_lt_mul_of_pos_right less positive
  exact Nat.lt_of_le_of_lt firstStep secondStep

/-- A crossing charged to a column is no more than one square below another charged crossing. -/
private theorem vertical_close {n : Nat} (i j k : Fin n)
    (first : Crossing (i, j)) (second : corner (i, k) ≤ n * n) :
    k.val ≤ j.val + 1 := by
  by_cases close : k.val ≤ j.val + 1
  · exact close
  · have gap : j.val + 1 < k.val := Nat.lt_of_not_ge close
    have strict := Nat.add_lt_add_left (square_lt_square gap)
      ((i.val + 1) * (i.val + 1))
    exact False.elim ((Nat.not_le_of_gt strict) (second.trans first.2))

/-- A crossing charged to a row is no more than one square to the left of another charged crossing. -/
private theorem horizontal_close {n : Nat} (i k j : Fin n)
    (first : n * n ≤ corner (i, j)) (second : Crossing (k, j)) :
    k.val ≤ i.val + 1 := by
  by_cases close : k.val ≤ i.val + 1
  · exact close
  · have gap : i.val + 1 < k.val := Nat.lt_of_not_ge close
    have strict := Nat.add_lt_add_right (square_lt_square gap) (j.val * j.val)
    exact False.elim ((Nat.not_le_of_gt strict) (second.1.trans first))

/-- Charge each candidate to its original row or column and its transverse parity. -/
private def charge {n : Nat} (index : Index n) : Fin n × Fin 4 :=
  if corner index ≤ n * n then
    (index.1, ⟨index.2.val % 2, by have bound := Nat.mod_lt index.2.val (by decide : 0 < 2); omega0⟩)
  else
    (index.2, ⟨2 + index.1.val % 2, by have bound := Nat.mod_lt index.1.val (by decide : 0 < 2); omega0⟩)

/-- Every ordered bounded Cartesian table contains each pair at most once. -/
private theorem table_nodup (rows columns : Nat) :
    ((List.ofFn fun i : Fin rows => List.ofFn fun j : Fin columns => (i, j)).flatten).Nodup := by
  let indices : List (Fin rows) := List.ofFn fun i => i
  let fiber := fun i : Fin rows => List.ofFn fun j : Fin columns => (i, j)
  have rowsEq : (List.ofFn fun i : Fin rows => fiber i) = indices.map fiber := by
    have mapped := OfFn.Basic.map_ofFn (function := fun i : Fin rows => i) (transform := fiber)
    change indices.map fiber = (List.ofFn fun i : Fin rows => fiber i) at mapped
    exact mapped.symm
  rw [rowsEq, ← Flatten.flatMap_eq]
  apply Nodup.flatMap fiber
    (OfFn.Nodup.nodup_ofFn_of_injective (fun _ _ equal => equal))
  · intro i _
    apply OfFn.Nodup.nodup_ofFn_of_injective
    intro j k equal
    exact congrArg Prod.snd equal
  · intro first _ second _ distinct pair firstMember secondMember
    obtain ⟨j, firstEq⟩ := OfFn.Basic.mem_ofFn.mp firstMember
    obtain ⟨k, secondEq⟩ := OfFn.Basic.mem_ofFn.mp secondMember
    exact distinct (congrArg Prod.fst (firstEq.trans secondEq.symm))

/-- The original row-major square indices occur without duplication. -/
theorem squares_nodup (n : Nat) : (squares n).Nodup :=
  table_nodup n n

/-- The line and parity charge distinguishes all candidate square indices. -/
private theorem charge_injective {n : Nat} (left right : Index n)
    (leftCross : Crossing left) (rightCross : Crossing right)
    (same : charge left = charge right) : left = right := by
  rcases left with ⟨i, j⟩
  rcases right with ⟨k, l⟩
  by_cases first : corner (i, j) ≤ n * n
  · by_cases second : corner (k, l) ≤ n * n
    · have line := congrArg Prod.fst same
      have parity := congrArg (fun value : Fin n × Fin 4 => value.2.val) same
      simp only [charge, ite_eq_left first, ite_eq_left second] at line parity
      subst k
      have firstClose := vertical_close i j l leftCross second
      have secondClose := vertical_close i l j rightCross first
      have equal : j.val = l.val := by omega0
      cases Fin.ext equal
      rfl
    · have parity := congrArg (fun value : Fin n × Fin 4 => value.2.val) same
      simp only [charge, ite_eq_left first, ite_eq_right second] at parity
      have bound := Nat.mod_lt j.val (by decide : 0 < 2)
      omega0
  · by_cases second : corner (k, l) ≤ n * n
    · have parity := congrArg (fun value : Fin n × Fin 4 => value.2.val) same
      simp only [charge, ite_eq_right first, ite_eq_left second] at parity
      have bound := Nat.mod_lt l.val (by decide : 0 < 2)
      omega0
    · have line := congrArg Prod.fst same
      have parity := congrArg (fun value : Fin n × Fin 4 => value.2.val) same
      simp only [charge, ite_eq_right first, ite_eq_right second] at line parity
      subst l
      have firstAbove : n * n ≤ corner (i, j) := (Nat.lt_of_not_ge first).le
      have secondAbove : n * n ≤ corner (k, j) := (Nat.lt_of_not_ge second).le
      have firstClose := horizontal_close i k j firstAbove rightCross
      have secondClose := horizontal_close k i j secondAbove leftCross
      have equal : i.val = k.val := by omega0
      cases Fin.ext equal
      rfl

/-- A function injective on a duplicate-free list maps it to a duplicate-free list. -/
private theorem nodup_map_on {Alpha Beta : Type} (function : Alpha → Beta) :
    ∀ {entries : List Alpha}, entries.Nodup →
      (∀ first ∈ entries, ∀ second ∈ entries, function first = function second → first = second) →
      (entries.map function).Nodup
  | [], _, _ => .nil
  | head :: tail, unique, injective => by
      have parts := List.pairwise_cons.mp unique
      apply List.Pairwise.cons
      · intro value member equal
        obtain ⟨source, sourceMember, sourceEqual⟩ := Map.mem_map.mp member
        apply parts.1 source sourceMember
        exact injective head List.mem_cons_self source (List.mem_cons_of_mem head sourceMember)
          (equal.trans sourceEqual.symm)
      · apply nodup_map_on function parts.2
        intro first firstMember second secondMember equal
        exact injective first (List.mem_cons_of_mem head firstMember)
          second (List.mem_cons_of_mem head secondMember) equal

/-- The exact number of selected square indices is at most four per original grid line.

Each candidate is charged to a row or column according to its intermediate
corner. Candidates with the same charge lie in equal or adjacent transverse
positions; the retained parity tag distinguishes those positions.
-/
theorem crossings_length_le (n : Nat) : (crossings n).length ≤ 4 * n := by
  let selected := crossings n
  let carrier := (List.ofFn fun i : Fin n => List.ofFn fun tag : Fin 4 => (i, tag)).flatten
  have selectedUnique : selected.Nodup := Nodup.filter _ (table_nodup n n)
  have mappedUnique : (selected.map charge).Nodup := by
    apply nodup_map_on charge selectedUnique
    intro first firstMember second secondMember same
    exact charge_injective first second ((mem_crossings first).mp firstMember)
      ((mem_crossings second).mp secondMember) same
  have carrierUnique : carrier.Nodup := table_nodup n 4
  have contained : ∀ value ∈ selected.map charge, value ∈ carrier := by
    intro value member
    rcases Map.mem_map.mp member with ⟨original, _, rfl⟩
    cases retained : charge original with
    | mk line tag =>
        exact mem_flatten_of_mem (OfFn.Basic.mem_ofFn.mpr ⟨line, rfl⟩)
          (OfFn.Basic.mem_ofFn.mpr ⟨tag, rfl⟩)
  have lengthBound := Nodup.nodup_length_le_of_mem mappedUnique carrierUnique contained
  change (selected.map charge).length ≤ carrier.length at lengthBound
  rewrite [Map.length_map, Flatten.length_flatten_ofFn] at lengthBound
  change (crossings n).length ≤ n * 4 at lengthBound
  omega0

/-- The actual total area of the selected closed squares is bounded by four mesh sides. -/
theorem crossingArea_le {n : Nat} (positive : 0 < n) :
    crossingArea n ≤ (4 : Rational) / (n : Rational) := by
  have positiveR := Fraction.Cast.Order.natCast_pos_direct positive
  have meshNonnegative : (0 : Rational) ≤ 1 / (n : Rational) :=
    Field.div_nonneg_direct (by decide) positiveR.le
  have areaNonnegative : (0 : Rational) ≤ area n :=
    Arithmetic.mul_nonneg_direct meshNonnegative meshNonnegative
  have countBound := Fraction.Cast.Order.natCast_le_direct (crossings_length_le n)
  rewrite [Fraction.Cast.natCast_mul_direct] at countBound
  change ((crossings n).length : Rational) ≤ (4 : Rational) * (n : Rational) at countBound
  have scaled := Arithmetic.mul_le_mul_of_nonneg_right_direct countBound areaNonnegative
  have cancel := Fraction.Field.mul_inv_cancel (n : Rational) positiveR.ne'
  calc
    crossingArea n ≤ ((4 : Rational) * (n : Rational)) * area n := scaled
    _ = (4 : Rational) * ((n : Rational) * (n : Rational)⁻¹) * (n : Rational)⁻¹ := by
      dsimp only [area]
      simp only [Fraction.Field.div_eq_mul_inv_direct]
      ring1
    _ = (4 : Rational) / (n : Rational) := by
      rewrite [cancel, Fraction.Field.div_eq_mul_inv_direct]
      ring1

/-- A dyadic grid has the same explicit reciprocal boundary-area payment. -/
theorem crossingArea_dyadic (depth : Nat) :
    crossingArea (2 ^ depth) ≤ (4 : Rational) / ((2 ^ depth : Nat) : Rational) :=
  crossingArea_le (Nat.pow_pos (by decide))

/-- Membership in the axis table is exactly the original zero-index condition. -/
theorem mem_axisSquares {n : Nat} (index : Index n) : index ∈ axisSquares n ↔ AxisStrip index := by
  constructor
  · intro member
    exact of_decide_eq_true (Filter.mem_filter.mp member).2
  · intro strip
    exact Filter.mem_filter.mpr ⟨squares_complete index, decide_eq_true strip⟩

/-- A zero coordinate in a closed positive grid interval forces its lower index to be zero. -/
private theorem index_zero_of_coordinate {n : Nat} (positive : 0 < n) (index : Fin n)
    (coordinate : Rational) (lowerBound : lower index ≤ coordinate) (zero : coordinate = 0) :
    index.val = 0 := by
  have lowerLe : lower index ≤ 0 := by
    rewrite [← zero]
    exact lowerBound
  have lowerNonnegative : 0 ≤ lower index := (Unit.node_bounds positive index.castSucc).1
  have lowerZero : lower index = 0 := Fraction.Order.Basic.le_antisymm _ _ lowerLe lowerNonnegative
  have scaled := Unit.node_scaled positive index.castSucc
  change lower index * (n : Rational) = (index.val : Rational) at scaled
  rewrite [lowerZero, Fraction.Field.zero_mul_direct] at scaled
  have indexLe : (index.val : Rational) ≤ (0 : Rational) := by
    rewrite [← scaled]
    exact le_rfl
  have indexNatLe : index.val ≤ 0 := Fraction.Cast.Order.natCast_le_iff_direct.mp indexLe
  exact Nat.eq_zero_of_le_zero indexNatLe

/-- Every square containing an original axis point is retained in the separate axis strip. -/
theorem axisStrip_of_square {n : Nat} (positive : 0 < n) (index : Index n)
    (point : Point Rational) (inside : Contains index point) (axis : point.x = 0 ∨ point.y = 0) :
    AxisStrip index := by
  rcases axis with first | second
  · exact Or.inl (index_zero_of_coordinate positive index.1 point.x inside.1 first)
  · exact Or.inr (index_zero_of_coordinate positive index.2 point.y inside.2.2.1 second)

/-- Quarter rotation retains the same original coordinate-axis strip coverage. -/
theorem quadrant_axisStrip_of_square {n : Nat} (positive : 0 < n) (quarter : Quadrant)
    (index : Index n) (point : Point Rational) (inside : QuadrantContains quarter index point)
    (axis : point.x = 0 ∨ point.y = 0) : AxisStrip index :=
  axisStrip_of_square positive index (Quadrant.unrotate quarter point) inside
    ((Quadrant.unrotate_axes quarter point).mpr axis)

/-- Charge an axis-strip square to its nonzero direction and the original line index. -/
private def axisCharge {n : Nat} (index : Index n) : Fin n × Fin 2 :=
  if index.1.val = 0 then (index.2, 0) else (index.1, 1)

/-- The axis charge distinguishes original indices in the two retained strips. -/
private theorem axisCharge_injective {n : Nat} (left right : Index n)
    (leftStrip : AxisStrip left) (rightStrip : AxisStrip right)
    (same : axisCharge left = axisCharge right) : left = right := by
  rcases left with ⟨i, j⟩
  rcases right with ⟨k, l⟩
  by_cases first : i.val = 0
  · by_cases second : k.val = 0
    · have line := congrArg Prod.fst same
      simp only [axisCharge, ite_eq_left first, ite_eq_left second] at line
      exact Prod.ext (Fin.ext (first.trans second.symm)) line
    · have tag := congrArg (fun value : Fin n × Fin 2 => value.2.val) same
      simp only [axisCharge, ite_eq_left first, ite_eq_right second] at tag
      omega0
  · by_cases second : k.val = 0
    · have tag := congrArg (fun value : Fin n × Fin 2 => value.2.val) same
      simp only [axisCharge, ite_eq_right first, ite_eq_left second] at tag
      omega0
    · have line := congrArg Prod.fst same
      simp only [axisCharge, ite_eq_right first, ite_eq_right second] at line
      have jzero : j.val = 0 := leftStrip.resolve_left first
      have lzero : l.val = 0 := rightStrip.resolve_left second
      exact Prod.ext line (Fin.ext (jzero.trans lzero.symm))

/-- The two separately retained axis strips contain at most two squares per grid line.

The charge retains the original line index and a tag distinguishing the two
strips. The common origin square is retained only once in the filtered grid.
-/
theorem axisSquares_length_le (n : Nat) : (axisSquares n).length ≤ 2 * n := by
  let selected := axisSquares n
  let carrier := (List.ofFn fun i : Fin n => List.ofFn fun tag : Fin 2 => (i, tag)).flatten
  have selectedUnique : selected.Nodup := Nodup.filter _ (table_nodup n n)
  have mappedUnique : (selected.map axisCharge).Nodup := by
    apply nodup_map_on axisCharge selectedUnique
    intro first firstMember second secondMember same
    exact axisCharge_injective first second ((mem_axisSquares first).mp firstMember)
      ((mem_axisSquares second).mp secondMember) same
  have carrierUnique : carrier.Nodup := table_nodup n 2
  have contained : ∀ value ∈ selected.map axisCharge, value ∈ carrier := by
    intro value member
    rcases Map.mem_map.mp member with ⟨original, _, rfl⟩
    cases retained : axisCharge original with
    | mk line tag =>
        exact mem_flatten_of_mem (OfFn.Basic.mem_ofFn.mpr ⟨line, rfl⟩)
          (OfFn.Basic.mem_ofFn.mpr ⟨tag, rfl⟩)
  have lengthBound := Nodup.nodup_length_le_of_mem mappedUnique carrierUnique contained
  change (selected.map axisCharge).length ≤ carrier.length at lengthBound
  rewrite [Map.length_map, Flatten.length_flatten_ofFn] at lengthBound
  change (axisSquares n).length ≤ n * 2 at lengthBound
  omega0

/-- The actual total area of the separate closed axis strips is at most two mesh sides. -/
theorem axisArea_le {n : Nat} (positive : 0 < n) :
    axisArea n ≤ (2 : Rational) / (n : Rational) := by
  have positiveR := Fraction.Cast.Order.natCast_pos_direct positive
  have meshNonnegative : (0 : Rational) ≤ 1 / (n : Rational) :=
    Field.div_nonneg_direct (by decide) positiveR.le
  have areaNonnegative : (0 : Rational) ≤ area n :=
    Arithmetic.mul_nonneg_direct meshNonnegative meshNonnegative
  have countBound := Fraction.Cast.Order.natCast_le_direct (axisSquares_length_le n)
  rewrite [Fraction.Cast.natCast_mul_direct] at countBound
  change ((axisSquares n).length : Rational) ≤ (2 : Rational) * (n : Rational) at countBound
  have scaled := Arithmetic.mul_le_mul_of_nonneg_right_direct countBound areaNonnegative
  have cancel := Fraction.Field.mul_inv_cancel (n : Rational) positiveR.ne'
  calc
    axisArea n ≤ ((2 : Rational) * (n : Rational)) * area n := scaled
    _ = (2 : Rational) * ((n : Rational) * (n : Rational)⁻¹) * (n : Rational)⁻¹ := by
      dsimp only [area]
      simp only [Fraction.Field.div_eq_mul_inv_direct]
      ring1
    _ = (2 : Rational) / (n : Rational) := by
      rewrite [cancel, Fraction.Field.div_eq_mul_inv_direct]
      ring1

set_option genInjectivity false in
/-- Grid positivity, cell-filtering and total-area specification laws for a retained boundary grid. -/
structure BoundaryGridLaws (n : Nat) (cells circleCells axisCells : List (Index n))
    (circleArea axisArea : Rational) : Prop where
  /-- The original grid has a positive number of intervals per coordinate. -/
  positive : 0 < n
  /-- The retained cells are the complete original ordered grid. -/
  cells_eq : cells = squares n
  /-- The circle candidates use the original endpoint-square test. -/
  circleCells_eq : circleCells = cells.filter (fun index => decide (Crossing index))
  /-- The axis cells use the original zero-index strip test. -/
  axisCells_eq : axisCells = cells.filter (fun index => decide (AxisStrip index))
  /-- The circle area consumes the retained candidate count and square area. -/
  circleArea_eq : circleArea = (circleCells.length : Rational) * area n
  /-- The axis area consumes the retained axis count and square area. -/
  axisArea_eq : axisArea = (axisCells.length : Rational) * area n

set_option genInjectivity false in
/-- A finite original unit grid with its retained circle candidates and axis strips.

The ordered square list is computed once. Both filtered lists come from that
same list, and each area is calculated from the corresponding retained list
and the actual square area. The equations connect all caches to the original
indexed grid rather than replacing its indices or endpoint conventions.
-/
structure BoundaryGrid (n : Nat) where
  /-- The ordered original square indices. -/
  cells : List (Index n)
  /-- The retained circle candidates, selected from those same cells. -/
  circleCells : List (Index n)
  /-- The separately retained axis-strip cells, selected from the same cells. -/
  axisCells : List (Index n)
  /-- The actual total area of the retained circle candidates. -/
  circleArea : Rational
  /-- The actual total area of the separately retained axis cells. -/
  axisArea : Rational
  /-- Grid positivity, cell-filtering and total-area specification laws. -/
  laws : BoundaryGridLaws n cells circleCells axisCells circleArea axisArea

constructive_injectivity BoundaryGrid

namespace BoundaryGrid

/-- The original grid has a positive number of intervals per coordinate. -/
theorem positive {n : Nat} (grid : BoundaryGrid n) : 0 < n :=
  grid.laws.positive

/-- The retained cells are the complete original ordered grid. -/
theorem cells_eq {n : Nat} (grid : BoundaryGrid n) : grid.cells = squares n :=
  grid.laws.cells_eq

/-- The circle candidates use the original endpoint-square test. -/
theorem circleCells_eq {n : Nat} (grid : BoundaryGrid n) :
    grid.circleCells = grid.cells.filter (fun index => decide (Crossing index)) :=
  grid.laws.circleCells_eq

/-- The axis cells use the original zero-index strip test. -/
theorem axisCells_eq {n : Nat} (grid : BoundaryGrid n) :
    grid.axisCells = grid.cells.filter (fun index => decide (AxisStrip index)) :=
  grid.laws.axisCells_eq

/-- The circle area consumes the retained candidate count and square area. -/
theorem circleArea_eq {n : Nat} (grid : BoundaryGrid n) :
    grid.circleArea = (grid.circleCells.length : Rational) * area n :=
  grid.laws.circleArea_eq

/-- The axis area consumes the retained axis count and square area. -/
theorem axisArea_eq {n : Nat} (grid : BoundaryGrid n) :
    grid.axisArea = (grid.axisCells.length : Rational) * area n :=
  grid.laws.axisArea_eq

end BoundaryGrid

/-- Construct the original grid and compute both boundary lists and areas once.

The two filters consume the same materialized ordered cell list. Each total
uses the corresponding retained filtered list, so clients can read both the
cells and their certified payment without recomputing either enumeration.
-/
@[expose] def BoundaryGrid.build (n : Nat) (positive : 0 < n) : BoundaryGrid n :=
  let cells := squares n
  let circleCells := cells.filter fun index => decide (Crossing index)
  let axisCells := cells.filter fun index => decide (AxisStrip index)
  let circleArea := (circleCells.length : Rational) * area n
  let axisArea := (axisCells.length : Rational) * area n
  ⟨cells, circleCells, axisCells, circleArea, axisArea, ⟨positive, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- The retained circle candidate indices occur without duplication. -/
theorem BoundaryGrid.circleCells_nodup {n : Nat} (grid : BoundaryGrid n) :
    grid.circleCells.Nodup := by
  rewrite [grid.circleCells_eq, grid.cells_eq]
  exact Nodup.filter _ (squares_nodup n)

/-- The retained axis-strip indices occur without duplication. -/
theorem BoundaryGrid.axisCells_nodup {n : Nat} (grid : BoundaryGrid n) :
    grid.axisCells.Nodup := by
  rewrite [grid.axisCells_eq, grid.cells_eq]
  exact Nodup.filter _ (squares_nodup n)

/-- The retained circle area has the same explicit bound for its original positive grid. -/
theorem BoundaryGrid.circleArea_le {n : Nat} (grid : BoundaryGrid n) :
    grid.circleArea ≤ (4 : Rational) / (n : Rational) := by
  have actual : grid.circleArea = crossingArea n := by
    rewrite [grid.circleArea_eq, grid.circleCells_eq, grid.cells_eq]
    rfl
  rewrite [actual]
  exact crossingArea_le grid.positive

/-- The retained axis area has its separate explicit bound for the same original grid. -/
theorem BoundaryGrid.axisArea_le {n : Nat} (grid : BoundaryGrid n) :
    grid.axisArea ≤ (2 : Rational) / (n : Rational) := by
  have actual : grid.axisArea = Grid.axisArea n := by
    rewrite [grid.axisArea_eq, grid.axisCells_eq, grid.cells_eq]
    rfl
  rewrite [actual]
  exact Grid.axisArea_le grid.positive

/-- The retained circle candidates cover every original mixed disk square in any quarter. -/
theorem BoundaryGrid.quadrant_mixed_mem {n : Nat} (grid : BoundaryGrid n) (quarter : Quadrant)
    (index : Index n) (insidePoint outsidePoint : Point Rational)
    (insideSquare : QuadrantContains quarter index insidePoint)
    (outsideSquare : QuadrantContains quarter index outsidePoint)
    (disk : InDisk insidePoint) (outside : ¬ InDisk outsidePoint) : index ∈ grid.circleCells := by
  have selected := (mem_crossings index).mpr
    (quadrant_crossing_of_mixed grid.positive quarter index insidePoint outsidePoint
      insideSquare outsideSquare disk outside)
  change index ∈ (squares n).filter (fun entry => decide (Crossing entry)) at selected
  rewrite [grid.circleCells_eq, grid.cells_eq]
  exact selected

/-- Every original closed square containing a circle point occurs in the retained list. -/
theorem BoundaryGrid.quadrant_circle_mem {n : Nat} (grid : BoundaryGrid n) (quarter : Quadrant)
    (index : Index n) (point : Point Rational)
    (inside : QuadrantContains quarter index point)
    (circle : point.x * point.x + point.y * point.y = 1) : index ∈ grid.circleCells := by
  have selected := (mem_crossings index).mpr
    (quadrant_crossing_of_circle grid.positive quarter index point inside circle)
  change index ∈ (squares n).filter (fun entry => decide (Crossing entry)) at selected
  rewrite [grid.circleCells_eq, grid.cells_eq]
  exact selected

/-- The retained axis cells cover every original axis point in any quarter square. -/
theorem BoundaryGrid.quadrant_axis_mem {n : Nat} (grid : BoundaryGrid n) (quarter : Quadrant)
    (index : Index n) (point : Point Rational) (inside : QuadrantContains quarter index point)
    (axis : point.x = 0 ∨ point.y = 0) : index ∈ grid.axisCells := by
  have selected := (mem_axisSquares index).mpr
    (quadrant_axisStrip_of_square grid.positive quarter index point inside axis)
  change index ∈ (squares n).filter (fun entry => decide (AxisStrip entry)) at selected
  rewrite [grid.axisCells_eq, grid.cells_eq]
  exact selected

end Purelib.Geometry.Space.Sphere.Stereographic.Sector.Grid

end
