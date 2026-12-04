module

public import Purelib.Curves.Legendre.Paths.SafePath.Connection.Rectangle.Order
public import Purelib.Curves.Legendre.Paths.AxisSegment
public import Purelib.Curves.Legendre.PicardFuchs.Clearance
public import Purelib.Geometry.Rational.Box.Outside.Preparation
import Purelib.Geometry.Rational.Box.Bounds
import Purelib.Data.Gaussian.Scale
import Purelib.Data.Rat.Fraction.Cast
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-! # The original cleared rectangular grid underlying the Legendre Euler sweep -/

public section

namespace Purelib.Curves.Legendre.Paths.SafePath.Connection.Rectangle

open Purelib.Curves.Legendre.PicardFuchs.Clearance (ParameterClearance)
open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Scale (scale)
open Purelib.Data.Rat.Fraction
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Purelib.Geometry.Rational

variable {columns rows : Nat}

/-- The common unit-parameter width of a uniform axis grid with the displayed positive step count. -/
@[expose] def width (count : Nat) : Rational := (count : Rational)⁻¹

/-- The original unit parameter width is strictly positive for a positive step count. -/
theorem width_positive {count : Nat} (positive : 0 < count) : 0 < width count :=
  Order.Field.inv_pos_direct (Cast.Order.natCast_pos_direct positive)

/-- Integer refinement divides the original width by the same retained refinement count. -/
theorem width_refine (count refinement : Nat) : width (count * refinement) = width count * width refinement := by
  unfold width
  rw [Cast.natCast_mul_direct, Field.inv_mul_direct]

/-- The indexed affine coordinate on an original, uniformly subdivided interval. -/
@[expose] def coordinate (first last : Rational) (count index : Nat) : Rational :=
  first + ((index : Rational) * width count) * (last - first)

/-- Enlarging the original interval index by one has the exact same scaled displacement. -/
theorem coordinate_succ (first last : Rational) (count index : Nat) :
    coordinate first last count (index + 1) =
      coordinate first last count index + width count * (last - first) := by
  unfold coordinate
  rewrite [Cast.natCast_add_direct, show (((1 : Nat) : Rational)) = 1 by decide +kernel]
  ring1

/-- The original affine coordinate reads the lower endpoint at index zero. -/
theorem coordinate_start (first last : Rational) (count : Nat) : coordinate first last count 0 = first := by
  unfold coordinate
  change first + (0 * width count) * (last - first) = first
  ring1

/-- The original affine coordinate reads the upper endpoint at its positive count. -/
theorem coordinate_finish (first last : Rational) {count : Nat} (positive : 0 < count) :
    coordinate first last count count = last := by
  unfold coordinate width
  have nonzero : (count : Rational) ≠ 0 := ne_of_gt (Cast.Order.natCast_pos_direct positive)
  rewrite [Purelib.Data.Rat.Fraction.Field.mul_inv_cancel (count : Rational) nonzero]
  ring1

/-- The exact rational coordinate is between the displayed bounds. -/
private theorem coordinate_between {first last : Rational} (ordered : first ≤ last)
    {count index : Nat} (positive : 0 < count) (bounded : index ≤ count) :
    first ≤ coordinate first last count index ∧ coordinate first last count index ≤ last := by
  let time := (index : Rational) * width count
  have denominator := Cast.Order.natCast_pos_direct positive
  have nonnegative : 0 ≤ time := mul_nonneg_direct
    (Cast.Order.natCast_le_direct (m := 0) (n := index) (Nat.zero_le index)) (width_positive positive).le
  have atMostOne : time ≤ 1 := by
    change (index : Rational) * (count : Rational)⁻¹ ≤ 1
    rewrite [← Field.div_eq_mul_inv_direct]
    exact (Order.Field.div_le_iff_pos denominator).mpr
      ((Cast.Order.natCast_le_direct bounded).trans_eq (Field.one_mul _).symm)
  have lengthNonnegative := sub_nonneg_direct ordered
  change first ≤ first + time * (last - first) ∧ first + time * (last - first) ≤ last
  exact ⟨le_add_of_nonneg_right (mul_nonneg_direct nonnegative lengthNonnegative),
    (add_le_add_direct (Order.Basic.le_refl _)
      (mul_le_mul_of_nonneg_right_direct atMostOne lengthNonnegative)).trans_eq (by ring1)⟩

/-- A vertex of the original rectangle uses its two displayed uniform affine coordinates. -/
@[expose] def vertex (box : Box) (column : Fin (columns + 1)) (row : Fin (rows + 1)) : Gaussian :=
  gaussian (coordinate box.xLower box.xUpper columns column.val) (coordinate box.yLower box.yUpper rows row.val)

/-- Every original grid vertex belongs to the same closed rectangle. -/
theorem vertex_inside (box : Box) (columnsPositive : 0 < columns) (rowsPositive : 0 < rows)
    (column : Fin (columns + 1)) (row : Fin (rows + 1)) : box.Contains (vertex box column row) :=
  let real := coordinate_between box.x_valid columnsPositive (Nat.le_of_lt_succ column.isLt)
  let imaginary := coordinate_between box.y_valid rowsPositive (Nat.le_of_lt_succ row.isLt)
  ⟨real.1, real.2, imaginary.1, imaginary.2⟩

/-- The actual horizontal displacement across the full original rectangle. -/
@[expose] def horizontalDirection (box : Box) : Gaussian := gaussian (box.xUpper - box.xLower) 0

/-- The actual vertical displacement across the full original rectangle. -/
@[expose] def verticalDirection (box : Box) : Gaussian := gaussian 0 (box.yUpper - box.yLower)

/-- The exact horizontal grid edge is scaled by the common column width. -/
theorem vertex_horizontal (box : Box) (column : Fin columns) (row : Fin (rows + 1)) :
    vertex box column.succ row =
      vertex box column.castSucc row + scale (width columns) (horizontalDirection box) := by
  apply Basic.ext
  · change coordinate box.xLower box.xUpper columns (column.val + 1) =
      (vertex box column.castSucc row + scale (width columns) (horizontalDirection box)).re
    rewrite [Basic.add_re, Scale.scale_re]
    exact coordinate_succ _ _ _ _
  · rewrite [Basic.add_im, Scale.scale_im]
    change coordinate box.yLower box.yUpper rows row.val =
      coordinate box.yLower box.yUpper rows row.val + width columns * 0
    ring1

/-- The exact vertical grid edge is scaled by the common row width. -/
theorem vertex_vertical (box : Box) (column : Fin (columns + 1)) (row : Fin rows) :
    vertex box column row.succ =
      vertex box column row.castSucc + scale (width rows) (verticalDirection box) := by
  apply Basic.ext
  · rewrite [Basic.add_re, Scale.scale_re]
    change coordinate box.xLower box.xUpper columns column.val =
      coordinate box.xLower box.xUpper columns column.val + width rows * 0
    ring1
  · change coordinate box.yLower box.yUpper rows (row.val + 1) =
      (vertex box column row.castSucc + scale (width rows) (verticalDirection box)).im
    rewrite [Basic.add_im, Scale.scale_im]
    exact coordinate_succ _ _ _ _

/-- Each original grid route reads the same retained box coordinates at its exact discrete indices. -/
def point (box : Box) (progress : Fin (rows * columns + 1)) (visit : Fin (columns + rows + 1)) : Gaussian :=
  let location := route progress visit
  vertex box location.1 location.2

/-- The original lower-left corner starts every mixed route. -/
theorem point_start (box : Box) (progress : Fin (rows * columns + 1)) :
    point box progress (0 : Fin (columns + rows + 1)) = gaussian box.xLower box.yLower := by
  unfold point
  rewrite [route_start]
  apply Basic.ext
  · exact coordinate_start _ _ _
  · exact coordinate_start _ _ _

/-- The original upper-right corner finishes every mixed route. -/
theorem point_finish (box : Box) (columnsPositive : 0 < columns) (rowsPositive : 0 < rows)
    (progress : Fin (rows * columns + 1)) :
    point box progress (Fin.last (columns + rows)) = gaussian box.xUpper box.yUpper := by
  unfold point
  rewrite [route_finish]
  apply Basic.ext
  · exact coordinate_finish _ _ columnsPositive
  · exact coordinate_finish _ _ rowsPositive

/-- Read the original grid vertex at the retained route's exact coordinate indices. -/
theorem point_eq_vertex (box : Box) (progress : Fin (rows * columns + 1)) (visit : Fin (columns + rows + 1)) :
    point box progress visit = vertex box (route progress visit).1 (route progress visit).2 := (rfl)

/-- Every vertex of an actual sweep route belongs to the original box. -/
theorem point_inside (box : Box) (columnsPositive : 0 < columns) (rowsPositive : 0 < rows)
    (progress : Fin (rows * columns + 1)) (visit : Fin (columns + rows + 1)) :
    box.Contains (point box progress visit) :=
  vertex_inside box columnsPositive rowsPositive _ _

/-- The two original outside certificates give their very same pole margins to every point of the box. -/
@[expose] def clearance {box : Box} (zero : Box.OutsideSide.Prepared box 0)
    (one : Box.OutsideSide.Prepared box 1) {parameter : Gaussian} (inside : box.Contains parameter) :
    ParameterClearance parameter :=
  ⟨zero.margin, zero.positive, (zero.lower inside).trans_eq (congrArg Norm.Basic.normSq (Basic.sub_zero _)),
    one.margin, one.positive, one.lower inside⟩

/-- The original rational interpolation between two members of one coordinate interval stays in that interval. -/
private theorem interpolate_between {floor ceiling first last fraction : Rational}
    (firstInside : floor ≤ first ∧ first ≤ ceiling) (lastInside : floor ≤ last ∧ last ≤ ceiling)
    (nonnegative : 0 ≤ fraction) (unit : fraction ≤ 1) :
    floor ≤ first + (last - first) * fraction ∧ first + (last - first) * fraction ≤ ceiling := by
  have complement := sub_nonneg_direct unit
  have lower := add_le_add_direct
    (mul_le_mul_of_nonneg_left_direct firstInside.1 complement)
    (mul_le_mul_of_nonneg_left_direct lastInside.1 nonnegative)
  have upper := add_le_add_direct
    (mul_le_mul_of_nonneg_left_direct firstInside.2 complement)
    (mul_le_mul_of_nonneg_left_direct lastInside.2 nonnegative)
  exact ⟨(show floor = (1 - fraction) * floor + fraction * floor by ring1).trans_le
    (lower.trans_eq (by ring1)),
    (show first + (last - first) * fraction = (1 - fraction) * first + fraction * last by ring1).trans_le
      (upper.trans_eq (by ring1))⟩

/-- A whole original axis whose two endpoints lie in the rectangle remains in that same rectangle. -/
theorem axis_inside {box : Box} {first last : Gaussian} (axis : AxisSegment first last)
    (firstInside : box.Contains first) (lastInside : box.Contains last)
    (fraction : Rational) (nonnegative : 0 ≤ fraction) (unit : fraction ≤ 1) :
    box.Contains (axis.pointAt fraction) := by
  have real := interpolate_between ⟨firstInside.1, firstInside.2.1⟩
    ⟨lastInside.1, lastInside.2.1⟩ nonnegative unit
  have imaginary := interpolate_between ⟨firstInside.2.2.1, firstInside.2.2.2⟩
    ⟨lastInside.2.2.1, lastInside.2.2.2⟩ nonnegative unit
  exact ⟨(axis.pointAt_re fraction).symm ▸ real.1, (axis.pointAt_re fraction).symm ▸ real.2,
    (axis.pointAt_im fraction).symm ▸ imaginary.1, (axis.pointAt_im fraction).symm ▸ imaginary.2⟩

/-- Charge an original axis of the rectangle with both retained outside margins throughout its unit interval. -/
def axisSafe {box : Box} (zero : Box.OutsideSide.Prepared box 0) (one : Box.OutsideSide.Prepared box 1)
    {first last : Gaussian} (axis : AxisSegment first last)
    (firstInside : box.Contains first) (lastInside : box.Contains last) : AxisSegment.Safe axis where
  avoidsZero := ⟨zero.margin, zero.positive, fun fraction lower upper =>
    zero.lower (axis_inside axis firstInside lastInside fraction lower upper)⟩
  avoidsOne := ⟨one.margin, one.positive, fun fraction lower upper =>
    one.lower (axis_inside axis firstInside lastInside fraction lower upper)⟩

/-- The exact grid step retains its original horizontal or vertical orientation even when its displacement vanishes. -/
def axis (box : Box) (progress : Fin (rows * columns + 1)) (step : Fin (columns + rows)) :
    AxisSegment (point box progress step.castSucc) (point box progress step.succ) :=
  let first := route progress step.castSucc
  let last := route progress step.succ
  if horizontal : last.2 = first.2 then
    (AxisSegment.horizontal (vertex box first.1 first.2).re (vertex box last.1 first.2).re
      (vertex box first.1 first.2).im).castParameters rfl (congrArg (vertex box last.1) horizontal.symm)
  else
    let fixed : last.1 = first.1 :=
      match route_step progress step with
      | .inl evidence => False.elim (horizontal evidence.2)
      | .inr evidence => evidence.1
    (AxisSegment.vertical (vertex box first.1 first.2).re (vertex box first.1 first.2).im
      (vertex box first.1 last.2).im).castParameters rfl (congrArg (fun column => vertex box column last.2) fixed.symm)

/-- Every actual sweep step uses the exact two original common rectangle margins. -/
def safe {box : Box} (zero : Box.OutsideSide.Prepared box 0) (one : Box.OutsideSide.Prepared box 1)
    (columnsPositive : 0 < columns) (rowsPositive : 0 < rows)
    (progress : Fin (rows * columns + 1)) (step : Fin (columns + rows)) :
    AxisSegment.Safe (axis box progress step) :=
  axisSafe zero one (axis box progress step)
    (point_inside box columnsPositive rowsPositive progress step.castSucc)
    (point_inside box columnsPositive rowsPositive progress step.succ)

/-- Every original visit outside the exchanged middle sees the same retained coordinate in both routes. -/
theorem point_same (box : Box) (slot : Fin (rows * columns)) (visit : Fin (columns + rows + 1))
    (outside : visit.val ≠ swapStart slot + 1) :
    point box slot.castSucc visit = point box slot.succ visit :=
  congrArg (fun index : Fin (columns + 1) × Fin (rows + 1) => vertex box index.1 index.2)
    (route_same slot visit outside)

/-- The original point and its successor are unchanged at all steps outside the exchanged pair. -/
theorem step_same (box : Box) (slot : Fin (rows * columns)) (step : Fin (columns + rows))
    (first : step.val ≠ swapStart slot) (last : step.val ≠ swapStart slot + 1) :
    point box slot.castSucc step.castSucc = point box slot.succ step.castSucc ∧
      point box slot.castSucc step.succ = point box slot.succ step.succ :=
  ⟨point_same box slot step.castSucc last,
    point_same box slot step.succ (fun equal => first (Nat.succ.inj equal))⟩

/-- The original step's width and unscaled directional Jacobian are selected by its retained vertex indices. -/
def stepData (box : Box) (progress : Fin (rows * columns + 1)) (step : Fin (columns + rows)) :
    Rational × Gaussian :=
  if (route progress step.succ).2 = (route progress step.castSucc).2 then
    (width columns, horizontalDirection box)
  else (width rows, verticalDirection box)

/-- Equal row indices select the original horizontal direction and width. -/
theorem stepData_of_sameRow (box : Box) (progress : Fin (rows * columns + 1)) (step : Fin (columns + rows))
    (same : (route progress step.succ).2 = (route progress step.castSucc).2) :
    stepData box progress step = (width columns, horizontalDirection box) := by
  unfold stepData
  rw [ite_eq_left same]

/-- Different row indices select the original vertical direction and width. -/
theorem stepData_of_differentRow (box : Box) (progress : Fin (rows * columns + 1)) (step : Fin (columns + rows))
    (different : (route progress step.succ).2 ≠ (route progress step.castSucc).2) :
    stepData box progress step = (width rows, verticalDirection box) := by
  unfold stepData
  rw [ite_eq_right different]

/-- A sweep with positive dimensions uses a positive width at every original step. -/
theorem stepData_positive (box : Box) (columnsPositive : 0 < columns) (rowsPositive : 0 < rows)
    (progress : Fin (rows * columns + 1)) (step : Fin (columns + rows)) :
    0 < (stepData box progress step).1 := by
  unfold stepData
  split
  · exact width_positive columnsPositive
  · exact width_positive rowsPositive

/-- Both the original Euler width and original direction are unchanged off the two exchanged steps. -/
theorem stepData_same (box : Box) (slot : Fin (rows * columns)) (step : Fin (columns + rows))
    (first : step.val ≠ swapStart slot) (last : step.val ≠ swapStart slot + 1) :
    stepData box slot.castSucc step = stepData box slot.succ step := by
  unfold stepData
  rewrite [route_same slot step.castSucc last]
  have outside : step.succ.val ≠ swapStart slot + 1 := fun equal => first (Nat.succ.inj equal)
  rw [route_same slot step.succ outside]

/-- The first swapped step is at its original row-plus-column position in the route. -/
def swapFirstStep (slot : Fin (rows * columns)) : Fin (columns + rows) :=
  ⟨swapStart slot, by
    have bound := swapStart_bound slot
    omega0⟩

/-- The second swapped step immediately follows the same original first step. -/
def swapSecondStep (slot : Fin (rows * columns)) : Fin (columns + rows) :=
  ⟨swapStart slot + 1, by
    have bound := swapStart_bound slot
    omega0⟩

/-- The first exchanged step retains the original swap start index. -/
theorem swapFirstStep_index (slot : Fin (rows * columns)) :
    (swapFirstStep slot).val = swapStart slot := (rfl)

/-- The second exchanged step retains the successor of that same original swap start index. -/
theorem swapSecondStep_index (slot : Fin (rows * columns)) :
    (swapSecondStep slot).val = swapStart slot + 1 := (rfl)

/-- At the actual exchanged position the route uses the same two original directions and widths in opposite orders.

The proof reads the original lower and upper rows of the four visited
corners. Both steps keep their original axis identity for a stationary
coordinate or a degenerate rectangle.
-/
theorem swap_stepData (box : Box) (slot : Fin (rows * columns)) :
    let first := swapFirstStep slot
    let last := swapSecondStep slot
    stepData box slot.castSucc first = (width columns, horizontalDirection box) ∧
      stepData box slot.castSucc last = (width rows, verticalDirection box) ∧
      stepData box slot.succ first = (width rows, verticalDirection box) ∧
      stepData box slot.succ last = (width columns, horizontalDirection box) := by
  intro first last
  let start := first.castSucc
  let middle := first.succ
  let finish := last.succ
  have startRead := (route_exchange_start slot).2
  have horizontalRead := (route_exchange_horizontal slot).2
  have verticalRead := (route_exchange_vertical slot).2
  have finishRead := (route_exchange_finish slot).2
  change (route slot.castSucc start).2.val = (swapRow slot).val at startRead
  change (route slot.castSucc middle).2.val = (swapRow slot).val at horizontalRead
  change (route slot.succ middle).2.val = (swapRow slot).val + 1 at verticalRead
  change (route slot.succ finish).2.val = (swapRow slot).val + 1 at finishRead
  have startSame : route slot.castSucc start = route slot.succ start := route_same slot start
    (fun equal => Nat.ne_of_lt (Nat.lt_succ_self (swapStart slot)) equal)
  have finishSame : route slot.castSucc finish = route slot.succ finish := route_same slot finish
    (fun equal => Nat.ne_of_gt (Nat.lt_succ_self (swapStart slot + 1)) equal)
  have middleSame : middle = last.castSucc := Fin.ext rfl
  have beforeFirst : (route slot.castSucc first.succ).2 = (route slot.castSucc first.castSucc).2 :=
    Fin.ext (horizontalRead.trans startRead.symm)
  have beforeLast : (route slot.castSucc last.succ).2 ≠ (route slot.castSucc last.castSucc).2 := by
    intro same
    have sameRow := congrArg Fin.val same
    change (route slot.castSucc finish).2.val = (route slot.castSucc last.castSucc).2.val at sameRow
    rewrite [← middleSame, finishSame, finishRead, horizontalRead] at sameRow
    exact Nat.succ_ne_self _ sameRow
  have afterFirst : (route slot.succ first.succ).2 ≠ (route slot.succ first.castSucc).2 := by
    intro same
    have sameRow := congrArg Fin.val same
    change (route slot.succ middle).2.val = (route slot.succ start).2.val at sameRow
    rewrite [← startSame, verticalRead, startRead] at sameRow
    exact Nat.succ_ne_self _ sameRow
  have afterLast : (route slot.succ last.succ).2 = (route slot.succ last.castSucc).2 := by
    apply Fin.ext
    change (route slot.succ finish).2.val = (route slot.succ last.castSucc).2.val
    rw [← middleSame, finishRead, verticalRead]
  exact ⟨ite_eq_left beforeFirst, ite_eq_right beforeLast, ite_eq_right afterFirst, ite_eq_left afterLast⟩

/-- Every step's original scaled direction is its actual displacement between retained vertices. -/
theorem point_succ (box : Box) (progress : Fin (rows * columns + 1)) (step : Fin (columns + rows)) :
    point box progress step.succ = point box progress step.castSucc +
      scale (stepData box progress step).1 (stepData box progress step).2 := by
  let first := route progress step.castSucc
  let last := route progress step.succ
  have original := route_step progress step
  change vertex box last.1 last.2 = vertex box first.1 first.2 + _
  cases original with
  | inl horizontal =>
    have horizontalIndex : last.1.val = first.1.val + 1 := horizontal.1
    have equal : last.2 = first.2 := horizontal.2
    have available : first.1.val < columns := by
      have bound := last.1.isLt
      omega0
    let column : Fin columns := ⟨first.1.val, available⟩
    have start : first.1 = column.castSucc := Fin.ext rfl
    have finish : last.1 = column.succ := Fin.ext horizontalIndex
    have data : stepData box progress step = (width columns, horizontalDirection box) := ite_eq_left equal
    rewrite [data, start, finish, equal]
    exact vertex_horizontal box column first.2
  | inr vertical =>
    have equal : last.1 = first.1 := vertical.1
    have verticalIndex : last.2.val = first.2.val + 1 := vertical.2
    have available : first.2.val < rows := by
      have bound := last.2.isLt
      omega0
    let row : Fin rows := ⟨first.2.val, available⟩
    have start : first.2 = row.castSucc := Fin.ext rfl
    have finish : last.2 = row.succ := Fin.ext verticalIndex
    have distinct : last.2 ≠ first.2 := fun same =>
      Nat.succ_ne_self _ (verticalIndex.symm.trans (congrArg Fin.val same))
    have data : stepData box progress step = (width rows, verticalDirection box) := ite_eq_right distinct
    rewrite [data, start, finish, equal]
    exact vertex_vertical box first.1 row

/-- The two whole side-direction quadrances add up to the same original squared box diagonal. -/
theorem diagonalSq_eq_directions (box : Box) :
    box.diagonalSq = Norm.Basic.normSq (horizontalDirection box) + Norm.Basic.normSq (verticalDirection box) := by
  rewrite [box.diagonalSq_eq_original]
  change (box.xUpper - box.xLower) ^ 2 + (box.yUpper - box.yLower) ^ 2 =
    ((box.xUpper - box.xLower) ^ 2 + 0 ^ 2) + (0 ^ 2 + (box.yUpper - box.yLower) ^ 2)
  ring1

/-- Equal axis counts use a single original width at all steps and both exchanged orders. -/
theorem stepData_squareWidth (box : Box) (count : Nat) (progress : Fin (count * count + 1))
    (step : Fin (count + count)) : (stepData box progress step).1 = width count := by
  unfold stepData
  split
  · rfl
  · rfl

/-- The actual displacement quadrance of each uniformly refined square-grid step is paid by the original box diagonal.

The common inverse count is squared once. Both directions and stationary
edges use the same bound and no crossing data is added to the rectangle.
-/
theorem step_quadrance_le (box : Box) (count : Nat) (progress : Fin (count * count + 1))
    (step : Fin (count + count)) :
    Norm.Basic.normSq (point box progress step.succ - point box progress step.castSucc) ≤
      width count ^ 2 * box.diagonalSq := by
  have directionBound : Norm.Basic.normSq (stepData box progress step).2 ≤ box.diagonalSq := by
    rewrite [diagonalSq_eq_directions]
    unfold stepData
    split
    · exact le_add_of_nonneg_right (Norm.Basic.normSq_nonneg _)
    · exact le_add_of_nonneg_left (Norm.Basic.normSq_nonneg _)
  rewrite [point_succ, show ∀ (base movement : Gaussian), base + movement - base = movement by
    intro base movement
    ring1, Scale.normSq_scale, stepData_squareWidth]
  exact mul_le_mul_of_nonneg_left_direct directionBound (sq_nonneg_direct _)

/-- The exact mixed displacement factor of a square-grid cell pays sixth-order width decay.

This is the factor appearing in the original Euler exchange charge. Both
corner displacements draw their quadrances from the same original diagonal.
-/
theorem swap_movement_le (box : Box) (count : Nat) :
    let first := Norm.Basic.normSq (scale (width count) (horizontalDirection box))
    let last := Norm.Basic.normSq (scale (width count) (verticalDirection box))
    first * last * (first + last) ≤ width count ^ 6 * box.diagonalSq ^ 3 := by
  intro first last
  let budget := width count ^ 2 * box.diagonalSq
  have firstNonnegative : 0 ≤ first := Norm.Basic.normSq_nonneg _
  have lastNonnegative : 0 ≤ last := Norm.Basic.normSq_nonneg _
  have total : first + last = budget := by
    unfold first last budget
    rewrite [Scale.normSq_scale, Scale.normSq_scale, diagonalSq_eq_directions]
    ring1
  have firstLe : first ≤ budget := (le_add_of_nonneg_right lastNonnegative).trans_eq total
  have lastLe : last ≤ budget := (le_add_of_nonneg_left firstNonnegative).trans_eq total
  have budgetNonnegative : 0 ≤ budget := firstNonnegative.trans firstLe
  exact (mul_le_mul_of_nonneg_right_direct
    ((mul_le_mul_of_nonneg_right_direct firstLe lastNonnegative).trans
      (mul_le_mul_of_nonneg_left_direct lastLe budgetNonnegative))
    (add_le_add_direct firstNonnegative lastNonnegative)).trans_eq (by
      rewrite [total]
      unfold budget
      ring1)

end Purelib.Curves.Legendre.Paths.SafePath.Connection.Rectangle

end
