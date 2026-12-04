module

meta import Purelib.Elab.ConstructiveInjectivity

public import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Grid.SegmentCover
public import Purelib.Geometry.Rational.Box.Basic
public import Purelib.Data.List.Path
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-!
# Mixed leaves and original circle cells

A finite path of original closed grid squares retains its actual vertices in
one original rational box. A change of disk membership along such a path
selects a mixed square in the same retained boundary grid.
-/

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic.Sector.Grid

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Rational (Box)
open Purelib.Data.Rat
open Fraction.Order
open Purelib.Approximation.Rational.Grid

/-- Clamp a coordinate to the original ordered endpoints. -/
private def clampCoordinate (first last value : Rational) : Rational :=
  max first (min last value)

/-- A clamped coordinate remains in the supplied original interval. -/
private theorem clampCoordinate_bounds (first last value : Rational) (ordered : first ≤ last) :
    first ≤ clampCoordinate first last value ∧ clampCoordinate first last value ≤ last :=
  ⟨Basic.le_max_left _ _, Basic.max_le ordered (Basic.min_le_left _ _)⟩

/-- Clamping consecutive ordered grid endpoints either repeats a point or stays in that cell. -/
private theorem clampCoordinate_pair (first last lower upper : Rational)
    (ordered : first ≤ last) (gridOrder : lower ≤ upper) :
    clampCoordinate first last lower = clampCoordinate first last upper ∨
      (lower ≤ clampCoordinate first last lower ∧ clampCoordinate first last lower ≤ upper ∧
       lower ≤ clampCoordinate first last upper ∧ clampCoordinate first last upper ≤ upper) := by
  by_cases before : last < lower
  · left
    have lowerLast : last ≤ lower := before.le
    have upperLast : last ≤ upper := lowerLast.trans gridOrder
    unfold clampCoordinate
    rewrite [Basic.min_eq_left lowerLast, Basic.min_eq_left upperLast,
      Basic.max_eq_right ordered]
    rfl
  · have lowerLast : lower ≤ last := Arithmetic.le_of_not_gt_direct before
    by_cases after : upper < first
    · left
      have firstUpper : upper ≤ first := after.le
      have firstLower : lower ≤ first := gridOrder.trans firstUpper
      unfold clampCoordinate
      rewrite [Basic.min_eq_right lowerLast]
      -- The upper node may exceed the segment end; either way its clamp is first.
      have upperBound : min last upper ≤ first := (Basic.min_le_right _ _).trans firstUpper
      rewrite [Basic.max_eq_left firstLower, Basic.max_eq_left upperBound]
      rfl
    · right
      have firstUpper : first ≤ upper := Arithmetic.le_of_not_gt_direct after
      constructor
      · exact (Basic.le_min lowerLast le_rfl).trans (Basic.le_max_right _ _)
      constructor
      · exact Basic.max_le firstUpper ((Basic.min_le_right _ _).trans gridOrder)
      constructor
      · exact (Basic.le_min lowerLast gridOrder).trans (Basic.le_max_right _ _)
      · exact Basic.max_le firstUpper (Basic.min_le_right _ _)

/-- Select one original grid interval for two consecutive clamped grid nodes.

When both clamped nodes coincide, the original coordinate selector handles
all endpoint and grid ties. Otherwise they both lie in the original interval
between the two grid nodes.
-/
private def clampedCoordinateIndex {n : Nat} (positive : 0 < n)
    (first last : Rational) (ordered : first ≤ last)
    (firstNonnegative : 0 ≤ first) (lastUnit : last ≤ 1) (index : Fin n) :
    { selected : Fin n //
      lower selected ≤ clampCoordinate first last (lower index) ∧
      clampCoordinate first last (lower index) ≤ upper selected ∧
      lower selected ≤ clampCoordinate first last (upper index) ∧
      clampCoordinate first last (upper index) ≤ upper selected } := by
  let left := clampCoordinate first last (lower index)
  let right := clampCoordinate first last (upper index)
  by_cases same : left = right
  · have range := clampCoordinate_bounds first last (lower index) ordered
    have inside : 0 ≤ left ∧ left ≤ 1 :=
      ⟨firstNonnegative.trans range.1, range.2.trans lastUnit⟩
    let selected := coordinate n positive left
    have contained := coordinate_contains positive left inside
    refine ⟨selected, contained.1, contained.2, ?_, ?_⟩
    · change lower selected ≤ right
      exact same ▸ contained.1
    · change right ≤ upper selected
      exact same ▸ contained.2
  · have mesh : (0 : Rational) ≤ 1 / (n : Rational) :=
      (Field.div_pos_direct (by decide) (Fraction.Cast.Order.natCast_pos_direct positive)).le
    have gridOrder : lower index ≤ upper index :=
      Arithmetic.le_of_sub_nonneg_direct ((width index).symm ▸ mesh)
    have pair := clampCoordinate_pair first last (lower index) (upper index) ordered gridOrder
    exact ⟨index, pair.resolve_left same⟩

/-- Assemble the actual consecutive steps of a bounded indexed path. -/
private def nodePath {α : Type} {Step : α → α → Type} {Included : α → Prop}
    (limit : Nat) (point : Nat → α)
    (included : ∀ index, index ≤ limit → Included (point index))
    (step : ∀ index, index < limit → Step (point index) (point (index + 1))) :
    (count offset : Nat) → (bound : offset + count ≤ limit) →
      Σ vertices, { path : Purelib.Data.List.Path Step Included (point offset) vertices //
        path.terminal = point (offset + count) }
  | 0, offset, bound =>
      ⟨[], .nil (point offset) (included offset (by omega0)), by
        change point offset = point (offset + 0)
        rewrite [Nat.add_zero]
        rfl⟩
  | count + 1, offset, bound =>
      let rest := nodePath limit point included step count (offset + 1) (by omega0)
      ⟨point (offset + 1) :: rest.1,
        .cons (step offset (by omega0)) rest.2.val, by
          change rest.2.val.terminal = point (offset + (count + 1))
          have equal : offset + 1 + count = offset + (count + 1) := by omega0
          exact rest.2.property.trans (congrArg point equal)⟩

set_option genInjectivity false in
/-- One original square containing both vertices of a path step in the same box. -/
structure CellStep {n : Nat} (quarter : Quadrant) (box : Box)
    (first last : Point Rational) where
  /-- The original bounded square index. -/
  index : Index n
  /-- The first vertex belongs to the original box. -/
  firstBox : box.Contains ⟨first.x, first.y⟩
  /-- The second vertex belongs to the original box. -/
  lastBox : box.Contains ⟨last.x, last.y⟩
  /-- The first vertex belongs to the original rotated square. -/
  firstSquare : QuadrantContains quarter index first
  /-- The second vertex belongs to the same original rotated square. -/
  lastSquare : QuadrantContains quarter index last

constructive_injectivity CellStep

/-- An ordered path of original square steps through points in the same box. -/
abbrev CellPath {n : Nat} (quarter : Quadrant) (box : Box)
    (first : Point Rational) (vertices : List (Point Rational)) :=
  Purelib.Data.List.Path (CellStep (n := n) quarter box)
    (fun point => box.Contains ⟨point.x, point.y⟩) first vertices

/-- A horizontal or vertical point in original positive-quadrant coordinates. -/
private def axisPoint (horizontal : Bool) (moving fixed : Rational) : Point Rational :=
  if horizontal then ⟨moving, fixed⟩ else ⟨fixed, moving⟩

/-- Consecutive clamped nodes form a step in one original rotated grid square. -/
private def clampedAxisStep {n : Nat} (positive : 0 < n) (quarter : Quadrant) (box : Box)
    (horizontal : Bool) (first last fixed : Rational) (ordered : first ≤ last)
    (firstNonnegative : 0 ≤ first) (lastUnit : last ≤ 1)
    (fixedUnit : 0 ≤ fixed ∧ fixed ≤ 1)
    (inBox : ∀ value, first ≤ value → value ≤ last →
      box.Contains ⟨(Quadrant.rotate quarter (axisPoint horizontal value fixed)).x,
        (Quadrant.rotate quarter (axisPoint horizontal value fixed)).y⟩)
    (index : Fin n) :
    CellStep (n := n) quarter box
      (Quadrant.rotate quarter (axisPoint horizontal (clampCoordinate first last (lower index)) fixed))
      (Quadrant.rotate quarter (axisPoint horizontal (clampCoordinate first last (upper index)) fixed)) := by
  let moving := clampedCoordinateIndex positive first last ordered firstNonnegative lastUnit index
  let constant := coordinate n positive fixed
  have fixedContains := coordinate_contains positive fixed fixedUnit
  have firstBounds := clampCoordinate_bounds first last (lower index) ordered
  have lastBounds := clampCoordinate_bounds first last (upper index) ordered
  have firstInside := inBox _ firstBounds.1 firstBounds.2
  have lastInside := inBox _ lastBounds.1 lastBounds.2
  cases horizontal with
  | false =>
    refine ⟨(constant, moving.val), firstInside, lastInside, ?_, ?_⟩
    · change Contains _ (Quadrant.unrotate quarter (Quadrant.rotate quarter _))
      rewrite [Quadrant.unrotate_rotate]
      exact ⟨fixedContains.1, fixedContains.2, moving.property.1, moving.property.2.1⟩
    · change Contains _ (Quadrant.unrotate quarter (Quadrant.rotate quarter _))
      rewrite [Quadrant.unrotate_rotate]
      exact ⟨fixedContains.1, fixedContains.2, moving.property.2.2.1, moving.property.2.2.2⟩
  | true =>
    refine ⟨(moving.val, constant), firstInside, lastInside, ?_, ?_⟩
    · change Contains _ (Quadrant.unrotate quarter (Quadrant.rotate quarter _))
      rewrite [Quadrant.unrotate_rotate]
      exact ⟨moving.property.1, moving.property.2.1, fixedContains.1, fixedContains.2⟩
    · change Contains _ (Quadrant.unrotate quarter (Quadrant.rotate quarter _))
      rewrite [Quadrant.unrotate_rotate]
      exact ⟨moving.property.2.2.1, moving.property.2.2.2, fixedContains.1, fixedContains.2⟩

/-- The actual scalar coordinate of one natural unit-grid node. -/
private def nodeCoordinate (n index : Nat) : Rational :=
  (index : Rational) * (1 / (n : Rational))

/-- The first scalar grid node is zero. -/
private theorem nodeCoordinate_zero (n : Nat) : nodeCoordinate n 0 = 0 := by
  unfold nodeCoordinate
  rewrite [Nat.cast_zero, Fraction.Field.zero_mul_direct]
  rfl

/-- The final scalar grid node of a positive grid is one. -/
private theorem nodeCoordinate_last {n : Nat} (positive : 0 < n) : nodeCoordinate n n = 1 := by
  have endpoint := Unit.node_one positive (Fin.last n) rfl
  have same : nodeCoordinate n n = Unit.node n (Fin.last n) := by
    unfold nodeCoordinate Unit.node
    rewrite [Fraction.Arithmetic.normalizedDiv_eq]
    change (n : Rational) * (1 / (n : Rational)) = (n : Rational) / (n : Rational)
    rewrite [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
    ring1
  exact same.trans endpoint

/-- Clamping the initial grid endpoint retains the original first coordinate. -/
private theorem clampCoordinate_zero (first last : Rational) (nonnegative : 0 ≤ first) :
    clampCoordinate first last 0 = first :=
  Basic.max_eq_left ((Basic.min_le_right _ _).trans nonnegative)

/-- Clamping the final grid endpoint retains the original last coordinate. -/
private theorem clampCoordinate_one (first last : Rational) (ordered : first ≤ last)
    (unit : last ≤ 1) : clampCoordinate first last 1 = last := by
  unfold clampCoordinate
  rewrite [Basic.min_eq_left unit, Basic.max_eq_right ordered]
  rfl

/-- Every quarter rotation sends an axis interval between two box points into the same box. -/
private theorem rotatedAxis_inBox (quarter : Quadrant) (box : Box) (horizontal : Bool)
    (first last fixed value : Rational) (lower : first ≤ value) (upper : value ≤ last)
    (firstBox : box.Contains ⟨(Quadrant.rotate quarter (axisPoint horizontal first fixed)).x,
      (Quadrant.rotate quarter (axisPoint horizontal first fixed)).y⟩)
    (lastBox : box.Contains ⟨(Quadrant.rotate quarter (axisPoint horizontal last fixed)).x,
      (Quadrant.rotate quarter (axisPoint horizontal last fixed)).y⟩) :
    box.Contains ⟨(Quadrant.rotate quarter (axisPoint horizontal value fixed)).x,
      (Quadrant.rotate quarter (axisPoint horizontal value fixed)).y⟩ := by
  have indices : ∀ index : Quadrant, index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 := by decide
  have negLower := Arithmetic.neg_le_neg_direct upper
  have negUpper := Arithmetic.neg_le_neg_direct lower
  rcases indices quarter with rfl | rfl | rfl | rfl <;> cases horizontal
  · exact ⟨firstBox.1, firstBox.2.1, firstBox.2.2.1.trans lower, upper.trans lastBox.2.2.2⟩
  · exact ⟨firstBox.1.trans lower, upper.trans lastBox.2.1, firstBox.2.2.1, firstBox.2.2.2⟩
  · exact ⟨lastBox.1.trans negLower, negUpper.trans firstBox.2.1, firstBox.2.2.1, firstBox.2.2.2⟩
  · exact ⟨firstBox.1, firstBox.2.1, firstBox.2.2.1.trans lower, upper.trans lastBox.2.2.2⟩
  · exact ⟨firstBox.1, firstBox.2.1, lastBox.2.2.1.trans negLower, negUpper.trans firstBox.2.2.2⟩
  · exact ⟨lastBox.1.trans negLower, negUpper.trans firstBox.2.1, firstBox.2.2.1, firstBox.2.2.2⟩
  · exact ⟨firstBox.1.trans lower, upper.trans lastBox.2.1, firstBox.2.2.1, firstBox.2.2.2⟩
  · exact ⟨firstBox.1, firstBox.2.1, lastBox.2.2.1.trans negLower, negUpper.trans firstBox.2.2.2⟩

/-- Construct the original-square path along a horizontal or vertical coordinate interval.

The retained path is built from consecutive actual grid nodes clamped to the
supplied ordered interval. The box premise certifies that the whole displayed
axis-aligned interval lies in the same original box.
-/
private def clampedAxisPath {n : Nat} (positive : 0 < n) (quarter : Quadrant) (box : Box)
    (horizontal : Bool) (first last fixed : Rational) (ordered : first ≤ last)
    (firstNonnegative : 0 ≤ first) (lastUnit : last ≤ 1)
    (fixedUnit : 0 ≤ fixed ∧ fixed ≤ 1)
    (inBox : ∀ value, first ≤ value → value ≤ last →
      box.Contains ⟨(Quadrant.rotate quarter (axisPoint horizontal value fixed)).x,
        (Quadrant.rotate quarter (axisPoint horizontal value fixed)).y⟩) :
    Σ vertices, { path : CellPath (n := n) quarter box
      (Quadrant.rotate quarter (axisPoint horizontal first fixed)) vertices //
      path.terminal = Quadrant.rotate quarter (axisPoint horizontal last fixed) } := by
  let points := fun index : Nat => Quadrant.rotate quarter
    (axisPoint horizontal (clampCoordinate first last (nodeCoordinate n index)) fixed)
  have included : ∀ index, index ≤ n →
      box.Contains ⟨(points index).x, (points index).y⟩ := by
    intro index _
    have bounds := clampCoordinate_bounds first last (nodeCoordinate n index) ordered
    exact inBox _ bounds.1 bounds.2
  have step : ∀ index, index < n → CellStep (n := n) quarter box
      (points index) (points (index + 1)) := by
    intro index bound
    let i : Fin n := ⟨index, bound⟩
    have low : nodeCoordinate n index = lower i := (lower_eq_mesh i).symm
    have high : nodeCoordinate n (index + 1) = upper i := (upper_eq_mesh i).symm
    change CellStep (n := n) quarter box
      (Quadrant.rotate quarter (axisPoint horizontal (clampCoordinate first last (nodeCoordinate n index)) fixed))
      (Quadrant.rotate quarter (axisPoint horizontal (clampCoordinate first last (nodeCoordinate n (index + 1))) fixed))
    rewrite [low, high]
    exact clampedAxisStep positive quarter box horizontal first last fixed ordered
      firstNonnegative lastUnit fixedUnit inBox i
  let constructed := nodePath (Step := CellStep (n := n) quarter box)
    (Included := fun point => box.Contains ⟨point.x, point.y⟩) n points included step n 0 (by omega0)
  have terminal : constructed.2.val.terminal = points n :=
    constructed.2.property.trans (congrArg points (Nat.zero_add n))
  have firstEq : points 0 = Quadrant.rotate quarter (axisPoint horizontal first fixed) := by
    change Quadrant.rotate quarter (axisPoint horizontal
      (clampCoordinate first last (nodeCoordinate n 0)) fixed) = _
    rewrite [nodeCoordinate_zero, clampCoordinate_zero first last firstNonnegative]
    rfl
  have lastEq : points n = Quadrant.rotate quarter (axisPoint horizontal last fixed) := by
    change Quadrant.rotate quarter (axisPoint horizontal
      (clampCoordinate first last (nodeCoordinate n n)) fixed) = _
    rewrite [nodeCoordinate_last positive, clampCoordinate_one first last ordered lastUnit]
    rfl
  have result : Σ vertices, { path : CellPath (n := n) quarter box (points 0) vertices //
      path.terminal = points n } := ⟨constructed.1, constructed.2.val, terminal⟩
  rewrite [firstEq, lastEq] at result
  exact result

set_option genInjectivity false in
/-- An original circle-cell index and mixed points retained in the same box. -/
structure MixedCell {n : Nat} (grid : BoundaryGrid n) (quarter : Quadrant) (box : Box) where
  /-- An index from the original grid. -/
  index : Index n
  /-- The original rational disk point. -/
  insidePoint : Point Rational
  /-- The original rational point outside the disk. -/
  outsidePoint : Point Rational
  /-- The first point belongs to the original box. -/
  insideBox : box.Contains ⟨insidePoint.x, insidePoint.y⟩
  /-- The second point belongs to the original box. -/
  outsideBox : box.Contains ⟨outsidePoint.x, outsidePoint.y⟩
  /-- The first point belongs to the retained original square. -/
  insideSquare : QuadrantContains quarter index insidePoint
  /-- The second point belongs to the same original square. -/
  outsideSquare : QuadrantContains quarter index outsidePoint
  /-- The first point belongs to the closed disk. -/
  disk : InDisk insidePoint
  /-- The second point is outside the closed disk. -/
  outside : ¬ InDisk outsidePoint
  /-- The index belongs to this original grid's circle cache. -/
  circle : index ∈ grid.circleCells

constructive_injectivity MixedCell

set_option genInjectivity false in
/-- A retained adjacent step where an exact decidable predicate changes. -/
private structure Transition {α : Type} (Step : α → α → Type) (predicate : α → Prop) where
  first : α
  last : α
  step : Step first last
  yes : predicate first
  no : ¬ predicate last

/-- Find a predicate change in the actual finite dependent path. -/
private def transition {α : Type} {Step : α → α → Type} {Included : α → Prop}
    (predicate : α → Prop) [DecidablePred predicate] :
    {first : α} → {vertices : List α} →
    (path : Purelib.Data.List.Path Step Included first vertices) →
    predicate first → ¬ predicate path.terminal → Transition Step predicate
  | _, _, .nil _ _, firstYes, lastNo => False.elim (lastNo firstYes)
  | _, _, .cons (finish := next) step tail, firstYes, lastNo =>
      if nextYes : predicate next then
        transition predicate tail nextYes lastNo
      else
        ⟨_, _, step, firstYes, nextYes⟩

/-- Select the first mixed step of a finite original-square path.

The selected index and both rational points are retained in the result. The
path must be constructed from the original box and grid separately.
-/
def BoundaryGrid.mixedOfCellPath {n : Nat} (grid : BoundaryGrid n)
    (quarter : Quadrant) (box : Box) {first : Point Rational} {vertices : List (Point Rational)}
    (path : CellPath (n := n) quarter box first vertices)
    (firstDisk : InDisk first) (lastOutside : ¬ InDisk path.terminal) : MixedCell grid quarter box :=
  let found := transition InDisk path firstDisk lastOutside
  ⟨found.step.index, found.first, found.last, found.step.firstBox, found.step.lastBox,
    found.step.firstSquare, found.step.lastSquare, found.yes, found.no,
    grid.quadrant_mixed_mem quarter found.step.index found.first found.last
      found.step.firstSquare found.step.lastSquare found.yes found.no⟩

/-- Select a mixed step when the supplied path starts outside and ends inside the disk. -/
private def mixedOfReversePath {n : Nat} (grid : BoundaryGrid n)
    (quarter : Quadrant) (box : Box) {first : Point Rational} {vertices : List (Point Rational)}
    (path : CellPath (n := n) quarter box first vertices)
    (firstOutside : ¬ InDisk first) (lastDisk : InDisk path.terminal) : MixedCell grid quarter box :=
  let found := transition (fun point => ¬ InDisk point) path firstOutside (fun outside => outside lastDisk)
  have disk : InDisk found.last := by
    by_cases inside : InDisk found.last
    · exact inside
    · exact False.elim (found.no inside)
  ⟨found.step.index, found.last, found.first, found.step.lastBox, found.step.firstBox,
    found.step.lastSquare, found.step.firstSquare, disk, found.yes,
    grid.quadrant_mixed_mem quarter found.step.index found.last found.first
      found.step.lastSquare found.step.firstSquare disk found.yes⟩

/-- Construct a mixed original square on an axis interval between two original box points. -/
private def mixedOfAxis {n : Nat} (grid : BoundaryGrid n) (quarter : Quadrant) (box : Box)
    (horizontal : Bool) (first last fixed : Rational)
    (firstUnit : 0 ≤ first ∧ first ≤ 1) (lastUnit : 0 ≤ last ∧ last ≤ 1)
    (fixedUnit : 0 ≤ fixed ∧ fixed ≤ 1)
    (firstBox : box.Contains ⟨(Quadrant.rotate quarter (axisPoint horizontal first fixed)).x,
      (Quadrant.rotate quarter (axisPoint horizontal first fixed)).y⟩)
    (lastBox : box.Contains ⟨(Quadrant.rotate quarter (axisPoint horizontal last fixed)).x,
      (Quadrant.rotate quarter (axisPoint horizontal last fixed)).y⟩)
    (firstDisk : InDisk (Quadrant.rotate quarter (axisPoint horizontal first fixed)))
    (lastOutside : ¬ InDisk (Quadrant.rotate quarter (axisPoint horizontal last fixed))) :
    MixedCell grid quarter box := by
  by_cases order : first ≤ last
  · let path := clampedAxisPath grid.positive quarter box horizontal first last fixed order
      firstUnit.1 lastUnit.2 fixedUnit
      (fun value lower upper => rotatedAxis_inBox quarter box horizontal first last fixed value
        lower upper firstBox lastBox)
    have outside : ¬ InDisk path.2.val.terminal := by
      rewrite [path.2.property]
      exact lastOutside
    exact grid.mixedOfCellPath quarter box path.2.val firstDisk outside
  · have orderReverse : last ≤ first := (Arithmetic.lt_of_not_ge_direct order).le
    let path := clampedAxisPath grid.positive quarter box horizontal last first fixed orderReverse
      lastUnit.1 firstUnit.2 fixedUnit
      (fun value lower upper => rotatedAxis_inBox quarter box horizontal last first fixed value
        lower upper lastBox firstBox)
    have disk : InDisk path.2.val.terminal := by
      rewrite [path.2.property]
      exact firstDisk
    exact mixedOfReversePath grid quarter box path.2.val lastOutside disk

/-- Mixing the first coordinate of one rotated point with the second of another stays in their box. -/
private theorem rotatedMix_inBox (quarter : Quadrant) (box : Box) (first last : Point Rational)
    (firstBox : box.Contains ⟨(Quadrant.rotate quarter first).x, (Quadrant.rotate quarter first).y⟩)
    (lastBox : box.Contains ⟨(Quadrant.rotate quarter last).x, (Quadrant.rotate quarter last).y⟩) :
    box.Contains ⟨(Quadrant.rotate quarter ⟨last.x, first.y⟩).x,
      (Quadrant.rotate quarter ⟨last.x, first.y⟩).y⟩ := by
  have indices : ∀ index : Quadrant, index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 := by decide
  rcases indices quarter with rfl | rfl | rfl | rfl
  · exact ⟨lastBox.1, lastBox.2.1, firstBox.2.2.1, firstBox.2.2.2⟩
  · exact ⟨firstBox.1, firstBox.2.1, lastBox.2.2.1, lastBox.2.2.2⟩
  · exact ⟨lastBox.1, lastBox.2.1, firstBox.2.2.1, firstBox.2.2.2⟩
  · exact ⟨firstBox.1, firstBox.2.1, lastBox.2.2.1, lastBox.2.2.2⟩

/-- Construct an original mixed circle cell from two points in one original box.

The box is contained in the same rotated closed unit quadrant. An actual
axis-aligned elbow stays in the box; the two finite grid-node paths on its
legs produce a mixed square without requiring a rational circle intersection.
The result retains this grid, the original box and both rational points.
-/
def BoundaryGrid.mixedOfLeaf {n : Nat} (grid : BoundaryGrid n) (quarter : Quadrant) (box : Box)
    (boxUnit : ∀ point : Point Rational, box.Contains ⟨point.x, point.y⟩ →
      (0 ≤ (Quadrant.unrotate quarter point).x ∧ (Quadrant.unrotate quarter point).x ≤ 1) ∧
      (0 ≤ (Quadrant.unrotate quarter point).y ∧ (Quadrant.unrotate quarter point).y ≤ 1))
    (insidePoint outsidePoint : Point Rational)
    (insideBox : box.Contains ⟨insidePoint.x, insidePoint.y⟩)
    (outsideBox : box.Contains ⟨outsidePoint.x, outsidePoint.y⟩)
    (insideDisk : InDisk insidePoint) (outsideDisk : ¬ InDisk outsidePoint) : MixedCell grid quarter box := by
  let first := Quadrant.unrotate quarter insidePoint
  let last := Quadrant.unrotate quarter outsidePoint
  have firstUnit := boxUnit insidePoint insideBox
  have lastUnit := boxUnit outsidePoint outsideBox
  have firstBox : box.Contains ⟨(Quadrant.rotate quarter first).x, (Quadrant.rotate quarter first).y⟩ := by
    change box.Contains ⟨(Quadrant.rotate quarter (Quadrant.unrotate quarter insidePoint)).x,
      (Quadrant.rotate quarter (Quadrant.unrotate quarter insidePoint)).y⟩
    rewrite [Quadrant.rotate_unrotate]
    exact insideBox
  have lastBox : box.Contains ⟨(Quadrant.rotate quarter last).x, (Quadrant.rotate quarter last).y⟩ := by
    change box.Contains ⟨(Quadrant.rotate quarter (Quadrant.unrotate quarter outsidePoint)).x,
      (Quadrant.rotate quarter (Quadrant.unrotate quarter outsidePoint)).y⟩
    rewrite [Quadrant.rotate_unrotate]
    exact outsideBox
  have firstDisk : InDisk (Quadrant.rotate quarter first) := by
    change InDisk (Quadrant.rotate quarter (Quadrant.unrotate quarter insidePoint))
    rewrite [Quadrant.rotate_unrotate]
    exact insideDisk
  have lastOutside : ¬ InDisk (Quadrant.rotate quarter last) := by
    change ¬ InDisk (Quadrant.rotate quarter (Quadrant.unrotate quarter outsidePoint))
    rewrite [Quadrant.rotate_unrotate]
    exact outsideDisk
  let elbow := Quadrant.rotate quarter ⟨last.x, first.y⟩
  have elbowBox : box.Contains ⟨elbow.x, elbow.y⟩ := rotatedMix_inBox quarter box first last firstBox lastBox
  by_cases elbowDisk : InDisk elbow
  · exact mixedOfAxis grid quarter box false first.y last.y last.x
      firstUnit.2 lastUnit.2 lastUnit.1 elbowBox lastBox elbowDisk lastOutside
  · exact mixedOfAxis grid quarter box true first.x last.x first.y
      firstUnit.1 lastUnit.1 firstUnit.2 firstBox elbowBox firstDisk elbowDisk

end Purelib.Geometry.Space.Sphere.Stereographic.Sector.Grid
