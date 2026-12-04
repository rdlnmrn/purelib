module

public import Purelib.Geometry.Rational.Box.CoordinateMap.NegativeScale
public import Purelib.Geometry.Rational.Box.Boundary.Strip
import Purelib.Data.List.Filter
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Original interior cells and boundary strips of the same affine pullback grid -/

namespace Purelib.Geometry.Rational.Box.CoordinateMap.NegativeScale

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List
open Purelib.Geometry.Rectangle.Partition
open Purelib.Geometry.Rational.Box.Boundary.Strip (BoundaryStripSide)

/-- An original target leaf touches one of its parent rectangle's original sides. -/
@[expose] public def TouchesBoundary (target cell : Rational.Box) : Prop :=
  cell.xLower = target.xLower ∨ cell.xUpper = target.xUpper ∨
    cell.yLower = target.yLower ∨ cell.yUpper = target.yUpper

/-- Decide the exact original side contact of the displayed child. -/
public instance (target cell : Rational.Box) : Decidable (TouchesBoundary target cell) := by
  unfold TouchesBoundary
  infer_instance

/-- Keep exactly the original target occurrences that are separated from the four outer sides. -/
public def interiorCells (target : Rational.Box) (depth : Nat) : List Rational.Box :=
  (PreparedBoxPartitions.cells depth target).filter (fun cell => decide (¬ TouchesBoundary target cell))

/-- Display exactly the original outer-band target occurrences with their actual rectangle weights. -/
public def boundaryCells (target : Rational.Box) (depth : Nat) : List Rational.Box :=
  (PreparedBoxPartitions.cells depth target).filter (fun cell => decide (TouchesBoundary target cell))

/-- A retained interior occurrence belongs to the exact original target grid. -/
public theorem interiorCells_mem {target cell : Rational.Box} {depth : Nat}
    (member : cell ∈ interiorCells target depth) :
    cell ∈ PreparedBoxPartitions.cells depth target :=
  (Filter.mem_filter.mp member).1

/-- A boundary occurrence has its original index in the grid and touches one original outside side. -/
public theorem boundaryCells_mem {target cell : Rational.Box} {depth : Nat}
    (member : cell ∈ boundaryCells target depth) :
    cell ∈ PreparedBoxPartitions.cells depth target ∧ TouchesBoundary target cell :=
  let shown := Filter.mem_filter.mp member
  ⟨shown.1, of_decide_eq_true shown.2⟩

/-- Each actual physical point locates either to a kept inverse cell or to a displayed boundary cell. -/
public def locateInteriorOrBoundary (target : Rational.Box) (depth : Nat) (factor : Rational) (positive : 0 < factor)
    (source : Canonical) (inside : (box target factor positive).Contains source) :
    {cell : Rational.Box // cell ∈ interiorCells target depth ∧ (box cell factor positive).Contains source} ⊕
      {cell : Rational.Box // cell ∈ boundaryCells target depth ∧ (box cell factor positive).Contains source} :=
  let found := locate target depth factor positive source inside
  if boundary : TouchesBoundary target found.val then
    .inr ⟨found.val, Filter.mem_filter.mpr ⟨found.property.1, decide_eq_true boundary⟩, found.property.2⟩
  else
    .inl ⟨found.val, Filter.mem_filter.mpr ⟨found.property.1, decide_eq_true boundary⟩, found.property.2⟩

/-- The original outer-band thickness shrinks with the retained original target grid depth. -/
public def stripWidth (target : Rational.Box) (depth : Nat) (factor : Rational) : Rational :=
  factor * (PreparedBoxPartitions.span target * (1 / 2 : Rational) ^ depth)

private theorem lower_distance {point outer near width : Rational} (same : near = outer) {upper : Rational}
    (inCell : point ≤ upper) (widthPaid : upper - near ≤ width) : point ≤ outer + width := by
  have close := (Arithmetic.sub_le_sub_right_direct inCell near).trans widthPaid
  rw [same] at close
  exact (Arithmetic.sub_le_iff_le_add_direct.mp close).trans_eq (by ring1)

private theorem upper_distance {point outer near width : Rational} (same : near = outer) {lower : Rational}
    (inCell : lower ≤ point) (widthPaid : near - lower ≤ width) : outer - width ≤ point := by
  have close := (Arithmetic.sub_le_sub_left_direct inCell near).trans widthPaid
  rw [same] at close
  exact Arithmetic.sub_le_iff_le_add_direct.mpr
    ((Arithmetic.sub_le_iff_le_add_direct.mp close).trans_eq (by ring1))

/-- Every displayed boundary cell is geometrically confined to a shrinking original source strip. -/
public def toSourceStrip {target cell : Rational.Box} {depth : Nat} (member : cell ∈ boundaryCells target depth)
    (factor : Rational) (positive : 0 < factor) {source : Canonical}
    (inside : (box cell factor positive).Contains source) :
    BoundaryStripSide (box target factor positive) (stripWidth target depth factor) source := by
  have sourceWidthX : (box cell factor positive).widthX = factor * cell.widthX := by
    dsimp only [box, Rational.Box.widthX]
    ring1
  have sourceWidthY : (box cell factor positive).widthY = factor * cell.widthY := by
    dsimp only [box, Rational.Box.widthY]
    ring1
  have horizontal : cell.widthX ≤ PreparedBoxPartitions.span cell :=
    (show cell.widthX = cell.widthX + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct le_rfl cell.widthY_nonneg)
  have vertical : cell.widthY ≤ PreparedBoxPartitions.span cell :=
    (show cell.widthY = 0 + cell.widthY by ring1).trans_le
      (Arithmetic.add_le_add_direct cell.widthX_nonneg le_rfl)
  have span := PreparedBoxPartitions.cells_span depth target (boundaryCells_mem member).1
  have payX : (box cell factor positive).widthX ≤ stripWidth target depth factor := by
    rw [sourceWidthX, stripWidth, ← span]
    exact Arithmetic.mul_le_mul_of_nonneg_left_direct horizontal positive.le
  have payY : (box cell factor positive).widthY ≤ stripWidth target depth factor := by
    rw [sourceWidthY, stripWidth, ← span]
    exact Arithmetic.mul_le_mul_of_nonneg_left_direct vertical positive.le
  have touch := (boundaryCells_mem member).2
  if left : cell.xLower = target.xLower then
    exact .right (upper_distance (congrArg (fun value => factor * -value) left) inside.1 payX)
  else if right : cell.xUpper = target.xUpper then
    exact .left (lower_distance (congrArg (fun value => factor * -value) right) inside.2.1 payX)
  else if bottom : cell.yLower = target.yLower then
    exact .top (upper_distance (congrArg (fun value => factor * -value) bottom) inside.2.2.1 payY)
  else
    have top : cell.yUpper = target.yUpper := by
      rcases touch with caseLeft | caseRight | caseBottom | caseTop
      · exact False.elim (left caseLeft)
      · exact False.elim (right caseRight)
      · exact False.elim (bottom caseBottom)
      · exact caseTop
    exact .bottom (lower_distance (congrArg (fun value => factor * -value) top) inside.2.2.2 payY)

/-- Splitting the same original target word into interior and boundary occurrences preserves every weighted value. -/
public theorem sumCells_partition (target : Rational.Box) (depth : Nat) (value : Rational.Box → Rational) :
    PreparedBoxPartitions.sumCells value (PreparedBoxPartitions.cells depth target) =
      PreparedBoxPartitions.sumCells value (interiorCells target depth) +
        PreparedBoxPartitions.sumCells value (boundaryCells target depth) := by
  let interior := fun cell : Rational.Box => decide (¬ TouchesBoundary target cell)
  let boundary := fun cell : Rational.Box => decide (TouchesBoundary target cell)
  change PreparedBoxPartitions.sumCells value (PreparedBoxPartitions.cells depth target) =
    PreparedBoxPartitions.sumCells value ((PreparedBoxPartitions.cells depth target).filter interior) +
      PreparedBoxPartitions.sumCells value ((PreparedBoxPartitions.cells depth target).filter boundary)
  generalize PreparedBoxPartitions.cells depth target = cells
  induction cells with
  | nil =>
    change (0 : Rational) = 0 + 0
    ring1
  | cons first last previous =>
    by_cases contact : TouchesBoundary target first
    · have rejected : ¬ decide (¬ TouchesBoundary target first) = true := fun selected =>
        of_decide_eq_true selected contact
      rw [Filter.filter_cons_of_neg (predicate := interior) rejected,
        Filter.filter_cons_of_pos (predicate := boundary) (decide_eq_true contact)]
      change value first + PreparedBoxPartitions.sumCells value last = _
      rw [previous]
      change _ = _ + (value first + _)
      ring1
    · have rejected : ¬ decide (TouchesBoundary target first) = true := fun selected =>
        contact (of_decide_eq_true selected)
      rw [Filter.filter_cons_of_pos (predicate := interior) (decide_eq_true contact),
        Filter.filter_cons_of_neg (predicate := boundary) rejected]
      change value first + PreparedBoxPartitions.sumCells value last = _
      rw [previous]
      change _ = (value first + _) + _
      ring1

end Purelib.Geometry.Rational.Box.CoordinateMap.NegativeScale
