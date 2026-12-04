module

public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.Interpolant.SegmentZero.Monotone
public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.TriangleProjectionPlane
public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Secants
public import Purelib.Data.Fin.Check
public import Purelib.Geometry.Space.Box.Clearance
import Purelib.Data.Fin
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Interval.Arithmetic.Width
import Purelib.Geometry.Rectangle.Partition.PreparedAxisPartitions
import Purelib.Geometry.Space.Box.Tetrahedra.Segment
import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.Interpolant.Fiber
import Purelib.Tactic.Ring

/-! # Finite sampled-axis regularity over an original rational chart box -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionVolume.AxisSlab

open Purelib.Data.Fin (Check divNat modNat)
open Purelib.Data.Rat (Interval)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Box.Partition (SegmentSplit)
open Purelib.Geometry.Space.Box.Partition.Tetrahedra (Index)
open Purelib.Geometry.Space.Metric (Plane3)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)

variable {box : Box} {partition : box.Partition} {equation : Sparse Rational 3}
  {volume : SectionVolume equation partition} {chart : Box} {axis : Fin 3} {increasing : Bool}

/-- The directed unit step along one actual original axis. -/
@[expose] public def direction (axis : Fin 3) (increasing : Bool) (coordinate : Fin 3) : Rational :=
  if coordinate = axis then (if increasing then 1 else -1) else 0

/-- The original direction's strict order between two ambient coordinates. -/
@[expose] public def Ordered (increasing : Bool) (first last : Rational) : Prop :=
  if increasing then first < last else last < first

/-- An original leaf's closed coordinate intervals meet the chart in every axis. -/
@[expose] public def Overlaps (chart leaf : Box) : Prop :=
  ∀ coordinate, (chart.axis coordinate).lower ≤ (leaf.axis coordinate).upper ∧
    (leaf.axis coordinate).lower ≤ (chart.axis coordinate).upper

/-- The actual finite overlap check uses both endpoint comparisons of each original axis. -/
private def overlapsDecision (chart leaf : Box) : Decidable (Overlaps chart leaf) :=
  @Nat.decidableForallFin 3 _ (fun coordinate => inferInstanceAs (Decidable
    ((chart.axis coordinate).lower ≤ (leaf.axis coordinate).upper ∧
      (leaf.axis coordinate).lower ≤ (chart.axis coordinate).upper)))

/-- An original tetrahedron must have positive sampled slope whenever its original leaf meets the chart. -/
@[expose] public def CellReady (volume : SectionVolume equation partition) (chart : Box) (axis : Fin 3)
    (increasing : Bool)
    (cell : Index partition) : Prop :=
  Overlaps chart (partition.leaves.get (divNat cell)) →
    0 < volume.affineDirectionalSlope (divNat cell) (modNat cell) (direction axis increasing)

/-- Decide exact chart overlap and the original signed sampled slope in that order. -/
private def readyDecision (volume : SectionVolume equation partition) (chart : Box) (axis : Fin 3) (increasing : Bool)
    (cell : Index partition) : Decidable (CellReady volume chart axis increasing cell) := by
  let leaf := partition.leaves.get (divNat cell)
  letI := overlapsDecision chart leaf
  change Decidable (Overlaps chart leaf →
    0 < volume.affineDirectionalSlope (divNat cell) (modNat cell) (direction axis increasing))
  infer_instance

/-- Test all original tetrahedra against one rational chart and signed coordinate axis.

The first rejection retains the original packed tetrahedron index and
the failed actual overlap/slope condition.
-/
public def inspect (volume : SectionVolume equation partition) (chart : Box) (axis : Fin 3) (increasing : Bool) :
    Check (CellReady volume chart axis increasing) :=
  letI := readyDecision volume chart axis increasing
  Check.check _

/-- A failed finite check identifies an original leaf overlap with nonpositive sampled slope. -/
public theorem failure (cell : Index partition) (rejected : ¬ CellReady volume chart axis increasing cell) :
    Overlaps chart (partition.leaves.get (divNat cell)) ∧
      volume.affineDirectionalSlope (divNat cell) (modNat cell) (direction axis increasing) ≤ 0 := by
  let leaf := partition.leaves.get (divNat cell)
  match overlapsDecision chart leaf with
  | .isTrue overlaps =>
    exact ⟨overlaps, Arithmetic.le_of_not_gt_direct (fun positive => rejected (fun _ => positive))⟩
  | .isFalse outside => exact (rejected (fun present => (outside present).elim)).elim

/-- The signed unit step reads the corresponding original component of a sampled plane normal. -/
private theorem signed_normal (original : Vector3 Rational) :
    original.dot ⟨direction axis increasing 0, direction axis increasing 1, direction axis increasing 2⟩ =
      if increasing then spatialCoordinate original axis else -spatialCoordinate original axis := by
  rcases (by decide +kernel : ∀ coordinate : Fin 3, coordinate = 0 ∨ coordinate = 1 ∨ coordinate = 2) axis
    with same | same | same
  · subst axis
    cases increasing
    · change original.t * -1 + original.r * 0 + original.s * 0 = -original.t
      ring1
    · change original.t * 1 + original.r * 0 + original.s * 0 = original.t
      ring1
  · subst axis
    cases increasing
    · change original.t * 0 + original.r * -1 + original.s * 0 = -original.r
      ring1
    · change original.t * 0 + original.r * 1 + original.s * 0 = original.r
      ring1
  · subst axis
    cases increasing
    · change original.t * 0 + original.r * 0 + original.s * -1 = -original.s
      ring1
    · change original.t * 0 + original.r * 0 + original.s * 1 = original.s
      ring1

/-- Strict original polynomial axis secants certify the entire sampled slab when every meeting leaf is enclosed.

The enclosing regularity box can be wider than the chart. The signed
bounds use only the two ends of the actual original axis range.
-/
public theorem readyOfSecants (proper : box.Proper) {regularity : Box} (secants : SecantRanges equation regularity)
    (enclosed : ∀ leaf : Fin partition.leaves.length,
      Overlaps chart (partition.leaves.get leaf) → (partition.leaves.get leaf).Refines regularity)
    (signed : Ordered increasing 0
      (if increasing then (secants axis).range.lower else (secants axis).range.upper)) :
    ∀ cell, CellReady volume chart axis increasing cell := by
  intro cell overlaps
  have bounded := volume.affineExtensionPlane_axis_contains proper (divNat cell) (modNat cell)
    secants (enclosed (divNat cell) overlaps) axis
  change 0 < volume.affineDirectionalSlope (divNat cell) (modNat cell) (direction axis increasing)
  rw [← volume.affineExtensionPlane_slope, signed_normal]
  cases increasing
  · have positive := Arithmetic.neg_lt_neg_direct (bounded.2.trans_lt signed)
    rw [neg_zero] at positive
    exact positive
  · exact signed.trans_le bounded.1

/-- A thin original leaf meeting the inner chart stays in its regularity box. -/
private theorem refines_of_overlap_width {leaf regularity : Box} (overlaps : Overlaps chart leaf)
    (width : ∀ coordinate, (leaf.axis coordinate).width ≤ chart.refinementClearance regularity) :
    leaf.Refines regularity := by
  let anchor : Fin 3 → Rational := fun coordinate => max (chart.axis coordinate).lower (leaf.axis coordinate).lower
  have inChart : chart.Contains anchor := fun coordinate =>
    ⟨Basic.le_max_left _ _, Basic.max_le (chart.axis coordinate).valid (overlaps coordinate).2⟩
  have inLeaf : leaf.Contains anchor := fun coordinate =>
    ⟨Basic.le_max_right _ _, Basic.max_le (overlaps coordinate).1 (leaf.axis coordinate).valid⟩
  have room := Box.le_refinementClearance_iff.mp (Basic.le_refl (chart.refinementClearance regularity))
    anchor inChart
  have covered {point : Fin 3 → Rational} (inside : leaf.Contains point) : regularity.Contains point :=
    Box.contains_of_coordinate_gap room
      (fun coordinate => (Interval.Bounds.abs_sub_le_width (inside coordinate) (inLeaf coordinate)).trans
        (width coordinate))
  intro coordinate
  let lower := covered (point := fun axis => (leaf.axis axis).lower) (fun axis => ⟨Basic.le_refl _,
    (leaf.axis axis).valid⟩)
  let upper := covered (point := fun axis => (leaf.axis axis).upper) (fun axis => ⟨(leaf.axis axis).valid,
    Basic.le_refl _⟩)
  exact ⟨(lower coordinate).1, (upper coordinate).2⟩

/-- Checked clearance and leaf widths certify positivity throughout an independently sampled chart slab.

The larger regularity box supplies the original polynomial secant range.
A meeting leaf stays in that box as soon as its widths fit the exact
chart-to-box clearance, even when the chart walls cut through the mesh.
-/
public theorem readyOfClearance (proper : box.Proper) {regularity : Box}
    (secants : SecantRanges equation regularity)
    (width : ∀ (leaf : Fin partition.leaves.length), Overlaps chart (partition.leaves.get leaf) →
      ∀ coordinate, ((partition.leaves.get leaf).axis coordinate).width ≤ chart.refinementClearance regularity)
    (signed : Ordered increasing 0
      (if increasing then (secants axis).range.lower else (secants axis).range.upper)) :
    ∀ cell, CellReady volume chart axis increasing cell :=
  readyOfSecants proper secants (fun leaf overlaps => refines_of_overlap_width overlaps (width leaf overlaps)) signed

/-- The absolute gap in the requested axial order is strictly positive. -/
private theorem gap_pos {first last : Rational} (ordered : Ordered increasing first last) :
    0 < (if increasing then last - first else first - last) := by
  cases increasing
  · exact Arithmetic.sub_pos_direct ordered
  · exact Arithmetic.sub_pos_direct ordered

/-- An axis-parallel displacement is the oriented coordinate gap times the retained unit direction. -/
private theorem delta_coordinate {first last : Fin 3 → Rational}
    (fixed : ∀ coordinate, coordinate ≠ axis → first coordinate = last coordinate) (coordinate : Fin 3) :
    last coordinate - first coordinate =
      (if increasing then last axis - first axis else first axis - last axis) *
        direction axis increasing coordinate := by
  by_cases along : coordinate = axis
  · subst coordinate
    unfold direction
    rw [ite_eq_left rfl]
    cases increasing
    · change last axis - first axis = (first axis - last axis) * -1
      ring1
    · change last axis - first axis = (last axis - first axis) * 1
      rw [mul_one]
  · unfold direction
    rw [ite_eq_right along, mul_zero, fixed coordinate along, sub_self]

/-- The actual sampled slope on a directed parallel segment is its signed axis slope times its clock length. -/
private theorem delta_slope (cell : Index partition) {first last : Fin 3 → Rational}
    (fixed : ∀ coordinate, coordinate ≠ axis → first coordinate = last coordinate) :
    volume.affineDirectionalSlope (divNat cell) (modNat cell) (fun coord => last coord - first coord) =
      (if increasing then last axis - first axis else first axis - last axis) *
        volume.affineDirectionalSlope (divNat cell) (modNat cell) (direction axis increasing) := by
  rw [← volume.affineExtensionPlane_slope, ← volume.affineExtensionPlane_slope]
  let normal := (volume.affineExtensionPlane (divNat cell) (modNat cell)).normal
  dsimp only [Vector3.dot]
  change normal.t * (last 0 - first 0) + normal.r * (last 1 - first 1) + normal.s * (last 2 - first 2) = _
  rw [delta_coordinate (increasing := increasing) fixed 0, delta_coordinate (increasing := increasing) fixed 1,
    delta_coordinate (increasing := increasing) fixed 2]
  ring1

/-- The exact ordered split of any in-chart axis segment inherits strict positivity from the finite slab check.

At the lower clock of each actual piece, the retained original
tetrahedron and the enclosing chart both contain the displayed
ambient point. Its original leaf therefore passed the overlap test.
-/
public theorem positiveOn (proper : box.Proper)
    (ready : ∀ cell, CellReady volume chart axis increasing cell)
    {first last : Fin 3 → Rational} {domain : Interval} {split : SegmentSplit partition first last domain}
    (slopes : SegmentSlopes volume split proper)
    (insideFirst : chart.Contains first) (insideLast : chart.Contains last)
    (within : 0 ≤ domain.lower ∧ domain.upper ≤ 1)
    (fixed : ∀ coordinate, coordinate ≠ axis → first coordinate = last coordinate)
    (ordered : Ordered increasing (first axis) (last axis)) :
    ∀ occurrence, 0 < slopes.get occurrence := by
  intro occurrence
  let interval := split.clocks.intervals.get occurrence
  let piece := split.pieces.get occurrence
  let leaf := partition.leaves.get (divNat piece.cell)
  have enclosed := split.clocks.interval_bounds (List.getElem_mem occurrence.isLt)
  let original := piece.location proper interval.lower (Basic.le_refl _) interval.ordered.le
  have captured := chart.segmentPoint_contains insideFirst insideLast
    (within.1.trans enclosed.1) (interval.ordered.le.trans (enclosed.2.trans within.2))
  have locationRead (coordinate : Fin 3) : (leaf.axis coordinate).Contains
      (Box.segmentPoint first last interval.lower coordinate) :=
    original.2.readback_coordinate coordinate ▸
      leaf.tetrahedron_contains (modNat piece.cell) original.2.barycentric coordinate
  have overlaps : Overlaps chart leaf := fun coordinate =>
    ⟨(captured coordinate).1.trans (locationRead coordinate).2,
      (locationRead coordinate).1.trans (captured coordinate).2⟩
  have rate : 0 < volume.affineDirectionalSlope (divNat piece.cell) (modNat piece.cell)
      (direction axis increasing) := ready piece.cell overlaps
  rw [slopes.get_eq_pieceClockSlope, volume.pieceClockSlope_direction]
  change 0 < volume.affineDirectionalSlope (divNat piece.cell) (modNat piece.cell) _
  rw [delta_slope (axis := axis) (increasing := increasing) piece.cell fixed]
  exact Arithmetic.mul_pos_direct (gap_pos ordered) rate

end Purelib.Geometry.Surfaces.Implicit.SectionVolume.AxisSlab
