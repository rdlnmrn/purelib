module

public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition
public import Purelib.Geometry.Space.Box.Partition.Segment
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.Fin
import Purelib.Data.List.Membership
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.List.Maximum
import Purelib.Geometry.Space.Tetrahedron.CommonFace
import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.FaceValueRange
import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Secants
import Purelib.Polynomial.Geometry.Grid.AxisWalks.Distance
import Purelib.Tactic.Ring

/-! # The original vertex interpolant on a checked tetrahedral partition -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionVolume

open Purelib.Algebra.FiniteSum.Fin (sumFin_congr)
open Purelib.Data.Fin (divNat modNat)
open Purelib.Data.List.Membership (getElem_of_mem)
open Purelib.Data.List.OfFn.Basic (mem_ofFn)
open Purelib.Data.Rat
open Bounds.Abs (abs_of_nonpositive)
open Fraction (Rational)
open Fraction.Order
open List.Maximum (nonnegativeMaximum le_nonnegativeMaximum_of_mem nonnegativeMaximum_nonneg)
open Purelib.Geometry.Rectangle.Partition.PreparedAxisPartitions renaming Interval → ClockCell
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Box.Partition
open Purelib.Polynomial.Multivariate (Sparse)

variable {box : Box} {partition : box.Partition} {equation : Sparse Rational 3}
  {point first last : Fin 3 → Rational} {interval : ClockCell} {domain : Interval}

/-- Read the original sampled affine interpolant at a retained spatial location. -/
@[expose] public def affineValue (volume : SectionVolume equation partition)
    (location : Tetrahedra.Location partition point) : Rational :=
  location.2.barycentric.affine ((volume.get location.1).get location.2.index).readings.value

/-- An original sampled interpolant and its equation differ by the quadratic allowance of its own leaf. -/
public theorem abs_affineValue_sub_equation_le (volume : SectionVolume equation partition)
    (location : Tetrahedra.Location partition point) :
    Fraction.abs (volume.affineValue location - equation.eval point) ≤
      FaceValueRange.remainderBound equation (partition.leaves.get location.1) := by
  let leaf := partition.leaves.get location.1
  let index := location.2.index
  let readings := ((volume.get location.1).get index).readings
  rw [affineValue, ← spatialEval_coordinates equation point, ← location.2.readback]
  exact FaceValueRange.abs_interpolationResidual_le equation leaf index location.2.barycentric
    readings.value readings.value_eq

/-- Independently sampled affine sections are close at a shared exact spatial point.

The original point names, leaf identities and vertex caches are retained
on both sides. The allowance is the sum of the two leafwise quadratic
bounds for the same underlying equation.
-/
public theorem abs_affineValue_sub_affineValue_le {other : box.Partition}
    (volume : SectionVolume equation partition) (next : SectionVolume equation other)
    (location : Tetrahedra.Location partition point) (nextLocation : Tetrahedra.Location other point) :
    Fraction.abs (volume.affineValue location - next.affineValue nextLocation) ≤
      FaceValueRange.remainderBound equation (partition.leaves.get location.1) +
        FaceValueRange.remainderBound equation (other.leaves.get nextLocation.1) := by
  have split : volume.affineValue location - next.affineValue nextLocation =
      (volume.affineValue location - equation.eval point) +
        (equation.eval point - next.affineValue nextLocation) := by ring1
  rw [split]
  apply (Bounds.Abs.abs_add_le_direct _ _).trans
  rw [Bounds.Abs.abs_sub_comm_direct (equation.eval point)]
  exact Arithmetic.add_le_add_direct (volume.abs_affineValue_sub_equation_le location)
    (next.abs_affineValue_sub_equation_le nextLocation)

/-- The checked intersection guarantees identical affine readings at every common spatial point. -/
public theorem affineValue_agrees (volume : SectionVolume equation partition)
    (faces : Tetrahedra.CheckedFaces partition) (proper : box.Proper)
    (left right : Tetrahedra.Location partition point) :
    volume.affineValue left = volume.affineValue right := by
  let first := partition.leaves.get left.1
  let firstRead := ((volume.get left.1).get left.2.index).readings
  let lastRead := ((volume.get right.1).get right.2.index).readings
  have face := faces (Fin.mkDivMod left.1 left.2.index) (Fin.mkDivMod right.1 right.2.index)
  rw [Tetrahedra.vertices_mkDivMod, Tetrahedra.vertices_mkDivMod] at face
  have common := left.2.readback.trans right.2.readback.symm
  have firstProper := partition.leaf_proper proper (List.getElem_mem left.1.isLt)
  have aligned := first.tetrahedron_weight_unique_of_position_eq firstProper left.2.index
    (common.trans (face.reindexLast_position common).symm)
  calc
    _ = (face.reindexLast right.2.barycentric).affine (fun index =>
        spatialEval equation (first.tetrahedronVertices left.2.index index)) := by
      apply sumFin_congr
      intro index
      change left.2.barycentric.weight index * firstRead.value index = _
      rw [firstRead.value_eq, aligned index]
    _ = _ := (face.reindexLast_affine common (spatialEval equation)).trans (sumFin_congr (fun index =>
      congrArg (fun value => right.2.barycentric.weight index * value) (lastRead.value_eq index).symm))

/-- The maximum absolute cached vertex reading in an original tetrahedron. -/
public def vertexMagnitude (volume : SectionVolume equation partition) (leaf : Fin partition.leaves.length)
    (index : Fin 6) : Rational :=
  nonnegativeMaximum (List.ofFn fun vertex =>
    Fraction.abs (((volume.get leaf).get index).readings.value vertex))

/-- Each original corner reading lies within the retained magnitude. -/
public theorem abs_value_le_vertexMagnitude (volume : SectionVolume equation partition)
    (leaf : Fin partition.leaves.length) (index : Fin 6) (vertex : Fin 4) :
    Fraction.abs (((volume.get leaf).get index).readings.value vertex) ≤ volume.vertexMagnitude leaf index :=
  le_nonnegativeMaximum_of_mem (mem_ofFn.mpr ⟨vertex, rfl⟩)

/-- The tetrahedron's retained vertex magnitude is nonnegative. -/
public theorem vertexMagnitude_nonneg (volume : SectionVolume equation partition)
    (leaf : Fin partition.leaves.length) (index : Fin 6) : 0 ≤ volume.vertexMagnitude leaf index :=
  nonnegativeMaximum_nonneg _

/-- The interpolant's global variation rate per unit of maximum Cartesian coordinate gap. -/
public def affineGapRate (volume : SectionVolume equation partition) : Rational :=
  nonnegativeMaximum (List.ofFn fun cell : Tetrahedra.Index partition =>
    (partition.leaves.get (divNat cell)).tetrahedronWeightSlopeRate (modNat cell) *
      volume.vertexMagnitude (divNat cell) (modNat cell))

/-- The finite interpolant displacement rate is nonnegative. -/
public theorem affineGapRate_nonneg (volume : SectionVolume equation partition) : 0 ≤ volume.affineGapRate :=
  nonnegativeMaximum_nonneg _

/-- The piece's affine reading uses its original barycentric weights and cached readings. -/
private theorem pieceAffineValue (volume : SectionVolume equation partition)
    (piece : SegmentPiece partition first last interval) (proper : box.Proper)
    (time : Rational) (lower : interval.lower ≤ time) (upper : time ≤ interval.upper) :
    volume.affineValue (piece.location proper time lower upper) =
      (piece.locate proper time lower upper).val.barycentric.affine
        ((volume.get (divNat piece.cell)).get (modNat piece.cell)).readings.value := by
  rw [affineValue, piece.location_barycentric, piece.location_index, piece.location_leaf]

/-- An actual segment piece's two closed endpoint interpolants differ within the global affine rate. -/
private theorem pieceAffineDistance (volume : SectionVolume equation partition)
    (piece : SegmentPiece partition first last interval) (proper : box.Proper) (gap : Rational)
    (gapNonneg : 0 ≤ gap) (close : ∀ axis, Fraction.abs (last axis - first axis) ≤ gap) :
    let left := piece.location proper interval.lower (Basic.le_refl _) interval.ordered.le
    let right := piece.location proper interval.upper interval.ordered.le (Basic.le_refl _)
    Fraction.abs (volume.affineValue left - volume.affineValue right) ≤
      (interval.upper - interval.lower) * (volume.affineGapRate * gap) := by
  let leaf := divNat piece.cell
  let index := modNat piece.cell
  let child := partition.leaves.get leaf
  let readings := ((volume.get leaf).get index).readings
  let left := piece.location proper interval.lower (Basic.le_refl _) interval.ordered.le
  let right := piece.location proper interval.upper interval.ordered.le (Basic.le_refl _)
  let cap := volume.vertexMagnitude leaf index
  let width := interval.upper - interval.lower
  have widthNonneg : 0 ≤ width := Arithmetic.sub_nonneg_direct interval.ordered.le
  let leftPoint := (piece.locate proper interval.lower (Basic.le_refl _) interval.ordered.le).val.barycentric
  let rightPoint := (piece.locate proper interval.upper interval.ordered.le (Basic.le_refl _)).val.barycentric
  have bound := leftPoint.affine_distance rightPoint readings.value cap
    (volume.abs_value_le_vertexMagnitude leaf index)
  have weight : leftPoint.weightDistance rightPoint = width * piece.weightSlopeSum := by
    have ordered : interval.lower ≤ interval.upper := interval.ordered.le
    have nonpositive := Arithmetic.sub_le_sub_right_direct ordered interval.upper
    rw [sub_self] at nonpositive
    unfold leftPoint rightPoint
    rw [piece.weightDistance_eq, abs_of_nonpositive nonpositive]
    exact congrArg (fun clock => clock * piece.weightSlopeSum) (by change -(interval.lower - interval.upper) = _; ring1)
  have localRate : child.tetrahedronWeightSlopeRate index * cap ≤ volume.affineGapRate :=
    le_nonnegativeMaximum_of_mem (mem_ofFn.mpr ⟨piece.cell, rfl⟩)
  change Fraction.abs (volume.affineValue left - volume.affineValue right) ≤ _
  rw [weight] at bound
  rw [volume.pieceAffineValue piece proper interval.lower (Basic.le_refl _) interval.ordered.le,
    volume.pieceAffineValue piece proper interval.upper interval.ordered.le (Basic.le_refl _)]
  calc
    _ ≤ width * piece.weightSlopeSum * cap := bound
    _ ≤ width * (child.tetrahedronWeightSlopeRate index * gap) * cap :=
      Arithmetic.mul_le_mul_of_nonneg_right_direct
        (Arithmetic.mul_le_mul_of_nonneg_left_direct (piece.weightSlopeSum_le proper gap close) widthNonneg)
        (volume.vertexMagnitude_nonneg leaf index)
    _ = width * ((child.tetrahedronWeightSlopeRate index * cap) * gap) := by ring1
    _ ≤ _ := Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Arithmetic.mul_le_mul_of_nonneg_right_direct localRate gapNonneg) widthNonneg

/-- The interpolant's variation is bounded along the entire retained rational segment subdivision.

The endpoint locations may use any original tetrahedra at the same
spatial positions. Each interval uses its own affine reading and exact
coordinate clock, while the checked faces identify all shared readings.
-/
public theorem segment_affineDistance (volume : SectionVolume equation partition)
    (faces : Tetrahedra.CheckedFaces partition) (proper : box.Proper)
    (split : SegmentSplit partition first last domain)
    (start : box.Contains first) (finish : box.Contains last) (within : 0 ≤ domain.lower ∧ domain.upper ≤ 1)
    (left : Tetrahedra.Location partition (Box.segmentPoint first last domain.lower))
    (right : Tetrahedra.Location partition (Box.segmentPoint first last domain.upper))
    (gap : Rational) (gapNonneg : 0 ≤ gap) (close : ∀ axis, Fraction.abs (last axis - first axis) ≤ gap) :
    Fraction.abs (volume.affineValue left - volume.affineValue right) ≤
      domain.width * (volume.affineGapRate * gap) := by
  let bounds : Interval.Bounds := ⟨domain.lower, domain.upper, domain.valid⟩
  let locate (time : Rational) (inside : bounds.Contains time) :=
    Tetrahedra.locate partition proper (Box.segmentPoint first last time)
      (box.segmentPoint_contains start finish (within.1.trans inside.1) (inside.2.trans within.2))
  let observation := fun time inside => volume.affineValue (locate time inside)
  let rate := volume.affineGapRate * gap
  have paid (interval : ClockCell) (member : interval ∈ split.clocks.intervals)
      (lower : bounds.Contains interval.lower) (upper : bounds.Contains interval.upper) :
      Fraction.abs (observation interval.lower lower - observation interval.upper upper) ≤
        (interval.upper - interval.lower) * rate + 0 := by
    obtain ⟨index, inList, original⟩ := getElem_of_mem member
    let occurrence : Fin split.clocks.intervals.length := ⟨index, inList⟩
    change split.clocks.intervals.get occurrence = interval at original
    cases original
    let stored := split.clocks.intervals.get occurrence
    let piece := split.pieces.get occurrence
    have firstEq := volume.affineValue_agrees faces proper (locate stored.lower lower)
      (piece.location proper stored.lower (Basic.le_refl _) stored.ordered.le)
    have lastEq := volume.affineValue_agrees faces proper (locate stored.upper upper)
      (piece.location proper stored.upper stored.ordered.le (Basic.le_refl _))
    change Fraction.abs (volume.affineValue (locate stored.lower lower) -
      volume.affineValue (locate stored.upper upper)) ≤ _
    rw [firstEq, lastEq, add_zero]
    exact volume.pieceAffineDistance piece proper gap gapNonneg close
  let firstInside : bounds.Contains domain.lower := ⟨Basic.le_refl _, domain.valid⟩
  let lastInside : bounds.Contains domain.upper := ⟨domain.valid, Basic.le_refl _⟩
  have traveled := split.clocks.walk.observation_distance observation rate 0 paid firstInside lastInside
  rw [mul_zero, add_zero] at traveled
  have firstEq := volume.affineValue_agrees faces proper left (locate domain.lower firstInside)
  have lastEq := volume.affineValue_agrees faces proper right (locate domain.upper lastInside)
  rw [firstEq, lastEq]
  exact traveled

/-- A regularity interval controls the signed interpolant increment through a whole axis-parallel split.

Each actual piece uses the original equation samples on the selected
tetrahedron's staircase edge. The same enclosing regularity interval
pays every piece, including across shared faces.
-/
public theorem segment_affine_axis_ge (volume : SectionVolume equation partition)
    (faces : Tetrahedra.CheckedFaces partition) (proper : box.Proper)
    (split : SegmentSplit partition first last domain)
    (start : box.Contains first) (finish : box.Contains last) (within : 0 ≤ domain.lower ∧ domain.upper ≤ 1)
    (left : Tetrahedra.Location partition (Box.segmentPoint first last domain.lower))
    (right : Tetrahedra.Location partition (Box.segmentPoint first last domain.upper))
    {regularity : Box} (secants : SecantRanges equation regularity) (axis : Fin 3)
    (covered : ∀ occurrence : Fin split.clocks.intervals.length,
      (partition.leaves.get (divNat (split.pieces.get occurrence).cell)).Refines regularity)
    (ordered : first axis ≤ last axis) (same : ∀ other, other ≠ axis → first other = last other) :
    domain.width * ((last axis - first axis) * (secants axis).range.lower) ≤
      volume.affineValue right - volume.affineValue left := by
  let bounds : Interval.Bounds := ⟨domain.lower, domain.upper, domain.valid⟩
  let locate (time : Rational) (inside : bounds.Contains time) :=
    Tetrahedra.locate partition proper (Box.segmentPoint first last time)
      (box.segmentPoint_contains start finish (within.1.trans inside.1) (inside.2.trans within.2))
  let observation := fun time inside => volume.affineValue (locate time inside)
  let rate := (last axis - first axis) * (secants axis).range.lower
  have paid (interval : ClockCell) (member : interval ∈ split.clocks.intervals)
      (lower : bounds.Contains interval.lower) (upper : bounds.Contains interval.upper) :
      (interval.upper - interval.lower) * rate ≤
        observation interval.upper upper - observation interval.lower lower := by
    obtain ⟨index, inList, original⟩ := getElem_of_mem member
    let occurrence : Fin split.clocks.intervals.length := ⟨index, inList⟩
    change split.clocks.intervals.get occurrence = interval at original
    cases original
    let stored := split.clocks.intervals.get occurrence
    let piece := split.pieces.get occurrence
    let startLocation := piece.locate proper stored.lower (Basic.le_refl _) stored.ordered.le
    let finishLocation := piece.locate proper stored.upper stored.ordered.le (Basic.le_refl _)
    let leaf := divNat piece.cell
    let index := modNat piece.cell
    let readings := ((volume.get leaf).get index).readings
    let readAt (time : Rational) := Box.segmentPoint first last time
    have scalar (other : Fin 3) (different : other ≠ axis) :
        readAt stored.lower other = readAt stored.upper other := by
      unfold readAt Box.segmentPoint
      rw [same other different, sub_self, zero_mul, zero_mul]
    have edgeRead (vertex : Fin 4) : readings.value vertex =
        spatialEval equation ((partition.leaves.get leaf).tetrahedronVertices startLocation.val.index vertex) := by
      rw [startLocation.property]
      exact readings.value_eq vertex
    have sameIndex : finishLocation.val.index = startLocation.val.index :=
      finishLocation.property.trans startLocation.property.symm
    obtain ⟨factor, factorIn, exactGap⟩ := startLocation.val.affine_axisFactor secants
      (partition.leaf_proper proper (List.getElem_mem leaf.isLt)) (covered occurrence) finishLocation.val
      sameIndex axis scalar readings.value edgeRead
    have firstEq := volume.affineValue_agrees faces proper (locate stored.lower lower)
      (piece.location proper stored.lower (Basic.le_refl _) stored.ordered.le)
    have lastEq := volume.affineValue_agrees faces proper (locate stored.upper upper)
      (piece.location proper stored.upper stored.ordered.le (Basic.le_refl _))
    change _ ≤ volume.affineValue (locate stored.upper upper) - volume.affineValue (locate stored.lower lower)
    rw [firstEq, lastEq, volume.pieceAffineValue piece proper, volume.pieceAffineValue piece proper]
    change _ ≤ finishLocation.val.barycentric.affine readings.value -
      startLocation.val.barycentric.affine readings.value
    rw [exactGap]
    have step : readAt stored.upper axis - readAt stored.lower axis =
        (stored.upper - stored.lower) * (last axis - first axis) := by
      unfold readAt Box.segmentPoint
      ring1
    rw [step, ← mul_assoc]
    exact Arithmetic.mul_le_mul_of_nonneg_left_direct factorIn.1
      (Arithmetic.mul_nonneg_direct (Arithmetic.sub_nonneg_direct stored.ordered.le)
        (Arithmetic.sub_nonneg_direct ordered))
  let firstInside : bounds.Contains domain.lower := ⟨Basic.le_refl _, domain.valid⟩
  let lastInside : bounds.Contains domain.upper := ⟨domain.valid, Basic.le_refl _⟩
  have traveled := split.clocks.walk.observation_sub_ge observation rate paid firstInside lastInside
  rw [volume.affineValue_agrees faces proper left (locate domain.lower firstInside),
    volume.affineValue_agrees faces proper right (locate domain.upper lastInside)]
  exact traveled

/-- Two genuine sampled zeros on the same regularity line are close at the inverse secant rate.

The original source is a zero of its own interpolant at the first
clock. The next interpolant starts at that same physical point and
vanishes at the last clock. Its actual crossed leaves and the common
positive secant floor control the difference in the original coordinate.
-/
public theorem axis_zero_distance_le {other : box.Partition}
    (volume : SectionVolume equation partition) (next : SectionVolume equation other)
    (faces : Tetrahedra.CheckedFaces other) (proper : box.Proper)
    (split : SegmentSplit other first last domain)
    (start : box.Contains first) (finish : box.Contains last) (within : 0 ≤ domain.lower ∧ domain.upper ≤ 1)
    (source : Tetrahedra.Location partition (Box.segmentPoint first last domain.lower))
    (left : Tetrahedra.Location other (Box.segmentPoint first last domain.lower))
    (right : Tetrahedra.Location other (Box.segmentPoint first last domain.upper))
    {regularity : Box} (secants : SecantRanges equation regularity) (axis : Fin 3)
    (covered : ∀ occurrence : Fin split.clocks.intervals.length,
      (other.leaves.get (divNat (split.pieces.get occurrence).cell)).Refines regularity)
    (ordered : first axis ≤ last axis) (same : ∀ other, other ≠ axis → first other = last other)
    (positive : 0 < (secants axis).range.lower)
    (sourceZero : volume.affineValue source = 0) (targetZero : next.affineValue right = 0) :
    Box.segmentPoint first last domain.upper axis - Box.segmentPoint first last domain.lower axis ≤
      (FaceValueRange.remainderBound equation (partition.leaves.get source.1) +
        FaceValueRange.remainderBound equation (other.leaves.get left.1)) / (secants axis).range.lower := by
  have position : (Box.segmentPoint first last domain.upper axis - Box.segmentPoint first last domain.lower axis) *
      (secants axis).range.lower = domain.width * ((last axis - first axis) * (secants axis).range.lower) := by
    change ((first axis + (last axis - first axis) * domain.upper) -
      (first axis + (last axis - first axis) * domain.lower)) * (secants axis).range.lower =
      (domain.upper - domain.lower) * ((last axis - first axis) * (secants axis).range.lower)
    ring1
  have grown := next.segment_affine_axis_ge faces proper split start finish within left right
    secants axis covered ordered same
  have error := volume.abs_affineValue_sub_affineValue_le next source left
  rw [sourceZero] at error
  rw [targetZero] at grown
  apply (Field.le_div_iff_pos positive).mpr
  rw [position]
  exact grown.trans ((Basic.le_max_left _ _).trans error)

end Purelib.Geometry.Surfaces.Implicit.SectionVolume
