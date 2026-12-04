module

public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.Interpolant.SegmentZero.Monotone
public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.TriangleProjectionPlane
import Purelib.Data.Fin
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Geometry.Space.Tetrahedron.Fiber.Edge
import Purelib.Tactic.Ring

/-! # Transport along an original tetrahedral fiber through a finer sampled section -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionVolume

open Purelib.Data.Fin (divNat modNat)
open Purelib.Data.Rat
open Fraction (Rational mul_left_cancel_of_nonzero)
open Fraction.Order
open Purelib.Geometry.Rectangle.Partition.PreparedAxisPartitions renaming Interval → ClockCell
open Purelib.Geometry.Space
open Purelib.Geometry.Space.Box.Partition
open Purelib.Geometry.Space.Tetrahedron (Barycentric)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open TetrahedronInspection (MixedAttempt VertexReadings)

variable {box : Box} {partition : box.Partition} {equation : Sparse Rational 3}
  {first last : Fin 3 → Rational} {interval : ClockCell} {domain : Interval}

/-- The original vertex of a staircase edge has its vertex weights in that same tetrahedron. -/
private def staircaseLocation (child : Box) (index : Fin 6) (slot : Fin 4) :
    child.TetrahedronLocation (fun axis => child.tetrahedronCoordinate index axis slot) :=
  ⟨index, Barycentric.vertex slot,
    (Barycentric.vertex_position slot (child.tetrahedronVertices index)).trans
      (child.tetrahedronVertices_eq index slot)⟩

/-- The exact affine gradient component lies in the enclosing original polynomial axis secants.

The existing sampled affine plane uses the two actual vertex values on
the finer tetrahedron's staircase edge in this axis. Its displacement
is the positive width of that leaf and all other coordinates agree.
-/
public theorem affineExtensionPlane_axis_contains (volume : SectionVolume equation partition)
    (proper : box.Proper) (leaf : Fin partition.leaves.length) (index : Fin 6) {regularity : Box}
    (secants : SecantRanges equation regularity) (enclosed : (partition.leaves.get leaf).Refines regularity)
    (axis : Fin 3) :
    (secants axis).range.Contains (spatialCoordinate (volume.affineExtensionPlane leaf index).normal axis) := by
  let child := partition.leaves.get leaf
  let edge := Box.tetrahedronAxisEdge index axis
  let lo := fun other => child.tetrahedronCoordinate index other edge.1
  let hi := fun other => child.tetrahedronCoordinate index other edge.2
  let width := (child.axis axis).width
  let basis : Fin 3 → Rational := fun other => if other = axis then 1 else 0
  have gap (other : Fin 3) : hi other - lo other = if other = axis then width else 0 :=
    child.tetrahedronAxisEdge_gap index axis other
  have motion (other : Fin 3) : hi other = lo other + width * basis other := by
    calc
      hi other = lo other + (hi other - lo other) := by ring1
      _ = _ := by
        rw [gap other]
        unfold basis
        by_cases same : other = axis
        · rw [ite_eq_left same, ite_eq_left same, mul_one]
        · rw [ite_eq_right same, ite_eq_right same, mul_zero]
  have fixed (other : Fin 3) (different : other ≠ axis) : lo other = hi other := by
    have moved := motion other
    unfold basis at moved
    rw [ite_eq_right different, mul_zero, add_zero] at moved
    exact moved.symm
  obtain ⟨factor, bounded, exactFactor⟩ := secants.axisFactor axis
    (enclosed.contains (fun other => child.tetrahedronCoordinate_contains index other edge.1))
    (enclosed.contains (fun other => child.tetrahedronCoordinate_contains index other edge.2)) fixed
  rw [gap axis, ite_eq_left rfl] at exactFactor
  let readings := ((volume.get leaf).get index).readings
  have read (slot : Fin 4) : volume.affineValue ⟨leaf, staircaseLocation child index slot⟩ =
      equation.eval (fun other => child.tetrahedronCoordinate index other slot) := by
    change (Barycentric.vertex slot).affine readings.value = _
    rw [Barycentric.vertex_affine, readings.value_eq, child.tetrahedronVertices_eq]
    exact spatialEval_coordinates equation (fun other => child.tetrahedronCoordinate index other slot)
  have linear := volume.affineValue_direction proper leaf (staircaseLocation child index edge.1)
    (staircaseLocation child index edge.2) rfl basis width motion
  rw [read edge.1, read edge.2, exactFactor] at linear
  have nonzero : width ≠ 0 :=
    (Arithmetic.sub_pos_direct ((partition.leaf_proper proper (List.getElem_mem leaf.isLt)) axis)).ne'
  have same := mul_left_cancel_of_nonzero nonzero linear
  have coordinate (normal : Vector3 Rational) : normal.dot ⟨basis 0, basis 1, basis 2⟩ =
      spatialCoordinate normal axis := by
    rcases (by decide +kernel : ∀ selected : Fin 3, selected = 0 ∨ selected = 1 ∨ selected = 2) axis with h | h | h
    · subst axis
      change normal.t * 1 + normal.r * 0 + normal.s * 0 = normal.t
      ring1
    · subst axis
      change normal.t * 0 + normal.r * 1 + normal.s * 0 = normal.r
      ring1
    · subst axis
      change normal.t * 0 + normal.r * 0 + normal.s * 1 = normal.s
      ring1
  exact (same.trans ((volume.affineExtensionPlane_slope leaf index basis).symm.trans (coordinate _))) ▸ bounded

/-- Each retained piece's clock slope is the exact affine slope along the whole directed segment. -/
public theorem pieceClockSlope_direction (volume : SectionVolume equation partition)
    (piece : SegmentPiece partition first last interval) (proper : box.Proper) :
    volume.pieceClockSlope piece proper = volume.affineDirectionalSlope (divNat piece.cell) (modNat piece.cell)
      (fun axis => last axis - first axis) := by
  let start := piece.location proper interval.lower (Basic.le_refl _) interval.ordered.le
  let finish := piece.location proper interval.upper interval.ordered.le (Basic.le_refl _)
  let width := interval.upper - interval.lower
  let direction := fun axis => last axis - first axis
  have moved (axis : Fin 3) : Box.segmentPoint first last interval.upper axis =
      Box.segmentPoint first last interval.lower axis + width * direction axis := by
    unfold Box.segmentPoint width direction
    ring1
  have slope := volume.affineValue_direction proper (divNat piece.cell) start.2 finish.2 rfl direction width moved
  change volume.affineValue finish - volume.affineValue start =
    width * volume.affineDirectionalSlope (divNat piece.cell) (modNat piece.cell) direction at slope
  rw [volume.pieceClockSlope_read piece proper]
  change (volume.affineValue finish - volume.affineValue start) / width = _
  let rate := volume.affineDirectionalSlope (divNat piece.cell) (modNat piece.cell) direction
  rw [slope, Fraction.Field.div_eq_mul_inv_direct]
  change (width * rate) * width⁻¹ = rate
  rw [show (width * rate) * width⁻¹ = rate * (width * width⁻¹) by ring1,
    Fraction.Field.mul_inv_cancel width (Arithmetic.sub_pos_direct interval.ordered).ne', mul_one]

namespace SegmentSlopes

variable {volume : SectionVolume equation partition} {split : SegmentSplit partition first last domain}
  {proper : box.Proper} {original : Box} {originalIndex : Fin 6}
  {readings : VertexReadings equation original originalIndex}

/-- The finer affine interpolant inherits the original directional floor along a covered fiber.

Every checked segment piece retains its actual finer tetrahedron. Its
three original secants belong to the coarse ranges whenever the finer
leaf lies in the original regularity box. The old directional enclosure
then bounds the cached finer slope on that same piece.
-/
public theorem get_ge_of_fiber (saved : SegmentSlopes volume split proper)
    (attempt : MixedAttempt readings) (fiber : Tetrahedron.Fiber readings.label)
    (firstRead : ∀ axis, first axis = fiber.first.affine (original.tetrahedronCoordinate originalIndex axis))
    (lastRead : ∀ axis, last axis = fiber.last.affine (original.tetrahedronCoordinate originalIndex axis))
    (occurrence : Fin split.clocks.intervals.length)
    (enclosed : (partition.leaves.get (divNat (split.pieces.get occurrence).cell)).Refines original) :
    attempt.slope.lower ≤ saved.get occurrence := by
  let piece := split.pieces.get occurrence
  let leaf := divNat piece.cell
  let index := modNat piece.cell
  let plane := volume.affineExtensionPlane leaf index
  let direction := fun axis => last axis - first axis
  let vertices := original.tetrahedronVertices originalIndex
  let factors := spatialCoordinate plane.normal
  have enclosedFactors (axis : Fin 3) : (attempt.secants axis).range.Contains (factors axis) :=
    volume.affineExtensionPlane_axis_contains proper leaf index attempt.secants enclosed axis
  have paired := attempt.pairing_contains fiber factors enclosedFactors
  have component (axis : Fin 3) : direction axis = fiberDisplacement fiber vertices axis :=
    (congrArg₂ (· - ·) (lastRead axis) (firstRead axis)).trans
      (fiberDisplacement_original original originalIndex fiber axis).symm
  have slope : volume.affineDirectionalSlope leaf index direction =
      SecantRanges.coordinatePairing (fiberDisplacement fiber vertices) factors := by
    rw [← volume.affineExtensionPlane_slope leaf index direction, component 0, component 1, component 2]
    let delta := fiberDisplacement fiber vertices
    change plane.normal.t * delta 0 + plane.normal.r * delta 1 + plane.normal.s * delta 2 =
      delta 0 * plane.normal.t + delta 1 * plane.normal.r + delta 2 * plane.normal.s
    ring1
  rw [saved.get_eq_pieceClockSlope occurrence, volume.pieceClockSlope_direction]
  exact paired.1.trans_eq slope.symm

end SegmentSlopes

/-- An external coordinate presentation of an original barycentric point reads the same polynomial. -/
private theorem endpointEquation {original : Box} {originalIndex : Fin 6}
    (point : Barycentric) (query : Fin 3 → Rational)
    (read : ∀ axis, query axis = point.affine (original.tetrahedronCoordinate originalIndex axis)) :
    equation.eval query = spatialEval equation (point.position (original.tetrahedronVertices originalIndex)) := by
  rw [original.tetrahedron_position_eq]
  exact (equation.eval_congr _ _ read).trans
    (spatialEval_coordinates equation
      (fun axis => point.affine (original.tetrahedronCoordinate originalIndex axis))).symm

/-- Transfer an original tetrahedral fiber to its unique exact root of the finer sampled section.

The strictly positive original directional floor controls the same
clock in every crossed finer cell. Each endpoint pays its own finer
interpolation error using the retained sign margin on its original
complementary face. The resulting exact root and positive slope bank
retain their actual finite split and original cells.
-/
public def refineFiber (volume : SectionVolume equation partition)
    (proper : box.Proper) (faces : Tetrahedra.CheckedFaces partition) {original : Box} {originalIndex : Fin 6}
    {readings : VertexReadings equation original originalIndex} (attempt : MixedAttempt readings)
    (fiber : Tetrahedron.Fiber readings.label) (direct : 0 < attempt.slope.lower)
    (firstRead : ∀ axis, first axis = fiber.first.affine (original.tetrahedronCoordinate originalIndex axis))
    (lastRead : ∀ axis, last axis = fiber.last.affine (original.tetrahedronCoordinate originalIndex axis))
    (split : SegmentSplit partition first last (⟨0, 1, by decide +kernel⟩ : Interval))
    (covered : ∀ occurrence : Fin split.clocks.intervals.length,
      (partition.leaves.get (divNat (split.pieces.get occurrence).cell)).Refines original)
    (start : Tetrahedra.Location partition (Box.segmentPoint first last 0))
    (finish : Tetrahedra.Location partition (Box.segmentPoint first last 1))
    (lowerError : FaceValueRange.remainderBound equation (partition.leaves.get start.1) <
      -attempt.firstRange.range.upper)
    (upperError : FaceValueRange.remainderBound equation (partition.leaves.get finish.1) <
      attempt.lastRange.range.lower) :
    { slopes : SegmentSlopes volume split proper // ∀ occurrence, 0 < slopes.get occurrence } ×
      SegmentZero volume split proper := by
  let slopes := SegmentSlopes.build volume split proper
  have positive (occurrence : Fin split.clocks.intervals.length) : 0 < slopes.get occurrence :=
    direct.trans_le (slopes.get_ge_of_fiber attempt fiber firstRead lastRead occurrence (covered occurrence))
  have startRead (axis : Fin 3) : Box.segmentPoint first last 0 axis =
      fiber.first.affine (original.tetrahedronCoordinate originalIndex axis) := by
    have read : Box.segmentPoint first last 0 axis = first axis := by unfold Box.segmentPoint; ring1
    exact read.trans (firstRead axis)
  have finishRead (axis : Fin 3) : Box.segmentPoint first last 1 axis =
      fiber.last.affine (original.tetrahedronCoordinate originalIndex axis) := by
    have read : Box.segmentPoint first last 1 axis = last axis := by unfold Box.segmentPoint; ring1
    exact read.trans (lastRead axis)
  let before := equation.eval (Box.segmentPoint first last 0)
  let after := equation.eval (Box.segmentPoint first last 1)
  have beforeRange : before ≤ attempt.firstRange.range.upper :=
    (endpointEquation fiber.first _ startRead).trans_le
      (attempt.firstRange.contains fiber.first (fun slot off => fiber.first_off slot (complementaryLabel off))).2
  have afterRange : attempt.lastRange.range.lower ≤ after :=
    (attempt.lastRange.contains fiber.last (fun slot off => fiber.last_off slot (complementaryLabel off))).1.trans_eq
      (endpointEquation fiber.last _ finishRead).symm
  have startPaid := volume.abs_affineValue_sub_equation_le start
  have finishPaid := volume.abs_affineValue_sub_equation_le finish
  have negative : volume.affineValue start < 0 := by
    have residual := (Basic.le_max_left _ _).trans startPaid
    calc
      volume.affineValue start = (volume.affineValue start - before) + before := by ring1
      _ ≤ FaceValueRange.remainderBound equation (partition.leaves.get start.1) + attempt.firstRange.range.upper :=
        Arithmetic.add_le_add_direct residual beforeRange
      _ < 0 := (Arithmetic.add_lt_add_right_direct lowerError attempt.firstRange.range.upper).trans_eq (by ring1)
  have positiveFinish : 0 < volume.affineValue finish := by
    rw [Bounds.Abs.abs_sub_comm_direct (volume.affineValue finish) after] at finishPaid
    have residual := (Basic.le_max_left _ _).trans finishPaid
    calc
      0 < attempt.lastRange.range.lower - FaceValueRange.remainderBound equation (partition.leaves.get finish.1) :=
        Arithmetic.sub_pos_direct upperError
      _ ≤ after - (after - volume.affineValue finish) := Arithmetic.sub_le_sub_direct afterRange residual
      _ = volume.affineValue finish := by ring1
  exact ⟨⟨slopes, positive⟩, volume.segmentZero split proper faces start finish negative positiveFinish⟩

namespace SegmentZero

variable {volume : SectionVolume equation partition} {proper : box.Proper}
  {split : SegmentSplit partition first last domain}
  {otherFirst otherLast : Fin 3 → Rational} {otherSplit : SegmentSplit partition otherFirst otherLast domain}

/-- Independently retained roots on the same oriented physical fiber agree on its exact sampled point.

Matching endpoints suffice even when the retained pieces and tetrahedron
presentations differ. A positive slope bank of the first split supplies
uniqueness on the same target section and clock domain.
-/
public theorem agrees_of_endpoints (source : SegmentZero volume split proper)
    (target : SegmentZero volume otherSplit proper)
    (slopes : SegmentSlopes volume split proper) (faces : Tetrahedra.CheckedFaces partition)
    (positive : ∀ occurrence, 0 < slopes.get occurrence)
    (firstRead : ∀ axis, otherFirst axis = first axis) (lastRead : ∀ axis, otherLast axis = last axis) :
    source.clock = target.clock ∧ ∀ axis, Box.segmentPoint first last source.clock axis =
      Box.segmentPoint otherFirst otherLast target.clock axis := by
  have aligned (clock : Rational) (axis : Fin 3) : Box.segmentPoint otherFirst otherLast clock axis =
      Box.segmentPoint first last clock axis := by
    unfold Box.segmentPoint
    rw [firstRead axis, lastRead axis]
  let presentation := target.location.ofEqualCoordinates (aligned target.clock)
  have zero : volume.affineValue presentation = 0 := target.zero
  have same := (source.unique slopes faces positive target.clock_in_domain presentation zero).symm
  exact ⟨same, fun axis => (congrArg (fun clock => Box.segmentPoint first last clock axis) same).trans
    (aligned target.clock axis).symm⟩

end SegmentZero

end Purelib.Geometry.Surfaces.Implicit.SectionVolume
