module

public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.Interpolant
public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.Segment
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Inspection.Clearance
import Purelib.Tactic.Ring

/-! # The affine near-zero collar retains the original admitted fibers -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionVolume

open Purelib.Algebra.FiniteSum.Fin (sumFin_congr)
open Purelib.Data.Rat
open Bounds.Abs (abs_mul_direct abs_of_nonnegative abs_sub_comm_direct)
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Box.Partition
open Purelib.Polynomial.Multivariate (Sparse)

variable {box : Box} {partition : box.Partition} {equation : Sparse Rational 3}
  {point first last : Fin 3 → Rational}

/-- Below the affine clearance, use the same spatial location to select its original admitted fiber. -/
@[expose] public def affineFiber (volume : SectionVolume equation partition)
    (ready : ∀ leaf, volume.LeafResolved leaf) (clearance : volume.Clearance)
    (location : Tetrahedra.Location partition point)
    (small : Fraction.abs (volume.affineValue location) < clearance.margin) :
    FiberLocation volume point :=
  let inspection := (volume.get location.1).get location.2.index
  ⟨location.1, location.2, inspection.locateAffineNear (ready location.1 location.2.index)
    location.2.barycentric (small.trans_le (clearance.le_cell location.1 location.2.index))⟩

namespace FiberLocation

variable {volume : SectionVolume equation partition}

/-- The exact increase of the target leaf's affine equation along its admitted fiber. -/
public def affineSlope (located : FiberLocation volume point) : Rational :=
  let barycentric := located.tetrahedron.barycentric
  let fiber := barycentric.fiber located.readings.label located.mixed
  fiber.last.affine located.readings.value - fiber.first.affine located.readings.value

/-- Moving to the exact linear zero along the retained fiber costs the affine residual over its positive slope.

The actual span on the requested coordinate is bounded by the width of
the same original tetrahedron's enclosing leaf box.
-/
public theorem abs_projectedCoordinate_sub_le (located : FiberLocation volume point) (residual : Rational)
    (small : Fraction.abs (located.tetrahedron.barycentric.affine located.readings.value) ≤ residual)
    (axis : Fin 3) :
    Fraction.abs (located.projectedCoordinate axis - point axis) ≤
      (residual / located.affineSlope) * ((partition.leaves.get located.leaf).axis axis).width := by
  let leaf := partition.leaves.get located.leaf
  let start := located.tetrahedron.barycentric
  let fiber := start.fiber located.readings.label located.mixed
  let values := located.readings.value
  let clock := start.mass located.readings.label true
  let zero := fiber.affineZero values
  let coordinate := leaf.tetrahedronCoordinate located.tetrahedron.index axis
  have read (position : Space.Tetrahedron.Barycentric) :
      position.affine values = position.affine (fun vertex =>
        spatialEval equation (leaf.tetrahedronVertices located.tetrahedron.index vertex)) :=
    sumFin_congr (fun vertex =>
      congrArg (fun value => position.weight vertex * value) (located.readings.value_eq vertex))
  have negative : fiber.first.affine values < 0 :=
    (read fiber.first).symm ▸ located.admitted.faceSigns.affine_negative fiber
  have positive : 0 < fiber.last.affine values :=
    (read fiber.last).symm ▸ located.admitted.faceSigns.affine_positive_last fiber
  have slope : 0 < located.affineSlope :=
    Arithmetic.sub_pos_direct (negative.trans positive)
  have clockRead (observation : Fin 4 → Rational) :
      start.affine observation =
        (1 - clock) * fiber.first.affine observation + clock * fiber.last.affine observation := by
    let within := located.mixed.clock_lt_one.le
    let readPoint := fiber.atTime clock located.mixed.2.le within
    calc
      _ = readPoint.affine observation := sumFin_congr (fun vertex =>
        congrArg (fun weight => weight * observation vertex)
          (start.fiber_atTime_weight located.readings.label located.mixed vertex).symm)
      _ = _ := fiber.atTime_affine clock located.mixed.2.le within observation
  have atZero := located.admitted.faceSigns.linearPointFromReadings_eq_atTime start located.mixed
    values located.readings.value_eq negative positive
  have zeroRead := fiber.affineZero_eval values negative positive
  dsimp only at zeroRead
  rw [fiber.atTime_affine] at zeroRead
  have exactResidual : start.affine values = (clock - zero) * located.affineSlope := by
    rw [clockRead values]
    change _ = (clock - zero) * (fiber.last.affine values - fiber.first.affine values)
    calc
      _ = (1 - clock) * fiber.first.affine values + clock * fiber.last.affine values -
          ((1 - zero) * fiber.first.affine values + zero * fiber.last.affine values) := by
        rw [zeroRead]
        ring1
      _ = _ := by ring1
  have clockGap : Fraction.abs (zero - clock) ≤ residual / located.affineSlope := by
    rw [abs_sub_comm_direct]
    apply (Field.le_div_iff_pos slope).mpr
    rw [← abs_of_nonnegative slope.le, ← abs_mul_direct, ← exactResidual]
    exact small
  have span := (leaf.axis axis).abs_sub_le_width
    (leaf.tetrahedron_contains located.tetrahedron.index fiber.last axis)
    (leaf.tetrahedron_contains located.tetrahedron.index fiber.first axis)
  have site : point axis = start.affine coordinate := (located.tetrahedron.readback_coordinate axis).symm
  have difference : located.projectedCoordinate axis - point axis =
      (zero - clock) * (fiber.last.affine coordinate - fiber.first.affine coordinate) := by
    change located.linearPoint.val.affine coordinate - point axis = _
    rw [located.linearPoint_eq, atZero, fiber.atTime_affine, site, clockRead coordinate]
    ring1
  rw [difference, abs_mul_direct]
  exact Arithmetic.mul_le_mul_direct clockGap span (Arithmetic.abs_nonneg_direct _)
    ((Arithmetic.abs_nonneg_direct _).trans clockGap)

end FiberLocation

/-- At an original affine zero, the other retained reading is bounded by the two actual residual allowances. -/
private theorem abs_affineValue_of_other_zero {other : box.Partition} (volume : SectionVolume equation partition)
    (next : SectionVolume equation other) (source : Tetrahedra.Location partition point)
    (target : Tetrahedra.Location other point) (zero : volume.affineValue source = 0) :
    Fraction.abs (next.affineValue target) ≤
      FaceValueRange.remainderBound equation (partition.leaves.get source.1) +
        FaceValueRange.remainderBound equation (other.leaves.get target.1) := by
  have bound := volume.abs_affineValue_sub_affineValue_le next source target
  have noOffset : next.affineValue target - 0 = next.affineValue target := by ring1
  rwa [abs_sub_comm_direct, zero, noOffset] at bound

/-- Carry an actual zero of one sampled section to the other mesh's admitted fiber at the same spatial point.

The exact local allowance uses the two original leaf boxes. A
verified clearance pays the target fiber's mixed signs.
-/
public def affineFiberFromZero {other : box.Partition} (volume : SectionVolume equation partition)
    (next : SectionVolume equation other) (ready : ∀ leaf, next.LeafResolved leaf) (clearance : next.Clearance)
    (source : Tetrahedra.Location partition point) (target : Tetrahedra.Location other point)
    (zero : volume.affineValue source = 0)
    (paid : FaceValueRange.remainderBound equation (partition.leaves.get source.1) +
      FaceValueRange.remainderBound equation (other.leaves.get target.1) < clearance.margin) :
    FiberLocation next point :=
  next.affineFiber ready clearance target
    ((volume.abs_affineValue_of_other_zero next source target zero).trans_lt paid)

/-- The actual projection of that original zero to the independently sampled mesh has a paid spatial bound.

The original leafwise allowances bound the target residual. The target
fiber's exact positive affine slope and its own leaf's spatial width
convert it to displacement in the requested coordinate.
-/
public theorem abs_affineFiberFromZero_sub_le {other : box.Partition} (volume : SectionVolume equation partition)
    (next : SectionVolume equation other) (ready : ∀ leaf, next.LeafResolved leaf) (clearance : next.Clearance)
    (source : Tetrahedra.Location partition point) (target : Tetrahedra.Location other point)
    (zero : volume.affineValue source = 0) (axis : Fin 3) :
    let allowance := FaceValueRange.remainderBound equation (partition.leaves.get source.1) +
      FaceValueRange.remainderBound equation (other.leaves.get target.1)
    ∀ paid : allowance < clearance.margin,
      let found := volume.affineFiberFromZero next ready clearance source target zero paid
      Fraction.abs (found.projectedCoordinate axis - point axis) ≤
        (allowance / found.affineSlope) * ((other.leaves.get target.1).axis axis).width := by
  dsimp only
  intro paid
  apply FiberLocation.abs_projectedCoordinate_sub_le
  exact volume.abs_affineValue_of_other_zero next source target zero

/-- A short rational segment starting on the original linear section stays in the computed affine collar.

The common coordinate gap pays the global affine rate. The retained
tetrahedron at any intermediate point may be selected independently of
its positions in the other cells.
-/
public theorem segment_affineCover (volume : SectionVolume equation partition)
    (faces : Tetrahedra.CheckedFaces partition) (proper : box.Proper)
    (start : box.Contains first) (finish : box.Contains last)
    (source : Tetrahedra.Location partition first) (zero : volume.affineValue source = 0)
    (gap : Rational) (gapNonneg : 0 ≤ gap) (close : ∀ axis, Fraction.abs (last axis - first axis) ≤ gap)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1)
    (location : Tetrahedra.Location partition (Box.segmentPoint first last time)) :
    Fraction.abs (volume.affineValue location) ≤ volume.affineGapRate * gap := by
  have same (axis : Fin 3) : first axis = Box.segmentPoint first last 0 axis := by
    change first axis = first axis + (last axis - first axis) * 0
    ring1
  let startLocation := source.ofEqualCoordinates same
  have startEq : volume.affineValue startLocation = volume.affineValue source := rfl
  by_cases strict : 0 < time
  ·
    let domain : Interval := ⟨0, time, lower⟩
    let split := partition.splitSegment proper first last start finish domain strict ⟨Basic.le_refl _, upper⟩
    have distance := volume.segment_affineDistance faces proper split start finish ⟨Basic.le_refl _, upper⟩
      startLocation location gap gapNonneg close
    have subtractZero (value : Rational) : value - 0 = value := by ring1
    rw [startEq, zero, Bounds.Abs.abs_sub_comm_direct, subtractZero] at distance
    have width : domain.width = time := subtractZero time
    rw [width] at distance
    exact distance.trans ((Arithmetic.mul_le_mul_of_nonneg_right_direct upper
      (Arithmetic.mul_nonneg_direct volume.affineGapRate_nonneg gapNonneg)).trans_eq (one_mul _))
  · have equal : time = 0 := Basic.le_antisymm _ _ (Arithmetic.le_of_not_gt_direct strict) lower
    cases equal
    rw [volume.affineValue_agrees faces proper location startLocation, startEq, zero,
      show Fraction.abs (0 : Rational) = 0 by decide +kernel]
    exact Arithmetic.mul_nonneg_direct volume.affineGapRate_nonneg gapNonneg

end Purelib.Geometry.Surfaces.Implicit.SectionVolume
