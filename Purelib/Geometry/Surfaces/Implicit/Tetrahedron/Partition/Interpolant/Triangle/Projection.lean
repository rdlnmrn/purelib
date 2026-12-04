module

public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.Interpolant.Triangle
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.Fin.Check
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Vector.Basic
import Purelib.Tactic.Ring

/-! # Direct line and triangle projection into one original sampled tetrahedron -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionVolume

open Purelib.Algebra.FiniteSum.Fin
open Purelib.Data.Fin (Check)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Field (div_mul_cancel_of_ne)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Box.Partition.Tetrahedra (TriangleLocation)
open Purelib.Geometry.Space.Tetrahedron (Barycentric)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)

variable {box : Box} {partition : box.Partition} {equation : Sparse Rational 3}

/-- The spatial point at a signed rational step along the supplied direction. -/
@[expose] public def pointOnLine (point direction : Fin 3 → Rational) (step : Rational) (axis : Fin 3) : Rational :=
  point axis + step * direction axis

/-- Pointwise equal spatial coordinates give the same signed weights of the original tetrahedron. -/
private theorem weights_congr (child : Box) (index : Fin 6) {first last : Fin 3 → Rational}
    (same : ∀ axis, first axis = last axis) (slot : Fin 4) :
    child.tetrahedronWeights index first slot = child.tetrahedronWeights index last slot := by
  rw [← child.tetrahedronWeightPlane_read index slot first, ← child.tetrahedronWeightPlane_read index slot last]
  exact congrArg (fun point : Vector3 Rational =>
    (child.tetrahedronWeightPlane index slot).normal.dot point +
      (child.tetrahedronWeightPlane index slot).constant) (Vector3.ext (same 0) (same 1) (same 2))

/-- Extend the original tetrahedron's sampled affine reading using signed weights at any point. -/
public def affineExtension (volume : SectionVolume equation partition)
    (leaf : Fin partition.leaves.length) (index : Fin 6) (point : Fin 3 → Rational) : Rational :=
  let child := partition.leaves.get leaf
  let readings := ((volume.get leaf).get index).readings.value
  let coordinates := vectorOfFn point
  sumFin (fun slot => child.tetrahedronWeights index coordinates.get slot * readings slot)

/-- The sampled affine extension uses the same four original signed weights and vertex values. -/
public theorem affineExtension_read (volume : SectionVolume equation partition)
    (leaf : Fin partition.leaves.length) (index : Fin 6) (point : Fin 3 → Rational) :
    volume.affineExtension leaf index point = sumFin (fun slot =>
      (partition.leaves.get leaf).tetrahedronWeights index point slot *
        ((volume.get leaf).get index).readings.value slot) := by
  unfold affineExtension
  exact sumFin_congr fun slot => congrArg (fun weight => weight * ((volume.get leaf).get index).readings.value slot)
    (weights_congr (partition.leaves.get leaf) index (vectorOfFn_apply point) slot)

/-- On the specified original tetrahedron the signed extension reads its original affine value. -/
public theorem affineExtension_eq_value (volume : SectionVolume equation partition) (proper : box.Proper)
    (leaf : Fin partition.leaves.length) {point : Fin 3 → Rational}
    (located : (partition.leaves.get leaf).TetrahedronLocation point) :
    volume.affineExtension leaf located.index point = volume.affineValue ⟨leaf, located⟩ := by
  let child := partition.leaves.get leaf
  let childProper := partition.leaf_proper proper (List.getElem_mem leaf.isLt)
  let readings := ((volume.get leaf).get located.index).readings.value
  rw [affineExtension_read]
  change (sumFin fun slot => child.tetrahedronWeights located.index point slot * readings slot) =
    sumFin fun slot => located.barycentric.weight slot * readings slot
  exact sumFin_congr fun slot =>
    congrArg (fun weight => weight * readings slot) (child.tetrahedronWeights_of_location childProper located slot)

/-- The extension changes along a line by the exact signed slope of the specified original tetrahedron. -/
public theorem affineExtension_direction (volume : SectionVolume equation partition)
    (leaf : Fin partition.leaves.length) (index : Fin 6) (point direction : Fin 3 → Rational) (step : Rational) :
    volume.affineExtension leaf index (pointOnLine point direction step) - volume.affineExtension leaf index point =
      step * volume.affineDirectionalSlope leaf index direction := by
  let child := partition.leaves.get leaf
  let readings := ((volume.get leaf).get index).readings.value
  have weightGap (slot : Fin 4) :
      child.tetrahedronWeights index (pointOnLine point direction step) slot -
        child.tetrahedronWeights index point slot =
      step * (child.tetrahedronWeightPlane index slot).normal.dot ⟨direction 0, direction 1, direction 2⟩ := by
    rw [← child.tetrahedronWeightPlane_read index slot (pointOnLine point direction step),
      ← child.tetrahedronWeightPlane_read index slot point]
    dsimp only [Vector3.dot, pointOnLine]
    ring1
  rw [affineDirectionalSlope_read]
  rw [affineExtension_read, affineExtension_read]
  rw [← sumFin_sub, ← sumFin_mul_left]
  apply sumFin_congr
  intro slot
  change _ = step * ((child.tetrahedronWeightPlane index slot).normal.dot
    ⟨direction 0, direction 1, direction 2⟩ * readings slot)
  calc
    _ = (child.tetrahedronWeights index (pointOnLine point direction step) slot -
        child.tetrahedronWeights index point slot) * readings slot := by ring1
    _ = _ := by rw [weightGap]; ring1

/-- The exact zero step of the affine extension along the supplied line. -/
public abbrev AffineProjectionStep (volume : SectionVolume equation partition)
    (leaf : Fin partition.leaves.length) (index : Fin 6) (point direction : Fin 3 → Rational) :=
  { step : Rational // volume.affineDirectionalSlope leaf index direction ≠ 0 ∧
    step = -(volume.affineExtension leaf index point) / volume.affineDirectionalSlope leaf index direction }

set_option genInjectivity false in
/-- The result of projecting along one line into the specified original sampled tetrahedron.

The unsuccessful cases retain the actual obstruction in the chosen
tetrahedron. A successful result retains its exact sampled affine zero.
-/
public inductive AffineProjection (volume : SectionVolume equation partition)
    (leaf : Fin partition.leaves.length) (index : Fin 6) (point direction : Fin 3 → Rational) where
  /-- The slope is zero. The extension value records whether the line has constant zero reading. -/
  | parallel (value : { value : Rational // value = volume.affineExtension leaf index point })
      (slopeZero : volume.affineDirectionalSlope leaf index direction = 0)
  /-- The affine zero step leaves the original tetrahedron through the displayed negative signed weight. -/
  | outside (step : AffineProjectionStep volume leaf index point direction) (slot : Fin 4)
      (failed : { weight : Rational // weight = (partition.leaves.get leaf).tetrahedronWeights
        index (pointOnLine point direction step.val) slot }) (negative : failed.val < 0)
  /-- The computed step is a checked zero in the specified original tetrahedron. -/
  | projected (step : AffineProjectionStep volume leaf index point direction)
      (target : (partition.leaves.get leaf).TetrahedronLocation (pointOnLine point direction step.val))
      (owner : target.index = index) (zero : volume.affineValue ⟨leaf, target⟩ = 0)

/-- Barycentric spatial readback depends on its weight function. -/
private theorem position_congr (first last : Barycentric) (vertices : Fin 4 → Vector3 Rational)
    (same : ∀ slot, first.weight slot = last.weight slot) :
    first.position vertices = last.position vertices := by
  have affine (values : Fin 4 → Rational) : first.affine values = last.affine values :=
    sumFin_congr fun slot => congrArg (fun value => value * values slot) (same slot)
  unfold Barycentric.position
  exact Vector3.ext (affine fun slot => (vertices slot).t) (affine fun slot => (vertices slot).r)
    (affine fun slot => (vertices slot).s)

/-- Return the original tetrahedron location with the already tested signed weights. -/
private def locateWithWeights (child : Box) (proper : child.Proper) (index : Fin 6) (point : Fin 3 → Rational)
    (weights : Fin 4 → Rational) (original : ∀ slot, weights slot = child.tetrahedronWeights index point slot)
    (checked : ∀ slot, 0 ≤ weights slot) : child.TetrahedronLocation point := by
  let candidate := child.locateTetrahedronAt proper index point
    (fun slot => (original slot) ▸ checked slot)
  have same (slot : Fin 4) : weights slot = candidate.val.barycentric.weight slot :=
    (original slot).trans ((congrArg (fun owner => child.tetrahedronWeights owner point slot)
      candidate.property.symm).trans (child.tetrahedronWeights_of_location proper candidate.val slot))
  let stored : Barycentric := ⟨weights, checked, (sumFin_congr same).trans candidate.val.barycentric.total⟩
  refine ⟨index, stored, (position_congr stored candidate.val.barycentric _ same).trans ?_⟩
  exact (congrArg (fun owner => candidate.val.barycentric.position (child.tetrahedronVertices owner))
    candidate.property.symm).trans candidate.val.readback

/-- The result reuses the specified original index. -/
private theorem locateWithWeights_index (child : Box) (proper : child.Proper) (index : Fin 6)
    (point : Fin 3 → Rational) (weights : Fin 4 → Rational)
    (original : ∀ slot, weights slot = child.tetrahedronWeights index point slot) (checked : ∀ slot, 0 ≤ weights slot) :
    (locateWithWeights child proper index point weights original checked).index = index := rfl

/-- Project one point with retained original affine value and directional slope.

Membership uses the unchanged original tetrahedron and its four signed
weights. Both supplied readings are tied to the original sampled extension.
-/
public def projectAffineLineWithReadings (volume : SectionVolume equation partition) (proper : box.Proper)
    (leaf : Fin partition.leaves.length) (index : Fin 6) (point direction : Fin 3 → Rational)
    (slope : {value : Rational // value = volume.affineDirectionalSlope leaf index direction})
    (value : {sampled : Rational // sampled = volume.affineExtension leaf index point}) :
    AffineProjection volume leaf index point direction := by
  let sampled := value.val
  if parallel : slope.val = 0 then
    exact .parallel ⟨sampled, value.property⟩ (slope.property.symm.trans parallel)
  else
    let proposed := -sampled / slope.val
    have transverse : volume.affineDirectionalSlope leaf index direction ≠ 0 :=
      fun zero => parallel (slope.property.trans zero)
    let step : AffineProjectionStep volume leaf index point direction :=
      ⟨proposed, transverse, (congrArg (fun denominator => -sampled / denominator) slope.property).trans
        (congrArg (fun reading => -reading / volume.affineDirectionalSlope leaf index direction) value.property)⟩
    let desired := pointOnLine point direction proposed
    let coordinates := vectorOfFn desired
    let child := partition.leaves.get leaf
    let read := child.tetrahedronWeights index coordinates.get
    let weights := vectorOfFn read
    have original (slot : Fin 4) : weights.get slot = child.tetrahedronWeights index desired slot :=
      (vectorOfFn_apply read slot).trans (weights_congr child index (vectorOfFn_apply desired) slot)
    match Check.check (fun slot => 0 ≤ weights.get slot) with
    | .invalid slot failed =>
      exact .outside step slot ⟨weights.get slot, original slot⟩ (Arithmetic.lt_of_not_ge_direct failed)
    | .valid checked =>
      let childProper := partition.leaf_proper proper (List.getElem_mem leaf.isLt)
      let actual := locateWithWeights child childProper index desired weights.get original checked
      have owner : actual.index = index := locateWithWeights_index child childProper index
        desired weights.get original checked
      refine .projected step actual owner ?_
      have observed := volume.affineExtension_direction leaf index point direction proposed
      rw [← slope.property, ← value.property] at observed
      change volume.affineExtension leaf index desired - sampled = proposed * slope.val at observed
      have product : proposed * slope.val = -sampled := div_mul_cancel_of_ne _ _ parallel
      have evaluate := volume.affineExtension_eq_value proper leaf actual
      have readback : volume.affineExtension leaf index desired = volume.affineValue ⟨leaf, actual⟩ :=
        (congrArg (fun cell => volume.affineExtension leaf cell desired) owner.symm).trans evaluate
      calc
        _ = (volume.affineExtension leaf index desired - sampled) + sampled := by rw [readback]; ring1
        _ = -sampled + sampled := congrArg (fun value => value + sampled) (observed.trans product)
        _ = 0 := by ring1

/-- Check the exact signed line projection into one specified original tetrahedron.

The starting point is arbitrary in the ambient coordinates. The extension
of the original sampled affine equation determines the proposed step.
The four original target weights determine membership.
-/
public def projectAffineLine (volume : SectionVolume equation partition) (proper : box.Proper)
    (leaf : Fin partition.leaves.length) (index : Fin 6) (point direction : Fin 3 → Rational) :
    AffineProjection volume leaf index point direction :=
  projectAffineLineWithReadings volume proper leaf index point direction
    ⟨volume.affineDirectionalSlope leaf index direction, rfl⟩ ⟨volume.affineExtension leaf index point, rfl⟩

/-- The line check returned either a parallel direction or a violated target facet. -/
@[expose] public def AffineProjection.Obstructed {volume : SectionVolume equation partition}
    {leaf : Fin partition.leaves.length} {index : Fin 6} {point direction : Fin 3 → Rational}
    (result : AffineProjection volume leaf index point direction) : Prop :=
  match result with
  | .parallel .. => True
  | .outside .. => True
  | .projected .. => False

namespace TriangleTransfer

variable {other : box.Partition} {sourceLeaf : Fin partition.leaves.length} {corners : Fin 3 → Fin 3 → Rational}

set_option genInjectivity false in
/-- The checked whole-triangle transfer into one specified original target tetrahedron.

A refusal retains the first failing source corner and its signed
line-projection evidence in the original target cell.
-/
public inductive Inspection (volume : SectionVolume equation partition) (next : SectionVolume equation other)
    (proper : box.Proper) (original : TriangleLocation partition sourceLeaf corners)
    (targetLeaf : Fin other.leaves.length) (index : Fin 6) (direction : Fin 3 → Rational) where
  /-- The transferred triangle preserves the specified original target owner and transverse direction. -/
  | transferred (transfer : TriangleTransfer volume next proper original direction)
      (leaf_eq : transfer.targetLeaf = targetLeaf) (index_eq : transfer.target.val.index = index)
      (transverse : next.affineDirectionalSlope targetLeaf index direction ≠ 0)
  /-- The original projection refused the specified source corner. -/
  | obstructed (corner : Fin 3) (result : AffineProjection next targetLeaf index (corners corner) direction)
      (failure : result.Obstructed)

set_option genInjectivity false in
/-- A once-checked affine corner zero in the specified target occurrence. -/
private structure CornerProjection (next : SectionVolume equation other) (targetLeaf : Fin other.leaves.length)
    (index : Fin 6) (point direction : Fin 3 → Rational) where
  /-- The checked signed step along the original source line. -/
  step : AffineProjectionStep next targetLeaf index point direction
  /-- The checked point in the requested original target tetrahedron. -/
  located : {point : (other.leaves.get targetLeaf).TetrahedronLocation (pointOnLine point direction step.val) //
    point.index = index}
  /-- The exact affine zero at the retained target point. -/
  zero : next.affineValue ⟨targetLeaf, located.val⟩ = 0

/-- The original failed projection on the first reported source corner. -/
private abbrev CornerFailure (next : SectionVolume equation other) (targetLeaf : Fin other.leaves.length)
    (index : Fin 6) (corners : Fin 3 → Fin 3 → Rational) (direction : Fin 3 → Rational) :=
  (corner : Fin 3) × { result : AffineProjection next targetLeaf index (corners corner) direction // result.Obstructed }

/-- Read the existing projection result as a short-circuiting corner check. -/
private def readCorner (next : SectionVolume equation other) (targetLeaf : Fin other.leaves.length)
    (index : Fin 6) (corners : Fin 3 → Fin 3 → Rational) (direction : Fin 3 → Rational) (corner : Fin 3)
    (result : AffineProjection next targetLeaf index (corners corner) direction) :
    Except (CornerFailure next targetLeaf index corners direction)
      (CornerProjection next targetLeaf index (corners corner) direction) :=
  match result with
  | .parallel value flat => .error ⟨corner, ⟨.parallel value flat, True.intro⟩⟩
  | .outside step slot weight negative => .error ⟨corner, ⟨.outside step slot weight negative, True.intro⟩⟩
  | .projected step target owner zero => .ok ⟨step, ⟨target, owner⟩, zero⟩

/-- Check the entire closed original affine zero triangle along a common rational direction.

The original source triangle carries exact corner zeros. The target
directional slope is computed once. Each corner projection is checked
once in source order, stopping at the first refusal. Successful corner
locations are retained to construct the whole transfer.
-/
public def inspect (volume : SectionVolume equation partition) (next : SectionVolume equation other)
    (proper : box.Proper) (original : TriangleLocation partition sourceLeaf corners)
    (targetLeaf : Fin other.leaves.length) (index : Fin 6) (direction : Fin 3 → Rational)
    (sourceZero : ∀ corner, volume.affineValue ⟨sourceLeaf, (original.atCorner proper corner).val⟩ = 0) :
    Inspection volume next proper original targetLeaf index direction := by
  let slope := next.affineDirectionalSlope targetLeaf index direction
  let test := fun corner => readCorner next targetLeaf index corners direction corner
    (projectAffineLineWithReadings next proper targetLeaf index (corners corner) direction ⟨slope, rfl⟩
      ⟨next.affineExtension targetLeaf index (corners corner), rfl⟩)
  let checks : Except (CornerFailure next targetLeaf index corners direction)
      (∀ corner : Fin 3, CornerProjection next targetLeaf index (corners corner) direction) := do
    let first ← test 0
    let second ← test 1
    let third ← test 2
    pure (Fin.cases first (fun tail =>
      Fin.cases second (fun rest => Fin.cases third (fun impossible => nomatch impossible) rest) tail))
  match checks with
  | .error failure => exact .obstructed failure.1 failure.2.val failure.2.property
  | .ok checked =>
    let steps := fun corner => (checked corner).step.val
    let moved := fun corner (axis : Fin 3) => (rfl : pointOnLine (corners corner) direction (steps corner) axis =
      corners corner axis + steps corner * direction axis)
    let located := fun corner => (checked corner).located
    let zero := fun corner => (checked corner).zero
    let transfer := ofCorners volume next proper original direction steps moved index located sourceZero zero
    have owner := ofCorners_owner volume next proper original direction steps moved index located sourceZero zero
    exact .transferred transfer owner.1 owner.2 (checked 0).step.property.1

end TriangleTransfer

end Purelib.Geometry.Surfaces.Implicit.SectionVolume
