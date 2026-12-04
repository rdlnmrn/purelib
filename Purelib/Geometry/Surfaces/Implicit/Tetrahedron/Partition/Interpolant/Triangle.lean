module

public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.Interpolant
public import Purelib.Geometry.Space.Box.Partition.Tetrahedra.Triangle
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.Rat.Fraction.Field
import Purelib.Geometry.Space.Tetrahedron.Orientation
import Purelib.Tactic.Ring

/-! # Exact parallel transport between sampled affine section triangles -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionVolume

open Purelib.Algebra.FiniteSum.Fin
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Box.Partition.Tetrahedra (Location TriangleLocation trianglePoint triangleBarycenter_eq)
open Purelib.Geometry.Space.Tetrahedron (referenceDeterminant)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)

variable {box : Box} {partition other : box.Partition} {equation : Sparse Rational 3}
  {leaf : Fin partition.leaves.length} {otherLeaf : Fin other.leaves.length}
  {corners projected : Fin 3 → Fin 3 → Rational} {source target direction : Fin 3 → Rational}
  {volume : SectionVolume equation partition} {next : SectionVolume equation other} {proper : box.Proper}

/-- The sampled affine directional slope in one specified original tetrahedron. -/
public def affineDirectionalSlope (volume : SectionVolume equation partition)
    (leaf : Fin partition.leaves.length) (index : Fin 6) (direction : Fin 3 → Rational) : Rational :=
  let child := partition.leaves.get leaf
  let readings := ((volume.get leaf).get index).readings.value
  sumFin (fun slot =>
    (child.tetrahedronWeightPlane index slot).normal.dot ⟨direction 0, direction 1, direction 2⟩ * readings slot)

/-- The signed slope is the original affine reading on the directional facet weights. -/
public theorem affineDirectionalSlope_read (volume : SectionVolume equation partition)
    (leaf : Fin partition.leaves.length) (index : Fin 6) (direction : Fin 3 → Rational) :
    volume.affineDirectionalSlope leaf index direction =
      sumFin (fun slot => ((partition.leaves.get leaf).tetrahedronWeightPlane index slot).normal.dot
        ⟨direction 0, direction 1, direction 2⟩ * ((volume.get leaf).get index).readings.value slot) := (rfl)

/-- A physical displacement along a direction reads its exact signed affine increment in one original tetrahedron.

The two locations use the given original leaf and the same tetrahedron.
Their original vertex readings and weight planes determine the slope.
-/
public theorem affineValue_direction (volume : SectionVolume equation partition) (proper : box.Proper)
    (leaf : Fin partition.leaves.length)
    (first : (partition.leaves.get leaf).TetrahedronLocation source)
    (last : (partition.leaves.get leaf).TetrahedronLocation target)
    (same : last.index = first.index) (direction : Fin 3 → Rational) (step : Rational)
    (motion : ∀ axis, target axis = source axis + step * direction axis) :
    volume.affineValue ⟨leaf, last⟩ - volume.affineValue ⟨leaf, first⟩ =
      step * volume.affineDirectionalSlope leaf first.index direction := by
  let child := partition.leaves.get leaf
  let readings := ((volume.get leaf).get first.index).readings.value
  let childProper := partition.leaf_proper proper (List.getElem_mem leaf.isLt)
  have weightGap (slot : Fin 4) :
      last.barycentric.weight slot - first.barycentric.weight slot =
        step * (child.tetrahedronWeightPlane first.index slot).normal.dot
          ⟨direction 0, direction 1, direction 2⟩ := by
    rw [← child.tetrahedronWeights_of_location childProper last slot,
      ← child.tetrahedronWeights_of_location childProper first slot, same,
      ← child.tetrahedronWeightPlane_read first.index slot target,
      ← child.tetrahedronWeightPlane_read first.index slot source]
    dsimp only [Vector3.dot]
    rw [motion 0, motion 1, motion 2]
    ring1
  unfold affineValue affineDirectionalSlope
  change last.barycentric.affine (((volume.get leaf).get last.index).readings.value) -
    first.barycentric.affine readings = _
  rw [same]
  change (sumFin fun slot => last.barycentric.weight slot * readings slot) -
      (sumFin fun slot => first.barycentric.weight slot * readings slot) = _
  rw [← sumFin_sub, ← sumFin_mul_left]
  apply sumFin_congr
  intro slot
  calc
    _ = (last.barycentric.weight slot - first.barycentric.weight slot) * readings slot := by ring1
    _ = _ := by rw [weightGap]; ring1

/-- At a convex triangle point the original sampled affine value is the same combination of its corner values. -/
public theorem affineValue_atWeights (volume : SectionVolume equation partition)
    (proper : box.Proper) (saved : TriangleLocation partition leaf corners)
    (weights : Fin 3 → Rational) (nonnegative : ∀ corner, 0 ≤ weights corner) (total : sumFin weights = 1) :
    volume.affineValue ⟨leaf, (saved.atWeights proper weights nonnegative total).val⟩ =
      sumFin (fun corner => weights corner * volume.affineValue ⟨leaf, (saved.atCorner proper corner).val⟩) := by
  let child := partition.leaves.get leaf
  let found := saved.atWeights proper weights nonnegative total
  let points := fun corner => saved.atCorner proper corner
  let readings := ((volume.get leaf).get saved.val.index).readings.value
  let childProper := partition.leaf_proper proper (List.getElem_mem leaf.isLt)
  have valueAt (corner : Fin 3) :
      volume.affineValue ⟨leaf, (points corner).val⟩ =
        sumFin (fun slot => child.tetrahedronWeights saved.val.index (corners corner) slot * readings slot) := by
    unfold affineValue
    change (sumFin fun slot => (points corner).val.barycentric.weight slot *
      (((volume.get leaf).get (points corner).val.index).readings.value slot)) = _
    have original (slot : Fin 4) := child.tetrahedronWeights_of_location childProper (points corner).val slot
    rw [(points corner).property] at original
    apply sumFin_congr
    intro slot
    rw [(points corner).property, ← original slot]
  unfold affineValue
  change (sumFin fun slot => found.val.barycentric.weight slot *
      (((volume.get leaf).get found.val.index).readings.value slot)) = _
  rw [found.property]
  calc
    _ = sumFin (fun slot => sumFin (fun corner => weights corner *
        (child.tetrahedronWeights saved.val.index (corners corner) slot * readings slot))) := by
      apply sumFin_congr
      intro slot
      rw [saved.atWeights_weight proper weights nonnegative total slot, ← sumFin_mul_right]
      apply sumFin_congr
      intro corner
      ring1
    _ = sumFin (fun corner => weights corner * volume.affineValue ⟨leaf, (points corner).val⟩) := by
      rw [sumFin_swap]
      apply sumFin_congr
      intro corner
      rw [sumFin_mul_left, valueAt corner]
    _ = _ := (sumFin_congr (fun corner => congrArg (fun value => weights corner * value) rfl))

/-- The same original tetrahedron reads equally at two retained presentations of one point. -/
public theorem affineValue_agrees_inCell (volume : SectionVolume equation partition) (proper : box.Proper)
    (leaf : Fin partition.leaves.length)
    (first last : (partition.leaves.get leaf).TetrahedronLocation source) (same : last.index = first.index) :
    volume.affineValue ⟨leaf, last⟩ = volume.affineValue ⟨leaf, first⟩ := by
  unfold affineValue
  change (sumFin fun slot => last.barycentric.weight slot *
      (((volume.get leaf).get last.index).readings.value slot)) = _
  rw [same]
  apply sumFin_congr
  intro slot
  have properLeaf := partition.leaf_proper proper (List.getElem_mem leaf.isLt)
  have a := (partition.leaves.get leaf).tetrahedronWeights_of_location properLeaf first slot
  have b := (partition.leaves.get leaf).tetrahedronWeights_of_location properLeaf last slot
  rw [same] at b
  rw [← b, a]

set_option genInjectivity false in
/-- Three ordered points on the same original sampled affine section.

The retained triangle location keeps the original tetrahedron and its
barycenter. Each corner has zero sampled affine value in that same
tetrahedron.
-/
public structure ZeroTriangle (volume : SectionVolume equation partition) (proper : box.Proper) where
  /-- The original leaf containing the triangle. -/
  targetLeaf : Fin partition.leaves.length
  /-- The three ordered spatial corner positions. -/
  targetPoints : Fin 3 → Fin 3 → Rational
  /-- The retained original tetrahedron location of the triangle. -/
  target : TriangleLocation partition targetLeaf targetPoints
  /-- Each retained corner has zero sampled affine value. -/
  targetZero : ∀ corner, volume.affineValue ⟨targetLeaf, (target.atCorner proper corner).val⟩ = 0

namespace ZeroTriangle

/-- Assemble three checked zero placements in one specified original tetrahedron. -/
@[expose] public def ofCorners (next : SectionVolume equation other) (proper : box.Proper) (index : Fin 6)
    (target : ∀ corner, {located : (other.leaves.get otherLeaf).TetrahedronLocation (projected corner) //
      located.index = index})
    (targetZero : ∀ corner, next.affineValue ⟨otherLeaf, (target corner).val⟩ = 0) :
    ZeroTriangle next proper := by
  let originalTarget := TriangleLocation.ofCorners proper index target
  refine ⟨otherLeaf, projected, originalTarget, fun corner => ?_⟩
  let selected := originalTarget.atCorner proper corner
  have owner : originalTarget.val.index = index := TriangleLocation.ofCorners_index proper index target
  change next.affineValue ⟨otherLeaf, selected.val⟩ = 0
  have same : selected.val.index = (target corner).val.index :=
    (selected.property.trans owner).trans (target corner).property.symm
  exact (next.affineValue_agrees_inCell proper otherLeaf (target corner).val selected.val same).trans
    (targetZero corner)

/-- Assembling the corner placements retains their specified leaf and tetrahedron index. -/
public theorem ofCorners_owner (next : SectionVolume equation other) (proper : box.Proper) (index : Fin 6)
    (target : ∀ corner, {located : (other.leaves.get otherLeaf).TetrahedronLocation (projected corner) //
      located.index = index})
    (targetZero : ∀ corner, next.affineValue ⟨otherLeaf, (target corner).val⟩ = 0) :
    let saved := ofCorners next proper index target targetZero
    saved.targetLeaf = otherLeaf ∧ saved.target.val.index = index :=
  ⟨rfl, TriangleLocation.ofCorners_index proper index target⟩

/-- The constructed target triangle reads the exact three supplied original placements. -/
public theorem ofCorners_points (next : SectionVolume equation other) (proper : box.Proper) (index : Fin 6)
    (target : ∀ corner, {located : (other.leaves.get otherLeaf).TetrahedronLocation (projected corner) //
      located.index = index})
    (targetZero : ∀ corner, next.affineValue ⟨otherLeaf, (target corner).val⟩ = 0) (corner axis : Fin 3) :
    (ofCorners next proper index target targetZero).targetPoints corner axis = projected corner axis := (rfl)

/-- Read the ordered ambient vector at one original triangle corner. -/
@[expose] public def corner (saved : ZeroTriangle next proper) (index : Fin 3) : Vector3 Rational :=
  ⟨saved.targetPoints index 0, saved.targetPoints index 1, saved.targetPoints index 2⟩

/-- The original target zero is read in its retained tetrahedron at every closed triangle weight. -/
public theorem zero_at (saved : ZeroTriangle next proper)
    (weights : Fin 3 → Rational) (nonnegative : ∀ corner, 0 ≤ weights corner) (total : sumFin weights = 1) :
    next.affineValue ⟨saved.targetLeaf, (saved.target.atWeights proper weights nonnegative total).val⟩ = 0 := by
  rw [next.affineValue_atWeights proper saved.target weights nonnegative total]
  refine (sumFin_congr (fun corner => ?_)).trans sumFin_zero
  rw [saved.targetZero corner, mul_zero]

/-- The zero triangle barycenter is an affine zero in the same retained target tetrahedron. -/
public theorem barycenter_zero (saved : ZeroTriangle next proper) :
    next.affineValue ⟨saved.targetLeaf, saved.target.val⟩ = 0 := by
  let weights := fun _ : Fin 3 => (1 : Rational) / 3
  have nonnegative (corner : Fin 3) : 0 ≤ weights corner := by
    change (0 : Rational) ≤ 1 / 3
    decide +kernel
  have total : sumFin weights = 1 := by
    change sumFin (fun _ : Fin 3 => (1 : Rational) / 3) = 1
    decide +kernel
  let atWeights := saved.target.atWeights proper weights nonnegative total
  let placed : Location other (trianglePoint saved.targetPoints weights) := ⟨saved.targetLeaf, atWeights.val⟩
  let centered := placed.ofEqualCoordinates (fun axis =>
    congrFun (triangleBarycenter_eq saved.targetPoints).symm axis)
  have agree := next.affineValue_agrees_inCell proper saved.targetLeaf centered.2 saved.target.val
    atWeights.property.symm
  exact agree.trans (saved.zero_at weights nonnegative total)

end ZeroTriangle

set_option genInjectivity false in
/-- A parallel transfer between two original affine zero triangles for the same equation.

Each corner has its checked location and zero value in the corresponding
original tetrahedron. The three signed shifts describe the actual
corner displacements along one common direction.
-/
public structure TriangleTransfer (volume : SectionVolume equation partition) (next : SectionVolume equation other)
    (proper : box.Proper) (original : TriangleLocation partition leaf corners) (direction : Fin 3 → Rational) where
  /-- The second preparation's exact original leaf. -/
  targetLeaf : Fin other.leaves.length
  /-- The exact original target coordinates at the three corresponding corners. -/
  targetPoints : Fin 3 → Fin 3 → Rational
  /-- The target corners fit one original tetrahedron. -/
  target : TriangleLocation other targetLeaf targetPoints
  /-- The signed steps along the chosen common direction at the three corners. -/
  shift : Fin 3 → Rational
  /-- Each target corner lies at its retained shift along the original source ray. -/
  moved : ∀ corner axis, targetPoints corner axis = corners corner axis + shift corner * direction axis
  /-- Each actual source corner has zero sampled affine value. -/
  sourceZero : ∀ corner, volume.affineValue ⟨leaf, (original.atCorner proper corner).val⟩ = 0
  /-- Each actual target corner has zero sampled affine value. -/
  targetZero : ∀ corner, next.affineValue ⟨targetLeaf, (target.atCorner proper corner).val⟩ = 0

namespace TriangleTransfer

variable {original : TriangleLocation partition leaf corners}

/-- Read the original target zero triangle with its same tetrahedron, corner order and zero certificate. -/
@[expose] public def targetImage (saved : TriangleTransfer volume next proper original direction) :
    ZeroTriangle next proper :=
  ⟨saved.targetLeaf, saved.targetPoints, saved.target, saved.targetZero⟩

/-- Construct the transfer from three checked target corner locations in the specified original tetrahedron. -/
@[expose] public def ofCorners (volume : SectionVolume equation partition) (next : SectionVolume equation other)
    (proper : box.Proper) (original : TriangleLocation partition leaf corners)
    (direction shift : Fin 3 → Rational)
    (moved : ∀ corner axis, projected corner axis = corners corner axis + shift corner * direction axis)
    (index : Fin 6)
    (target : ∀ corner, {located : (other.leaves.get otherLeaf).TetrahedronLocation (projected corner) //
      located.index = index})
    (sourceZero : ∀ corner, volume.affineValue ⟨leaf, (original.atCorner proper corner).val⟩ = 0)
    (targetZero : ∀ corner, next.affineValue ⟨otherLeaf, (target corner).val⟩ = 0) :
    TriangleTransfer volume next proper original direction :=
  let image := ZeroTriangle.ofCorners next proper index target targetZero
  ⟨image.targetLeaf, image.targetPoints, image.target, shift, moved, sourceZero, image.targetZero⟩

/-- The three-corner constructor retains the supplied original target leaf and tetrahedron index. -/
public theorem ofCorners_owner (volume : SectionVolume equation partition) (next : SectionVolume equation other)
    (proper : box.Proper) (original : TriangleLocation partition leaf corners)
    (direction shift : Fin 3 → Rational)
    (moved : ∀ corner axis, projected corner axis = corners corner axis + shift corner * direction axis)
    (index : Fin 6)
    (target : ∀ corner, {located : (other.leaves.get otherLeaf).TetrahedronLocation (projected corner) //
      located.index = index})
    (sourceZero : ∀ corner, volume.affineValue ⟨leaf, (original.atCorner proper corner).val⟩ = 0)
    (targetZero : ∀ corner, next.affineValue ⟨otherLeaf, (target corner).val⟩ = 0) :
    let retained := ofCorners volume next proper original direction shift moved index target sourceZero targetZero
    retained.targetLeaf = otherLeaf ∧ retained.target.val.index = index :=
  ⟨rfl, TriangleLocation.ofCorners_index proper index target⟩

/-- The original target zero is read in its retained tetrahedron at every closed triangle weight. -/
public theorem target_zero_at (saved : TriangleTransfer volume next proper original direction)
    (weights : Fin 3 → Rational) (nonnegative : ∀ corner, 0 ≤ weights corner) (total : sumFin weights = 1) :
    next.affineValue ⟨saved.targetLeaf, (saved.target.atWeights proper weights nonnegative total).val⟩ = 0 :=
  saved.targetImage.zero_at weights nonnegative total

/-- The transferred barycenter is an affine zero in the same retained target tetrahedron. -/
public theorem target_barycenter_zero (saved : TriangleTransfer volume next proper original direction) :
    next.affineValue ⟨saved.targetLeaf, saved.target.val⟩ = 0 :=
  saved.targetImage.barycenter_zero

/-- The original source zero is read in its retained tetrahedron at every closed triangle weight. -/
public theorem source_zero_at (saved : TriangleTransfer volume next proper original direction)
    (weights : Fin 3 → Rational) (nonnegative : ∀ corner, 0 ≤ weights corner) (total : sumFin weights = 1) :
    volume.affineValue ⟨leaf, (original.atWeights proper weights nonnegative total).val⟩ = 0 := by
  rw [volume.affineValue_atWeights proper original weights nonnegative total]
  refine (sumFin_congr (fun corner => ?_)).trans sumFin_zero
  rw [saved.sourceZero corner, mul_zero]

/-- The whole triangle uses the convex combination of its three retained signed line steps. -/
public def stepAt (saved : TriangleTransfer volume next proper original direction) (weights : Fin 3 → Rational) :
    Rational :=
  sumFin (fun corner => weights corner * saved.shift corner)

/-- Every convex target point stays on the same directed line through its source point. -/
public theorem pointAt_eq (saved : TriangleTransfer volume next proper original direction)
    (weights : Fin 3 → Rational) (axis : Fin 3) :
    trianglePoint saved.targetPoints weights axis =
      trianglePoint corners weights axis + saved.stepAt weights * direction axis := by
  unfold trianglePoint stepAt
  rw [← sumFin_mul_right, ← sumFin_add]
  apply sumFin_congr
  intro corner
  rw [saved.moved corner axis]
  ring1

/-- Produce the actual target zero at the retained step on the line through a convex source point.

The readback is in the original target tetrahedron. The spatial
presentation uses the source point and the same exact parallel shift.
-/
public def projectAt (saved : TriangleTransfer volume next proper original direction)
    (weights : Fin 3 → Rational) (nonnegative : ∀ corner, 0 ≤ weights corner) (total : sumFin weights = 1) :
    {located : (other.leaves.get saved.targetLeaf).TetrahedronLocation
      (fun axis => trianglePoint corners weights axis + saved.stepAt weights * direction axis) //
      located.index = saved.target.val.index ∧ next.affineValue ⟨saved.targetLeaf, located⟩ = 0} :=
  let actual := saved.target.atWeights proper weights nonnegative total
  let placed : Location other (trianglePoint saved.targetPoints weights) := ⟨saved.targetLeaf, actual.val⟩
  let shifted := placed.ofEqualCoordinates (saved.pointAt_eq weights)
  ⟨shifted.2, actual.property, saved.target_zero_at weights nonnegative total⟩

/-- The signed triangle determinant tested with the indicated common spatial direction. -/
public def determinantAlong (points : Fin 3 → Fin 3 → Rational) (direction : Fin 3 → Rational) : Rational :=
  let coordinates (corner : Fin 3) : Vector3 Rational :=
    ⟨points corner 0, points corner 1, points corner 2⟩
  let dir : Vector3 Rational := ⟨direction 0, direction 1, direction 2⟩
  referenceDeterminant ((coordinates 0).sub dir) (coordinates 0) (coordinates 1) (coordinates 2)

/-- Parallel shifts preserve the exact signed determinant measured in the original common direction. -/
public theorem determinantAlong_eq (saved : TriangleTransfer volume next proper original direction) :
    determinantAlong saved.targetPoints direction = determinantAlong corners direction := by
  unfold determinantAlong referenceDeterminant Vector3.determinant Vector3.displacement Vector3.sub
  dsimp only
  rw [saved.moved 0 0, saved.moved 0 1, saved.moved 0 2,
    saved.moved 1 0, saved.moved 1 1, saved.moved 1 2,
    saved.moved 2 0, saved.moved 2 1, saved.moved 2 2]
  ring1

/-- The signed affine value of a second occurrence on the same target line is its exact shift error times the slope.

The second occurrence must fit the retained target tetrahedron. The result
uses that tetrahedron's original sampling and preserves the sign of the
signed directional increment.
-/
public theorem affineValue_onLine (saved : TriangleTransfer volume next proper original direction)
    (weights : Fin 3 → Rational) (nonnegative : ∀ corner, 0 ≤ weights corner) (total : sumFin weights = 1)
    (step : Rational)
    (probe : (other.leaves.get saved.targetLeaf).TetrahedronLocation
      (fun axis => trianglePoint corners weights axis + step * direction axis))
    (index : probe.index = saved.target.val.index) :
    next.affineValue ⟨saved.targetLeaf, probe⟩ =
      (step - saved.stepAt weights) * next.affineDirectionalSlope saved.targetLeaf saved.target.val.index direction :=
  by
    let zero := saved.target.atWeights proper weights nonnegative total
    have motion (axis : Fin 3) : trianglePoint corners weights axis + step * direction axis =
        trianglePoint saved.targetPoints weights axis + (step - saved.stepAt weights) * direction axis := by
      rw [saved.pointAt_eq]
      ring1
    have face := next.affineValue_direction proper saved.targetLeaf zero.val probe
      (index.trans zero.property.symm) direction (step - saved.stepAt weights) motion
    rw [zero.property] at face
    have evaluated : next.affineValue ⟨saved.targetLeaf, zero.val⟩ = 0 :=
      saved.target_zero_at weights nonnegative total
    rw [evaluated] at face
    exact (show next.affineValue ⟨saved.targetLeaf, probe⟩ = next.affineValue ⟨saved.targetLeaf, probe⟩ - 0
      by ring1).trans face

/-- Any zero on the same line in the retained target tetrahedron has the selected shift if the slope is nonzero. -/
public theorem unique_step (saved : TriangleTransfer volume next proper original direction)
    (weights : Fin 3 → Rational) (nonnegative : ∀ corner, 0 ≤ weights corner) (total : sumFin weights = 1)
    (step : Rational)
    (probe : (other.leaves.get saved.targetLeaf).TetrahedronLocation
      (fun axis => trianglePoint corners weights axis + step * direction axis))
    (index : probe.index = saved.target.val.index)
    (zero : next.affineValue ⟨saved.targetLeaf, probe⟩ = 0)
    (transverse : next.affineDirectionalSlope saved.targetLeaf saved.target.val.index direction ≠ 0) :
    step = saved.stepAt weights := by
  have vanish := (saved.affineValue_onLine weights nonnegative total step probe index).symm.trans zero
  by_cases equal : step = saved.stepAt weights
  · exact equal
  · have different : step - saved.stepAt weights ≠ 0 := by
      intro h
      apply equal
      calc
        step = (step - saved.stepAt weights) + saved.stepAt weights := by ring1
        _ = 0 + saved.stepAt weights := congrArg (fun value => value + saved.stepAt weights) h
        _ = saved.stepAt weights := by ring1
    exact (Purelib.Data.Rat.Fraction.Field.mul_ne_zero_direct different transverse vanish).elim

end TriangleTransfer

end Purelib.Geometry.Surfaces.Implicit.SectionVolume
