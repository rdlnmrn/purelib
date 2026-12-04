module

public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.TriangleProjectionPlane
public import Purelib.Geometry.Surfaces.Triangulation.AffineCut.Central
import Purelib.Data.Rat.Fraction.Order.Arithmetic

/-! # Centered projection into a prepared original affine tetrahedron -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionVolume

open Purelib.Algebra.FiniteSum.Fin
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Metric (Plane3)
open Purelib.Geometry.Surfaces.Triangulation.AffineCut
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)

variable {box : Box} {partition : box.Partition} {equation : Sparse Rational 3}
  {volume : SectionVolume equation partition} {proper : box.Proper}
  {center : Vector3 Rational} {leaf : Fin partition.leaves.length} {index : Fin 6}

/-- Read the direction from one common centre through the original point. -/
@[expose] public def radialDirection (center : Vector3 Rational) (source : Fin 3 → Rational)
    (axis : Fin 3) : Rational := source axis - spatialCoordinate center axis

/-- The original affine plane reads the sampled extension at the common centre. -/
private theorem radialCenter_read (volume : SectionVolume equation partition) (center : Vector3 Rational)
    (leaf : Fin partition.leaves.length) (index : Fin 6) :
    level (volume.affineExtensionPlane leaf index) center =
      volume.affineExtension leaf index (spatialCoordinate center) := by
  cases center with
  | mk t r s => exact volume.affineExtensionPlane_level leaf index (spatialCoordinate ⟨t, r, s⟩)

set_option genInjectivity false in
/-- One original tetrahedron whose sampled affine extension is strictly negative at the common centre. -/
public structure RadialCell (volume : SectionVolume equation partition) (center : Vector3 Rational)
    (leaf : Fin partition.leaves.length) (index : Fin 6) where
  /-- The cached sampled affine plane of this exact original tetrahedron occurrence. -/
  plane : Plane3 Rational
  /-- The plane is computed from the original retained sample values. -/
  plane_eq : plane = volume.affineExtensionPlane leaf index
  /-- The retained affine level at the common centre. -/
  centerValue : Rational
  /-- The centre level reads the retained plane at this exact centre. -/
  centerValue_eq : centerValue = level plane center
  /-- The common centre is below this original affine section. -/
  below : centerValue < 0

namespace RadialCell

/-- Admit the one original tetrahedron with its exact exterior centre reading or prove the failed sign. -/
public def inspect (volume : SectionVolume equation partition) (center : Vector3 Rational)
    (leaf : Fin partition.leaves.length) (index : Fin 6) :
    RadialCell volume center leaf index ⊕
      { value : Rational // value = volume.affineExtension leaf index (spatialCoordinate center) ∧ 0 ≤ value } :=
  let plane := volume.affineExtensionPlane leaf index
  let value := level plane center
  if below : value < 0 then
    .inl ⟨plane, rfl, value, rfl, below⟩
  else .inr ⟨value, radialCenter_read volume center leaf index, Arithmetic.le_of_not_gt_direct below⟩

/-- The cached tetrahedron and original source corner determine the exact retained ray slope. -/
public theorem slope_read (cell : RadialCell volume center leaf index) (source : Fin 3 → Rational) :
    centralSlope cell.plane center ⟨source 0, source 1, source 2⟩ =
      volume.affineDirectionalSlope leaf index (radialDirection center source) := by
  rw [cell.plane_eq]
  cases center with
  | mk t r s => exact volume.affineExtensionPlane_slope leaf index (radialDirection ⟨t, r, s⟩ source)

/-- The cached centre value is the original sampled extension at the shared centre. -/
public theorem centerValue_read (cell : RadialCell volume center leaf index) :
    cell.centerValue = volume.affineExtension leaf index (spatialCoordinate center) := by
  rw [cell.centerValue_eq, cell.plane_eq, radialCenter_read]

/-- A signed affine line step along the actual source ray is the central projection step of this plane. -/
public theorem step_read (cell : RadialCell volume center leaf index) (source : Fin 3 → Rational)
    (step : AffineProjectionStep volume leaf index (spatialCoordinate center) (radialDirection center source)) :
    step.val = centralStep cell.plane center ⟨source 0, source 1, source 2⟩ := by
  rw [step.property.2, centralStep, cell.slope_read source, cell.plane_eq, radialCenter_read]

/-- The existing line projector and the shared central chart compute the same exact projected point. -/
public theorem point_read (cell : RadialCell volume center leaf index) (source : Fin 3 → Rational)
    (step : AffineProjectionStep volume leaf index (spatialCoordinate center) (radialDirection center source)) :
    (⟨pointOnLine (spatialCoordinate center) (radialDirection center source) step.val 0,
      pointOnLine (spatialCoordinate center) (radialDirection center source) step.val 1,
      pointOnLine (spatialCoordinate center) (radialDirection center source) step.val 2⟩ : Vector3 Rational) =
      centralPoint cell.plane center ⟨source 0, source 1, source 2⟩ := by
  rw [centralPoint, ← cell.step_read source step]
  cases center
  rfl

/-- The exact source cut through the common centre induced by this original target tetrahedron facet. -/
public def facetPlane (cell : RadialCell volume center leaf index) (slot : Fin 4) : Plane3 Rational :=
  centralPullback cell.plane ((partition.leaves.get leaf).tetrahedronWeightPlane index slot) center

/-- The pulled-back facet reads the original signed weight at the same exact radial line step.

The slope factor is positive on an admitted ray, so this reading preserves
zero, strict inside, and strict outside tests for that original facet.
-/
public theorem facetPlane_read (cell : RadialCell volume center leaf index) (source : Fin 3 → Rational)
    (step : AffineProjectionStep volume leaf index (spatialCoordinate center) (radialDirection center source))
    (slot : Fin 4) :
    level (cell.facetPlane slot) ⟨source 0, source 1, source 2⟩ =
      centralSlope cell.plane center ⟨source 0, source 1, source 2⟩ *
        (partition.leaves.get leaf).tetrahedronWeights index
          (pointOnLine (spatialCoordinate center) (radialDirection center source) step.val) slot := by
  unfold facetPlane
  let facet := (partition.leaves.get leaf).tetrahedronWeightPlane index slot
  have transverse : centralSlope cell.plane center ⟨source 0, source 1, source 2⟩ ≠ 0 :=
    fun zero => step.property.1 ((cell.slope_read source).symm.trans zero)
  rw [centralPullback_read cell.plane facet center _ transverse, ← cell.point_read source step]
  rw [← (partition.leaves.get leaf).tetrahedronWeightPlane_read index slot]
  rfl

end RadialCell

set_option genInjectivity false in
/-- A source ray whose positive step reaches an actual original sampled zero. -/
public structure RadialCorner (cell : RadialCell volume center leaf index) (source : Fin 3 → Rational) where
  /-- The exact original affine step along the shared centre-to-source ray. -/
  step : AffineProjectionStep volume leaf index (spatialCoordinate center) (radialDirection center source)
  /-- The same ray has positive slope for this original oriented affine plane. -/
  slopePositive : 0 < centralSlope cell.plane center ⟨source 0, source 1, source 2⟩
  /-- The projected point is in the supplied original tetrahedron. -/
  target : (partition.leaves.get leaf).TetrahedronLocation
    (pointOnLine (spatialCoordinate center) (radialDirection center source) step.val)
  /-- The target retains the exact original tetrahedron index. -/
  owner : target.index = index
  /-- The original sampled affine zero is exact at the retained target location. -/
  zero : volume.affineValue ⟨leaf, target⟩ = 0

namespace RadialCorner

/-- The actual checked placement reads each coordinate of the same radial point. -/
@[expose] public def point {cell : RadialCell volume center leaf index} {source : Fin 3 → Rational}
    (placed : RadialCorner cell source) : Fin 3 → Rational :=
  pointOnLine (spatialCoordinate center) (radialDirection center source) placed.step.val

/-- The original line step is strictly positive. -/
public theorem step_pos {cell : RadialCell volume center leaf index} {source : Fin 3 → Rational}
    (placed : RadialCorner cell source) : 0 < placed.step.val := by
  rw [cell.step_read source placed.step]
  exact centralStep_pos cell.plane center _ (cell.centerValue_eq ▸ cell.below) placed.slopePositive

/-- Two actual source occurrences of the same ray have identical projected coordinates in this original cell. -/
public theorem agrees_sameCell {cell : RadialCell volume center leaf index} {first last : Fin 3 → Rational}
    (before : RadialCorner cell first) (after : RadialCorner cell last) (same : ∀ axis, first axis = last axis)
    (axis : Fin 3) : before.point axis = after.point axis := by
  have original : (⟨first 0, first 1, first 2⟩ : Vector3 Rational) = ⟨last 0, last 1, last 2⟩ :=
    Vector3.ext (same 0) (same 1) (same 2)
  have steps : before.step.val = after.step.val := by
    rw [cell.step_read first before.step, cell.step_read last after.step, original]
  rw [point, point, pointOnLine, pointOnLine, radialDirection, radialDirection, steps, same axis]

set_option genInjectivity false in
/-- The exact projection or geometric refusal of an original source point within a chosen tetrahedron. -/
public inductive Inspection (cell : RadialCell volume center leaf index) (source : Fin 3 → Rational) where
  /-- This ray has nonpositive slope for the inspected original affine extension. -/
  | slope (nonpositive : centralSlope cell.plane center ⟨source 0, source 1, source 2⟩ ≤ 0)
  /-- The oriented zero step lies outside its original target tetrahedron at the indicated signed weight. -/
  | outside (step : AffineProjectionStep volume leaf index (spatialCoordinate center) (radialDirection center source))
      (positive : 0 < centralSlope cell.plane center ⟨source 0, source 1, source 2⟩) (slot : Fin 4)
      (failed : { value : Rational // value = (partition.leaves.get leaf).tetrahedronWeights index
        (pointOnLine (spatialCoordinate center) (radialDirection center source) step.val) slot })
      (negative : failed.val < 0)
  /-- The inspected original sample owns the exact positive radial placement. -/
  | projected (placed : RadialCorner cell source)

/-- Check one exact source ray against the same original affine extension and tetrahedron. -/
public def inspect (cell : RadialCell volume center leaf index) (proper : box.Proper) (source : Fin 3 → Rational) :
    Inspection cell source :=
  let slope := centralSlope cell.plane center ⟨source 0, source 1, source 2⟩
  if positive : 0 < slope then
    match volume.projectAffineLineWithReadings proper leaf index (spatialCoordinate center)
        (radialDirection center source) ⟨slope, cell.slope_read source⟩ ⟨cell.centerValue, cell.centerValue_read⟩ with
    | .parallel _ zero => False.elim (positive.ne' ((cell.slope_read source).trans zero))
    | .outside step slot failed negative => .outside step positive slot failed negative
    | .projected step target owner zero => .projected ⟨step, positive, target, owner, zero⟩
  else .slope (Arithmetic.le_of_not_gt_direct positive)

/-- The retained original corner inspection refused an admissible placement in the selected target cell. -/
@[expose] public def Inspection.Refused {cell : RadialCell volume center leaf index}
    {point : Fin 3 → Rational}
    (tested : RadialCorner.Inspection cell point) : Prop :=
  match tested with
  | .slope .. | .outside .. => True
  | .projected .. => False

end RadialCorner

/-- Three actual source corners projected in order to the same original sampled target tetrahedron. -/
public abbrev RadialTriangle (cell : RadialCell volume center leaf index) (source : Fin 3 → Fin 3 → Rational) :=
  ∀ corner, RadialCorner cell (source corner)

namespace RadialTriangle

variable {cell : RadialCell volume center leaf index} {source : Fin 3 → Fin 3 → Rational}

/-- The three exact projected corners assemble the ordinary retained convex zero triangle. -/
public def targetImage (saved : RadialTriangle cell source) (proper : box.Proper) : ZeroTriangle volume proper :=
  ZeroTriangle.ofCorners volume proper index (fun corner => ⟨(saved corner).target, (saved corner).owner⟩)
    (fun corner => (saved corner).zero)

/-- Each original target image corner is the same rational centered projection of its actual source. -/
public theorem targetImage_corner (saved : RadialTriangle cell source) (proper : box.Proper) (corner : Fin 3) :
    (saved.targetImage proper).corner corner =
      centralPoint cell.plane center ⟨source corner 0, source corner 1, source corner 2⟩ := by
  unfold targetImage
  let located := fun slot => (⟨(saved slot).target, (saved slot).owner⟩ :
    { point : (partition.leaves.get leaf).TetrahedronLocation (saved slot).point // point.index = index })
  have read (axis : Fin 3) := ZeroTriangle.ofCorners_points volume proper index located
    (fun slot => (saved slot).zero) corner axis
  exact (Vector3.ext (read 0) (read 1) (read 2)).trans (cell.point_read (source corner) (saved corner).step)

/-- The ordinary target image retains the specified original sampled leaf and tetrahedron. -/
public theorem targetImage_owner (saved : RadialTriangle cell source) (proper : box.Proper) :
    (saved.targetImage proper).targetLeaf = leaf ∧ (saved.targetImage proper).target.val.index = index :=
  ZeroTriangle.ofCorners_owner volume proper index (fun corner => ⟨(saved corner).target, (saved corner).owner⟩)
    (fun corner => (saved corner).zero)

/-- An original convex source point projects exactly into its retained target image triangle.

Positive ray slopes normalize the actual source weights. The returned
weights keep the original three target corner occurrences and construct
the exact centered projection in their checked affine tetrahedron.
-/
public def coordinates (saved : RadialTriangle cell source) (proper : box.Proper) (weights : Fin 3 → Rational)
    (nonnegative : ∀ slot, 0 ≤ weights slot) (total : sumFin weights = 1) :
    Coordinates (saved.targetImage proper).corner (centralPoint cell.plane center
      (trianglePosition (fun slot => ⟨source slot 0, source slot 1, source slot 2⟩) weights)) :=
  let corners := fun slot => (⟨source slot 0, source slot 1, source slot 2⟩ : Vector3 Rational)
  let slopes (slot : Fin 3) := centralSlope cell.plane center (corners slot)
  let positive := fun slot => (saved slot).slopePositive
  let target := scaleWeights weights slopes nonnegative total positive
  ⟨target, (trianglePosition_congr target.val (saved.targetImage_corner proper)).trans
    (centralPoint_trianglePosition cell.plane center corners weights nonnegative total positive)⟩

/-- The retained radial coordinates use the same positive slopes for their original corner weights. -/
public theorem coordinates_weight (saved : RadialTriangle cell source) (proper : box.Proper)
    (weights : Fin 3 → Rational) (nonnegative : ∀ slot, 0 ≤ weights slot) (total : sumFin weights = 1)
    (slot : Fin 3) :
    let slopes := fun corner => centralSlope cell.plane center ⟨source corner 0, source corner 1, source corner 2⟩
    (saved.coordinates proper weights nonnegative total).val.val slot =
      weights slot * slopes slot / sumFin (fun corner => weights corner * slopes corner) :=
  scaleWeights_read _ _ _ _ _ _

/-- A point of the ordinary target image has original convex source weights on the same positive rays. -/
public def inverseCoordinates (saved : RadialTriangle cell source) (proper : box.Proper) {projected : Vector3 Rational}
    (found : Coordinates (saved.targetImage proper).corner projected) :
    { weights : Fin 3 → Rational // (∀ slot, 0 ≤ weights slot) ∧ sumFin weights = 1 ∧
      centralPoint cell.plane center
        (trianglePosition (fun slot => ⟨source slot 0, source slot 1, source slot 2⟩) weights) = projected } :=
  centralInverseCoordinates cell.plane center (fun slot => ⟨source slot 0, source slot 1, source slot 2⟩)
    (fun slot => (saved slot).slopePositive)
    ⟨found.val, (trianglePosition_congr found.val.val (saved.targetImage_corner proper)).symm.trans found.property⟩

/-- The first original corner that failed the centered projection. -/
public abbrev Refusal (cell : RadialCell volume center leaf index) (source : Fin 3 → Fin 3 → Rational) :=
  (corner : Fin 3) × { tested : RadialCorner.Inspection cell (source corner) // tested.Refused }

/-- A single original corner check either retains its positive placement or its exact refusal. -/
private def checkCorner (cell : RadialCell volume center leaf index) (proper : box.Proper)
    (source : Fin 3 → Fin 3 → Rational) (corner : Fin 3) :
    Except (Refusal cell source) (RadialCorner cell (source corner)) :=
  match RadialCorner.inspect cell proper (source corner) with
  | .slope value => .error ⟨corner, ⟨.slope value, True.intro⟩⟩
  | .outside step positive slot failed negative =>
    .error ⟨corner, ⟨.outside step positive slot failed negative, True.intro⟩⟩
  | .projected saved => .ok saved

/-- Inspect the three original source corners in order, keeping each placement and stopping at the first refusal. -/
public def inspect (cell : RadialCell volume center leaf index) (proper : box.Proper)
    (source : Fin 3 → Fin 3 → Rational) : Except (Refusal cell source) (RadialTriangle cell source) := do
  let first ← checkCorner cell proper source 0
  let second ← checkCorner cell proper source 1
  let third ← checkCorner cell proper source 2
  pure (Fin.cases first (fun tail =>
    Fin.cases second (fun rest => Fin.cases third (fun impossible => nomatch impossible) rest) tail))

end RadialTriangle

end Purelib.Geometry.Surfaces.Implicit.SectionVolume
