module

public import Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions.AxisCuts
public import Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions.Refinement
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Data.List.Flatten
import Purelib.Data.List.Map
import Purelib.Data.List.Membership
import Purelib.Data.List.Nodup

/-!
# Original dyadic leaf corners and strict interior vertices

The two original midpoint axes determine the complete leaf-corner support.
Their strict interior words give the unique vertices omitted when the
whole open refined rectangle is removed.
-/

public section

namespace Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions

open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List
open Purelib.Geometry.Rational.Box.Gaussian

/-- Enumerate a finite Cartesian point grid from its exact axis coordinate words. -/
private def axisProduct (horizontal vertical : List Coordinate) : List Canonical :=
  horizontal.flatMap fun x => vertical.map fun y => ⟨x, y⟩

/-- The complete coordinate support of a dyadic rectangle, in Cartesian axis order. -/
def vertices (depth : Nat) (box : Box) : List Canonical :=
  axisProduct (closedAxis depth box.xLower box.xUpper) (closedAxis depth box.yLower box.yUpper)

/-- The strict interior coordinate support of a dyadic rectangle, in Cartesian axis order. -/
def interiorVertices (depth : Nat) (box : Box) : List Canonical :=
  axisProduct (interiorAxis depth box.xLower box.xUpper) (interiorAxis depth box.yLower box.yUpper)

/-- A Cartesian point belongs precisely when both original coordinates belong to their own axes. -/
private theorem mem_axisProduct_iff (horizontal vertical : List Coordinate) (point : Canonical) :
    point ∈ axisProduct horizontal vertical ↔ point.re ∈ horizontal ∧ point.im ∈ vertical := by
  constructor
  · intro member
    obtain ⟨x, inHorizontal, column⟩ := Flatten.mem_flatMap.mp member
    obtain ⟨y, inVertical, same⟩ := Map.mem_map.mp column
    exact ⟨(congrArg Canonical.re same) ▸ inHorizontal, (congrArg Canonical.im same) ▸ inVertical⟩
  · rintro ⟨horizontalMember, verticalMember⟩
    exact Flatten.mem_flatMap.mpr ⟨point.re, horizontalMember, Map.mem_map.mpr
      ⟨point.im, verticalMember, Canonical.ext rfl rfl⟩⟩

/-- A Cartesian point grid retains distinct entries when each original axis does. -/
private theorem axisProduct_nodup {horizontal vertical : List Coordinate} (left : horizontal.Nodup)
    (right : vertical.Nodup) : (axisProduct horizontal vertical).Nodup := by
  apply Nodup.flatMap (fun x => vertical.map (fun y => (⟨x, y⟩ : Canonical))) left
  · intro x _
    exact Nodup.nodup_map_of_injective (fun _ _ equal => congrArg Canonical.im equal) right
  · intro first _ last _ different point firstColumn lastColumn
    obtain ⟨y, _, firstRead⟩ := Map.mem_map.mp firstColumn
    obtain ⟨other, _, lastRead⟩ := Map.mem_map.mp lastColumn
    exact different (congrArg Canonical.re (firstRead.trans lastRead.symm))

/-- The original four box corners are exactly the products of its displayed endpoints. -/
private theorem cornerPoints_zero (box : Box) (point : Canonical) :
    point ∈ cornerPoints 0 box ↔
      (point.re = box.xLower ∨ point.re = box.xUpper) ∧ (point.im = box.yLower ∨ point.im = box.yUpper) := by
  change point ∈ [Corners.lowerLeft box, Corners.lowerRight box, Corners.upperRight box, Corners.upperLeft box] ↔ _
  constructor
  · intro member
    rcases Membership.mem_cons.mp member with lowerLeft | remaining
    · exact ⟨.inl (congrArg Canonical.re lowerLeft), .inl (congrArg Canonical.im lowerLeft)⟩
    rcases Membership.mem_cons.mp remaining with lowerRight | remaining
    · exact ⟨.inr (congrArg Canonical.re lowerRight), .inl (congrArg Canonical.im lowerRight)⟩
    rcases Membership.mem_cons.mp remaining with upperRight | remaining
    · exact ⟨.inr (congrArg Canonical.re upperRight), .inr (congrArg Canonical.im upperRight)⟩
    have upperLeft := Membership.mem_singleton.mp remaining
    exact ⟨.inl (congrArg Canonical.re upperLeft), .inr (congrArg Canonical.im upperLeft)⟩
  · rintro ⟨left | right, bottom | top⟩
    · have same : point = Corners.lowerLeft box := Canonical.ext left bottom
      exact same.symm ▸ List.mem_cons_self
    · have same : point = Corners.upperLeft box := Canonical.ext left top
      exact same.symm ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    · have same : point = Corners.lowerRight box := Canonical.ext right bottom
      exact same.symm ▸ List.mem_cons_of_mem _ List.mem_cons_self
    · have same : point = Corners.upperRight box := Canonical.ext right top
      exact same.symm ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)

/-- At a successor depth, an original corner belongs to at least one retained child subdivision. -/
private theorem cornerPoints_succ_iff (depth : Nat) (box : Box) (point : Canonical) :
    point ∈ cornerPoints (depth + 1) box ↔
      ∃ xHigh yHigh : Bool, point ∈ cornerPoints depth (child box xHigh yHigh) := by
  constructor
  · intro member
    obtain ⟨leaf, original, corner⟩ := Flatten.mem_flatMap.mp member
    obtain ⟨xHigh, yHigh, below⟩ := mem_cells_succ.mp original
    exact ⟨xHigh, yHigh, Flatten.mem_flatMap.mpr ⟨leaf, below, corner⟩⟩
  · rintro ⟨xHigh, yHigh, member⟩
    obtain ⟨leaf, original, corner⟩ := Flatten.mem_flatMap.mp member
    exact Flatten.mem_flatMap.mpr ⟨leaf, mem_cells_succ.mpr ⟨xHigh, yHigh, original⟩, corner⟩

/-- The original dyadic leaf corners are exactly the products of the two original closed axes.

Each successor case chooses the retained horizontal and vertical halves
independently. Their actual quadrant has the prescribed two half-axes.
-/
theorem mem_cornerPoints_iff (depth : Nat) (box : Box) (point : Canonical) :
    point ∈ cornerPoints depth box ↔
      point.re ∈ closedAxis depth box.xLower box.xUpper ∧ point.im ∈ closedAxis depth box.yLower box.yUpper := by
  induction depth generalizing box with
  | zero =>
      have corners := cornerPoints_zero box point
      exact ⟨fun member =>
        let endpoints := corners.mp member
        ⟨(mem_closedAxis_zero _ _ _).mpr endpoints.1, (mem_closedAxis_zero _ _ _).mpr endpoints.2⟩,
        fun member => corners.mpr
          ⟨(mem_closedAxis_zero _ _ _).mp member.1, (mem_closedAxis_zero _ _ _).mp member.2⟩⟩
  | succ depth previous =>
      refine (cornerPoints_succ_iff depth box point).trans ⟨?_, ?_⟩
      · rintro ⟨xHigh, yHigh, member⟩
        have axes := (previous (child box xHigh yHigh)).mp member
        exact ⟨(mem_closedAxis_succ depth _ _ _).mpr ⟨xHigh, axes.1⟩,
          (mem_closedAxis_succ depth _ _ _).mpr ⟨yHigh, axes.2⟩⟩
      · rintro ⟨horizontal, vertical⟩
        obtain ⟨xHigh, horizontal⟩ := (mem_closedAxis_succ depth _ _ _).mp horizontal
        obtain ⟨yHigh, vertical⟩ := (mem_closedAxis_succ depth _ _ _).mp vertical
        exact ⟨xHigh, yHigh, (previous (child box xHigh yHigh)).mpr ⟨horizontal, vertical⟩⟩

/-- The duplicate-free coordinate enumeration covers precisely the original dyadic leaf corners. -/
theorem mem_vertices_iff (depth : Nat) (box : Box) (point : Canonical) :
    point ∈ vertices depth box ↔ point ∈ cornerPoints depth box :=
  (mem_axisProduct_iff _ _ _).trans (mem_cornerPoints_iff depth box point).symm

/-- The complete coordinate enumeration of a proper dyadic rectangle has no repeated vertex. -/
theorem vertices_nodup (depth : Nat) (box : Box) (proper : box.Proper) :
    (vertices depth box).Nodup :=
  axisProduct_nodup (closedAxis_nodup depth proper.1) (closedAxis_nodup depth proper.2)

/-- The closed dyadic rectangle has one more coordinate per axis than original intervals. -/
theorem vertices_length (depth : Nat) (box : Box) :
    (vertices depth box).length = (2 ^ depth + 1) * (2 ^ depth + 1) := by
  unfold vertices axisProduct
  exact (Flatten.flatMap_map_length _ _ _).trans
    (congrArg₂ Nat.mul (closedAxis_length depth _ _) (closedAxis_length depth _ _))

/-- An enumerated interior vertex is an actual original leaf corner strictly inside the original box. -/
theorem mem_interiorVertices_iff (depth : Nat) (box : Box) (proper : box.Proper) (point : Canonical) :
    point ∈ interiorVertices depth box ↔ point ∈ cornerPoints depth box ∧ box.StrictContains point := by
  let x := mem_interiorAxis_iff depth box.xLower box.xUpper point.re proper.1
  let y := mem_interiorAxis_iff depth box.yLower box.yUpper point.im proper.2
  let corners := mem_cornerPoints_iff depth box point
  refine (mem_axisProduct_iff _ _ _).trans ⟨?_, ?_⟩
  · rintro ⟨horizontal, vertical⟩
    obtain ⟨inX, left, right⟩ := x.mp horizontal
    obtain ⟨inY, bottom, top⟩ := y.mp vertical
    exact ⟨corners.mpr ⟨inX, inY⟩, left, right, bottom, top⟩
  · rintro ⟨member, left, right, bottom, top⟩
    have axes := corners.mp member
    exact ⟨x.mpr ⟨axes.1, left, right⟩, y.mpr ⟨axes.2, bottom, top⟩⟩

/-- Strict interior vertices of a proper dyadic rectangle occur once each. -/
theorem interiorVertices_nodup (depth : Nat) (box : Box) (proper : box.Proper) :
    (interiorVertices depth box).Nodup :=
  axisProduct_nodup (interiorAxis_nodup depth proper.1) (interiorAxis_nodup depth proper.2)

/-- The strict interior has one fewer coordinate per axis than original dyadic intervals. -/
theorem interiorVertices_length (depth : Nat) (box : Box) :
    (interiorVertices depth box).length = (2 ^ depth - 1) * (2 ^ depth - 1) := by
  unfold interiorVertices axisProduct
  exact (Flatten.flatMap_map_length _ _ _).trans
    (congrArg₂ Nat.mul (interiorAxis_length depth _ _) (interiorAxis_length depth _ _))

end Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions
