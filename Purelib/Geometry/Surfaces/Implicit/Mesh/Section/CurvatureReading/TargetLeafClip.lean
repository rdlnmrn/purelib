module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.CurvatureReading.TargetClipping
public import Purelib.Geometry.Plane.Point.Basic
import Purelib.Algebra.FiniteSum.Rational.Squares
import Purelib.Data.List.Flatten
import Purelib.Data.List.OfFn.Basic
import Purelib.Geometry.Triangles.ClippedTriangle.Fan.Continuation
import Purelib.Geometry.Triangles.ClippedTriangle.Fan.Rectangle

/-! # Read the actual original triangle occurrences contributing to an atlas leaf -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CurvatureReading

open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr sumFin_mul_right)
open Purelib.Algebra.FiniteSum.Rational.Squares (coordinateSum coordinateSum_map_flatten_ofFn
  coordinateSum_map_ofFn coordinateSum_map_eq_sumFin coordinateSum_eq_sum)
open Purelib.Data.List.OfFn.Basic (mem_ofFn)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.List.OfFn.Basic (mem_ofFn)
open Purelib.Data.Rat.Fraction renaming abs → ratAbs
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions (cells)
open Purelib.Geometry.Polygons.SignedArea
open Purelib.Geometry.Triangles.ClippedTriangle.Fan
  (boxCuts cellArea continueCuts continueCuts_area_append continueCuts_nil)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

variable {ambient : Space.Box} {input : SectionInput ambient} {equation : Sparse Rational 3}
  {prepared : Prepared input equation} {spatialDepth extraDepth : Nat} {quarter : QuarterPeriod.Quadrature}
  {original : CurvatureReading prepared spatialDepth extraDepth quarter} {cornerDepth : Nat}
  {rows : List (ProjectedRow original cornerDepth)} {target : Box} {depth : Nat}

namespace AtlasClipping

/-- An exact slot of an original cached row in the clipped atlas. -/
public abbrev TriangleSlot (rows : List (ProjectedRow original cornerDepth)) := Fin rows.length × Fin 4

/-- Read the actual original triangle from its retained radial slot. -/
public def triangleAt (rows : List (ProjectedRow original cornerDepth)) (slot : TriangleSlot rows) :
    CoordinateTriangle :=
  (rows.get slot.1).source.projectedTriangle slot.2

/-- Read the original projected anchor of the same actual row. -/
public def tagAt (rows : List (ProjectedRow original cornerDepth)) (slot : TriangleSlot rows) : Point Rational :=
  (rows.get slot.1).source.projectedTag

/-- The tag is the actual original projected anchor in the original atlas row. -/
public theorem tagAt_eq (rows : List (ProjectedRow original cornerDepth)) (slot : TriangleSlot rows) :
    tagAt rows slot = (rows.get slot.1).source.projectedTag := (rfl)

/-- List the original triangle slots on the given chart axis and ambient leaf. -/
public def leafSlots (rows : List (ProjectedRow original cornerDepth)) (axis : Fin 3)
    (leaf : Fin input.partition.leaves.length) : List (TriangleSlot rows) :=
  (List.ofFn fun i =>
    if leaf = (rows.get i).ambientLeaf then
      if axis = (rows.get i).axis then List.ofFn (fun slot : Fin 4 => (i, slot)) else []
    else []).flatten

/-- A slot belongs to a leaf bank exactly when its original row belongs to the selected leaf and axis. -/
public theorem mem_leafSlots (rows : List (ProjectedRow original cornerDepth)) (axis : Fin 3)
    (leaf : Fin input.partition.leaves.length) (slot : TriangleSlot rows) :
    slot ∈ leafSlots rows axis leaf ↔ leaf = (rows.get slot.1).ambientLeaf ∧ axis = (rows.get slot.1).axis := by
  let entries (row : Fin rows.length) : List (TriangleSlot rows) :=
    if leaf = (rows.get row).ambientLeaf then
      if axis = (rows.get row).axis then List.ofFn (fun corner : Fin 4 => (row, corner)) else []
    else []
  change slot ∈ (List.ofFn entries).flatten ↔ _
  constructor
  · intro present
    obtain ⟨block, blockMember, slotMember⟩ := Data.List.Flatten.block_of_member _ present
    obtain ⟨row, rfl⟩ := mem_ofFn.mp blockMember
    unfold entries at slotMember
    by_cases inLeaf : leaf = (rows.get row).ambientLeaf
    · rw [ite_eq_left inLeaf] at slotMember
      by_cases inAxis : axis = (rows.get row).axis
      · rw [ite_eq_left inAxis] at slotMember
        obtain ⟨corner, rfl⟩ := mem_ofFn.mp slotMember
        exact ⟨inLeaf, inAxis⟩
      · rw [ite_eq_right inAxis] at slotMember
        exact False.elim (List.not_mem_nil slotMember)
    · rw [ite_eq_right inLeaf] at slotMember
      exact False.elim (List.not_mem_nil slotMember)
  · intro selected
    apply Data.List.mem_flatten_of_mem (word := entries slot.1) (mem_ofFn.mpr ⟨slot.1, rfl⟩)
    unfold entries
    rw [ite_eq_left selected.1, ite_eq_left selected.2]
    exact mem_ofFn.mpr ⟨slot.2, rfl⟩

/-- The area after the exact original rectangle cuts adds over each original triangle. -/
private theorem cut_area_eq_sum (box : Box) (triangles : List CoordinateTriangle) :
    CoordinateFan.areaSum (continueCuts (boxCuts box) triangles) =
      coordinateSum (triangles.map (cellArea box)) := by
  induction triangles with
  | nil => rw [continueCuts_nil]; rfl
  | cons triangle rest known =>
    change CoordinateFan.areaSum (continueCuts (boxCuts box) ([triangle] ++ rest)) =
      cellArea box triangle + coordinateSum (rest.map (cellArea box))
    rw [continueCuts_area_append, known]
    rfl

/-- The cached clipped weight is the signed sum of its four retained original triangle clips. -/
public theorem weight_eq_sum_slots (bank : AtlasClipping rows target depth) (i : Fin rows.length)
    (j : Fin (cells (depth + 1) target).length) :
    bank.weight i j = sumFin (fun slot : Fin 4 =>
      cellArea ((cells (depth + 1) target).get j) (triangleAt rows (i, slot))) := by
  rw [bank.weight_original, cut_area_eq_sum, (rows.get i).fan_eq, coordinateSum_map_ofFn]
  rfl

/-- The cached absolute mass reads its four exact original triangle clip magnitudes. -/
public theorem absoluteWeight_eq_sum_slots (bank : AtlasClipping rows target depth) (i : Fin rows.length)
    (j : Fin (cells (depth + 1) target).length) :
    bank.absoluteWeight i j = sumFin (fun slot : Fin 4 =>
      ratAbs (cellArea ((cells (depth + 1) target).get j) (triangleAt rows (i, slot)))) := by
  rw [bank.absoluteWeight_eq_sum, ← coordinateSum_eq_sum, (rows.get i).fan_eq, coordinateSum_map_ofFn]
  rfl

/-- A sum over the original triangle slots equals its exact regrouping by original radial rows. -/
public theorem sum_leafSlots_eq_rows (axis : Fin 3) (leaf : Fin input.partition.leaves.length)
    (value : TriangleSlot rows → Rational) :
    sumFin (fun i : Fin (leafSlots rows axis leaf).length => value ((leafSlots rows axis leaf).get i)) =
      sumFin (fun i => if leaf = (rows.get i).ambientLeaf then
        (if axis = (rows.get i).axis then sumFin (fun slot : Fin 4 => value (i, slot)) else 0) else 0) := by
  calc
    _ = coordinateSum ((leafSlots rows axis leaf).map value) :=
      (coordinateSum_map_eq_sumFin (leafSlots rows axis leaf) value).symm
    _ = _ := by
      unfold leafSlots
      rw [coordinateSum_map_flatten_ofFn]
      apply sumFin_congr
      intro i
      by_cases inLeaf : leaf = (rows.get i).ambientLeaf
      · rw [ite_eq_left inLeaf, ite_eq_left inLeaf]
        by_cases inAxis : axis = (rows.get i).axis
        · rw [ite_eq_left inAxis, ite_eq_left inAxis, coordinateSum_map_ofFn]
        · rw [ite_eq_right inAxis, ite_eq_right inAxis]
          rfl
      · rw [ite_eq_right inLeaf, ite_eq_right inLeaf]
        rfl

/-- A weighted leaf fold reads exactly the selected original row slots, preserving their signs. -/
public theorem foldLeaf_eq_sum_slots (bank : AtlasClipping rows target depth) (axis : Fin 3)
    (j : Fin (cells (depth + 1) target).length) (leaf : Fin input.partition.leaves.length)
    (coefficient : Fin rows.length → Rational) :
    bank.foldLeaf axis j leaf coefficient = sumFin (fun index : Fin (leafSlots rows axis leaf).length =>
      let slot := (leafSlots rows axis leaf).get index
      cellArea ((cells (depth + 1) target).get j) (triangleAt rows slot) * coefficient slot.1) := by
  let value := fun slot : TriangleSlot rows =>
    cellArea ((cells (depth + 1) target).get j) (triangleAt rows slot) * coefficient slot.1
  change _ = sumFin (fun index : Fin (leafSlots rows axis leaf).length =>
    value ((leafSlots rows axis leaf).get index))
  rw [sum_leafSlots_eq_rows, bank.foldLeaf_eq]
  apply sumFin_congr
  intro i
  by_cases inLeaf : leaf = (rows.get i).ambientLeaf
  · rw [ite_eq_left inLeaf, ite_eq_left inLeaf]
    by_cases inAxis : axis = (rows.get i).axis
    · rw [ite_eq_left inAxis, ite_eq_left inAxis, bank.weight_eq_sum_slots, ← sumFin_mul_right]
    · rw [ite_eq_right inAxis, ite_eq_right inAxis]
  · rw [ite_eq_right inLeaf, ite_eq_right inLeaf]

/-- The weighted leaf atom reads exactly the selected original row slots, preserving their signs. -/
public theorem leafAtom_eq_sum_slots (bank : AtlasClipping rows target depth) (axis : Fin 3)
    (j : Fin (cells (depth + 1) target).length) (leaf : Fin input.partition.leaves.length) :
    bank.leafAtom axis j leaf = sumFin (fun index : Fin (leafSlots rows axis leaf).length =>
      let slot := (leafSlots rows axis leaf).get index
      cellArea ((cells (depth + 1) target).get j) (triangleAt rows slot) * (rows.get slot.1).coefficient) := by
  rw [bank.leafAtom_eq_fold, bank.foldLeaf_eq_sum_slots]

end AtlasClipping

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CurvatureReading
