module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.CurvatureReading.TargetLeafRetagFan
public import Purelib.Data.List.Permutation
import Purelib.Data.Fin.Check
import Purelib.Data.List.Membership

/-! # Verify which original leaf slots can be omitted from a target atom -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CurvatureReading.AtlasClipping

open Purelib.Data.Fin renaming Check → FiniteCheck
open Purelib.Data.List
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions (cells)
open Purelib.Geometry.Triangles.ClippedTriangle.Fan (cellArea)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond

variable {ambient : Space.Box} {input : SectionInput ambient} {equation : Sparse Rational 3}
  {prepared : Prepared input equation} {spatialDepth extraDepth : Nat} {quarter : QuarterPeriod.Quadrature}
  {original : CurvatureReading prepared spatialDepth extraDepth quarter} {cornerDepth : Nat}
  {rows : List (ProjectedRow original cornerDepth)} {target : Box} {depth count : Nat}

/-- The unmatched occurrences are taken from the same original leaf slot list in its original order. -/
public def omittedSlots (axis : Fin 3) (leaf : Fin input.partition.leaves.length)
    (selected : Fin count → TriangleSlot rows) : List (TriangleSlot rows) :=
  let selectedSlots := List.ofFn selected
  (leafSlots rows axis leaf).filter (fun slot =>
    match Membership.decideEq slot selectedSlots with
    | .isTrue _ => false
    | .isFalse _ => true)

set_option genInjectivity false in
/-- The actual selected and unmatched original slots account for the whole leaf atom exactly. -/
public structure SelectedInventory (axis : Fin 3) (leaf : Fin input.partition.leaves.length)
    (box : Box) (selected : Fin count → TriangleSlot rows) where
  /-- Original unmatched occurrences are retained as an executable list. -/
  omitted : List (TriangleSlot rows)
  /-- The displayed list is the actual unmatched occurrence scan. -/
  omitted_eq : omitted = omittedSlots axis leaf selected
  /-- The selected and omitted occurrences account for the original leaf, including multiplicity. -/
  ordering : List.Perm (leafSlots rows axis leaf) (List.ofFn selected ++ omitted)
  /-- Each original omitted triangle has zero signed area in this cell. -/
  zero : ∀ slot ∈ omitted, cellArea box (triangleAt rows slot) = 0

set_option genInjectivity false in
/-- Inspect the exact original slot partition and the signed clips of its unmatched slots. -/
public inductive InventoryInspection (axis : Fin 3) (leaf : Fin input.partition.leaves.length)
    (box : Box) (selected : Fin count → TriangleSlot rows) where
  /-- The exact original partition and all its zero-clip proofs have been checked. -/
  | checked (inventory : SelectedInventory axis leaf box selected)
  /-- The retained finite obstruction identifies a missing, repeated, or excess occurrence. -/
  | slotMismatch (omitted : List (TriangleSlot rows)) (omitted_eq : omitted = omittedSlots axis leaf selected)
      (failure : Permutation.Invalid (leafSlots rows axis leaf) (List.ofFn selected ++ omitted))
  /-- This exact unmatched original occurrence contributes a nonzero signed clip. -/
  | nonzeroClip (omitted : List (TriangleSlot rows)) (omitted_eq : omitted = omittedSlots axis leaf selected)
      (ordering : List.Perm (leafSlots rows axis leaf) (List.ofFn selected ++ omitted))
      (originalIndex : Fin omitted.length) (nonzero : cellArea box (triangleAt rows (omitted.get originalIndex)) ≠ 0)

/-- Check the actual original selection and its zero-clip complement without matching any geometry coordinates. -/
public def inspectInventory (axis : Fin 3) (leaf : Fin input.partition.leaves.length)
    (box : Box) (selected : Fin count → TriangleSlot rows) : InventoryInspection axis leaf box selected :=
  let omitted := omittedSlots axis leaf selected
  match Permutation.certify (leafSlots rows axis leaf) (List.ofFn selected ++ omitted) with
  | .error failure => .slotMismatch omitted rfl failure
  | .ok inventory =>
    match FiniteCheck.check (fun i : Fin omitted.length => cellArea box (triangleAt rows (omitted.get i)) = 0) with
    | .invalid index notZero => .nonzeroClip omitted rfl inventory.permutation index notZero
    | .valid zero => .checked ⟨omitted, rfl, inventory.permutation, by
      intro slot member
      obtain ⟨index, reads⟩ := List.mem_iff_get.mp member
      exact reads ▸ zero index⟩

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CurvatureReading.AtlasClipping
