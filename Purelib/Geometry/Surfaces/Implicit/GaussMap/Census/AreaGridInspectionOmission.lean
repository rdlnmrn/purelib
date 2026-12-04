module

public import Purelib.Geometry.Surfaces.Implicit.GaussMap.Census.Area.Grid.Inspection
public import Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Algebra.FiniteSum.Fin.Rational
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Data.List.Membership
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions.BoundaryContent
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Tactic.Ring

/-! # Classify each actual retained inverse failure on the original target grid -/

namespace Purelib.Geometry.Surfaces.Implicit.GaussMap.Census.Named.AtlasGrid.Inspection

open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_add sumFin_congr sumFin_mul_left)
open Purelib.Algebra.FiniteSum.Fin.Rational (sum_constant)
open Purelib.Algebra.FiniteSum.Rational.Order.IndexedBudget (sumFin_le)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.List
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions
  (cells boundaryIndices selectedContent_le_boundary)
open Purelib.Geometry.Rational renaming Box → RayBox
open Purelib.Geometry.Rational.Box.Content (boxContent)
open Purelib.Geometry.Space (Box)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (LinkOrder)

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {equation : Sparse Rational 3} {ambient : Box} {partition : ambient.Partition}
  {orders : VectorData (LinkOrder owner) vertexCount} {points : Fin vertexCount → Vector3 Rational}
  {depth : Nat} {target : RayBox} {inspection : Inspection equation partition orders points depth target}
  {axis : Fin 3} {index : Fin (cells (depth + 1) target).length}

set_option genInjectivity false in
/-- One original inverse outcome is accepted, absent at a target seam side, or absent in the interior.

Absence refers to the exact entry of the retained inspection. The grid,
original midpoint, and original failure stage are retained by the same
inspection and indices.
-/
public inductive Coverage (inspection : Inspection equation partition orders points depth target)
    (axis : Fin 3) (index : Fin (cells (depth + 1) target).length) where
  /-- The exact inverse cell is present. -/
  | retained (included : inspection.grid.omits axis index = false)
  /-- The exact inverse cell is absent at a named original boundary side. -/
  | seam (omitted : inspection.grid.omits axis index = true)
      (side : Fin 4) (member : index ∈ boundaryIndices (depth + 1) target side)
  /-- The exact inverse cell is absent away from all four original boundary words. -/
  | interior (omitted : inspection.grid.omits axis index = true)
      (away : ∀ side : Fin 4, index ∉ boundaryIndices (depth + 1) target side)

/-- The exact atlas option reads the accepted entry from the original retained inspection. -/
private theorem grid_entry (inspection : Inspection equation partition orders points depth target)
    (axis : Fin 3) (index : Fin (cells (depth + 1) target).length) :
    (inspection.grid.get axis).get index = ((inspection.get axis).get index).entry := by
  rw [inspection.grid_get axis, (inspection.get axis).grid_get index]

/-- Check membership by the original natural index values, retaining the actual word occurrence. -/
private def indexMembership {count : Nat} (i : Fin count) : (indices : List (Fin count)) → Decidable (i ∈ indices)
  | [] => .isFalse List.not_mem_nil
  | first :: rest =>
    match Nat.decEq i.val first.val with
    | .isTrue equal =>
      .isTrue (Membership.mem_cons.mpr (.inl (Fin.ext equal)))
    | .isFalse different =>
      match indexMembership i rest with
      | .isTrue retained => .isTrue (.tail first retained)
      | .isFalse absent => .isFalse (fun member =>
        (Membership.mem_cons.mp member).elim (fun equal => different (congrArg Fin.val equal)) absent)

/-- Classify an original inspection result without rerunning its census, height, or anchor verification. -/
public def classify (inspection : Inspection equation partition orders points depth target) (axis : Fin 3)
    (index : Fin (cells (depth + 1) target).length) : Coverage inspection axis index := by
  let entry := ((inspection.get axis).get index).entry
  have exactEntry : inspection.grid.omits axis index = entry.isNone :=
    (inspection.grid.omits_eq axis index).trans (congrArg Option.isNone (grid_entry inspection axis index))
  if omitted : entry.isNone = true then
    let side := boundaryIndices (depth + 1) target
    letI : Decidable (index ∈ side 0) := indexMembership index (side 0)
    letI : Decidable (index ∈ side 1) := indexMembership index (side 1)
    letI : Decidable (index ∈ side 2) := indexMembership index (side 2)
    letI : Decidable (index ∈ side 3) := indexMembership index (side 3)
    if first : index ∈ side 0 then
      exact .seam (exactEntry.trans omitted) 0 first
    else if second : index ∈ side 1 then
      exact .seam (exactEntry.trans omitted) 1 second
    else if third : index ∈ side 2 then
      exact .seam (exactEntry.trans omitted) 2 third
    else if fourth : index ∈ side 3 then
      exact .seam (exactEntry.trans omitted) 3 fourth
    else
      refine .interior (exactEntry.trans omitted) (fun edge present => ?_)
      have edges : ∀ edge : Fin 4, edge = 0 ∨ edge = 1 ∨ edge = 2 ∨ edge = 3 := by decide +kernel
      rcases edges edge with rfl | rfl | rfl | rfl
      · exact first present
      · exact second present
      · exact third present
      · exact fourth present
  else
    apply Coverage.retained
    apply exactEntry.trans
    cases tested : entry.isNone with
    | false => rfl
    | true => exact (omitted tested).elim

/-- Cache the actual seam and interior dispositions without copying or rechecking the inverse data. -/
public abbrev CoverageTable (inspection : Inspection equation partition orders points depth target) :=
  DependentVector fun axis : Fin 3 => DependentVector fun j : Fin (cells (depth + 1) target).length =>
    Coverage inspection axis j

/-- Classify once at each original axis and rectangle occurrence. -/
public def coverage (inspection : Inspection equation partition orders points depth target) :
    CoverageTable inspection :=
  DependentVector.ofFn fun axis => DependentVector.ofFn fun index => inspection.classify axis index

namespace Coverage

/-- Test the exact finite disposition of this original rectangle for a seam-side omission. -/
public def isSeam (saved : Coverage inspection axis index) : Bool :=
  match saved with
  | .seam .. => true
  | _ => false

/-- Every selected seam rectangle has its checked original side occurrence. -/
public theorem seam_member (saved : Coverage inspection axis index) (selected : saved.isSeam = true) :
    ∃ side : Fin 4, index ∈ boundaryIndices (depth + 1) target side := by
  cases saved with
  | retained included => cases selected
  | seam omitted side member => exact ⟨side, member⟩
  | interior omitted away => cases selected

/-- Select an omitted source value only at an actual covered seam side. -/
public def seamValue (saved : Coverage inspection axis index) (value : Rational) : Rational :=
  match saved with
  | .seam .. => value
  | _ => 0

/-- The seam selector reads exactly the value at the retained checked omission. -/
public theorem seamValue_eq (saved : Coverage inspection axis index) (value : Rational) :
    saved.seamValue value = if saved.isSeam then value else 0 := by
  cases saved <;> rfl

/-- Select an omitted source value only at an actual interior omission. -/
public def interiorValue (saved : Coverage inspection axis index) (value : Rational) : Rational :=
  match saved with
  | .interior .. => value
  | _ => 0

/-- The two checked classes partition the actual omitted value at this exact original rectangle. -/
public theorem value_eq (saved : Coverage inspection axis index) (value : Rational) :
    (if inspection.grid.omits axis index then value else 0) =
      saved.seamValue value + saved.interiorValue value := by
  cases saved with
  | retained included =>
    rw [ite_eq_right (fun omitted => Bool.false_ne_true (included.symm.trans omitted))]
    change (0 : Rational) = 0 + 0
    decide +kernel
  | seam omitted side member =>
    rw [ite_eq_left omitted]
    change value = value + 0
    ring1
  | interior omitted away =>
    rw [ite_eq_left omitted]
    change value = 0 + value
    ring1

end Coverage

namespace CoverageTable

/-- Fold the actual omitted seam values in their original chart and rectangle order. -/
public def seamSum (table : CoverageTable inspection)
    (value : Fin 3 → Fin (cells (depth + 1) target).length → Rational) : Rational :=
  sumFin fun axis => sumFin fun index => ((table.get axis).get index).seamValue (value axis index)

/-- Fold the actual omitted interior values in their original chart and rectangle order. -/
public def interiorSum (table : CoverageTable inspection)
    (value : Fin 3 → Fin (cells (depth + 1) target).length → Rational) : Rational :=
  sumFin fun axis => sumFin fun index => ((table.get axis).get index).interiorValue (value axis index)

/-- Every actual failed original rectangle is counted exactly once across the two classes. -/
public theorem omittedSum_eq (table : CoverageTable inspection)
    (value : Fin 3 → Fin (cells (depth + 1) target).length → Rational) :
    (sumFin fun axis => sumFin fun index => if inspection.grid.omits axis index then value axis index else 0) =
      table.seamSum value + table.interiorSum value := by
  unfold seamSum interiorSum
  rw [← sumFin_add]
  apply sumFin_congr
  intro axis
  rw [← sumFin_add]
  exact sumFin_congr fun index => ((table.get axis).get index).value_eq (value axis index)

/-- A common local rate times target content pays the exact seam portion, even with interior failures. -/
public theorem seamSum_le_content (table : CoverageTable inspection)
    (value : Fin 3 → Fin (cells (depth + 1) target).length → Rational) (rate : Rational)
    (nonnegative : 0 ≤ rate)
    (bounded : ∀ axis j, ((table.get axis).get j).isSeam = true →
      value axis j ≤ rate * boxContent ((cells (depth + 1) target).get j)) :
    table.seamSum value ≤ rate * (12 * boxContent target * (1 / 2 : Rational) ^ (depth + 1)) := by
  let area := fun axis j => if ((table.get axis).get j).isSeam then
    boxContent ((cells (depth + 1) target).get j) else 0
  let limit := 4 * boxContent target * (1 / 2 : Rational) ^ (depth + 1)
  have localBound (axis : Fin 3) (j : Fin (cells (depth + 1) target).length) :
      ((table.get axis).get j).seamValue (value axis j) ≤ rate * area axis j := by
    rw [Coverage.seamValue_eq]
    unfold area
    by_cases selected : ((table.get axis).get j).isSeam = true
    · rw [ite_eq_left selected, ite_eq_left selected]
      exact bounded axis j selected
    · rw [ite_eq_right selected, ite_eq_right selected, Fraction.Field.mul_zero_direct]
  have areaBound (axis : Fin 3) : sumFin (area axis) ≤ limit :=
    selectedContent_le_boundary (depth + 1) target (fun j => ((table.get axis).get j).isSeam)
      (fun j => ((table.get axis).get j).seam_member)
  unfold seamSum
  calc
    _ ≤ sumFin (fun axis => sumFin (fun j => rate * area axis j)) :=
      sumFin_le (fun axis => sumFin_le (localBound axis))
    _ = rate * sumFin (fun axis => sumFin (area axis)) :=
      (sumFin_congr (fun axis => sumFin_mul_left rate (area axis))).trans (sumFin_mul_left _ _)
    _ ≤ rate * (sumFin fun _ : Fin 3 => limit) :=
      Arithmetic.mul_le_mul_of_nonneg_left_direct (sumFin_le areaBound) nonnegative
    _ = _ := by rw [sum_constant]; change rate * ((3 : Rational) * limit) = _; unfold limit; ring1

end CoverageTable

end Purelib.Geometry.Surfaces.Implicit.GaussMap.Census.Named.AtlasGrid.Inspection
