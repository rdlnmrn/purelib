module

public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Neighborhood.Section
import Purelib.Data.List.Flatten
import Purelib.Data.List.Map
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Search
import Purelib.Data.Rat.List.Minimum
import Purelib.Data.Rat.Fraction.Order.Arithmetic

/-! # Common clearance of the retained graph coverage bank -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph.Patch.NeighborhoodScale

open Purelib.Data.List (mem_flatten_of_mem)
open Purelib.Data.List.Map (mem_map mem_map_of_mem)
open Purelib.Data.List.OfFn.Basic (mem_ofFn)
open Purelib.Data.List.Search (firstAccepted)
open Purelib.Data.Rat.List.Minimum (positiveMinimum positiveMinimum_le_of_mem)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Space (Box)
open Purelib.Polynomial.Multivariate (Sparse)

variable {equation : Sparse Rational 3} {outer : Box} {request : NeighborhoodScale equation outer}
  {partition : outer.Partition} {sections : SectionVolume equation partition}

set_option genInjectivity false in
/-- A common positive spatial buffer paid by all of the actual retained chart boxes.

The original leaf and tetrahedron select the same cached coverage
result, including every mixed cell. Signed exclusions impose only the
unit initial bound used by the finite minimum.
-/
public structure PartitionBuffer (covered : PartitionCover request sections) where
  /-- The paid common rational buffer. -/
  gap : Rational
  /-- The same buffer is strictly positive. -/
  positive : 0 < gap
  /-- Every original retained row pays this buffer. -/
  paid : ∀ leaf index, gap ≤ ((covered.get leaf).get index).refinementClearance

namespace PartitionBuffer

set_option genInjectivity false in
/-- Measure the actual stored chart coverage and retain an exact unbuffered original row if one occurs. -/
public inductive Outcome (covered : PartitionCover request sections) where
  /-- The complete original bank pays one positive common buffer. -/
  | ready (buffer : PartitionBuffer covered)
  /-- The selected original row has zero exact clearance to one of its chart walls. -/
  | touches (leaf : Fin partition.leaves.length) (index : Fin 6)
      (zero : ((covered.get leaf).get index).refinementClearance = 0)

set_option genInjectivity false in
/-- Cache one exact clearance reading with both original indices. -/
private structure Reading (covered : PartitionCover request sections) where
  /-- The original leaf of the graph coverage bank. -/
  leaf : Fin partition.leaves.length
  /-- The original tetrahedron within that leaf. -/
  index : Fin 6
  /-- The exact retained clearance of the chart relative to its original cell. -/
  gap : Rational
  /-- The stored clearance uses the same original graph coverage row. -/
  gap_eq : gap = ((covered.get leaf).get index).refinementClearance

/-- Read one original leaf row and measure each retained tetrahedron once. -/
private def row (covered : PartitionCover request sections) (leaf : Fin partition.leaves.length) :
    List (Reading covered) :=
  let cells := covered.get leaf
  List.ofFn fun index => ⟨leaf, index, (cells.get index).refinementClearance, rfl⟩

/-- The ordered list of exact clearance readings from all original leaf rows. -/
private def readings (covered : PartitionCover request sections) : List (Reading covered) :=
  (List.ofFn (row covered)).flatten

/-- Both original indices have their exact clearance entry in the retained list. -/
private theorem reading_mem (covered : PartitionCover request sections) (leaf : Fin partition.leaves.length)
    (index : Fin 6) :
    (⟨leaf, index, ((covered.get leaf).get index).refinementClearance, rfl⟩ : Reading covered) ∈ readings covered :=
  mem_flatten_of_mem (mem_ofFn.mpr ⟨leaf, rfl⟩) (mem_ofFn.mpr ⟨index, rfl⟩)

/-- If the retained finite minimum is nonpositive, an original reading must be nonpositive. -/
private theorem exists_nonpositive {covered : PartitionCover request sections} :
    (saved : List (Reading covered)) → positiveMinimum (saved.map Reading.gap) ≤ 0 →
      ∃ reading ∈ saved, reading.gap ≤ 0
  | [], low => False.elim ((show (0 : Rational) < 1 by decide +kernel).2 low)
  | first :: rest, low => by
    change min first.gap (positiveMinimum (rest.map Reading.gap)) ≤ 0 at low
    if bad : first.gap ≤ 0 then
      exact ⟨first, List.Mem.head rest, bad⟩
    else if tailBad : positiveMinimum (rest.map Reading.gap) ≤ 0 then
      obtain ⟨reading, member, failed⟩ := exists_nonpositive rest tailBad
      exact ⟨reading, List.Mem.tail first member, failed⟩
    else
      exact ((Basic.lt_min (Arithmetic.lt_of_not_ge_direct bad)
        (Arithmetic.lt_of_not_ge_direct tailBad)).2 low).elim

/-- Compute one common buffer from the entire actual original coverage bank.

Each endpoint measurement is retained for the finite minimum and any
failure diagnosis. A refusal identifies the original first zero-gap row;
its weak whole-cell coverage remains available.
-/
public def inspect (covered : PartitionCover request sections) : Outcome covered := by
  let saved := readings covered
  let gap := positiveMinimum (saved.map Reading.gap)
  if positive : 0 < gap then
    refine .ready ⟨gap, positive, fun leaf index => ?_⟩
    exact positiveMinimum_le_of_mem (mem_map_of_mem (reading_mem covered leaf index))
  else
    let failed := firstAccepted (fun reading : Reading covered => reading.gap ≤ 0)
      (fun _ => inferInstance) saved (exists_nonpositive saved (Arithmetic.le_of_not_gt_direct positive))
    let entry := failed.val.entry
    have low : ((covered.get entry.leaf).get entry.index).refinementClearance ≤ 0 :=
      entry.gap_eq ▸ failed.val.accepted
    have nonnegative := ((covered.get entry.leaf).get entry.index).refinementClearance_nonneg
    exact .touches entry.leaf entry.index (Basic.le_antisymm _ _ low nonnegative)

end PartitionBuffer

end Purelib.Geometry.Surfaces.Implicit.Graph.Patch.NeighborhoodScale
