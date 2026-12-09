module

public import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Grid
public import Purelib.Integration.Box.Common
public import Purelib.CCL.Progressive.IntegrationPrograms
import Purelib.Integration.Partition.Uniform.Grid
public import Purelib.Data.List.GetD
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Flatten
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Data.Rat.Grid.Uniform

open Purelib.Data

/-!
# Original sector grids as Cartesian partitions

The positive original grid determines the two normalized unit partitions used
by Cartesian common refinement. Their interval occurrences retain the same
bounded coordinate indices and endpoints as the original sector squares.
-/

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic.Sector.Grid

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.List
open Purelib.Integration.Partition
open Purelib.Integration.Partition.Unit
open Purelib.Integration.Partition.Uniform
open Purelib.CCL.Progressive

/-- The original positive grid's normalized coordinate partition. -/
@[expose] def coordinatePartition (n : Nat) : Normalized :=
  Normalized.ofRequest (IntegrationPrograms.uniformCuts (n - 1))

/-- Both Cartesian axes use the actual original coordinate partition. -/
@[expose] def productPartition (n : Nat) : Integration.Box.Common.ProductPartition :=
  ⟨coordinatePartition n, coordinatePartition n⟩

/-- The Cartesian partition determined by this retained original boundary grid. -/
@[expose] def BoundaryGrid.productPartition {n : Nat} (_grid : BoundaryGrid n) :
    Integration.Box.Common.ProductPartition := Grid.productPartition n

/-- Compute the actual common children of two retained original boundary grids. -/
@[expose] def BoundaryGrid.common {n m : Nat} (left : BoundaryGrid n) (right : BoundaryGrid m) :=
  Integration.Box.Common.entries left.productPartition right.productPartition

/-- The original coordinate interval with its two grid-node endpoints. -/
@[expose] def coordinateInterval {n : Nat} (index : Fin n) : Interval :=
  ⟨lower index, upper index⟩

/-- Reading a consecutive interval chain preserves each original natural index. -/
private theorem consecutive_read (denominator : Nat) : ∀ (count start index : Nat),
    index ≤ count →
    Purelib.Data.List.getElem?
      (Interval.intervalsBetween (Rat.Grid.Uniform.point denominator start)
        (Rat.Grid.Uniform.point denominator (start + count + 1))
        (Rat.Grid.Uniform.nodes denominator start count)) index =
      some ⟨Rat.Grid.Uniform.point denominator (start + index),
        Rat.Grid.Uniform.point denominator (start + index + 1)⟩
  | 0, start, 0, _ => by rw [Nat.add_zero]; rfl
  | 0, _, index + 1, bounded => (Nat.not_succ_le_zero index bounded).elim
  | count + 1, start, 0, _ => by rw [Nat.add_zero]; rfl
  | count + 1, start, index + 1, bounded => by
      have tailBound : index ≤ count := Nat.le_of_succ_le_succ bounded
      have tail := consecutive_read denominator count (start + 1) index tailBound
      have endpoint : start + (count + 1) + 1 = (start + 1) + count + 1 := by omega0
      have first : start + (index + 1) = (start + 1) + index := by omega0
      change Purelib.Data.List.getElem?
        (Interval.intervalsBetween (Rat.Grid.Uniform.point denominator (start + 1))
          (Rat.Grid.Uniform.point denominator (start + (count + 1) + 1))
          (Rat.Grid.Uniform.nodes denominator (start + 1) count)) index = _
      rw [endpoint, first]
      exact tail

/-- The coordinate partition reads the original interval at its original bounded index. -/
theorem coordinatePartition_read {n : Nat} (positive : 0 < n) (index : Fin n) :
    Purelib.Data.List.getElem? (coordinatePartition n).intervals index.val =
      some (coordinateInterval index) := by
  cases n with
  | zero => exact (Nat.not_lt_zero 0 positive).elim
  | succ extra =>
      change Purelib.Data.List.getElem?
        (Normalized.ofRequest (IntegrationPrograms.uniformCuts extra)).intervals index.val = _
      rw [Uniform.Grid.uniform_intervals, Nat.zero_add]
      have result := consecutive_read (extra + 1) extra 0 index.val (Nat.le_of_lt_succ index.isLt)
      rw [Nat.zero_add, Nat.zero_add] at result
      change Purelib.Data.List.getElem? _ index.val = some
        (⟨lower index, upper index⟩ : Interval)
      convert result using 1
      unfold lower upper Approximation.Rational.Grid.Unit.node Rat.Grid.Uniform.point
      rw [Data.Rat.Fraction.Arithmetic.normalizedDiv_eq,
        Data.Rat.Fraction.Arithmetic.normalizedDiv_eq]
      rfl

/-- The original positive grid has exactly one retained interval per coordinate index. -/
theorem coordinatePartition_length {n : Nat} (positive : 0 < n) :
    (coordinatePartition n).intervals.length = n := by
  cases n with
  | zero => exact (Nat.not_lt_zero 0 positive).elim
  | succ extra =>
      change (Normalized.ofRequest (IntegrationPrograms.uniformCuts extra)).intervals.length = extra + 1
      rw [Uniform.Grid.uniform_intervals, Interval.intervalsBetween_length, Rat.Grid.Uniform.nodes_length]

/-- The retained coordinate partition is the ordered table of all original coordinate intervals. -/
theorem coordinatePartition_intervals {n : Nat} (positive : 0 < n) :
    (coordinatePartition n).intervals = List.ofFn (fun index : Fin n => coordinateInterval index) := by
  let intervals := (coordinatePartition n).intervals
  have size : n = intervals.length := (coordinatePartition_length positive).symm
  calc
    intervals = List.ofFn (fun index : Fin intervals.length => intervals[index.val]'index.isLt) :=
      (OfFn.Basic.ofFn_getElem intervals).symm
    _ = List.ofFn (fun index : Fin n => coordinateInterval index) := by
      apply OfFn.Basic.ofFn_congr_size size.symm
      intro first second same
      have read := Purelib.Data.List.getElem?_eq_getElem intervals first.val first.isLt
      have original := coordinatePartition_read positive second
      change Purelib.Data.List.getElem? intervals second.val = _ at original
      rw [← same] at original
      exact Option.some.inj (read.symm.trans original)

/-- The original square enumeration reads the exact Cartesian interval products in its own order.

The first original coordinate varies in the outer loop. Each factor is an
occurrence from the actual normalized coordinate partition, with no change of
physical axes or replacement of the original square table. -/
theorem squares_intervals {n : Nat} (positive : 0 < n) :
    (squares n).map (fun index => (coordinateInterval index.1, coordinateInterval index.2)) =
      (coordinatePartition n).intervals.flatMap (fun first =>
        (coordinatePartition n).intervals.map (fun second => (first, second))) := by
  rw [coordinatePartition_intervals positive]
  unfold squares
  rw [Purelib.Data.List.Flatten.flatMap_eq, Purelib.Data.List.Flatten.map_flatten]
  apply congrArg List.flatten
  rw [OfFn.Basic.map_ofFn, OfFn.Basic.map_ofFn]
  apply OfFn.Basic.ofFn_congr
  intro first
  change (List.ofFn (fun second : Fin n => (first, second))).map
      (fun index => (coordinateInterval index.1, coordinateInterval index.2)) =
    (List.ofFn (fun second : Fin n => coordinateInterval second)).map
      (fun second => (coordinateInterval first, second))
  rw [OfFn.Basic.map_ofFn, OfFn.Basic.map_ofFn]
  rfl

/-- An original interval owner supplies its same bounded sector-grid coordinate. -/
@[expose] def ownerIndex {n : Nat} (positive : 0 < n) {child : Interval}
    (owner : Ownership.IntervalOwner (coordinatePartition n).intervals child) : Fin n :=
  ⟨owner.index, by
    have bounded := Purelib.Data.List.index_lt_length_of_getElem?
      (coordinatePartition n).intervals owner.index owner.parent owner.at_index
    rw [coordinatePartition_length positive] at bounded
    exact bounded⟩

/-- The owner's cached interval is exactly the original interval at its retained index. -/
theorem owner_parent {n : Nat} (positive : 0 < n) {child : Interval}
    (owner : Ownership.IntervalOwner (coordinatePartition n).intervals child) :
    owner.parent = coordinateInterval (ownerIndex positive owner) := by
  apply Option.some.inj
  exact owner.at_index.symm.trans (coordinatePartition_read positive (ownerIndex positive owner))

/-- Each common child retains the original left grid's actual square index. -/
@[expose] def leftIndex {n m : Nat} (positive : 0 < n)
    (entry : Integration.Box.Common.Entry (productPartition n) (productPartition m)) : Index n :=
  (ownerIndex positive entry.horizontal.val.leftOwner,
    ownerIndex positive entry.vertical.val.leftOwner)

/-- Each common child retains the original right grid's actual square index. -/
@[expose] def rightIndex {n m : Nat} (positive : 0 < m)
    (entry : Integration.Box.Common.Entry (productPartition n) (productPartition m)) : Index m :=
  (ownerIndex positive entry.horizontal.val.rightOwner,
    ownerIndex positive entry.vertical.val.rightOwner)

/-- Both original left-axis parent intervals read the endpoints of the same retained square index. -/
theorem left_parents {n m : Nat} (positive : 0 < n)
    (entry : Integration.Box.Common.Entry (productPartition n) (productPartition m)) :
    entry.horizontal.val.leftOwner.parent = coordinateInterval (leftIndex positive entry).1 ∧
      entry.vertical.val.leftOwner.parent = coordinateInterval (leftIndex positive entry).2 :=
  ⟨owner_parent positive entry.horizontal.val.leftOwner, owner_parent positive entry.vertical.val.leftOwner⟩

/-- Both original right-axis parent intervals read the endpoints of the same retained square index. -/
theorem right_parents {n m : Nat} (positive : 0 < m)
    (entry : Integration.Box.Common.Entry (productPartition n) (productPartition m)) :
    entry.horizontal.val.rightOwner.parent = coordinateInterval (rightIndex positive entry).1 ∧
      entry.vertical.val.rightOwner.parent = coordinateInterval (rightIndex positive entry).2 :=
  ⟨owner_parent positive entry.horizontal.val.rightOwner, owner_parent positive entry.vertical.val.rightOwner⟩

/-- A retained original square index is in the original circle cache exactly when its endpoint test holds. -/
theorem BoundaryGrid.mem_circleCells {n : Nat} (grid : BoundaryGrid n) (index : Index n) :
    index ∈ grid.circleCells ↔ Crossing index := by
  rw [grid.circleCells_eq, grid.cells_eq]
  exact mem_crossings index

end Purelib.Geometry.Space.Sphere.Stereographic.Sector.Grid

end
