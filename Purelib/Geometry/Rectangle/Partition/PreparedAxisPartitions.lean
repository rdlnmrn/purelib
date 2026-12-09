module
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Data.List.Membership
public import Purelib.Algebra.FiniteSum.Rational.Squares
import Purelib.Data.List.Sort.RationalKey.Basic
public import Purelib.Data.List.Map
import Purelib.Data.List.Pairwise
public import Purelib.Data.List.Search
public import Purelib.Data.List.Filter
import Purelib.Polynomial.Geometry.Grid.Incidence
import Purelib.Data.Rat.Fraction

import Purelib.Polynomial.Geometry.Grid.AxisWalks
import Purelib.Polynomial.Geometry.Grid.ClearGrid
public import Purelib.Polynomial.Geometry.Grid.Axis.Span
public import Purelib.Polynomial.Geometry.Grid.AxisNeighbors
import Init.Data.List.Lemmas
import Init.Prelude
import Mathlib.Order.Basic
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Order.Defs.PartialOrder
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Tactic.Ring
import Purelib.Tactic.QuotientFreeOmega

/-!
# Finite interval partitions containing prescribed rational cuts

Sort and deduplicate the in-range cuts together with the two endpoints.
The cached adjacent intervals cover the entire original interval, retain
every requested in-range coordinate as an endpoint, and preserve total
width exactly. Out-of-range cuts are excluded by an exact membership law.
-/

namespace Purelib.Geometry.Rectangle

open Purelib
open Purelib.Algebra.FiniteSum.Rational
open Purelib.Data.List.Sort
open Purelib.Data.Rat
open Purelib.Polynomial.Geometry.Grid
open Purelib.Polynomial.Geometry.Grid.Axis.Full.Interval
open Purelib.Polynomial.Geometry.Grid.ClearGrid
open _root_.Purelib.Polynomial.Geometry.Grid renaming ClearGrid -> Grid
open Purelib.Data.List

namespace Partition.PreparedAxisPartitions

/-- The rational coordinate type of the axis partition. -/
public abbrev Coordinate := Fraction.Rational
/-- A proper coordinate interval with the identity key. -/
public abbrev Interval := Grid.Interval (id : Coordinate →
  Coordinate)

end Partition.PreparedAxisPartitions

open Purelib.Polynomial.Geometry.Grid.AxisWalks (IncreasingWalk)
open Purelib.Polynomial.Geometry.Grid.Axis.Full.Interval (Span)
open Purelib.Algebra.FiniteSum.Rational.Squares (coordinateSum)

namespace Partition.PreparedAxisPartitions

/-- Sorted insertion adds at most one coordinate.

The original insertion either keeps an equal coordinate, prepends a new one, or
recurses into the unchanged tail. These cases add at most one entry. -/
private theorem insert_length (point : Coordinate) (points : List
  Coordinate) :
    (RationalKey.Basic.insert id point points).length ≤ points.length + 1 := by
  induction points with
  | nil => exact le_rfl
  | cons head tail ih =>
      unfold RationalKey.Basic.insert
      split
      · exact le_rfl
      · split
        · simpa only [List.length_cons] using Nat.succ_le_succ ih
        · exact Nat.le_succ _

/-- Sorting and deduplicating cannot increase the coordinate count.

Each retained tail is sorted before inserting the displayed head. The insertion
bound accounts for at most one entry per original occurrence. -/
public theorem sort_length (points : List Coordinate) : (RationalKey.Basic.sort id points).length
  ≤ points.length := by
  induction points with
  | nil => exact le_rfl
  | cons head tail ih => exact (insert_length head _).trans (Nat.succ_le_succ ih)

/-- A strictly ordered coordinate list has one fewer adjacent intervals.

A nonempty strictly ordered axis contributes one adjacent interval per
following coordinate. Empty and singleton axes retain zero intervals. -/
public theorem adjacent_length (points : List Coordinate) (ordered : points.Pairwise (fun first
  last => first < last)) :
    (Interval.adjacent (key := id) points ordered).length = points.length - 1 := by
  induction points with
  | nil => rfl
  | cons first rest ih =>
      cases rest with
      | nil => rfl
      | cons next tail =>
          change (Interval.adjacent (key := id) (next :: tail) _).length + 1 = _
          rw [ih]
          simp only [List.length_cons]
          omega

end Partition.PreparedAxisPartitions

set_option genInjectivity false in
/-- Ordering, membership, interval-construction, count and covering-walk laws for an axis partition. -/
public structure AxisPartitionLaws (lower upper : Partition.PreparedAxisPartitions.Coordinate)
    (cuts : List Partition.PreparedAxisPartitions.Coordinate)
    (coordinates : List Partition.PreparedAxisPartitions.Coordinate)
    (intervals : List Partition.PreparedAxisPartitions.Interval)
    (count : Nat) (walk : IncreasingWalk intervals lower upper) : Prop where
  /-- The original lower endpoint is strictly below the upper endpoint. -/
  proper : lower < upper
  /-- The cached coordinates are strictly increasing. -/
  ordered : coordinates.Pairwise (fun first last => first < last)
  /-- Exactly the endpoints and requested in-range cuts occur in the coordinate cache. -/
  coordinates_spec : ∀ point, point ∈ coordinates ↔
    point = lower ∨ point = upper ∨ (point ∈ cuts ∧ lower ≤ point ∧ point ≤ upper)
  /-- The interval cache is the adjacent-interval construction on the coordinates. -/
  intervals_eq : intervals = Interval.adjacent coordinates ordered
  /-- The cached count is the actual interval-list length. -/
  count_eq : count = intervals.length
  /-- The number of intervals is at most one more than the number of requested cuts. -/
  count_le : count ≤ cuts.length + 1
  /-- The covering walk traverses exactly the cached interval list. -/
  walk_edges : walk.edges = intervals

set_option genInjectivity false in
/-- Both geometry and counts are retained as data. The exact coordinate membership
law also admits independently generated sorted caches. -/
public structure AxisPartition (lower upper : Partition.PreparedAxisPartitions.Coordinate)
    (cuts : List Partition.PreparedAxisPartitions.Coordinate) where
  /-- The cached sorted list of endpoints and in-range cuts. -/
  coordinates : List Partition.PreparedAxisPartitions.Coordinate
  /-- The cached adjacent intervals. -/
  intervals : List Partition.PreparedAxisPartitions.Interval
  /-- The cached number of intervals. -/
  count : Nat
  /-- An increasing walk covering the original interval with retained intervals. -/
  walk : IncreasingWalk intervals lower upper
  /-- Ordering, membership, interval-construction, count and covering-walk laws. -/
  laws : AxisPartitionLaws lower upper cuts coordinates intervals count walk

constructive_injectivity AxisPartition

namespace AxisPartition

open Partition.PreparedAxisPartitions renaming Interval → PartitionCell
open Partition.PreparedAxisPartitions (Coordinate)

/-- The original lower endpoint is strictly below the upper endpoint. -/
public theorem proper {lower upper : Coordinate} {cuts : List Coordinate}
    (partition : AxisPartition lower upper cuts) : lower < upper :=
  partition.laws.proper

/-- The cached coordinates are strictly increasing. -/
public theorem ordered {lower upper : Coordinate} {cuts : List Coordinate}
    (partition : AxisPartition lower upper cuts) :
    partition.coordinates.Pairwise (fun first last => first < last) :=
  partition.laws.ordered

/-- Exactly the endpoints and requested in-range cuts occur in the coordinate cache. -/
public theorem coordinates_spec {lower upper : Coordinate} {cuts : List Coordinate}
    (partition : AxisPartition lower upper cuts) :
    ∀ point, point ∈ partition.coordinates ↔
      point = lower ∨ point = upper ∨ (point ∈ cuts ∧ lower ≤ point ∧ point ≤ upper) :=
  partition.laws.coordinates_spec

/-- The interval cache is the adjacent-interval construction on the coordinates. -/
public theorem intervals_eq {lower upper : Coordinate} {cuts : List Coordinate}
    (partition : AxisPartition lower upper cuts) :
    partition.intervals = Interval.adjacent partition.coordinates partition.ordered :=
  partition.laws.intervals_eq

/-- The cached count is the actual interval-list length. -/
public theorem count_eq {lower upper : Coordinate} {cuts : List Coordinate}
    (partition : AxisPartition lower upper cuts) :
    partition.count = partition.intervals.length :=
  partition.laws.count_eq

/-- The number of intervals is at most one more than the number of requested cuts. -/
public theorem count_le {lower upper : Coordinate} {cuts : List Coordinate}
    (partition : AxisPartition lower upper cuts) :
    partition.count ≤ cuts.length + 1 :=
  partition.laws.count_le

/-- The covering walk traverses exactly the cached interval list. -/
public theorem walk_edges {lower upper : Coordinate} {cuts : List Coordinate}
    (partition : AxisPartition lower upper cuts) :
    partition.walk.edges = partition.intervals :=
  partition.laws.walk_edges

/-- Adopt the same original partition through equality of its retained requested cut lists. -/
@[expose] public def reindex {lower upper : Partition.PreparedAxisPartitions.Coordinate}
    {first last : List Partition.PreparedAxisPartitions.Coordinate}
    (partition : AxisPartition lower upper first) (same : first = last) : AxisPartition lower upper last :=
  same ▸ partition

/-- Changing only the equal cut-list index preserves the actual original cached cell count. -/
public theorem reindex_count {lower upper : Partition.PreparedAxisPartitions.Coordinate}
    {first last : List Partition.PreparedAxisPartitions.Coordinate}
    (partition : AxisPartition lower upper first) (same : first = last) :
    (partition.reindex same).count = partition.count := by
  cases same
  rfl

/-- Changing only the equal cut-list index preserves every original cached interval occurrence in order. -/
public theorem reindex_intervals {lower upper : Partition.PreparedAxisPartitions.Coordinate}
    {first last : List Partition.PreparedAxisPartitions.Coordinate}
    (partition : AxisPartition lower upper first) (same : first = last) :
    (partition.reindex same).intervals = partition.intervals := by
  cases same
  rfl

variable {lower upper : Partition.PreparedAxisPartitions.Coordinate} {cuts : List
  Partition.PreparedAxisPartitions.Coordinate}

/-- Consecutive adjacent intervals share their common endpoint.

The later-index bound selects two consecutive intervals of the original
adjacent construction. Their stored common coordinate is unchanged by the
recursive tail. -/
private theorem adjacent_consecutive (points : List Partition.PreparedAxisPartitions.Coordinate)
    (ordered : points.Pairwise (fun first last => first < last)) :
    ∀ (index : Nat)
      (later : index + 1 < (Interval.adjacent (key := id) points ordered).length),
      ((Interval.adjacent (key := id) points ordered)[index]'(Nat.lt_trans (Nat.lt_succ_self _) later)).upper =
        ((Interval.adjacent (key := id) points ordered)[index + 1]'later).lower := by
  induction points with
  | nil =>
      intro index later
      simp only [Interval.adjacent, List.length_nil] at later
      omega
  | cons first rest ih =>
      cases rest with
      | nil =>
          intro index later
          simp only [Interval.adjacent, List.length_nil] at later
          omega
      | cons second tail =>
          intro index later
          cases index with
          | zero =>
              cases tail with
              | nil =>
                  simp only [Interval.adjacent, List.length_cons, List.length_nil] at later
                  omega
              | cons third remaining => rfl
          | succ index =>
              have previous := ih (List.pairwise_cons.mp ordered).2 index (by
                simp only [Interval.adjacent, List.length_cons] at later
                omega)
              exact previous

/-- Transport consecutive-endpoint equalities across equality of interval lists.

The supplied equality identifies the entire retained interval lists. It
transports both bounded reads and their exact shared endpoint together. -/
private theorem consecutive_transport {first last : List Partition.PreparedAxisPartitions.Interval} (equal : first =
    last)
    (consecutive : ∀ (index : Nat) (later : index + 1 < first.length),
      (first[index]'(Nat.lt_trans (Nat.lt_succ_self _) later)).upper =
        (first[index + 1]'later).lower) :
    ∀ (index : Nat) (later : index + 1 < last.length),
      (last[index]'(Nat.lt_trans (Nat.lt_succ_self _) later)).upper =
        (last[index + 1]'later).lower := by
  cases equal
  exact consecutive

/-- Read the preceding original interval occurrence of a bounded consecutive-pair position. -/
@[expose] public def previousIndex (partition : AxisPartition lower upper cuts)
    (pair : Fin (partition.intervals.length - 1)) : Fin partition.intervals.length :=
  ⟨pair.val, Nat.lt_of_lt_of_le pair.isLt (Nat.sub_le partition.intervals.length 1)⟩

/-- Read the immediate following original interval occurrence of a bounded consecutive-pair position. -/
@[expose] public def nextIndex (partition : AxisPartition lower upper cuts)
    (pair : Fin (partition.intervals.length - 1)) : Fin partition.intervals.length :=
  ⟨pair.val + 1, Eq.mp (congrArg (fun total => pair.val + 1 < total)
      (Nat.sub_add_cancel (Nat.lt_of_le_of_lt (Nat.zero_le pair.val)
        (Nat.lt_of_lt_of_le pair.isLt (Nat.sub_le partition.intervals.length 1)))))
    (Nat.add_lt_add_right pair.isLt 1)⟩

/-- Consecutive retained partition intervals share an endpoint.

The interval cache equals the original adjacent construction on the cached
ordered coordinates. Transporting its two consecutive reads preserves their
common endpoint. -/
public theorem consecutive (partition : AxisPartition lower upper cuts) (index : Nat)
    (later : index + 1 < partition.intervals.length) :
    (partition.intervals[index]'(Nat.lt_trans (Nat.lt_succ_self _) later)).upper =
      (partition.intervals[index + 1]'later).lower := by
  exact consecutive_transport partition.intervals_eq.symm
    (adjacent_consecutive partition.coordinates partition.ordered) index later

/-- Construct a partition containing every in-range requested cut.

Filter the cuts to the closed interval, sort and deduplicate them with both
endpoints, and cache adjacent intervals, their count bound and their increasing
covering walk. -/
@[expose] public def build (lower upper : Partition.PreparedAxisPartitions.Coordinate) (proper :
  lower < upper) (cuts : List Partition.PreparedAxisPartitions.Coordinate) :
  AxisPartition lower upper cuts := by
  let candidates := lower :: upper :: cuts.filter (fun point => decide (lower ≤ point ∧ point ≤ upper))
  let coordinates := RationalKey.Basic.sort id candidates
  have ordered := RationalKey.Basic.pairwise_sort id candidates
  have spec (point : Partition.PreparedAxisPartitions.Coordinate) : point ∈ coordinates ↔
      point = lower ∨ point = upper ∨ (point ∈ cuts ∧ lower ≤ point ∧ point ≤ upper) := by
    have sorted := RationalKey.Basic.keys_sort id candidates point
    rewrite [Map.map_id, Map.map_id] at sorted
    constructor
    · intro member
      rcases Membership.mem_cons.mp (sorted.mp member) with atLower | member
      · exact Or.inl atLower
      · rcases Membership.mem_cons.mp member with atUpper | member
        · exact Or.inr (Or.inl atUpper)
        · obtain ⟨cutMember, accepted⟩ := Filter.mem_filter.mp member
          exact Or.inr (Or.inr ⟨cutMember, of_decide_eq_true accepted⟩)
    · intro member
      apply sorted.mpr
      rcases member with atLower | atUpper | member
      · exact Membership.mem_cons.mpr (Or.inl atLower)
      · exact Membership.mem_cons.mpr (Or.inr (Membership.mem_cons.mpr (Or.inl atUpper)))
      · exact Membership.mem_cons.mpr (Or.inr (Membership.mem_cons.mpr (Or.inr
          (Filter.mem_filter.mpr ⟨member.1, decide_eq_true member.2⟩))))
  have bounded (point : Partition.PreparedAxisPartitions.Coordinate) (member : point ∈ coordinates) :
    lower ≤ point ∧ point ≤ upper := by
    rcases (spec point).mp member with rfl | rfl | member
    · exact ⟨le_rfl, proper.le⟩
    · exact ⟨proper.le, le_rfl⟩
    · exact member.2
  have lowerMember : lower ∈ coordinates.map id := by
    rw [Map.map_id]
    exact (spec lower).mpr (Or.inl rfl)
  have upperMember : upper ∈ coordinates.map id := by
    rw [Map.map_id]
    exact (spec upper).mpr (Or.inr (Or.inl rfl))
  let span := Span.ofBounds coordinates ordered bounded lowerMember upperMember
  let intervals := Interval.adjacent coordinates ordered
  let count := intervals.length
  have countLe : count ≤ cuts.length + 1 := by
    have sorted := Partition.PreparedAxisPartitions.sort_length candidates
    have filtered := Filter.length_filter_le (fun point => decide (lower ≤ point ∧ point ≤ upper)) cuts
    change (Interval.adjacent coordinates ordered).length ≤ _
    rw [Partition.PreparedAxisPartitions.adjacent_length coordinates ordered]
    dsimp only [coordinates, candidates] at sorted ⊢
    simp only [List.length_cons] at sorted
    omega
  exact ⟨coordinates, intervals, count, span.walk ordered,
    ⟨proper, ordered, spec, rfl, rfl, countLe, span.walk_edges ordered⟩⟩

/-- The lower endpoint occurs in the retained coordinates.

The coordinate-cache specification includes the original lower endpoint
explicitly. Its membership refers to the same retained coordinate cache. -/
public theorem lower_mem (partition : AxisPartition lower upper cuts) : lower ∈ partition.coordinates
  :=
  (partition.coordinates_spec lower).mpr (Or.inl rfl)

/-- The upper endpoint occurs in the retained coordinates.

The coordinate-cache specification includes the original upper endpoint
explicitly. Its membership refers to the same retained coordinate cache. -/
public theorem upper_mem (partition : AxisPartition lower upper cuts) : upper ∈ partition.coordinates
  :=
  (partition.coordinates_spec upper).mpr (Or.inr (Or.inl rfl))

/-- Every requested cut inside the closed interval is retained.

The requested coordinate belongs to the original cut bank and lies between its
endpoints. The exact cache specification retains that same occurrence. -/
public theorem cut_mem (partition : AxisPartition lower upper cuts) {point :
  Partition.PreparedAxisPartitions.Coordinate} (member : point ∈ cuts)
    (inside : lower ≤ point ∧ point ≤ upper) : point ∈ partition.coordinates :=
  (partition.coordinates_spec point).mpr (Or.inr (Or.inr ⟨member, inside⟩))

/-- Every retained coordinate lies between the original endpoints.

The exact cache specification identifies either original endpoint or an in-
range requested coordinate. All three alternatives give the displayed closed
bounds. -/
public theorem coordinate_bounds (partition : AxisPartition lower upper cuts) {point :
  Partition.PreparedAxisPartitions.Coordinate}
    (member : point ∈ partition.coordinates) : lower ≤ point ∧ point ≤ upper := by
  rcases (partition.coordinates_spec point).mp member with rfl | rfl | member
  · exact ⟨le_rfl, partition.proper.le⟩
  · exact ⟨partition.proper.le, le_rfl⟩
  · exact member.2

/-- Every retained interval lies within the original interval.

The interval cache is exactly the retained covering walk. Its edge bounds
certify the same selected interval against the original frame endpoints. -/
public theorem interval_bounds (partition : AxisPartition lower upper cuts) {interval :
  Partition.PreparedAxisPartitions.Interval} (member : interval ∈ partition.intervals) :
    lower ≤ interval.lower ∧ interval.upper ≤ upper := by
  rw [← partition.walk_edges] at member
  exact partition.walk.edge_bounds interval member

/-- Both endpoints of an actual retained partition interval occur in the same original coordinate cache. -/
public theorem endpoints_mem (partition : AxisPartition lower upper cuts) {interval : PartitionCell}
    (member : interval ∈ partition.intervals) :
    interval.lower ∈ partition.coordinates ∧ interval.upper ∈ partition.coordinates := by
  rewrite [partition.intervals_eq] at member
  exact Interval.endpoints_mem partition.coordinates partition.ordered member

/-- Retained adjacent intervals are pairwise ordered without interior overlap.

The stored intervals are the adjacent construction on strictly ordered cached
coordinates. Their original endpoint order forbids interior overlap. -/
public theorem separated (partition : AxisPartition lower upper cuts) :
    partition.intervals.Pairwise Interval.Before := by
  rw [partition.intervals_eq]
  exact Interval.adjacent_pairwise partition.coordinates partition.ordered

/-- A strict interior point of one original separated interval identifies any other retained interval containing it. -/
private theorem interval_eq_in_separated (intervals : List PartitionCell) (ordered : intervals.Pairwise Interval.Before)
    {first last : PartitionCell} (firstMember : first ∈ intervals) (lastMember : last ∈ intervals)
    (point : Coordinate) (firstInside : first.lower < point ∧ point < first.upper)
    (lastInside : last.lower ≤ point ∧ point ≤ last.upper) : first = last := by
  induction intervals with
  | nil => exact (List.not_mem_nil firstMember).elim
  | cons head tail retained =>
      rcases Membership.mem_cons.mp firstMember with firstEq | firstMember
      · subst first
        rcases Membership.mem_cons.mp lastMember with lastEq | lastMember
        · exact lastEq.symm
        · have before := (List.pairwise_cons.mp ordered).1 last lastMember
          exact (not_lt_of_ge (before.trans lastInside.1) firstInside.2).elim
      · rcases Membership.mem_cons.mp lastMember with lastEq | lastMember
        · subst last
          have before := (List.pairwise_cons.mp ordered).1 first firstMember
          exact (not_lt_of_ge (lastInside.2.trans before) firstInside.1).elim
        · exact retained (List.pairwise_cons.mp ordered).2 firstMember lastMember

/-- The same original strict cell point uniquely identifies its containing retained partition interval. -/
public theorem interval_eq_of_interior (partition : AxisPartition lower upper cuts)
    {first last : PartitionCell} (firstMember : first ∈ partition.intervals) (lastMember : last ∈ partition.intervals)
    (point : Coordinate) (firstInside : first.lower < point ∧ point < first.upper)
    (lastInside : last.lower ≤ point ∧ point ≤ last.upper) : first = last :=
  interval_eq_in_separated partition.intervals partition.separated firstMember lastMember point firstInside lastInside

/-- Equal actual interval lower coordinates identify their same original bounded partition occurrences. -/
public theorem index_eq_of_lower (partition : AxisPartition lower upper cuts) (first last : Fin partition.count)
    (same :
      (partition.intervals[(Fin.cast partition.count_eq first).val]'(Fin.cast partition.count_eq first).isLt).lower =
      (partition.intervals[(Fin.cast partition.count_eq last).val]'(Fin.cast partition.count_eq last).isLt).lower) :
    first = last := by
  let firstIndex := Fin.cast partition.count_eq first
  let lastIndex := Fin.cast partition.count_eq last
  let firstCell := partition.intervals[firstIndex.val]'firstIndex.isLt
  let lastCell := partition.intervals[lastIndex.val]'lastIndex.isLt
  change firstCell.lower = lastCell.lower at same
  apply Fin.ext
  rcases Nat.lt_trichotomy first.val last.val with before | equal | after
  · have separate := Pairwise.pairwise_get_of_val_lt partition.separated firstIndex lastIndex before
    change firstCell.upper ≤ lastCell.lower at separate
    rewrite [← same] at separate
    exact (not_lt_of_ge separate firstCell.ordered).elim
  · exact equal
  · have separate := Pairwise.pairwise_get_of_val_lt partition.separated lastIndex firstIndex after
    change lastCell.upper ≤ firstCell.lower at separate
    rewrite [same] at separate
    exact (not_lt_of_ge separate lastCell.ordered).elim

/-- Select the same original bounded occurrence of a supplied retained partition interval.

The original membership scan compares its actual lower coordinate with
the retained lower-coordinate list. Strict original interval order
identifies the exact original interval payload at the returned index.
-/
@[expose] public def indexOf (partition : AxisPartition lower upper cuts) (interval : PartitionCell)
    (member : interval ∈ partition.intervals) :
    {index : Fin partition.count //
      partition.intervals[(Fin.cast partition.count_eq index).val]'(
        (Fin.cast partition.count_eq index).isLt) = interval} :=
  let coordinates := partition.intervals.map (fun interval => interval.lower)
  let included : interval.lower ∈ coordinates := Map.mem_map.mpr ⟨interval, member, rfl⟩
  let actual := Membership.indexOf interval.lower coordinates included
  let originalIndex := Fin.cast
    (Map.length_map (fun interval : PartitionCell => interval.lower) partition.intervals) actual
  let index := Fin.cast partition.count_eq.symm originalIndex
  ⟨index, by
    change partition.intervals[originalIndex.val]'originalIndex.isLt = interval
    have read := Membership.indexOf_getElem interval.lower coordinates included
    have lowerRead : (partition.intervals[originalIndex.val]'originalIndex.isLt).lower = interval.lower :=
      (Map.getElem_map (fun interval : PartitionCell => interval.lower) partition.intervals actual.val
        originalIndex.isLt actual.isLt).symm.trans read
    have selected := List.getElem_mem originalIndex.isLt
    have selectedOriginal := Eq.mp (congrArg
      (fun values : List PartitionCell => partition.intervals[originalIndex.val]'originalIndex.isLt ∈ values)
        partition.intervals_eq) selected
    have memberOriginal := Eq.mp (congrArg (fun values : List PartitionCell => interval ∈ values)
      partition.intervals_eq) member
    exact AxisNeighbors.eq_of_lower partition.ordered selectedOriginal memberOriginal lowerRead⟩

/-- No retained cut lies strictly inside one of the actual adjacent pieces. The
disjunction also handles cuts equal to either endpoint.

The retained coordinate occurs on the original strictly ordered axis. No
original axis occurrence lies inside one of its adjacent intervals, including
endpoint equality. -/
public theorem coordinate_outside (partition : AxisPartition lower upper cuts) {interval :
  Partition.PreparedAxisPartitions.Interval}
    (member : interval ∈ partition.intervals) {point : Partition.PreparedAxisPartitions.Coordinate} (present : point ∈
      partition.coordinates) :
    point ≤ interval.lower ∨ interval.upper ≤ point := by
  rw [partition.intervals_eq] at member
  exact Incidence.Interval.entry_side partition.coordinates partition.ordered member present

/-- Two original cached coordinates with no intervening cached coordinate are the endpoints of their containing cell.

The strict query lies in that actual coordinate gap and in the supplied
retained interval. Original coordinate separation and the supplied gap's
exhaustive coordinate condition derive both endpoint readbacks.
-/
public theorem interval_endpoints_of_gap (partition : AxisPartition lower upper cuts)
    (first last point : Coordinate) (firstMember : first ∈ partition.coordinates)
    (lastMember : last ∈ partition.coordinates)
    (outside : ∀ value ∈ partition.coordinates, value ≤ first ∨ last ≤ value)
    (between : first < point ∧ point < last) {interval : PartitionCell}
    (member : interval ∈ partition.intervals) (inside : interval.lower ≤ point ∧ point ≤ interval.upper) :
    interval.lower = first ∧ interval.upper = last := by
  have firstBefore : first ≤ interval.lower := by
    rcases partition.coordinate_outside member firstMember with before | after
    · exact before
    · exact (not_lt_of_ge (inside.2.trans after) between.1).elim
  have lastAfter : interval.upper ≤ last := by
    rcases partition.coordinate_outside member lastMember with before | after
    · exact (not_lt_of_ge (before.trans inside.1) between.2).elim
    · exact after
  have endpoints := partition.endpoints_mem member
  have lowerBefore : interval.lower ≤ first := by
    rcases outside interval.lower endpoints.1 with before | after
    · exact before
    · exact (not_lt_of_ge (after.trans inside.1) between.2).elim
  have upperAfter : last ≤ interval.upper := by
    rcases outside interval.upper endpoints.2 with before | after
    · exact (not_lt_of_ge (inside.2.trans before) between.1).elim
    · exact after
  exact ⟨Fraction.Order.Basic.le_antisymm _ _ lowerBefore firstBefore,
    Fraction.Order.Basic.le_antisymm _ _ lastAfter upperAfter⟩

/-- Every requested cut lies outside the interior of each retained interval.

Cuts below or above the original frame are already outside every retained
interval. In-range cuts occur in the coordinate cache and satisfy its adjacent-
interval separation law. -/
public theorem cut_outside (partition : AxisPartition lower upper cuts) {interval :
  Partition.PreparedAxisPartitions.Interval}
    (member : interval ∈ partition.intervals) {point : Partition.PreparedAxisPartitions.Coordinate} (present : point ∈
        cuts) :
    point ≤ interval.lower ∨ interval.upper ≤ point := by
  if below : point < lower then
    exact Or.inl (below.le.trans (partition.interval_bounds member).1)
  else if above : upper < point then
    exact Or.inr ((partition.interval_bounds member).2.trans above.le)
  else
    exact partition.coordinate_outside member (partition.cut_mem present ⟨le_of_not_gt below, le_of_not_gt above⟩)

set_option genInjectivity false in
/-- A containing interval is returned as executable data, including queries at
either outer endpoint.

The record retains the actual selected interval, its membership in the cached
partition, and closed lower and upper bounds for the supplied query. -/
public structure Located (partition : AxisPartition lower upper cuts)
  (point : Partition.PreparedAxisPartitions.Coordinate) where
  /-- An actual interval containing the query. -/ interval :
    Partition.PreparedAxisPartitions.Interval
  /-- The selected interval belongs to the retained partition. -/ member : interval ∈ partition.intervals
  /-- The query lies between the selected interval's closed endpoints. -/ inside : interval.lower ≤ point ∧ point ≤
    interval.upper

constructive_injectivity Located

/-- Scan an increasing finite walk for an interval containing the point.

Strictly ordered outer endpoints and closed point bounds ensure the scan
returns an actual interval with its membership and containment proofs. -/
@[expose] public def locateWalk (intervals : List Partition.PreparedAxisPartitions.Interval)
  (point : Partition.PreparedAxisPartitions.Coordinate) :
    {start finish : Partition.PreparedAxisPartitions.Coordinate} →
      IncreasingWalk intervals start finish → start < finish →
    start ≤ point → point ≤ finish →
      {interval : Partition.PreparedAxisPartitions.Interval // interval ∈ intervals ∧
        interval.lower ≤ point ∧ point ≤ interval.upper}
  | _, _, .nil _, proper, _, _ => (lt_irrefl _ proper).elim
  | _, _, .cons interval member tail, _, lower, upper =>
      if before : point ≤ interval.upper then ⟨interval, member, lower, before⟩
      else locateWalk intervals point tail
        ((lt_of_not_ge before).trans_le upper) (le_of_not_ge before) upper

/-- Locate a bounded coordinate in an actual retained interval.

The original increasing-walk scan returns an interval from the retained bank.
The query bounds and original proper frame certify containment at either outer
endpoint as well. -/
@[expose] public def locate (partition : AxisPartition lower upper cuts)
  (point : Partition.PreparedAxisPartitions.Coordinate) (inside : lower ≤ point ∧ point ≤ upper) :
    Located partition point :=
  let found := locateWalk partition.intervals point
    partition.walk partition.proper inside.1 inside.2
  ⟨found.val, found.property.1, found.property.2⟩

set_option genInjectivity false in
/-- A retained cut is a literal endpoint of an actual adjacent interval. The bit
says whether it is the upper endpoint.

The record retains an actual interval and a Boolean identifying its requested
lower or upper endpoint. Its exact reading equals the original cached
coordinate. -/
public structure Endpoint (partition : AxisPartition lower upper cuts)
  (point : Partition.PreparedAxisPartitions.Coordinate) where
  /-- An actual interval having the specified endpoint. -/ interval :
    Partition.PreparedAxisPartitions.Interval
  /-- The selected interval belongs to the retained partition. -/ member : interval ∈ partition.intervals
  /-- Whether the specified point is the upper endpoint. -/ high : Bool
  /-- The selected endpoint equals the requested coordinate. -/ endpoint_eq : (if high then interval.upper else
    interval.lower) = point

constructive_injectivity Endpoint

/-- An actual partition interval incident to the outer upper endpoint uses its upper-endpoint role.

Its lower endpoint cannot equal the outer upper bound: the stored proper
width would place its finish beyond the original interval bounds. This
concerns the supplied Endpoint cache and performs no neighbor scan.
-/
public theorem Endpoint.high_upper {partition : AxisPartition lower upper cuts}
    (located : Endpoint partition upper) : located.high = true := by
  cases selected : located.high with
  | false =>
      have lowerEq : located.interval.lower = upper := by
        have equal := located.endpoint_eq
        rewrite [selected] at equal
        exact equal
      have beyond : upper < located.interval.upper :=
        Eq.mp (congrArg (fun value : Partition.PreparedAxisPartitions.Coordinate =>
          value < located.interval.upper) lowerEq) located.interval.ordered
      exact False.elim ((not_lt_of_ge (partition.interval_bounds located.member).2) beyond)
  | true => rfl

/-- The supplied final-endpoint cache retains the literal original upper coordinate. -/
public theorem Endpoint.upper_eq {partition : AxisPartition lower upper cuts}
    (located : Endpoint partition upper) : located.interval.upper = upper := by
  have equal := located.endpoint_eq
  rewrite [located.high_upper] at equal
  exact equal

/-- Select an actual partition interval having the requested retained endpoint.

The neighbor construction returns the lower endpoint at the first cut and an
upper endpoint when a preceding interval is available. -/
@[expose] public def endpoint (partition : AxisPartition lower upper
  cuts) (point : Partition.PreparedAxisPartitions.Coordinate) (member : point ∈
  partition.coordinates) :
    Endpoint partition point := by
  have keyMember : point ∈ partition.coordinates.map id := by simpa only [Map.map_id] using member
  let neighbors := AxisNeighbors.neighbors point partition.coordinates partition.ordered keyMember
  cases neighbors with
  | first after _ =>
    exact ⟨after.interval, by rw [partition.intervals_eq]; exact after.member, false, after.endpoint_eq⟩
  | last before _ =>
    exact ⟨before.interval, by rw [partition.intervals_eq]; exact before.member, true, before.endpoint_eq⟩
  | interior before _ =>
    exact ⟨before.interval, by rw [partition.intervals_eq]; exact before.member, true, before.endpoint_eq⟩
  | singleton only =>
      exact (partition.proper.ne ((only lower partition.lower_mem).trans (only upper partition.upper_mem).symm)).elim

/-- Retain the whole original first-occurrence scan locating this actual adjacent interval by its lower key.

Strict ordered adjacency makes the lower key unique in the SAME original
interval bank. The scan is new finite metadata work; it does not acquire
or classify an interval and preserves its complete stored payload.
-/
public def intervalPosition (partition : AxisPartition lower upper cuts)
    (interval : Partition.PreparedAxisPartitions.Interval) (member : interval ∈ partition.intervals) :
    {selected : Search.Occurrence (fun entry : Partition.PreparedAxisPartitions.Interval =>
      entry.lower = interval.lower) partition.intervals //
      Search.firstOccurrence (fun entry => entry.lower = interval.lower) (fun _ => inferInstance)
        partition.intervals = some selected} :=
  Search.firstAccepted (fun entry => entry.lower = interval.lower) (fun _ => inferInstance)
    partition.intervals ⟨interval, member, rfl⟩

/-- Original ordered-adjacent uniqueness identifies the complete selected interval, not merely its lower coordinate. -/
public theorem intervalOccurrence_entry_eq (partition : AxisPartition lower upper cuts)
    (interval : Partition.PreparedAxisPartitions.Interval) (member : interval ∈ partition.intervals)
    (selected : Search.Occurrence (fun entry : Partition.PreparedAxisPartitions.Interval =>
      entry.lower = interval.lower) partition.intervals) : selected.entry = interval :=
  AxisNeighbors.eq_of_lower partition.ordered
    (Eq.mp (congrArg (fun intervals => selected.entry ∈ intervals) partition.intervals_eq) selected.member)
    (Eq.mp (congrArg (fun intervals => interval ∈ intervals) partition.intervals_eq) member) selected.accepted

/-- Select the actual following interval at a retained coordinate before the final endpoint.

The original finite neighbor worker returns the literal adjacent interval.
Its maximum and singleton cases contradict the strict outer bound; no
proposition witness is extracted to choose runtime geometry. -/
public def following (partition : AxisPartition lower upper cuts)
    (point : Partition.PreparedAxisPartitions.Coordinate) (member : point ∈ partition.coordinates)
    (before : point < upper) : AxisNeighbors.AtEndpoint partition.intervals point false := by
  have keyMember : point ∈ partition.coordinates.map id := by
    simpa only [Map.map_id] using member
  let neighbors := AxisNeighbors.neighbors point partition.coordinates partition.ordered keyMember
  cases neighbors with
  | first after _ =>
      exact ⟨after.interval, partition.intervals_eq.symm ▸ after.member, after.endpoint_eq⟩
  | last _ maximum => exact (not_lt_of_ge (maximum upper partition.upper_mem) before).elim
  | interior _ after =>
      exact ⟨after.interval, partition.intervals_eq.symm ▸ after.member, after.endpoint_eq⟩
  | singleton only => exact (before.ne (only upper partition.upper_mem).symm).elim

/-- Sum the widths of a finite interval list.

The finite structural coordinate sum accumulates each retained interval width
in list order. The empty interval bank contributes zero. -/
@[expose] public def widthSum (intervals : List Partition.PreparedAxisPartitions.Interval) :
  Partition.PreparedAxisPartitions.Coordinate := coordinateSum (intervals.map fun interval => interval.upper -
      interval.lower)

/-- The widths along an increasing walk telescope to its endpoint difference.

Each walk step retains the interval ending where the remaining walk begins.
Scalar addition telescopes those displayed widths to the original endpoint
difference. -/
private theorem widthSum_walk {intervals : List Partition.PreparedAxisPartitions.Interval} :
    {start finish : Partition.PreparedAxisPartitions.Coordinate} → (walk : IncreasingWalk intervals start
        finish) →
      widthSum walk.edges = finish - start
  | _, _, .nil _ => by change (0 : Partition.PreparedAxisPartitions.Coordinate) = _ - _; ring1
  | _, _, .cons interval _ tail => by
      change interval.upper - interval.lower + widthSum tail.edges = _
      rw [widthSum_walk tail]
      simp only [id_eq]
      ring1

/-- The retained interval widths sum to the original interval width.

The cached interval list is the exact edge list of the retained covering walk.
Its scalar width sum therefore reaches the original frame endpoints. -/
public theorem widthSum_eq (partition : AxisPartition lower upper cuts) :
  widthSum partition.intervals = upper - lower := by
  rw [← partition.walk_edges]
  exact widthSum_walk partition.walk

end AxisPartition

end Purelib.Geometry.Rectangle
