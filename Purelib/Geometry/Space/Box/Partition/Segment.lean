module

public import Purelib.Geometry.Space.Box.Partition.Tetrahedra
public import Purelib.Geometry.Space.Box.Tetrahedra.Segment
public import Purelib.Geometry.Rectangle.Partition.PreparedAxisPartitions
public import Purelib.Geometry.Space.Tetrahedron.Fiber.Stability
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.List.Flatten
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.Rat.Interval.Bisection
import Purelib.Tactic.Ring

/-!
# A finite tetrahedron-owned split of an original rational segment

The original tetrahedra each supply a closed exact clip. Their endpoints
form the ordered clock cuts. Locating one midpoint determines a containing
original tetrahedron for the entire adjacent interval, including both ends.
-/

namespace Purelib.Geometry.Space.Box.Partition

open Purelib.Algebra.FiniteSum.Fin
open Purelib.Algebra.FiniteSum.Rational.Order (weight_sum_nonnegative)
open Purelib.Data.List
open Purelib.Data.Fin (divNat modNat divNat_mkDivMod modNat_mkDivMod)
open Purelib.Data.Rat
open Bounds.Abs (abs_mul_direct)
open Fraction (Rational)
open Fraction.Order
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Rectangle (AxisPartition)
open Purelib.Geometry.Rectangle.Partition.PreparedAxisPartitions renaming Interval → ClockCell
open Tetrahedra (Index)

variable {box : Box}

/-- The original segment point at this clock passes the indicated tetrahedron's four membership tests. -/
public abbrev SegmentContains (partition : box.Partition) (first last : Fin 3 → Rational)
    (cell : Index partition) (time : Rational) : Prop :=
  ∀ vertex, 0 ≤ (partition.leaves.get (divNat cell)).tetrahedronWeights (modNat cell)
    (segmentPoint first last time) vertex

/-- The finite ordered bank of exact original tetrahedral parameter clips. -/
public abbrev SegmentClips (partition : box.Partition) (first last : Fin 3 → Rational) (domain : Interval) :=
  DependentVector (fun cell : Index partition => domain.Clip (partition.SegmentContains first last cell))

/-- Compute the exact parameter clip at every original tetrahedron once. -/
public def clipSegment (partition : box.Partition) (first last : Fin 3 → Rational) (domain : Interval) :
    SegmentClips partition first last domain :=
  DependentVector.ofFn fun cell =>
    (partition.leaves.get (divNat cell)).clipTetrahedron (modNat cell) first last domain

namespace SegmentClips

variable {partition : box.Partition} {first last : Fin 3 → Rational} {domain : Interval}

/-- A nonempty clip contributes both of its original endpoints. -/
private def clipEndpoints {test : Rational → Prop} : domain.Clip test → List Rational
  | .empty _ => []
  | .bounded interval _ => [interval.lower, interval.upper]

/-- Enumerate the displayed clock endpoints of every nonempty original clip. -/
public def endpoints (clips : SegmentClips partition first last domain) : List Rational :=
  (List.ofFn fun cell => clipEndpoints (clips.get cell)).flatten

/-- A selected nonempty original clip contributes its two endpoints to the actual cut list. -/
private theorem endpoints_mem (clips : SegmentClips partition first last domain) (cell : Index partition)
    (interval : Interval) (exactly : ∀ time,
      interval.Contains time ↔ domain.Contains time ∧ partition.SegmentContains first last cell time)
    (selected : clips.get cell = .bounded interval exactly) :
    interval.lower ∈ clips.endpoints ∧ interval.upper ∈ clips.endpoints := by
  have member : clipEndpoints (clips.get cell) ∈ List.ofFn (fun index => clipEndpoints (clips.get index)) :=
    OfFn.Basic.mem_ofFn.mpr ⟨cell, rfl⟩
  rw [selected] at member
  change [interval.lower, interval.upper] ∈ List.ofFn (fun index => clipEndpoints (clips.get index)) at member
  exact ⟨mem_flatten_of_mem member List.mem_cons_self,
    mem_flatten_of_mem member (List.mem_cons_of_mem _ List.mem_cons_self)⟩

/-- A list containing at most two readings per entry contributes at most twice its length. -/
private theorem flatten_length_le (blocks : List (List Rational))
    (small : ∀ entry ∈ blocks, entry.length ≤ 2) : blocks.flatten.length ≤ 2 * blocks.length := by
  induction blocks with
  | nil => exact Nat.zero_le _
  | cons head tail remaining =>
    have count := Nat.add_le_add (small head List.mem_cons_self)
      (remaining fun entry member => small entry (List.mem_cons_of_mem head member))
    change (head ++ List.flatten tail).length ≤ 2 * (tail.length + 1)
    rw [List.length_append, Nat.mul_succ, Nat.add_comm (2 * tail.length) 2]
    exact count

/-- Each original tetrahedral clip contributes at most two cuts. -/
public theorem endpoints_length_le {domain : Interval} (clips : SegmentClips partition first last domain) :
    clips.endpoints.length ≤ 2 * (partition.leaves.length * 6) := by
  unfold endpoints
  apply (flatten_length_le _ ?_).trans_eq
  · rw [OfFn.Basic.length_ofFn]
  · intro entry member
    obtain ⟨cell, original⟩ := OfFn.Basic.mem_ofFn.mp member
    rw [← original]
    cases clips.get cell with
    | empty _ => exact Nat.zero_le _
    | bounded _ _ => exact Nat.le_refl _

end SegmentClips

set_option genInjectivity false in
/-- One actual adjacent clock interval and its original containing tetrahedron. -/
public structure SegmentPiece (partition : box.Partition) (first last : Fin 3 → Rational) (interval : ClockCell) where
  /-- The original packed leaf and tetrahedron index. -/
  cell : Index partition
  /-- Every parameter in the original interval lies in that same tetrahedron. -/
  contains : ∀ time, interval.lower ≤ time → time ≤ interval.upper → partition.SegmentContains first last cell time

namespace SegmentPiece

variable {partition : box.Partition} {first last : Fin 3 → Rational} {interval : ClockCell}

/-- Read the segment point in the same original tetrahedron at any clock of the selected piece. -/
public def locate (piece : SegmentPiece partition first last interval) (proper : box.Proper)
    (time : Rational) (lower : interval.lower ≤ time) (upper : time ≤ interval.upper) :
    { located : (partition.leaves.get (divNat piece.cell)).TetrahedronLocation (segmentPoint first last time) //
      located.index = modNat piece.cell } :=
  (partition.leaves.get (divNat piece.cell)).locateTetrahedronAt
    (partition.leaf_proper proper (List.getElem_mem (divNat piece.cell).isLt)) (modNat piece.cell)
    (segmentPoint first last time) (piece.contains time lower upper)

/-- Read a point of the segment piece in its stored original partition occurrence. -/
@[expose] public def location (piece : SegmentPiece partition first last interval) (proper : box.Proper)
    (time : Rational) (lower : interval.lower ≤ time) (upper : time ≤ interval.upper) :
    Tetrahedra.Location partition (segmentPoint first last time) :=
  let found := piece.locate proper time lower upper
  let leaf := divNat piece.cell
  let child := partition.leaves.get leaf
  ⟨leaf, ⟨modNat piece.cell, found.val.barycentric,
    (congrArg (fun index => found.val.barycentric.position (child.tetrahedronVertices index))
      found.property).symm.trans found.val.readback⟩⟩

/-- The spatial location uses the piece's exact original barycentric weights. -/
public theorem location_barycentric (piece : SegmentPiece partition first last interval) (proper : box.Proper)
    (time : Rational) (lower : interval.lower ≤ time) (upper : time ≤ interval.upper) :
    (piece.location proper time lower upper).2.barycentric = (piece.locate proper time lower upper).val.barycentric :=
  (rfl)

/-- The spatial location retains the piece's original leaf. -/
public theorem location_leaf (piece : SegmentPiece partition first last interval) (proper : box.Proper)
    (time : Rational) (lower : interval.lower ≤ time) (upper : time ≤ interval.upper) :
    (piece.location proper time lower upper).1 = divNat piece.cell :=
  (rfl)

/-- The spatial location retains the piece's original tetrahedron index. -/
public theorem location_index (piece : SegmentPiece partition first last interval) (proper : box.Proper)
    (time : Rational) (lower : interval.lower ≤ time) (upper : time ≤ interval.upper) :
    (piece.location proper time lower upper).2.index = modNat piece.cell :=
  (rfl)

/-- Sum the absolute slopes of the original tetrahedron's four affine segment weights. -/
public def weightSlopeSum (piece : SegmentPiece partition first last interval) : Rational :=
  let child := partition.leaves.get (divNat piece.cell)
  let index := modNat piece.cell
  sumFin fun vertex => Fraction.abs (child.tetrahedronWeights index last vertex -
    child.tetrahedronWeights index first vertex)

/-- The total absolute weight slope is nonnegative. -/
public theorem weightSlopeSum_nonnegative (piece : SegmentPiece partition first last interval) :
    0 ≤ piece.weightSlopeSum :=
  weight_sum_nonnegative _ (fun _ => Arithmetic.abs_nonneg_direct _)

/-- A common endpoint coordinate gap bounds the retained piece's actual weight slope sum. -/
public theorem weightSlopeSum_le (piece : SegmentPiece partition first last interval) (proper : box.Proper)
    (gap : Rational) (close : ∀ axis, Fraction.abs (last axis - first axis) ≤ gap) :
    piece.weightSlopeSum ≤
      (partition.leaves.get (divNat piece.cell)).tetrahedronWeightSlopeRate (modNat piece.cell) * gap :=
  let leaf := divNat piece.cell
  (partition.leaves.get leaf).tetrahedronWeightSlopeSum_le
    (partition.leaf_proper proper (List.getElem_mem leaf.isLt)) (modNat piece.cell) first last gap close

/-- The same original tetrahedron turns a clock difference into an exact barycentric weight distance.

The two readbacks come from the retained segment piece at its original
closed clocks. Each signed weight difference is the clock difference
times the affine slope at the corresponding original vertex.
-/
public theorem weightDistance_eq (piece : SegmentPiece partition first last interval) (proper : box.Proper)
    (firstTime lastTime : Rational)
    (firstLower : interval.lower ≤ firstTime) (firstUpper : firstTime ≤ interval.upper)
    (lastLower : interval.lower ≤ lastTime) (lastUpper : lastTime ≤ interval.upper) :
    let left := (piece.locate proper firstTime firstLower firstUpper).val.barycentric
    let right := (piece.locate proper lastTime lastLower lastUpper).val.barycentric
    left.weightDistance right = Fraction.abs (firstTime - lastTime) * piece.weightSlopeSum := by
  let child := partition.leaves.get (divNat piece.cell)
  let index := modNat piece.cell
  have childProper := partition.leaf_proper proper (List.getElem_mem (divNat piece.cell).isLt)
  let left := piece.locate proper firstTime firstLower firstUpper
  let right := piece.locate proper lastTime lastLower lastUpper
  have readLeft (vertex : Fin 4) : left.val.barycentric.weight vertex =
      child.tetrahedronWeights index (segmentPoint first last firstTime) vertex := by
    rw [show index = left.val.index from left.property.symm]
    exact (child.tetrahedronWeights_of_location childProper left.val vertex).symm
  have readRight (vertex : Fin 4) : right.val.barycentric.weight vertex =
      child.tetrahedronWeights index (segmentPoint first last lastTime) vertex := by
    rw [show index = right.val.index from right.property.symm]
    exact (child.tetrahedronWeights_of_location childProper right.val vertex).symm
  have slope (vertex : Fin 4) : left.val.barycentric.weight vertex - right.val.barycentric.weight vertex =
      (firstTime - lastTime) *
        (child.tetrahedronWeights index last vertex - child.tetrahedronWeights index first vertex) := by
    rw [readLeft, readRight, child.tetrahedronWeights_segment, child.tetrahedronWeights_segment]
    ring1
  change left.val.barycentric.weightDistance right.val.barycentric = _
  rw [left.val.barycentric.weightDistance_eq]
  calc
    _ = sumFin (fun vertex => Fraction.abs (firstTime - lastTime) *
        Fraction.abs (child.tetrahedronWeights index last vertex - child.tetrahedronWeights index first vertex)) := by
      apply sumFin_congr
      intro vertex
      rw [slope, abs_mul_direct]
    _ = _ := sumFin_mul_left _ _

/-- The midpoint's original containing tetrahedron contains the whole adjacent interval. -/
private def assign {domain : Interval} (clips : SegmentClips partition first last domain)
    (clocks : AxisPartition domain.lower domain.upper clips.endpoints)
    (proper : box.Proper) (start : box.Contains first) (finish : box.Contains last)
    (within : 0 ≤ domain.lower ∧ domain.upper ≤ 1) (interval : ClockCell)
    (member : interval ∈ clocks.intervals) : SegmentPiece partition first last interval := by
  let bounds : Interval.Bounds := ⟨interval.lower, interval.upper, interval.ordered.le⟩
  let middle := Interval.Bisection.midpoint bounds
  have lower := Interval.Bisection.lower_lt_midpoint bounds interval.ordered
  have upper := Interval.Bisection.midpoint_lt_upper bounds interval.ordered
  have inside : domain.Contains middle :=
    ⟨(clocks.interval_bounds member).1.trans lower.le, upper.le.trans (clocks.interval_bounds member).2⟩
  let point := segmentPoint first last middle
  let leaf := partition.locate point (box.segmentPoint_contains start finish
    (within.1.trans inside.1) (inside.2.trans within.2))
  let child := partition.leaves.get leaf.val
  have childProper := partition.leaf_proper proper (List.getElem_mem leaf.val.isLt)
  let tetrahedron := child.locateTetrahedron childProper point leaf.property
  let cell := Fin.mkDivMod leaf.val tetrahedron.index
  have passes : partition.SegmentContains first last cell middle := by
    intro vertex
    change 0 ≤ (partition.leaves.get (divNat cell)).tetrahedronWeights (modNat cell) point vertex
    rw [show divNat cell = leaf.val from divNat_mkDivMod _ _,
      show modNat cell = tetrahedron.index from modNat_mkDivMod _ _,
      child.tetrahedronWeights_of_location childProper tetrahedron vertex]
    exact tetrahedron.barycentric.nonnegative vertex
  cases selected : clips.get cell with
  | empty excluded => exact (excluded middle inside passes).elim
  | bounded clipped exactly =>
    have retained := clips.endpoints_mem cell clipped exactly selected
    have accepts := (exactly middle).mpr ⟨inside, passes⟩
    have begins : clipped.lower ≤ interval.lower :=
      (clocks.cut_outside member retained.1).resolve_right
        (fun after => (upper.trans_le after).2 accepts.1)
    have ends : interval.upper ≤ clipped.upper :=
      (clocks.cut_outside member retained.2).resolve_left
        (fun before => (before.trans_lt lower).2 accepts.2)
    exact ⟨cell, fun time after before => ((exactly time).mp ⟨begins.trans after, before.trans ends⟩).2⟩

end SegmentPiece

set_option genInjectivity false in
/-- The ordered clock subdivision and original containing tetrahedra of a whole segment. -/
public structure SegmentSplit (partition : box.Partition) (first last : Fin 3 → Rational) (domain : Interval) where
  /-- The retained original exact tetrahedral clips. -/
  clips : SegmentClips partition first last domain
  /-- The original clock walks through the sorted clip endpoints. -/
  clocks : AxisPartition domain.lower domain.upper clips.endpoints
  /-- Every actual adjacent clock interval keeps its original containing tetrahedron. -/
  pieces : DependentVector (fun index : Fin clocks.intervals.length =>
    SegmentPiece partition first last (clocks.intervals.get index))

/-- The original full walk traverses at most one more interval than its potential tetrahedral cuts. -/
public theorem SegmentSplit.walk_length_le {partition : box.Partition} {first last : Fin 3 → Rational}
    {domain : Interval} (split : SegmentSplit partition first last domain) :
    split.clocks.walk.edges.length ≤ 2 * (partition.leaves.length * 6) + 1 := by
  rw [split.clocks.walk_edges, ← split.clocks.count_eq]
  exact split.clocks.count_le.trans (Nat.add_le_add_right split.clips.endpoints_length_le 1)

/-- Split the original segment inside the requested positive subinterval of its unit clock. -/
public def splitSegment (partition : box.Partition) (proper : box.Proper)
    (first last : Fin 3 → Rational) (start : box.Contains first) (finish : box.Contains last)
    (domain : Interval) (positive : domain.lower < domain.upper) (within : 0 ≤ domain.lower ∧ domain.upper ≤ 1) :
    SegmentSplit partition first last domain :=
  let clips := partition.clipSegment first last domain
  let clocks := AxisPartition.build domain.lower domain.upper positive clips.endpoints
  ⟨clips, clocks, DependentVector.ofFn fun index =>
    SegmentPiece.assign clips clocks proper start finish within (clocks.intervals.get index)
      (List.getElem_mem index.isLt)⟩

end Purelib.Geometry.Space.Box.Partition
