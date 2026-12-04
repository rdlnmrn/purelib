module

public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Observation
public import Purelib.Integration.Box.Common.Tagged
public import Purelib.Geometry.Rectangle.Partition.PreparedRectangleOverlap
public import Purelib.Geometry.Rational.Box.Separation
public import Purelib.Geometry.Rational.Box.Intersection
public import Purelib.Algebra.FiniteSum.Fin
import Purelib.Algebra.FiniteSum.Rational.Squares
import Purelib.Data.List.Membership
import Purelib.Data.List.Flatten
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Map
import Purelib.Data.List.Fold
import Purelib.Tactic.Ring

/-!
# Original cut-tree and Cartesian-box overlaps

Occurrences are indexed in the original observation and in both target axis
lists. This retains repeated samples and their original cached readings.
-/

public section

namespace Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.GridOverlap

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Algebra.FiniteSum.Rational
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Integration.Box.Common (ProductPartition)
open Purelib.Geometry.Rectangle.Partition
open Purelib.Integration.Partition (Interval)
open Purelib.Integration.Partition.Unit (Normalized)
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr sumFin_mul_left sumFin_mul_right)
open Purelib.Algebra.FiniteSum.Rational.Squares (coordinateSum coordinateSum_eq_sum)

/-- An original sample occurrence and two original target interval occurrences. -/
abbrev Index {box : Box} {mesh : Mesh box} {source : Canonical → Rational}
    (observation : Observation mesh source) (target : ProductPartition) :=
  Fin observation.samples.length × Fin target.horizontal.intervals.length ×
    Fin target.vertical.intervals.length

/-- Read the original retained sample at its occurrence index. -/
@[expose] def sample {box : Box} {mesh : Mesh box} {source : Canonical → Rational}
    {observation : Observation mesh source} {target : ProductPartition}
    (index : Index observation target) : Sample source := observation.samples.get index.1

/-- The target box at the original indexed horizontal and vertical intervals. -/
@[expose] def targetBox {box : Box} {mesh : Mesh box} {source : Canonical → Rational}
    {observation : Observation mesh source} {target : ProductPartition}
    (index : Index observation target) : Box :=
  let x := target.horizontal.intervals.get index.2.1
  let y := target.vertical.intervals.get index.2.2
  ⟨x.start, x.finish, y.start, y.finish,
    (target.horizontal.valid x (List.get_mem _ _)).2.1.le,
    (target.vertical.valid y (List.get_mem _ _)).2.1.le⟩

/-- The original target box selected by its two bounded interval indices. -/
@[expose] def boxAt (target : ProductPartition) (x : Fin target.horizontal.intervals.length)
    (y : Fin target.vertical.intervals.length) : Box :=
  let horizontal := target.horizontal.intervals.get x
  let vertical := target.vertical.intervals.get y
  ⟨horizontal.start, horizontal.finish, vertical.start, vertical.finish,
    (target.horizontal.valid horizontal (List.get_mem _ _)).2.1.le,
    (target.vertical.valid vertical (List.get_mem _ _)).2.1.le⟩

/-- A triple's target box is its two original indexed target intervals. -/
theorem targetBox_eq_boxAt {box : Box} {mesh : Mesh box} {source : Canonical → Rational}
    {observation : Observation mesh source} {target : ProductPartition}
    (index : Index observation target) : targetBox index = boxAt target index.2.1 index.2.2 := (rfl)

/-- Every indexed Cartesian target box refines the unit box. -/
theorem boxAt_refines_unit (target : ProductPartition) (x : Fin target.horizontal.intervals.length)
    (y : Fin target.vertical.intervals.length) : (boxAt target x y).Refines Box.unit := by
  have hx := target.horizontal.valid (target.horizontal.intervals.get x) (List.get_mem _ _)
  have hy := target.vertical.valid (target.vertical.intervals.get y) (List.get_mem _ _)
  exact ⟨hx.1, hx.2.2, hy.1, hy.2.2⟩

/-- Enumerate all original occurrence triples in sample, horizontal, vertical order. -/
@[expose] def indices {box : Box} {mesh : Mesh box} {source : Canonical → Rational}
    (observation : Observation mesh source) (target : ProductPartition) : List (Index observation target) :=
  (List.ofFn fun i : Fin observation.samples.length => i).flatMap fun i =>
    (List.ofFn fun j : Fin target.horizontal.intervals.length => j).flatMap fun j =>
      (List.ofFn fun k : Fin target.vertical.intervals.length => (i, j, k))

/-- The actual clamped overlap content of the two retained parent boxes. -/
@[expose] def content {box : Box} {mesh : Mesh box} {source : Canonical → Rational}
    {observation : Observation mesh source} {target : ProductPartition}
    (index : Index observation target) : Rational :=
  PreparedRectangleOverlap.content (sample index).box (targetBox index)

/-- Every occurrence has nonnegative overlap content, including collapsed overlaps. -/
theorem content_nonnegative {box : Box} {mesh : Mesh box} {source : Canonical → Rational}
    {observation : Observation mesh source} {target : ProductPartition}
    (index : Index observation target) : 0 ≤ content index :=
  PreparedRectangleOverlap.content_nonnegative _ _

/-- Interior-separated parents, including edge contacts, have zero overlap content. -/
theorem content_zero_of_separated {box : Box} {mesh : Mesh box} {source : Canonical → Rational}
    {observation : Observation mesh source} {target : ProductPartition}
    (index : Index observation target)
    (separated : (targetBox index).InteriorSeparated (sample index).box) : content index = 0 :=
  PreparedRectangleOverlap.content_separated separated

/-- A genuinely nonempty closed overlap has a displayed point in both original parents. -/
theorem common_point {box : Box} {mesh : Mesh box} {source : Canonical → Rational}
    {observation : Observation mesh source} {target : ProductPartition}
    (index : Index observation target) (overlap : ¬ (sample index).box.Separated (targetBox index)) :
    (sample index).box.Contains (Box.overlapPoint (sample index).box (targetBox index)) ∧
      (targetBox index).Contains (Box.overlapPoint (sample index).box (targetBox index)) :=
  Box.contains_overlapPoint_of_not_separated overlap

/-- The actual closed intersection of an occurrence's two original parent boxes.

The displayed common point certifies endpoint ordering, including an edge or
point intersection. The original leaf tag remains attached to its parent. -/
@[expose] def overlapBox {box : Box} {mesh : Mesh box} {source : Canonical → Rational}
    {observation : Observation mesh source} {target : ProductPartition}
    (index : Index observation target) (overlap : ¬ (sample index).box.Separated (targetBox index)) : Box :=
  let point := Box.overlapPoint (sample index).box (targetBox index)
  let common := Box.Point.pointBox point
  let inside := common_point index overlap
  Box.Intersection.intersection (sample index).box (targetBox index) common
    ⟨inside.1.1, inside.1.2.1, inside.1.2.2.1, inside.1.2.2.2⟩
    ⟨inside.2.1, inside.2.2.1, inside.2.2.2.1, inside.2.2.2.2⟩

/-- The actual closed intersection refines both retained parent boxes. -/
theorem overlapBox_refines {box : Box} {mesh : Mesh box} {source : Canonical → Rational}
    {observation : Observation mesh source} {target : ProductPartition}
    (index : Index observation target) (overlap : ¬ (sample index).box.Separated (targetBox index)) :
    (overlapBox index overlap).Refines (sample index).box ∧
      (overlapBox index overlap).Refines (targetBox index) :=
  ⟨⟨Basic.le_max_left _ _,
      Basic.min_le_left _ _,
      Basic.le_max_left _ _,
      Basic.min_le_left _ _⟩,
    ⟨Basic.le_max_right _ _,
      Basic.min_le_right _ _,
      Basic.le_max_right _ _,
      Basic.min_le_right _ _⟩⟩

/-- A clamped lower endpoint is the maximum when it does not exceed the upper bound. -/
private theorem clamp_lower {a b p : Rational} (bound : p ≤ b) :
    PreparedRectangleOverlap.clamp a b p = max a p := by
  by_cases pa : p ≤ a
  · rw [PreparedRectangleOverlap.clamp, ite_eq_left pa, Basic.max_eq_left pa]
  · have ap : a ≤ p := (Basic.le_total a p).resolve_right pa
    rw [PreparedRectangleOverlap.clamp, ite_eq_right pa, Basic.max_eq_right ap]
    by_cases bp : b ≤ p
    · rw [ite_eq_left bp]
      exact le_antisymm bp bound
    · rw [ite_eq_right bp]

/-- A clamped upper endpoint is the minimum when it is at least the lower bound. -/
private theorem clamp_upper {a b p : Rational} (ordered : a ≤ b) (bound : a ≤ p) :
    PreparedRectangleOverlap.clamp a b p = min b p := by
  by_cases pa : p ≤ a
  · have eq : p = a := le_antisymm pa bound
    rw [PreparedRectangleOverlap.clamp, ite_eq_left pa, eq,
      Basic.min_eq_right ordered]
  · rw [PreparedRectangleOverlap.clamp, ite_eq_right pa]
    by_cases bp : b ≤ p
    · rw [ite_eq_left bp, Basic.min_eq_left bp]
    · have pb : p ≤ b := (Basic.le_total p b).resolve_right bp
      rw [ite_eq_right bp, Basic.min_eq_right pb]

/-- The retained content is the exact area of the actual closed intersection. -/
theorem content_overlapBox {box : Box} {mesh : Mesh box} {source : Canonical → Rational}
    {observation : Observation mesh source} {target : ProductPartition}
    (index : Index observation target) (overlap : ¬ (sample index).box.Separated (targetBox index)) :
    content index = Box.Content.boxContent (overlapBox index overlap) := by
  have point := common_point index overlap
  have xl := point.2.1.trans point.1.2.1
  have xu := point.1.1.trans point.2.2.1
  have yl := point.2.2.2.1.trans point.1.2.2.2
  have yu := point.1.2.2.1.trans point.2.2.2.2
  change (PreparedRectangleOverlap.clamp _ _ (targetBox index).xUpper -
      PreparedRectangleOverlap.clamp _ _ (targetBox index).xLower) *
    (PreparedRectangleOverlap.clamp _ _ (targetBox index).yUpper -
      PreparedRectangleOverlap.clamp _ _ (targetBox index).yLower) = _
  rw [clamp_upper (sample index).box.x_valid xu, clamp_lower xl,
    clamp_upper (sample index).box.y_valid yu, clamp_lower yl]
  rfl

/-- Every bounded original occurrence triple appears in the ordered enumeration. -/
theorem indices_complete {box : Box} {mesh : Mesh box} {source : Canonical → Rational}
    (observation : Observation mesh source) (target : ProductPartition)
    (index : Index observation target) : index ∈ indices observation target := by
  apply Purelib.Data.List.Flatten.mem_flatMap.mpr
  refine ⟨index.1, Purelib.Data.List.OfFn.Basic.mem_ofFn.mpr ⟨index.1, rfl⟩, ?_⟩
  apply Purelib.Data.List.Flatten.mem_flatMap.mpr
  refine ⟨index.2.1, Purelib.Data.List.OfFn.Basic.mem_ofFn.mpr ⟨index.2.1, rfl⟩, ?_⟩
  exact Purelib.Data.List.OfFn.Basic.mem_ofFn.mpr ⟨index.2.2, by cases index; rfl⟩

/-- Overlap content telescopes through an arbitrary retained vertical cut. -/
theorem vertical_content (observed parent : Box) (cut : Rational)
    (inside : parent.xLower ≤ cut ∧ cut ≤ parent.xUpper) :
    PreparedRectangleOverlap.content observed (parent.verticalLeft cut inside) +
      PreparedRectangleOverlap.content observed (parent.verticalRight cut inside) =
        PreparedRectangleOverlap.content observed parent := by
  dsimp only [PreparedRectangleOverlap.content, Box.verticalLeft, Box.verticalRight]
  ring1

/-- Overlap content telescopes through an arbitrary retained horizontal cut. -/
theorem horizontal_content (observed parent : Box) (cut : Rational)
    (inside : parent.yLower ≤ cut ∧ cut ≤ parent.yUpper) :
    PreparedRectangleOverlap.content observed (parent.horizontalLower cut inside) +
      PreparedRectangleOverlap.content observed (parent.horizontalUpper cut inside) =
        PreparedRectangleOverlap.content observed parent := by
  dsimp only [PreparedRectangleOverlap.content, Box.horizontalLower, Box.horizontalUpper]
  ring1

/-- A cut tree's ordered original samples conserve overlap with any fixed box.

The same clamped overlap is summed for each original occurrence. Structural
induction follows the actual independently nested cuts, including cuts at an
endpoint, and does not require sample tags to lie in the overlap. -/
theorem samples_content {box : Box} (mesh : Mesh box) (source : Canonical → Rational)
    (observed : Box) :
    ((mesh.samples source).map (fun sample => PreparedRectangleOverlap.content observed sample.box)).sum =
      PreparedRectangleOverlap.content observed box := by
  induction mesh with
  | leaf tag =>
      change PreparedRectangleOverlap.content observed _ + 0 = _
      ring1
  | @vertical parent cut inside left right leftIH rightIH =>
      change (((left.samples source ++ right.samples source).map
        (fun sample => PreparedRectangleOverlap.content observed sample.box)).sum) = _
      rw [Purelib.Data.List.Map.map_append,
        Purelib.Data.List.Fold.sum_append Purelib.Data.Rat.Fraction.Field.zero_add
          Purelib.Data.Rat.Fraction.Field.add_assoc, leftIH, rightIH]
      exact vertical_content observed parent cut inside
  | @horizontal parent cut inside lower upper lowerIH upperIH =>
      change (((lower.samples source ++ upper.samples source).map
        (fun sample => PreparedRectangleOverlap.content observed sample.box)).sum) = _
      rw [Purelib.Data.List.Map.map_append,
        Purelib.Data.List.Fold.sum_append Purelib.Data.Rat.Fraction.Field.zero_add
          Purelib.Data.Rat.Fraction.Field.add_assoc, lowerIH, upperIH]
      exact horizontal_content observed parent cut inside

/-- The same conservation law uses an observation's original cached occurrences. -/
theorem observation_content {box : Box} {mesh : Mesh box} {source : Canonical → Rational}
    (observation : Observation mesh source) (observed : Box) :
    (observation.samples.map (fun sample => PreparedRectangleOverlap.content observed sample.box)).sum =
      PreparedRectangleOverlap.content observed box := by
  rw [observation.samples_eq]
  exact samples_content mesh source observed

/-- Every indexed target box refines the original unit box. -/
theorem targetBox_refines_unit {box : Box} {mesh : Mesh box} {source : Canonical → Rational}
    {observation : Observation mesh source} {target : ProductPartition}
    (index : Index observation target) : (targetBox index).Refines Box.unit := by
  let x := target.horizontal.intervals.get index.2.1
  let y := target.vertical.intervals.get index.2.2
  have xv := target.horizontal.valid x (List.get_mem _ _)
  have yv := target.vertical.valid y (List.get_mem _ _)
  exact ⟨xv.1, xv.2.2, yv.1, yv.2.2⟩

/-- Each original target box receives its exact content from the original unit-root mesh.

The sum traverses the observation's retained sample occurrences, including
zero-width leaves. Its summands use the fixed original target box and the
same clamped content as the occurrence adapter. -/
theorem target_content {mesh : Mesh Box.unit} {source : Canonical → Rational}
    {observation : Observation mesh source} {target : ProductPartition}
    (index : Index observation target) :
    (observation.samples.map (fun sample =>
      PreparedRectangleOverlap.content (targetBox index) sample.box)).sum =
      Box.Content.boxContent (targetBox index) := by
  calc
    _ = PreparedRectangleOverlap.content (targetBox index) Box.unit :=
      observation_content observation (targetBox index)
    _ = Box.Content.boxContent (targetBox index) :=
      PreparedRectangleOverlap.content_contains (targetBox_refines_unit index)

/-- Every original sample box refines the root of its cut tree. -/
theorem samples_refines {box : Box} (mesh : Mesh box) (source : Canonical → Rational)
    (sample : Sample source) (member : sample ∈ mesh.samples source) : sample.box.Refines box := by
  induction mesh with
  | leaf tag =>
      have equal := Purelib.Data.List.Membership.mem_singleton.mp member
      cases equal
      exact Box.refines_refl _
  | @vertical parent cut inside left right leftIH rightIH =>
      change sample ∈ left.samples source ++ right.samples source at member
      rcases Purelib.Data.List.Membership.mem_append.mp member with first | last
      · exact (leftIH first).trans (parent.verticalLeft_refines cut inside)
      · exact (rightIH last).trans (parent.verticalRight_refines cut inside)
  | @horizontal parent cut inside lower upper lowerIH upperIH =>
      change sample ∈ lower.samples source ++ upper.samples source at member
      rcases Purelib.Data.List.Membership.mem_append.mp member with first | last
      · exact (lowerIH first).trans (parent.horizontalLower_refines cut inside)
      · exact (upperIH last).trans (parent.horizontalUpper_refines cut inside)

/-- Every original cached occurrence of a unit-root observation refines the unit box. -/
theorem sample_refines_unit {mesh : Mesh Box.unit} {source : Canonical → Rational}
    (observation : Observation mesh source) (index : Fin observation.samples.length) :
    (observation.samples.get index).box.Refines Box.unit := by
  have member := Eq.mp (congrArg (fun xs => observation.samples.get index ∈ xs)
    observation.samples_eq) (List.get_mem observation.samples index)
  exact samples_refines mesh source _ member

/-- Endpoint increments telescope along the original interval chain. -/
private theorem axis_chain (read : Rational → Rational) {start finish : Rational}
    {intervals : List Interval} (chain : Interval.Chain start finish intervals) :
    coordinateSum (intervals.map (fun interval => read interval.finish - read interval.start)) =
      read finish - read start := by
  induction chain with
  | nil point => change (0 : Rational) = read point - read point; ring1
  | @cons start middle finish tail rest ih =>
      change (read middle - read start) + coordinateSum (tail.map _) = _
      rw [ih]
      ring1

/-- A unit partition's original indexed clamped increments cover an ordered unit subinterval. -/
private theorem axis_sum (partition : Normalized) (lower upper : Rational)
    (lowerBound : 0 ≤ lower) (ordered : lower ≤ upper) (upperBound : upper ≤ 1) :
    sumFin (fun index : Fin partition.intervals.length =>
      PreparedRectangleOverlap.clamp lower upper (partition.intervals.get index).finish -
        PreparedRectangleOverlap.clamp lower upper (partition.intervals.get index).start) = upper - lower := by
  let read := PreparedRectangleOverlap.clamp lower upper
  have atZero : read 0 = lower := by
    change (if (0 : Rational) ≤ lower then lower else if upper ≤ 0 then upper else 0) = lower
    rw [ite_eq_left lowerBound]
  have atOne : read 1 = upper := by
    change (if (1 : Rational) ≤ lower then lower else if upper ≤ 1 then upper else 1) = upper
    by_cases h : (1 : Rational) ≤ lower
    · rw [ite_eq_left h]
      exact le_antisymm ordered (upperBound.trans h)
    · rw [ite_eq_right h, ite_eq_left upperBound]
  have chain := axis_chain read partition.chain
  rw [atZero, atOne] at chain
  exact (Squares.coordinateSum_map_eq_sumFin
    partition.intervals (fun interval => read interval.finish - read interval.start)).symm.trans chain

/-- The target boxes' ordered indexed overlaps recover each original leaf's cached weight.

Both sums range over the actual target interval indices. Endpoint-chain
telescoping works for collapsed leaf widths and does not alter its tag. -/
theorem sample_content {mesh : Mesh Box.unit} {source : Canonical → Rational}
    (observation : Observation mesh source) (target : ProductPartition)
    (index : Fin observation.samples.length) :
    sumFin (fun x : Fin target.horizontal.intervals.length =>
      sumFin (fun y : Fin target.vertical.intervals.length =>
        content (observation := observation) (target := target) (index, x, y))) =
      (observation.samples.get index).weight := by
  let sample := observation.samples.get index
  have inside := sample_refines_unit observation index
  have horizontal := axis_sum target.horizontal sample.box.xLower sample.box.xUpper
    inside.1 sample.box.x_valid inside.2.1
  have vertical := axis_sum target.vertical sample.box.yLower sample.box.yUpper
    inside.2.2.1 sample.box.y_valid inside.2.2.2
  rw [sample.weight_eq]
  calc
    _ = sumFin (fun x : Fin target.horizontal.intervals.length =>
      (PreparedRectangleOverlap.clamp sample.box.xLower sample.box.xUpper
        (target.horizontal.intervals.get x).finish -
       PreparedRectangleOverlap.clamp sample.box.xLower sample.box.xUpper
        (target.horizontal.intervals.get x).start) *
      sumFin (fun y : Fin target.vertical.intervals.length =>
        PreparedRectangleOverlap.clamp sample.box.yLower sample.box.yUpper
          (target.vertical.intervals.get y).finish -
        PreparedRectangleOverlap.clamp sample.box.yLower sample.box.yUpper
          (target.vertical.intervals.get y).start)) := by
        apply sumFin_congr
        intro x
        dsimp only [GridOverlap.content, GridOverlap.sample, GridOverlap.targetBox, PreparedRectangleOverlap.content]
        exact sumFin_mul_left (K := Rational) _ (fun y : Fin target.vertical.intervals.length =>
          PreparedRectangleOverlap.clamp sample.box.yLower sample.box.yUpper
            (target.vertical.intervals.get y).finish -
          PreparedRectangleOverlap.clamp sample.box.yLower sample.box.yUpper
            (target.vertical.intervals.get y).start)
    _ = (sumFin (fun x : Fin target.horizontal.intervals.length =>
      PreparedRectangleOverlap.clamp sample.box.xLower sample.box.xUpper
        (target.horizontal.intervals.get x).finish -
      PreparedRectangleOverlap.clamp sample.box.xLower sample.box.xUpper
        (target.horizontal.intervals.get x).start)) *
      (sumFin (fun y : Fin target.vertical.intervals.length =>
      PreparedRectangleOverlap.clamp sample.box.yLower sample.box.yUpper
        (target.vertical.intervals.get y).finish -
      PreparedRectangleOverlap.clamp sample.box.yLower sample.box.yUpper
        (target.vertical.intervals.get y).start)) := sumFin_mul_right _ _
    _ = Box.Content.boxContent sample.box := by
      rw [horizontal, vertical]
      rfl

/-- Weight the overlap with the cached value at the original leaf tag. -/
@[expose] def weighted {box : Box} {mesh : Mesh box} {source : Canonical → Rational}
    {observation : Observation mesh source} {target : ProductPartition}
    (index : Index observation target) : Rational := (sample index).value * content index

/-- Indexed original leaf occurrences conserve each target box's content. -/
theorem indexed_target_content {mesh : Mesh Box.unit} {source : Canonical → Rational}
    (observation : Observation mesh source) (target : ProductPartition)
    (x : Fin target.horizontal.intervals.length) (y : Fin target.vertical.intervals.length) :
    sumFin (fun i : Fin observation.samples.length =>
      content (observation := observation) (target := target) (i, x, y)) =
        Box.Content.boxContent (boxAt target x y) := by
  calc
    _ = sumFin (fun i : Fin observation.samples.length =>
      PreparedRectangleOverlap.content (boxAt target x y) (observation.samples.get i).box) := by
      apply sumFin_congr
      intro i
      exact PreparedRectangleOverlap.content_comm _ _
    _ = coordinateSum (observation.samples.map (fun sample =>
      PreparedRectangleOverlap.content (boxAt target x y) sample.box)) :=
      (Squares.coordinateSum_map_eq_sumFin observation.samples
        (fun sample => PreparedRectangleOverlap.content (boxAt target x y) sample.box)).symm
    _ = PreparedRectangleOverlap.content (boxAt target x y) Box.unit :=
      (coordinateSum_eq_sum _).trans (observation_content observation (boxAt target x y))
    _ = Box.Content.boxContent (boxAt target x y) :=
      PreparedRectangleOverlap.content_contains (boxAt_refines_unit target x y)

/-- Each leaf's overlap contributions retain its cached signed reading and weight. -/
theorem sample_weighted {mesh : Mesh Box.unit} {source : Canonical → Rational}
    (observation : Observation mesh source) (target : ProductPartition)
    (i : Fin observation.samples.length) :
    sumFin (fun x : Fin target.horizontal.intervals.length =>
      sumFin (fun y : Fin target.vertical.intervals.length =>
        weighted (observation := observation) (target := target) (i, x, y))) =
      (observation.samples.get i).weighted := by
  calc
    _ = sumFin (fun x : Fin target.horizontal.intervals.length =>
      (observation.samples.get i).value * sumFin (fun y : Fin target.vertical.intervals.length =>
        content (observation := observation) (target := target) (i, x, y))) := by
      apply sumFin_congr
      intro x
      change sumFin (fun y : Fin target.vertical.intervals.length =>
        (observation.samples.get i).value * content (observation := observation)
          (target := target) (i, x, y)) = _
      exact sumFin_mul_left (observation.samples.get i).value _
    _ = (observation.samples.get i).value *
      sumFin (fun x : Fin target.horizontal.intervals.length =>
        sumFin (fun y : Fin target.vertical.intervals.length =>
          content (observation := observation) (target := target) (i, x, y))) := sumFin_mul_left _ _
    _ = (observation.samples.get i).weighted := by rw [sample_content observation target i]; rfl

/-- Ordered overlap occurrences recover the original observation's cached signed total. -/
theorem weighted_observation {mesh : Mesh Box.unit} {source : Canonical → Rational}
    (observation : Observation mesh source) (target : ProductPartition) :
    sumFin (fun i : Fin observation.samples.length =>
      sumFin (fun x : Fin target.horizontal.intervals.length =>
        sumFin (fun y : Fin target.vertical.intervals.length =>
          weighted (observation := observation) (target := target) (i, x, y)))) = observation.total := by
  calc
    _ = sumFin (fun i : Fin observation.samples.length => (observation.samples.get i).weighted) :=
      sumFin_congr (sample_weighted observation target)
    _ = coordinateSum (observation.samples.map Sample.weighted) :=
      (Squares.coordinateSum_map_eq_sumFin _ _).symm
    _ = observation.total := (coordinateSum_eq_sum _).trans observation.total_eq.symm

/-- Regrouping by an indexed target reading recovers its original content-weighted sum.

The target values are supplied at their original bounded indices; each is
multiplied by the overlaps with all original leaf occurrences. -/
theorem weighted_target {mesh : Mesh Box.unit} {source : Canonical → Rational}
    (observation : Observation mesh source) (target : ProductPartition)
    (value : Fin target.horizontal.intervals.length → Fin target.vertical.intervals.length → Rational) :
    sumFin (fun x => sumFin (fun y => sumFin (fun i : Fin observation.samples.length =>
      value x y * content (observation := observation) (target := target) (i, x, y)))) =
    sumFin (fun x => sumFin (fun y => value x y * Box.Content.boxContent (boxAt target x y))) := by
  apply sumFin_congr
  intro x
  apply sumFin_congr
  intro y
  calc
    _ = value x y * sumFin (fun i : Fin observation.samples.length =>
      content (observation := observation) (target := target) (i, x, y)) := sumFin_mul_left _ _
    _ = _ := congrArg (value x y * ·) (indexed_target_content observation target x y)

/-- Summing the actual ordered occurrence list agrees with the three indexed sums. -/
theorem indices_sum {box : Box} {mesh : Mesh box} {source : Canonical → Rational}
    (observation : Observation mesh source) (target : ProductPartition)
    (value : Index observation target → Rational) :
    ((indices observation target).map value).sum =
      sumFin (fun i : Fin observation.samples.length =>
        sumFin (fun x : Fin target.horizontal.intervals.length =>
          sumFin (fun y : Fin target.vertical.intervals.length => value (i, x, y)))) := by
  rw [← coordinateSum_eq_sum]
  unfold indices
  rw [Purelib.Data.List.Flatten.flatMap_eq, Purelib.Data.List.OfFn.Basic.map_ofFn]
  apply (Squares.coordinateSum_map_flatten_ofFn _ value).trans
  apply sumFin_congr
  intro i
  change coordinateSum (((List.ofFn fun x : Fin target.horizontal.intervals.length => x).flatMap
    (fun x => List.ofFn fun y : Fin target.vertical.intervals.length => (i, x, y))).map value) = _
  rw [Purelib.Data.List.Flatten.flatMap_eq, Purelib.Data.List.OfFn.Basic.map_ofFn]
  apply (Squares.coordinateSum_map_flatten_ofFn _ value).trans
  apply sumFin_congr
  intro x
  exact Squares.coordinateSum_map_ofFn _ value

/-- The original ordered overlap list recovers the cached observation total. -/
theorem indices_weighted_observation {mesh : Mesh Box.unit} {source : Canonical → Rational}
    (observation : Observation mesh source) (target : ProductPartition) :
    ((indices observation target).map weighted).sum = observation.total :=
  (indices_sum observation target weighted).trans (weighted_observation observation target)

/-- The original ordered overlap list also recovers any original indexed target reading.

The target value is selected by the same two target indices retained in each
triple. Reordering the finite sums preserves every original leaf occurrence. -/
theorem indices_weighted_target {mesh : Mesh Box.unit} {source : Canonical → Rational}
    (observation : Observation mesh source) (target : ProductPartition)
    (value : Fin target.horizontal.intervals.length → Fin target.vertical.intervals.length → Rational) :
    ((indices observation target).map (fun index =>
      value index.2.1 index.2.2 * content index)).sum =
      sumFin (fun x => sumFin (fun y => value x y * Box.Content.boxContent (boxAt target x y))) := by
  rw [indices_sum]
  calc
    _ = sumFin (fun x => sumFin (fun i : Fin observation.samples.length => sumFin (fun y =>
      value x y * content (observation := observation) (target := target) (i, x, y)))) :=
        Purelib.Algebra.FiniteSum.Fin.sumFin_swap _
    _ = sumFin (fun x => sumFin (fun y => sumFin (fun i : Fin observation.samples.length =>
      value x y * content (observation := observation) (target := target) (i, x, y)))) := by
      apply sumFin_congr
      intro x
      exact Purelib.Algebra.FiniteSum.Fin.sumFin_swap _
    _ = _ := weighted_target observation target value

/-- The target's original tags, rather than overlap-child tags, supply its indexed reading. -/
theorem indices_weighted_target_tags {mesh : Mesh Box.unit} {source : Canonical → Rational}
    (observation : Observation mesh source) (target : ProductPartition)
    (tags : Purelib.Integration.Box.Common.ParentTags target) :
    ((indices observation target).map (fun index =>
      source (tags.tag index.2.1.val index.2.2.val) * content index)).sum =
      sumFin (fun x => sumFin (fun y =>
        source (tags.tag x.val y.val) * Box.Content.boxContent (boxAt target x y))) :=
  indices_weighted_target observation target (fun x y => source (tags.tag x.val y.val))

end Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.GridOverlap

end
