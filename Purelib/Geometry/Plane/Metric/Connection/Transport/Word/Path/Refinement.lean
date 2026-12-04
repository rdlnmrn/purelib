module

import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Dense.Rational.Pair.Path.Basic
import Purelib.Geometry.Plane.Metric.Connection.Transport.Step
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
import Purelib.Data.Gaussian.Norm.Basic

import Purelib.Algebra.Quadratic.Pair.Scale
import Purelib.Algebra.Quadratic.Pair.Norm.Product
import Purelib.Algebra.Quadratic.Pair.Norm.Positive

public import Purelib.Geometry.Plane.Metric.Connection.Transport.Word.Path.Coverage
public import Purelib.Geometry.Plane.Metric.Connection.Transport.Word.Source
import Purelib.Geometry.Plane.Metric.Connection.Transport.Word.Path.Bounds
import Purelib.RationalFunctions.Curve.Canonical.Circle.Basic
import Purelib.Approximation.Gaussian.Geometric.Refinement
import Purelib.Data.Gaussian.Norm.Weighted
import Purelib.Data.Gaussian.Norm.Product
import Purelib.Data.Gaussian.Multiplication
import Purelib.Data.Gaussian.RationalEmbedding
import Purelib.Data.Rat.Fraction.Compatibility
import Purelib.Data.List.Map
import Purelib.Data.List.Prefix.Take
import Purelib.RationalFunctions.Curve.Scale
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring
public import Purelib.Geometry.Plane.Metric.Connection.Transport
import Purelib.RationalFunctions.Curve.Turning.Map.Differential
import Purelib.RationalFunctions.Multivariate.Differential
import Purelib.Geometry.Plane.Metric.Connection.Transport.Word.Bounds

open Purelib.Data.Rat.Geometric.QuarterRadius
/-!
# Same-time refinement of original retained physical path readings

Actual child indices and time locations retain the supplied coarse and fine
banks and their original parent-to-child inventory equation. Stored prefixes
and the original local quotient/secant bounds compare readings at the same
physical time, using the old step on the first half and its retained
midpoint step on the second half.
-/

public section

namespace Purelib.Geometry.Plane.Metric.Connection.Transport.Word.Path

open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Rational.Plane
open Purelib.Data.List
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Integration.Partition
open Purelib.Integration.Partition.Uniform
open Purelib.Approximation.Rational
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)

variable {scale : RationalFunction 2} {map : RationalMap}
  {path : RationalMap.Horizontal map 0} {source : path.curve.Differential}
  {coarse fine : Bank scale path source}

/-- Read an actual normalized physical interval rotation from the same retained prefix and step curve. -/
@[expose] def rotation (reading : Path coarse) (index : Index coarse) (time : Rational) : Canonical :=
  reading.rotationPrefix index.val index.isLt.le * (reading.entry index).values.rotation.point time

/-- The actual normalized interval reading has unit quadrance at every rational time. -/
theorem rotation_normSq (reading : Path coarse) (index : Index coarse) (time : Rational) :
    (reading.rotation index time).normSq = 1 := by
  dsimp only [rotation]
  rewrite [Canonical.normSq_mul, reading.rotationPrefix_normSq, (reading.entry index).values.rotation_eq,
    Step.rotation_normSq, Fraction.Field.one_mul]
  rfl

/-- The actual fine left-child index retains the supplied fine inventory equation and original coarse occurrence. -/
@[expose] def leftChildIndex (original : fine.entries = Bank.refineEntries coarse.entries)
    (index : Index coarse) : Index fine :=
  ⟨2 * index.val, by
    have lengths := (congrArg List.length original).trans (Bank.refineEntries_length coarse.entries)
    have child : 2 * index.val < 2 * coarse.entries.length := by
      have bound := index.isLt
      omega0
    exact Nat.lt_of_lt_of_le child lengths.symm.le⟩

/-- The actual fine midpoint-child index retains the same supplied inventory and bounded original parent. -/
@[expose] def rightChildIndex (original : fine.entries = Bank.refineEntries coarse.entries)
    (index : Index coarse) : Index fine :=
  ⟨2 * index.val + 1, by
    have lengths := (congrArg List.length original).trans (Bank.refineEntries_length coarse.entries)
    have child : 2 * index.val + 1 < 2 * coarse.entries.length := by
      have bound := index.isLt
      omega0
    exact Nat.lt_of_lt_of_le child lengths.symm.le⟩

/-- The actual retained left child is the same original parent's first child, including its complete step cache. -/
theorem leftChild_entry (reading : Path coarse) (refined : Path fine)
    (original : fine.entries = Bank.refineEntries coarse.entries) (index : Index coarse) :
    refined.entry (leftChildIndex original index) = (reading.entry index).refine.1 := by
  dsimp only [entry]
  apply (getElem_congr original rfl _).trans
  exact Bank.refineEntries_get_left coarse.entries index.val index.isLt _

/-- The actual retained midpoint child is the same original parent's second child and original midpoint cache. -/
theorem rightChild_entry (reading : Path coarse) (refined : Path fine)
    (original : fine.entries = Bank.refineEntries coarse.entries) (index : Index coarse) :
    refined.entry (rightChildIndex original index) = (reading.entry index).refine.2 := by
  dsimp only [entry]
  apply (getElem_congr original rfl _).trans
  exact Bank.refineEntries_get_right coarse.entries index.val index.isLt _

/-- The left-child finite coordinate is exactly twice the same original bounded parent coordinate. -/
theorem leftChildIndex_val (original : fine.entries = Bank.refineEntries coarse.entries)
    (index : Index coarse) : (leftChildIndex original index).val = 2 * index.val := rfl

/-- The midpoint-child finite coordinate is the original left-child coordinate plus one. -/
theorem rightChildIndex_val (original : fine.entries = Bank.refineEntries coarse.entries)
    (index : Index coarse) : (rightChildIndex original index).val = 2 * index.val + 1 := rfl

/-- Refine an actual original time location through the supplied original fine bank's true child inventory.

The executable original rational order selects the first child at or before
the actual midpoint, including the midpoint itself. The second child is
selected strictly afterward. Both membership witnesses come from the
original parent location and actual retained child entries; no comparison
of desired outputs is supplied.
-/
def refineLocation (reading : Path coarse) (refined : Path fine)
    (original : fine.entries = Bank.refineEntries coarse.entries) {time : Rational}
    (location : Location coarse time) : Location fine time :=
  match Basic.instDecidableLE time (Interval.midpoint location.entry.interval) with
  | isTrue before =>
      Interval.Location.ofIndex (leftChildIndex original location.index)
        (by
          have actual := reading.leftChild_entry refined original location.index
          change (refined.entry (leftChildIndex original location.index)).interval.start ≤ time
          rewrite [actual]
          exact location.lower)
        (by
          have actual := reading.leftChild_entry refined original location.index
          change time ≤ (refined.entry (leftChildIndex original location.index)).interval.finish
          rewrite [actual]
          exact before)
  | isFalse after =>
      Interval.Location.ofIndex (rightChildIndex original location.index)
        (by
          have actual := reading.rightChild_entry refined original location.index
          change (refined.entry (rightChildIndex original location.index)).interval.start ≤ time
          rewrite [actual]
          exact (Basic.le_total time (Interval.midpoint location.entry.interval)).resolve_left after)
        (by
          have actual := reading.rightChild_entry refined original location.index
          change time ≤ (refined.entry (rightChildIndex original location.index)).interval.finish
          rewrite [actual]
          exact location.upper)

/-- The actual fine prefix before the selected left child reads the same original complete parent-pair inventory. -/
theorem rotationPrefix_children (refined : Path fine)
    (original : fine.entries = Bank.refineEntries coarse.entries) (index : Index coarse) :
    refined.rotationPrefix (leftChildIndex original index).val (leftChildIndex original index).isLt.le =
      ((coarse.entries.take index.val).map (fun entry => entry.refine.1.rotation * entry.refine.2.rotation)).prod := by
  rewrite [refined.rotationPrefix_eq, fine.cached.rotationFactors_eq, ← Map.map_take]
  rewrite [leftChildIndex_val, original, Bank.refineEntries_take]
  exact Bank.refineEntries_rotation_product _

/-- The same original parent-prefix occurrences derive the actual stored coarse/fine prefix comparison. -/
theorem rotationPrefix_refinement_le (reading : Path coarse) (refined : Path fine)
    (original : fine.entries = Bank.refineEntries coarse.entries) (index : Index coarse) (width : Rational)
    (within : ∀ entry ∈ coarse.entries, entry.interval.Within 0 1)
    (widths : ∀ entry ∈ coarse.entries, entry.interval.finish - entry.interval.start ≤ width)
    (expression : RationalPolynomial) (originalExpression : expression = Step.angularExpression scale map)
    (floor secantBound valueBound : Rational) (bounds : UnitBounds scale map expression floor secantBound valueBound) :
    (reading.rotationPrefix index.val index.isLt.le -
      refined.rotationPrefix (leftChildIndex original index).val (leftChildIndex original index).isLt.le).normSq ≤
        (index.val : Rational) * ((index.val : Rational) * refinementBound width floor secantBound valueBound) := by
  rewrite [reading.rotationPrefix_eq, coarse.cached.rotationFactors_eq, ← Map.map_take,
    refined.rotationPrefix_children original index]
  have paid := Gaussian.Norm.Product.normSq_prod_map_sub_le (coarse.entries.take index.val) Entry.rotation
    (fun entry => entry.refine.1.rotation * entry.refine.2.rotation)
    (refinementBound width floor secantBound valueBound)
    (fun entry _ => entry.rotation_normSq)
    (fun entry _ => by
      rewrite [Canonical.normSq_mul, entry.refine.1.rotation_normSq, entry.refine.2.rotation_normSq]
      rfl)
    (fun entry member => entry.refinement_unit_le (within entry (List.mem_of_mem_take member))
      width (widths entry (List.mem_of_mem_take member)) expression originalExpression
      floor secantBound valueBound bounds)
  exact paid.trans_eq (by rewrite [Prefix.Take.length_take_of_le index.isLt.le]; rfl)

/-- The fine first-half normalized reading retains the exact original parent's frozen step at the same physical time. -/
theorem rotation_leftChild (reading : Path coarse) (refined : Path fine)
    (original : fine.entries = Bank.refineEntries coarse.entries) (index : Index coarse) (time : Rational) :
    refined.rotation (leftChildIndex original index) time =
      refined.rotationPrefix (leftChildIndex original index).val (leftChildIndex original index).isLt.le *
        (reading.entry index).values.rotation.point time := by
  dsimp only [rotation]
  rewrite [reading.leftChild_entry refined original index]
  rfl

/-- The fine second-half normalized reading uses the same stored complete first child and actual midpoint step. -/
theorem rotation_rightChild (reading : Path coarse) (refined : Path fine)
    (original : fine.entries = Bank.refineEntries coarse.entries) (index : Index coarse) (time : Rational) :
    refined.rotation (rightChildIndex original index) time =
      refined.rotationPrefix (leftChildIndex original index).val (leftChildIndex original index).isLt.le *
        ((reading.entry index).refine.1.rotation * (reading.entry index).refine.2.values.rotation.point time) := by
  dsimp only [rotation]
  change refined.rotationPrefix ((leftChildIndex original index).val + 1) _ * _ = _
  rewrite [refined.rotationPrefix_succ, reading.leftChild_entry refined original index,
    reading.rightChild_entry refined original index]
  exact Gaussian.Basic.mul_assoc _ _ _

/-- The actual first-half reading changes only its original stored prefix, while retaining the identical old step. -/
theorem refinement_left_rotation_le (reading : Path coarse) (refined : Path fine)
    (original : fine.entries = Bank.refineEntries coarse.entries) (index : Index coarse) (time width : Rational)
    (within : ∀ entry ∈ coarse.entries, entry.interval.Within 0 1)
    (widths : ∀ entry ∈ coarse.entries, entry.interval.finish - entry.interval.start ≤ width)
    (expression : RationalPolynomial) (originalExpression : expression = Step.angularExpression scale map)
    (floor secantBound valueBound : Rational) (bounds : UnitBounds scale map expression floor secantBound valueBound) :
    (reading.rotation index time - refined.rotation (leftChildIndex original index) time).normSq ≤
      refinementBound width floor secantBound valueBound * (index.val : Rational) ^ 2 := by
  have previous := reading.rotationPrefix_refinement_le refined original index width within widths
    expression originalExpression floor secantBound valueBound bounds
  have unit : ((reading.entry index).values.rotation.point time).normSq = 1 := by
    rewrite [(reading.entry index).values.rotation_eq]
    exact Step.rotation_normSq _ _ _
  rewrite [reading.rotation_leftChild refined original index time]
  change (_ * (reading.entry index).values.rotation.point time -
    _ * (reading.entry index).values.rotation.point time).normSq ≤ _
  have difference : reading.rotationPrefix index.val index.isLt.le * (reading.entry index).values.rotation.point time -
      refined.rotationPrefix (leftChildIndex original index).val (leftChildIndex original index).isLt.le *
        (reading.entry index).values.rotation.point time =
      (reading.rotationPrefix index.val index.isLt.le -
        refined.rotationPrefix (leftChildIndex original index).val (leftChildIndex original index).isLt.le) *
          (reading.entry index).values.rotation.point time := by ring1
  rewrite [difference, Canonical.normSq_mul, unit, Fraction.Field.mul_one_direct]
  exact previous.trans_eq (by ring1)

/-- The actual second-half reading pays its original prefix changes and its genuine truncated midpoint-step error.

Unit original factors give weights equal to the actual preceding parent
count and one final partial cell. The original weighted norm inequality
therefore retains count-squared payment, without an additional unaccounted
factor in the original request schedule.
-/
theorem refinement_right_rotation_le (reading : Path coarse) (refined : Path fine)
    (original : fine.entries = Bank.refineEntries coarse.entries) (index : Index coarse) (time width : Rational)
    (within : ∀ entry ∈ coarse.entries, entry.interval.Within 0 1)
    (widths : ∀ entry ∈ coarse.entries, entry.interval.finish - entry.interval.start ≤ width)
    (lower : Interval.midpoint (reading.entry index).interval ≤ time)
    (upper : time ≤ (reading.entry index).interval.finish)
    (expression : RationalPolynomial) (originalExpression : expression = Step.angularExpression scale map)
    (floor secantBound valueBound : Rational) (bounds : UnitBounds scale map expression floor secantBound valueBound) :
    (reading.rotation index time - refined.rotation (rightChildIndex original index) time).normSq ≤
      refinementBound width floor secantBound valueBound * ((index.val : Rational) + 1) ^ 2 := by
  have previous := reading.rotationPrefix_refinement_le refined original index width within widths
    expression originalExpression floor secantBound valueBound bounds
  have last := (reading.entry index).refinement_right_unit_le
    (within (reading.entry index) (List.getElem_mem index.isLt)) time width lower upper
    (widths (reading.entry index) (List.getElem_mem index.isLt))
    expression originalExpression floor secantBound valueBound bounds
  let coarsePrevious := reading.rotationPrefix index.val index.isLt.le
  let finePrevious :=
    refined.rotationPrefix (leftChildIndex original index).val (leftChildIndex original index).isLt.le
  let coarseCurrent := (reading.entry index).values.rotation.point time
  let fineCurrent := (reading.entry index).refine.1.rotation * (reading.entry index).refine.2.values.rotation.point time
  have currentUnit : coarseCurrent.normSq = 1 := by
    dsimp only [coarseCurrent]
    rewrite [(reading.entry index).values.rotation_eq]
    exact Step.rotation_normSq _ _ _
  have first : ((coarsePrevious - finePrevious) * coarseCurrent).normSq ≤
      refinementBound width floor secantBound valueBound * (index.val : Rational) ^ 2 := by
    rewrite [Canonical.normSq_mul, currentUnit, Fraction.Field.mul_one_direct]
    exact previous.trans_eq (by ring1)
  have second : (finePrevious * (coarseCurrent - fineCurrent)).normSq ≤
      refinementBound width floor secantBound valueBound * (1 : Rational) ^ 2 := by
    rewrite [Canonical.normSq_mul, refined.rotationPrefix_normSq, Fraction.Field.one_mul]
    exact last.trans_eq (by ring1)
  have weighted := Gaussian.Norm.Weighted.normSq_add_weighted
    (x := (coarsePrevious - finePrevious) * coarseCurrent)
    (y := finePrevious * (coarseCurrent - fineCurrent))
    (density := refinementBound width floor secantBound valueBound) (a := (index.val : Rational)) (b := 1)
    (Fraction.Cast.Order.natCast_le_direct (Nat.zero_le index.val)) (show (0 : Rational) ≤ 1 by decide)
    ((Gaussian.Norm.Basic.normSq_eq_canonical _).trans_le first)
    ((Gaussian.Norm.Basic.normSq_eq_canonical _).trans_le second)
  rewrite [Gaussian.Norm.Basic.normSq_eq_canonical] at weighted
  rewrite [reading.rotation_rightChild refined original index time]
  change (coarsePrevious * coarseCurrent - finePrevious * fineCurrent).normSq ≤ _
  rewrite [Gaussian.Multiplication.product_difference_identity]
  exact weighted

/-- The actual time-refinement constructor selects the retained left child at or before the original midpoint. -/
theorem refineLocation_left (reading : Path coarse) (refined : Path fine)
    (original : fine.entries = Bank.refineEntries coarse.entries) {time : Rational}
    (location : Location coarse time) (before : time ≤ Interval.midpoint location.entry.interval) :
    (reading.refineLocation refined original location).index = leftChildIndex original location.index := by
  cases comparison : Basic.instDecidableLE time (Interval.midpoint location.entry.interval) with
  | isTrue actual =>
      dsimp only [refineLocation]
      rewrite [comparison]
      rfl
  | isFalse actual => exact False.elim (actual before)

/-- The actual time-refinement constructor selects the retained midpoint child strictly after that midpoint. -/
theorem refineLocation_right (reading : Path coarse) (refined : Path fine)
    (original : fine.entries = Bank.refineEntries coarse.entries) {time : Rational}
    (location : Location coarse time) (after : ¬time ≤ Interval.midpoint location.entry.interval) :
    (reading.refineLocation refined original location).index = rightChildIndex original location.index := by
  cases comparison : Basic.instDecidableLE time (Interval.midpoint location.entry.interval) with
  | isTrue actual => exact False.elim (after actual)
  | isFalse actual =>
      dsimp only [refineLocation]
      rewrite [comparison]
      rfl

/-- Actual midpoint refinement preserves the original earliest-containing occurrence convention.

Every preceding original parent had already finished before this time.
Actual child midpoint bounds preserve those failures. On the second half,
the newly preceding first child has also genuinely finished before the
time by the same executable strict-midpoint branch.
-/
theorem refineLocation_earliest (reading : Path coarse) (refined : Path fine)
    (original : fine.entries = Bank.refineEntries coarse.entries) {time : Rational}
    (location : Location coarse time)
    (ordered : ∀ entry ∈ coarse.entries, entry.interval.start ≤ entry.interval.finish)
    (earliest : location.Earliest) : (reading.refineLocation refined original location).Earliest := by
  intro previous bound before
  have refinedBound : previous < (Bank.refineEntries coarse.entries).length :=
    Nat.lt_of_lt_of_le bound (congrArg List.length original).le
  have retained : fine.entries[previous]'bound =
      (Bank.refineEntries coarse.entries)[previous]'refinedBound := getElem_congr original rfl bound
  cases comparison : Basic.instDecidableLE time (Interval.midpoint location.entry.interval) with
  | isTrue inside =>
      rewrite (config := {transparency := .default})
        [reading.refineLocation_left refined original location inside, leftChildIndex_val] at before
      rewrite [retained]
      exact Bank.refineEntries_finishes_before time coarse.entries location.index.val ordered earliest
        previous refinedBound before
  | isFalse outside =>
      rewrite (config := {transparency := .default})
        [reading.refineLocation_right refined original location outside, rightChildIndex_val] at before
      by_cases preceding : previous < 2 * location.index.val
      · rewrite [retained]
        exact Bank.refineEntries_finishes_before time coarse.entries location.index.val ordered earliest
          previous refinedBound preceding
      · have same : previous = (leftChildIndex original location.index).val := by
          have value : previous = 2 * location.index.val := by omega0
          exact value.trans (leftChildIndex_val original location.index).symm
        have actual : fine.entries[previous]'bound = refined.entry (leftChildIndex original location.index) :=
          getElem_congr (Eq.refl fine.entries) same bound
        rewrite [actual, reading.leftChild_entry refined original location.index]
        exact outside

/-- The refined original occurrence and an independently run whole-word scan select the identical bounded index. -/
theorem refineLocation_index_eq_locate (reading : Path coarse) (refined : Path fine)
    (original : fine.entries = Bank.refineEntries coarse.entries) {time : Rational}
    (location : Location coarse time)
    (ordered : ∀ entry ∈ coarse.entries, entry.interval.start ≤ entry.interval.finish)
    (earliest : location.Earliest) (start finish : Rational)
    (chain : Interval.Chain start finish (fine.entries.map Entry.interval))
    (nonempty : 0 < fine.entries.length) (lower : start ≤ time) (upper : time ≤ finish) :
    (reading.refineLocation refined original location).index =
      (refined.locate start finish time chain nonempty lower upper).index :=
  Interval.Location.index_eq_of_earliest (reading.refineLocation_earliest refined original location ordered earliest)
    (refined.locate_earliest start finish time chain nonempty lower upper)

/-- Every actual retained parent time location has the same count-squared refinement payment at that physical time.

The derived fine location is in the supplied original fine bank. Actual
parent-to-child provenance selects the correct half; the original prefix
products and genuine truncated coefficient estimate derive the comparison.
The bound is independent of the particular admitted physical time.
-/
theorem refinement_rotation_le (reading : Path coarse) (refined : Path fine)
    (original : fine.entries = Bank.refineEntries coarse.entries) {time : Rational}
    (location : Location coarse time) (width : Rational)
    (within : ∀ entry ∈ coarse.entries, entry.interval.Within 0 1)
    (widths : ∀ entry ∈ coarse.entries, entry.interval.finish - entry.interval.start ≤ width)
    (expression : RationalPolynomial) (originalExpression : expression = Step.angularExpression scale map)
    (floor secantBound valueBound : Rational) (bounds : UnitBounds scale map expression floor secantBound valueBound) :
    (reading.rotation location.index time -
      refined.rotation (reading.refineLocation refined original location).index time).normSq ≤
        (coarse.entries.length : Rational) * ((coarse.entries.length : Rational) *
          refinementBound width floor secantBound valueBound) := by
  have allowanceNonnegative := refinementBound_nonnegative width floor secantBound valueBound
    bounds.1 bounds.2.1 bounds.2.2.1
  cases comparison : Basic.instDecidableLE time (Interval.midpoint location.entry.interval) with
  | isTrue before =>
      rewrite [reading.refineLocation_left refined original location before]
      have localBound := reading.refinement_left_rotation_le refined original location.index time width within widths
        expression originalExpression floor secantBound valueBound bounds
      have counts := Arithmetic.pow_le_pow_direct
        (Fraction.Cast.Order.natCast_le_direct (Nat.zero_le location.index.val))
        (Fraction.Cast.Order.natCast_le_direct location.index.isLt.le) 2
      exact localBound.trans ((Arithmetic.mul_le_mul_of_nonneg_left_direct counts allowanceNonnegative).trans_eq
        (by ring1))
  | isFalse after =>
      rewrite [reading.refineLocation_right refined original location after]
      have lower : Interval.midpoint location.entry.interval ≤ time :=
        (Basic.le_total time (Interval.midpoint location.entry.interval)).resolve_left after
      have localBound := reading.refinement_right_rotation_le refined original location.index time width within widths
        lower location.upper expression originalExpression floor secantBound valueBound bounds
      have cast := Fraction.Cast.Order.natCast_le_direct (Nat.succ_le_of_lt location.index.isLt)
      change ((location.index.val + 1 : Nat) : Rational) ≤ (coarse.entries.length : Rational) at cast
      rewrite [Fraction.Cast.natCast_add_direct] at cast
      change (location.index.val : Rational) + 1 ≤ (coarse.entries.length : Rational) at cast
      have counts := Arithmetic.pow_le_pow_direct
        (Arithmetic.add_le_add_direct
          (Fraction.Cast.Order.natCast_le_direct (Nat.zero_le location.index.val)) (show (0 : Rational) ≤ 1 by decide))
        cast 2
      exact localBound.trans ((Arithmetic.mul_le_mul_of_nonneg_left_direct counts allowanceNonnegative).trans_eq
        (by ring1))

/-- Actual retained unit-stage point readings have the same genuine dyadic adjacent allowance at every admitted time. -/
theorem adjacent_rotation_le (values : At scale path source Grid.unitInterval)
    (reading : Path coarse) (refined : Path fine) (depth : Nat)
    (coarseOriginal : coarse.entries = ((Bank.ofUnit values).advance depth).entries)
    (fineOriginal : fine.entries = Bank.refineEntries coarse.entries) {time : Rational}
    (location : Location coarse time)
    (expression : RationalPolynomial) (original : expression = Step.angularExpression scale map)
    (floor secantBound valueBound : Rational) (bounds : UnitBounds scale map expression floor secantBound valueBound) :
    (reading.rotation location.index time -
      refined.rotation (reading.refineLocation refined fineOriginal location).index time).normSq ≤
        quarterRadius (refinementScale floor secantBound valueBound) depth := by
  have within : ∀ entry ∈ coarse.entries, entry.interval.Within 0 1 :=
    coarseOriginal.symm ▸ (Bank.ofUnit values).advance_within 0 1 (Bank.ofUnit_within values) depth
  have widths : ∀ entry ∈ coarse.entries,
      entry.interval.finish - entry.interval.start = (1 / 2 : Rational) ^ depth :=
    coarseOriginal.symm ▸ (Bank.ofUnit values).advance_width (Bank.ofUnit_width values) depth
  have count : coarse.entries.length = 2 ^ depth := by
    rewrite [coarseOriginal, Bank.advance_length, Bank.ofUnit_length, Nat.mul_one]
    rfl
  have actual := reading.refinement_rotation_le refined fineOriginal location ((1 / 2 : Rational) ^ depth)
    within (fun entry member => (widths entry member).le) expression original floor secantBound valueBound bounds
  have widthBound := dyadic_width_bounds depth
  have fourth := refinementBound_le_fourth widthBound.1 widthBound.2 bounds.1 bounds.2.1 bounds.2.2.1
  have paid := Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Arithmetic.mul_le_mul_of_nonneg_left_direct fourth
      (Fraction.Cast.Order.natCast_le_direct (Nat.zero_le coarse.entries.length)))
    (Fraction.Cast.Order.natCast_le_direct (Nat.zero_le coarse.entries.length))
  apply actual.trans (paid.trans_eq ?_)
  rewrite [count]
  exact dyadic_count_fourth _ _

/-- The actual original physical reading has its retained initial-to-current metric normalizer.

The original prefix chain and same step domain telescope through the actual
selected starting point. The normalized rotation still reads the original
prefix list and retained original rotation curve.
-/
theorem normalization (reading : Path coarse) (index : Index coarse) (start finish time : Rational)
    (chain : Interval.Chain start finish (coarse.entries.map Entry.interval))
    (startDomain : Step.Domain scale map start) (domain : Step.Domain scale map time)
    (domains : ∀ entry ∈ coarse.entries, Step.Domain scale map entry.interval.start ∧
      Step.Domain scale map entry.interval.finish) :
    reading.point index time =
      (⟨scale.eval (Point.environment (map.eval ⟨start, 0⟩)) /
        scale.eval (Point.environment (map.eval ⟨time, 0⟩)), 0⟩ : Canonical) * reading.rotation index time := by
  dsimp only [point, rotation]
  rewrite [reading.physicalPrefix_normalization index start finish chain startDomain domains,
    (reading.entry index).values.point time domain.1 domain.2.1 domain.2.2.ne',
    (reading.entry index).values.rotation_eq]
  let initialScale := scale.eval (Point.environment (map.eval ⟨start, 0⟩))
  let parentScale := scale.eval (Point.environment (map.eval ⟨(reading.entry index).interval.start, 0⟩))
  let currentScale := scale.eval (Point.environment (map.eval ⟨time, 0⟩))
  let previous := reading.rotationPrefix index.val index.isLt.le
  let currentRotation :=
    (Step.rotation (Conformal.Square.curveAngular scale source (reading.entry index).interval.start)
      (reading.entry index).interval.start).point time
  have scalar := Fraction.Compatibility.div_mul_div_telescope initialScale parentScale currentScale
    (domains (reading.entry index) (List.getElem_mem index.isLt)).1.2.2.ne' domain.2.2.ne'
  have factors : (⟨initialScale / parentScale, 0⟩ : Canonical) * ⟨parentScale / currentScale, 0⟩ =
      ⟨initialScale / currentScale, 0⟩ :=
    (Gaussian.RationalEmbedding.coordinate_mul (initialScale / parentScale)
    (parentScale / currentScale)).symm.trans
      (congrArg Gaussian.RationalEmbedding.PolynomialEmbedding.coordinate scalar)
  change ((⟨initialScale / parentScale, 0⟩ : Canonical) * previous) *
    (⟨parentScale / currentScale, 0⟩ * currentRotation) =
      ⟨initialScale / currentScale, 0⟩ * (previous * currentRotation)
  calc
    _ = ((⟨initialScale / parentScale, 0⟩ : Canonical) * ⟨parentScale / currentScale, 0⟩) *
        (previous * currentRotation) := by ring1
    _ = _ := by rewrite [factors]; rfl

/-- The current original metric measures same-time physical differences by their actual normalized rotation error. -/
theorem difference_quadrance (reading : Path coarse) (refined : Path fine) (first : Index coarse) (second : Index fine)
    (start finish time : Rational)
    (coarseChain : Interval.Chain start finish (coarse.entries.map Entry.interval))
    (fineChain : Interval.Chain start finish (fine.entries.map Entry.interval))
    (startDomain : Step.Domain scale map start) (domain : Step.Domain scale map time)
    (coarseDomains : ∀ entry ∈ coarse.entries, Step.Domain scale map entry.interval.start ∧
      Step.Domain scale map entry.interval.finish)
    (fineDomains : ∀ entry ∈ fine.entries, Step.Domain scale map entry.interval.start ∧
      Step.Domain scale map entry.interval.finish) :
    let difference := reading.point first time - refined.point second time
    ((Field.conformal (RationalFunction.mul scale scale)).formAt (map.eval ⟨time, 0⟩)).quadrance
      ⟨difference.re, difference.im⟩ =
        (scale.eval (Point.environment (map.eval ⟨start, 0⟩))) ^ 2 *
          (reading.rotation first time - refined.rotation second time).normSq := by
  have actualDifference : reading.point first time - refined.point second time =
      (⟨scale.eval (Point.environment (map.eval ⟨start, 0⟩)) /
        scale.eval (Point.environment (map.eval ⟨time, 0⟩)), 0⟩ : Canonical) *
          (reading.rotation first time - refined.rotation second time) := by
    rewrite [reading.normalization first start finish time coarseChain startDomain domain coarseDomains,
      refined.normalization second start finish time fineChain startDomain domain fineDomains]
    ring1
  dsimp only
  rewrite [actualDifference, Gram.quadrance, Field.Conformal.formAt, RationalFunction.eval_mul]
  dsimp only [Gram.pairing, Gram.ofCoefficients, Gram.ofMatrix]
  have nonzero := domain.2.2.ne'
  generalize current_eq : scale.eval (Point.environment (map.eval ⟨time, 0⟩)) = current at nonzero ⊢
  have cancel := Fraction.Field.mul_inv_cancel current nonzero
  generalize normalized_eq : reading.rotation first time - refined.rotation second time = normalized
  simp only [Gaussian.Basic.mul_re, Gaussian.Basic.mul_im, Fraction.Field.div_eq_mul_inv_direct]
  calc
    _ = (scale.eval (Point.environment (map.eval ⟨start, 0⟩))) ^ 2 * normalized.normSq *
        ((current * current⁻¹) * (current * current⁻¹)) := by
      dsimp only [Canonical.normSq]
      ring1
    _ = _ := by rewrite [cancel]; ring1

/-- Original supplied prefix-cache readings indexed by their same original retained bank family. -/
@[expose] def Readings (banks : Nat → Bank scale path source) : Type := ∀ depth, Path (banks depth)

/-- Original actual time locations indexed by the same retained stage banks and physical time. -/
@[expose] def Locations (banks : Nat → Bank scale path source) (time : Rational) : Type :=
  ∀ depth, Location (banks depth) time

/-- Original location refinement provenance over the same supplied stage banks and actual prefix readings.

This proposition records only the genuine next-location constructor equation.
Original `UnitStagesFrom` already retains the actual parent-to-child inventory;
no desired pointwise comparison, output or ODE identity is a field.
-/
@[expose] def Refinements
    {values : At scale path source Grid.unitInterval}
    {banks : Nat → Bank scale path source} {origin : Nat} (stages : Bank.UnitStagesFrom values origin banks)
    (readings : Readings banks) {time : Rational} (locations : Locations banks time) : Prop :=
  ∀ depth, locations (depth + 1) =
    (readings depth).refineLocation (readings (depth + 1)) (stages.refine_entries depth) (locations depth)

/-- Factor the actual next-location construction over its original indexed bank and prefix caches. -/
private def nextLocation
    {values : At scale path source Grid.unitInterval}
    {banks : Nat → Bank scale path source} {origin : Nat} (stages : Bank.UnitStagesFrom values origin banks)
    (readings : Readings banks) (time : Rational) (depth : Nat) :
    Location (banks depth) time → Location (banks (depth + 1)) time :=
  (readings depth).refineLocation (readings (depth + 1)) (stages.refine_entries depth)

/-- Construct actual finite stage locations from the original first location and supplied original cache families.

Only bounded location selection advances. All metric, step, bank and prefix
objects are supplied original caches; this constructor rebuilds none of them.
Callers can retain its returned locations before evaluating physical points.
-/
def locationsOfFirst
    {values : At scale path source Grid.unitInterval}
    {banks : Nat → Bank scale path source} {origin : Nat} (stages : Bank.UnitStagesFrom values origin banks)
    (readings : Readings banks) (time : Rational) (first : Location (banks 0) time) : Locations banks time
  | 0 => first
  | depth + 1 => nextLocation stages readings time depth (locationsOfFirst stages readings time first depth)

/-- The constructed zero-stage location is exactly the supplied original bounded first location. -/
theorem locationsOfFirst_zero
    {values : At scale path source Grid.unitInterval}
    {banks : Nat → Bank scale path source} {origin : Nat} (stages : Bank.UnitStagesFrom values origin banks)
    (readings : Readings banks) (time : Rational) (first : Location (banks 0) time) :
    locationsOfFirst stages readings time first 0 = first :=
  Eq.trans (show _ = first from rfl) (Eq.refl _)

/-- Every actual constructed next location retains the original bank and prefix-family construction equation. -/
theorem locationsOfFirst_refinements
    {values : At scale path source Grid.unitInterval}
    {banks : Nat → Bank scale path source} {origin : Nat} (stages : Bank.UnitStagesFrom values origin banks)
    (readings : Readings banks) (time : Rational) (first : Location (banks 0) time) :
    Refinements stages readings (locationsOfFirst stages readings time first) := by
  intro depth
  exact Eq.trans (show _ = _ from rfl) (Eq.refl _)

namespace Refinements

variable {values : At scale path source Grid.unitInterval}
  {banks : Nat → Bank scale path source} {origin : Nat} {stages : Bank.UnitStagesFrom values origin banks}
  {readings : Readings banks} {time : Rational} {locations : Locations banks time}

/-- Original earliest-occurrence provenance is preserved at every actual finite synchronized refinement. -/
theorem earliest (refinements : Refinements stages readings locations)
    (initial : (locations 0).Earliest) : ∀ depth, (locations depth).Earliest
  | 0 => initial
  | depth + 1 => by
      rewrite [refinements depth]
      exact (readings depth).refineLocation_earliest (readings (depth + 1)) (stages.refine_entries depth)
        (locations depth) (fun entry member => (stages.within depth entry member).2.1)
        (refinements.earliest initial depth)

/-- Any independently selected earliest original occurrence has the identical synchronized finite coordinate. -/
theorem index_eq_of_earliest (refinements : Refinements stages readings locations)
    (initial : (locations 0).Earliest) (depth : Nat) (independent : Location (banks depth) time)
    (independentEarliest : independent.Earliest) : (locations depth).index = independent.index :=
  Interval.Location.index_eq_of_earliest (refinements.earliest initial depth) independentEarliest

/-- Independently selected earliest occurrences read the identical physical point from the original stored prefixes. -/
theorem pointAt_eq_of_earliest (refinements : Refinements stages readings locations)
    (initial : (locations 0).Earliest) (depth : Nat) (independent : Location (banks depth) time)
    (independentEarliest : independent.Earliest) :
    (readings depth).pointAt (locations depth) = (readings depth).pointAt independent :=
  congrArg (fun index => (readings depth).point index time)
    (refinements.index_eq_of_earliest initial depth independent independentEarliest)

/-- Genuine cell estimates and original location-construction equations derive adjacent same-time comparisons. -/
theorem adjacent (refinements : Refinements stages readings locations)
    (expression : RationalPolynomial) (original : expression = Step.angularExpression scale map)
    (floor secantBound valueBound : Rational) (bounds : UnitBounds scale map expression floor secantBound valueBound)
    (depth : Nat) :
    Gaussian.Norm.Basic.normSq
      ((readings (depth + 1)).rotation (locations (depth + 1)).index time -
        (readings depth).rotation (locations depth).index time) ≤
      quarterRadius (refinementScale floor secantBound valueBound) (origin + depth) := by
  have actual := adjacent_rotation_le values (readings depth) (readings (depth + 1)) (origin + depth)
    (stages depth) (stages.refine_entries depth) (locations depth)
    expression original floor secantBound valueBound bounds
  rewrite [← refinements depth] at actual
  have reverse : Gaussian.Norm.Basic.normSq
      ((readings (depth + 1)).rotation (locations (depth + 1)).index time -
        (readings depth).rotation (locations depth).index time) =
      ((readings depth).rotation (locations depth).index time -
        (readings (depth + 1)).rotation (locations (depth + 1)).index time).normSq := by
    dsimp only [Gaussian.Norm.Basic.normSq, Canonical.normSq]
    simp only [Gaussian.Basic.sub_re, Gaussian.Basic.sub_im]
    ring1
  exact reverse.trans_le actual

/-- Every finite later original same-time reading receives the derived uniform original quarter-radius allowance.

The original finite-tail theorem consumes the actual adjacent comparisons.
All bank, prefix, location and source owners remain the supplied originals;
this is a quantitative comparison, not a declaration of a parallel solution.
-/
theorem later_close (refinements : Refinements stages readings locations)
    (expression : RationalPolynomial) (original : expression = Step.angularExpression scale map)
    (floor secantBound valueBound : Rational) (bounds : UnitBounds scale map expression floor secantBound valueBound)
    {earlier later : Nat} (ordered : earlier ≤ later) :
    Gaussian.Norm.Basic.normSq
      ((readings later).rotation (locations later).index time -
        (readings earlier).rotation (locations earlier).index time) ≤
      quarterRadius (4 * refinementScale floor secantBound valueBound) (origin + earlier) := by
  have derived := GeometricApproximation.later_close_of_adjacent
    (fun depth => (readings depth).rotation (locations depth).index time)
    (quarterRadius (refinementScale floor secantBound valueBound) origin)
    (quarterRadius_nonneg
      (refinementScale_nonnegative bounds.1 bounds.2.1 bounds.2.2.1) origin)
    (fun depth => (refinements.adjacent expression original floor secantBound valueBound bounds depth).trans_eq
      (quarterRadius_add _ origin depth)) ordered
  exact derived.trans_eq (by
    rewrite [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow,
      quarterRadius_eq_mul_pow, _root_.pow_add]
    exact (show ∀ movement first second : Rational,
      (4 * (movement * first)) * second = (4 * movement) * (first * second) from
        fun movement first second => by ring1) _ _ _)

/-- Every finite later actual same-time physical reading is paid in the same original initial metric units. -/
theorem physical_later_le (refinements : Refinements stages readings locations)
    (expression : RationalPolynomial) (original : expression = Step.angularExpression scale map)
    (floor secantBound valueBound : Rational) (bounds : UnitBounds scale map expression floor secantBound valueBound)
    {earlier later : Nat} (ordered : earlier ≤ later) :
    let difference := (readings earlier).pointAt (locations earlier) - (readings later).pointAt (locations later)
    ((Field.conformal (RationalFunction.mul scale scale)).formAt (map.eval ⟨time, 0⟩)).quadrance
      ⟨difference.re, difference.im⟩ ≤
        quarterRadius ((scale.eval (Point.environment (map.eval ⟨0, 0⟩))) ^ 2 *
          (4 * refinementScale floor secantBound valueBound)) (origin + earlier) := by
  have domains (depth : Nat) : ∀ entry ∈ (banks depth).entries,
      Step.Domain scale map entry.interval.start ∧ Step.Domain scale map entry.interval.finish := by
    intro entry member
    have within := stages.within depth entry member
    exact ⟨bounds.2.2.2.1 _ within.1 (within.2.1.trans within.2.2),
      bounds.2.2.2.1 _ (within.1.trans within.2.1) within.2.2⟩
  have within := stages.within earlier (locations earlier).entry (List.getElem_mem (locations earlier).index.isLt)
  have domain := bounds.2.2.2.1 time (within.1.trans (locations earlier).lower)
    ((locations earlier).upper.trans within.2.2)
  have identity := (readings earlier).difference_quadrance (readings later)
    (locations earlier).index (locations later).index 0 1 time (stages.chain earlier) (stages.chain later)
    (bounds.2.2.2.1 0 (by decide) (by decide)) domain (domains earlier) (domains later)
  have bound := refinements.later_close expression original floor secantBound valueBound bounds ordered
  have reverse : ((readings earlier).rotation (locations earlier).index time -
      (readings later).rotation (locations later).index time).normSq =
      Gaussian.Norm.Basic.normSq ((readings later).rotation (locations later).index time -
        (readings earlier).rotation (locations earlier).index time) := by
    dsimp only [Gaussian.Norm.Basic.normSq, Canonical.normSq]
    simp only [Gaussian.Basic.sub_re, Gaussian.Basic.sub_im]
    ring1
  have paid := Arithmetic.mul_le_mul_of_nonneg_left_direct (reverse.trans_le bound)
    (Arithmetic.sq_nonneg_direct (scale.eval (Point.environment (map.eval ⟨0, 0⟩))))
  exact identity.trans_le (paid.trans_eq (by
    rewrite [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow]
    ring1))

/-- Genuine finite all-later physical bounds hold for independently selected original earliest occurrences.

The actual earliest property comes from the original whole-word scan.
Derived finite index uniqueness transports the original synchronized bound;
no point, selector, output or integral equality is supplied as a premise.
-/
theorem physical_later_le_of_earliest (refinements : Refinements stages readings locations)
    (initial : (locations 0).Earliest) (independent : Locations banks time)
    (independentEarliest : ∀ depth, (independent depth).Earliest)
    (expression : RationalPolynomial) (original : expression = Step.angularExpression scale map)
    (floor secantBound valueBound : Rational) (bounds : UnitBounds scale map expression floor secantBound valueBound)
    {earlier later : Nat} (ordered : earlier ≤ later) :
    let difference := (readings earlier).pointAt (independent earlier) - (readings later).pointAt (independent later)
    ((Field.conformal (RationalFunction.mul scale scale)).formAt (map.eval ⟨time, 0⟩)).quadrance
      ⟨difference.re, difference.im⟩ ≤
        quarterRadius ((scale.eval (Point.environment (map.eval ⟨0, 0⟩))) ^ 2 *
          (4 * refinementScale floor secantBound valueBound)) (origin + earlier) := by
  have actual := refinements.physical_later_le expression original floor secantBound valueBound bounds ordered
  have first := refinements.pointAt_eq_of_earliest initial earlier (independent earlier) (independentEarliest earlier)
  have last := refinements.pointAt_eq_of_earliest initial later (independent later) (independentEarliest later)
  dsimp only at actual ⊢
  rewrite [first, last] at actual
  exact actual

/-- The same original saved-bank request pays every actual finite later same-time physical comparison.

The supplied bank identity adopts that actual returned cache in the original
stage family. Its dependent transports retain the same original prefix and
location values. The genuine uniform finite-tail bound and the same
`Paid.payment` establish the target inequality, with no new finite search.
-/
theorem paid_later (refinements : Refinements stages readings locations)
    (expression : RationalPolynomial) (original : expression = Step.angularExpression scale map)
    (floor secantBound valueBound : Rational) (bounds : UnitBounds scale map expression floor secantBound valueBound)
    {saved : Bank scale path source} {current : Nat} {target : Rational}
    (paid : Bank.Paid saved current ((scale.eval (Point.environment (map.eval ⟨0, 0⟩))) ^ 2 *
      (4 * refinementScale floor secantBound valueBound)) target)
    (originalIndex : origin = paid.index) (originalPaid : banks 0 = paid.bank) (later : Nat) :
    let savedReading : Path paid.bank := originalPaid ▸ readings 0
    let savedLocation : Location paid.bank time := originalPaid ▸ locations 0
    let difference := savedReading.pointAt savedLocation - (readings later).pointAt (locations later)
    ((Field.conformal (RationalFunction.mul scale scale)).formAt (map.eval ⟨time, 0⟩)).quadrance
      ⟨difference.re, difference.im⟩ < target := by
  have same := (readings 0).pointAt_transport (locations 0) originalPaid
  dsimp only
  rewrite [same]
  have bound := refinements.physical_later_le expression original floor secantBound valueBound bounds
    (earlier := 0) (later := later) (Nat.zero_le later)
  rewrite [Nat.add_zero, originalIndex] at bound
  exact bound.trans_lt paid.payment

/-- The same original saved-bank payment controls independently scanned original earliest occurrences. -/
theorem paid_later_of_earliest (refinements : Refinements stages readings locations)
    (initial : (locations 0).Earliest) (independent : Locations banks time)
    (independentEarliest : ∀ depth, (independent depth).Earliest)
    (expression : RationalPolynomial) (original : expression = Step.angularExpression scale map)
    (floor secantBound valueBound : Rational) (bounds : UnitBounds scale map expression floor secantBound valueBound)
    {saved : Bank scale path source} {current : Nat} {target : Rational}
    (paid : Bank.Paid saved current ((scale.eval (Point.environment (map.eval ⟨0, 0⟩))) ^ 2 *
      (4 * refinementScale floor secantBound valueBound)) target)
    (originalIndex : origin = paid.index) (originalPaid : banks 0 = paid.bank) (later : Nat) :
    let savedReading : Path paid.bank := originalPaid ▸ readings 0
    let savedLocation : Location paid.bank time := originalPaid ▸ independent 0
    let difference := savedReading.pointAt savedLocation - (readings later).pointAt (independent later)
    ((Field.conformal (RationalFunction.mul scale scale)).formAt (map.eval ⟨time, 0⟩)).quadrance
      ⟨difference.re, difference.im⟩ < target := by
  have same := (readings 0).pointAt_transport (independent 0) originalPaid
  dsimp only
  rewrite [same]
  have actual := refinements.physical_later_le_of_earliest initial independent independentEarliest
    expression original floor secantBound valueBound bounds (earlier := 0) (later := later) (Nat.zero_le later)
  rewrite [Nat.add_zero, originalIndex] at actual
  exact actual.trans_lt paid.payment

/-- One original request simultaneously pays actual same-time refinement and the genuine covariant residual.

The physical reading and location are the same retained returned-bank
objects. Original seed provenance, coefficient witnesses, supplied circle
differential and numeric connection derive the residual payment; no ODE or
integral identity is assumed.
-/
theorem paid_consistency (refinements : Refinements stages readings locations)
    (expression : RationalPolynomial) (original : expression = Step.angularExpression scale map)
    (floor secantBound valueBound : Rational) (bounds : UnitBounds scale map expression floor secantBound valueBound)
    {saved : Bank scale path source} {current : Nat} {target : Rational}
    (paid : Bank.Paid saved current ((scale.eval (Point.environment (map.eval ⟨0, 0⟩))) ^ 2 *
      (4 * refinementScale floor secantBound valueBound)) target)
    (originalSaved : saved = (Bank.ofUnit values).advance current)
    (originalIndex : origin = paid.index) (originalPaid : banks 0 = paid.bank) (later : Nat)
    (circleDifferential : (Purelib.RationalFunctions.Curve.Canonical.Circle.circle 1).Differential)
    {admitted : (Field.conformal (RationalFunction.mul scale scale)).Admitted (map.eval ⟨time, 0⟩)}
    {data : Field.Differential (Field.conformal (RationalFunction.mul scale scale)) (map.eval ⟨time, 0⟩) admitted}
    (connection : Connection data) :
    let savedReading : Path paid.bank := originalPaid ▸ readings 0
    let savedLocation : Location paid.bank time := originalPaid ▸ locations 0
    let difference := savedReading.pointAt savedLocation - (readings later).pointAt (locations later)
    ((Field.conformal (RationalFunction.mul scale scale)).formAt (map.eval ⟨time, 0⟩)).quadrance
      ⟨difference.re, difference.im⟩ < target ∧
        data.form.quadrance (savedReading.defectAt savedLocation connection) < target := by
  dsimp only
  constructor
  · exact refinements.paid_later expression original floor secantBound valueBound bounds paid
      originalIndex originalPaid later
  · let savedReading : Path paid.bank := originalPaid ▸ readings 0
    let savedLocation : Location paid.bank time := originalPaid ▸ locations 0
    exact paid.residual expression original floor secantBound valueBound bounds originalSaved savedReading
      savedLocation.index circleDifferential time savedLocation.lower savedLocation.upper connection

/-- The retained same-time normalized rotations form their original geometric observation.

The original finite bank, prefix and synchronized-location families remain
its sample owners. The already derived all-later refinement bound supplies
coherence; no sample, bank, prefix or location constructor is replayed.
-/
def geometric (refinements : Refinements stages readings locations)
    (expression : RationalPolynomial) (original : expression = Step.angularExpression scale map)
    (floor secantBound valueBound : Rational) (bounds : UnitBounds scale map expression floor secantBound valueBound) :
    GeometricApproximation where
  sample depth := (readings depth).rotation (locations depth).index time
  errorScale := quarterRadius (4 * refinementScale floor secantBound valueBound) origin
  errorScale_nonneg := quarterRadius_nonneg
    (Arithmetic.mul_nonneg_direct (by decide)
      (refinementScale_nonnegative bounds.1 bounds.2.1 bounds.2.2.1)) origin
  later_close ordered :=
    (refinements.later_close expression original floor secantBound valueBound bounds ordered).trans_eq
      (quarterRadius_add _ origin _)
  centerBound := 1
  centerBound_nonneg := by decide
  sample_bounded depth := by
    rewrite (config := {transparency := .default})
      [Gaussian.Norm.Basic.normSq_eq_canonical, (readings depth).rotation_normSq]
    exact Fraction.Order.Basic.le_refl _

/-- The same-time geometric sample reads the actual retained prefix and original step rotation. -/
theorem geometric_sample (refinements : Refinements stages readings locations)
    (expression : RationalPolynomial) (original : expression = Step.angularExpression scale map)
    (floor secantBound valueBound : Rational) (bounds : UnitBounds scale map expression floor secantBound valueBound)
    (depth : Nat) :
    (geometric refinements expression original floor secantBound valueBound bounds).sample depth =
      (readings depth).rotation (locations depth).index time := by
  exact Eq.trans (show _ = (readings depth).rotation (locations depth).index time from rfl) (Eq.refl _)

/-- The original starting depth determines the exact retained geometric movement scale. -/
theorem geometric_errorScale (refinements : Refinements stages readings locations)
    (expression : RationalPolynomial) (original : expression = Step.angularExpression scale map)
    (floor secantBound valueBound : Rational) (bounds : UnitBounds scale map expression floor secantBound valueBound) :
    (geometric refinements expression original floor secantBound valueBound bounds).errorScale =
      quarterRadius (4 * refinementScale floor secantBound valueBound) origin := by
  exact Eq.trans (show _ =
    quarterRadius (4 * refinementScale floor secantBound valueBound) origin from rfl) (Eq.refl _)

/-- Every geometric sample retains its actual physical transport point in the original metric normalization.

The same bank, prefix and time-location caches determine both sides. The
original unit-domain and incidence laws supply the initial/current scale
ratio; no transport, sample or coordinate cache is reconstructed.
-/
theorem geometric_point (refinements : Refinements stages readings locations)
    (expression : RationalPolynomial) (original : expression = Step.angularExpression scale map)
    (floor secantBound valueBound : Rational) (bounds : UnitBounds scale map expression floor secantBound valueBound)
    (depth : Nat) :
    (readings depth).pointAt (locations depth) =
      (⟨scale.eval (Point.environment (map.eval ⟨0, 0⟩)) /
        scale.eval (Point.environment (map.eval ⟨time, 0⟩)), 0⟩ : Canonical) *
          (geometric refinements expression original floor secantBound valueBound bounds).sample depth := by
  have domains : ∀ entry ∈ (banks depth).entries,
      Step.Domain scale map entry.interval.start ∧ Step.Domain scale map entry.interval.finish := by
    intro entry member
    have within := stages.within depth entry member
    exact ⟨bounds.2.2.2.1 _ within.1 (within.2.1.trans within.2.2),
      bounds.2.2.2.1 _ (within.1.trans within.2.1) within.2.2⟩
  have within := stages.within depth (locations depth).entry (List.getElem_mem (locations depth).index.isLt)
  have domain := bounds.2.2.2.1 time (within.1.trans (locations depth).lower)
    ((locations depth).upper.trans within.2.2)
  rewrite [geometric_sample]
  exact (readings depth).normalization (locations depth).index 0 1 time (stages.chain depth)
    (bounds.2.2.2.1 0 (by decide) (by decide)) domain domains

end Refinements

/-- Materialize the physical curve represented by one retained original prefix and step.

The supplied common factor permits a second nominal word to start at an
already retained physical product. Only the missing scaled numerator is
constructed; the original step denominator remains the same object.
-/
def physicalCurve (reading : Path coarse) (index : Index coarse) (factor : Canonical) : RationalCurve :=
  (reading.entry index).values.curve.scale (factor * reading.physicalPrefix index.val index.isLt.le)

/-- The physical curve uses the same retained step curve and original bounded prefix. -/
theorem physicalCurve_original (reading : Path coarse) (index : Index coarse) (factor : Canonical) :
    reading.physicalCurve index factor =
      (reading.entry index).values.curve.scale (factor * reading.physicalPrefix index.val index.isLt.le) := by
  exact Eq.trans (show _ = _ from rfl) (Eq.refl _)

/-- Differentiate a supplied retained physical curve, sharing the original step denominator derivative.

The target cache and exact original construction equation are supplied.
Only the scaled target numerator's derivative is computed; the original
prefix, curve and denominator derivative are consumed unchanged.
-/
def physicalDifferential (reading : Path coarse) (index : Index coarse) (factor : Canonical)
    (target : RationalCurve) (original : target = reading.physicalCurve index factor) :
    target.Differential :=
  (reading.entry index).values.differential.scale
    (factor * reading.physicalPrefix index.val index.isLt.le) target
    (original.trans (reading.physicalCurve_original index factor))

/-- The materialized physical curve reads the same supplied factor times its original prefix path. -/
theorem physicalCurve_point (reading : Path coarse) (index : Index coarse) (factor : Canonical)
    (time : Rational) : (reading.physicalCurve index factor).point time = factor * reading.point index time := by
  rewrite [reading.physicalCurve_original, RationalCurve.scale_point]
  dsimp only [point]
  exact Gaussian.Basic.mul_assoc _ _ _

/-- The retained physical differential reads the same supplied factor times the original prefix tangent. -/
theorem physicalDifferential_tangent (reading : Path coarse) (index : Index coarse) (factor : Canonical)
    (target : RationalCurve) (original : target = reading.physicalCurve index factor) (time : Rational) :
    (reading.physicalDifferential index factor target original).tangent time = factor * reading.tangent index time := by
  have targetOriginal := original.trans (reading.physicalCurve_original index factor)
  have actual := RationalCurve.Differential.tangent_scale (reading.entry index).values.differential
    (factor * reading.physicalPrefix index.val index.isLt.le)
    ((reading.physicalDifferential index factor target original).cast targetOriginal) time
  rewrite [RationalCurve.Differential.cast_tangent] at actual
  apply actual.trans
  dsimp only [tangent]
  exact Gaussian.Basic.mul_assoc _ _ _

/-- A nonzero constant initial vector preserves the actual physical field's complete turning coefficient.

The supplied curve retains its original construction equation. Its genuine
differential retains both original formal derivative readbacks. The same
interval chain and positive scale domains exclude the
original physical point from zero; quadratic multiplication then cancels
the genuine initial-vector norm without changing any source programme.
-/
theorem physicalDifferential_turning (reading : Path coarse) (index : Index coarse) (factor : Canonical)
    (factorNonzero : factor ≠ 0) (target : RationalCurve) (original : target = reading.physicalCurve index factor)
    (differential : target.Differential)
    (time start finish : Rational) (chain : Interval.Chain start finish (coarse.entries.map Entry.interval))
    (startDomain : Step.Domain scale map start) (domain : Step.Domain scale map time)
    (domains : ∀ entry ∈ coarse.entries, Step.Domain scale map entry.interval.start ∧
      Step.Domain scale map entry.interval.finish) :
    Turn.Differential.eta (⟨(target.point time).re, (target.point time).im⟩ : Pair Rational 1)
      ⟨(differential.tangent time).re, (differential.tangent time).im⟩ =
        Turn.Differential.eta (⟨(reading.point index time).re, (reading.point index time).im⟩ : Pair Rational 1)
          ⟨(reading.tangent index time).re, (reading.tangent index time).im⟩ := by
  have actualNonzero : reading.point index time ≠ 0 := by
    intro zero
    have metric := reading.point_quadrance index start finish time chain startDomain domain domains
    rewrite [zero, Canonical.normSq_zero, Fraction.Field.mul_zero_direct] at metric
    exact Fraction.Field.mul_ne_zero_direct startDomain.2.2.ne' startDomain.2.2.ne'
      ((show _ * _ = (scale.eval (Point.environment (map.eval ⟨start, 0⟩))) ^ 2 by ring1).trans metric.symm)
  have factorPair : (⟨factor.re, factor.im⟩ : Pair Rational 1) ≠ 0 := by
    intro zero
    exact factorNonzero (Gaussian.Basic.ext (congrArg Pair.re zero) (congrArg Pair.im zero))
  have positionPair : (⟨(reading.point index time).re, (reading.point index time).im⟩ : Pair Rational 1) ≠ 0 := by
    intro zero
    exact actualNonzero (Gaussian.Basic.ext (congrArg Pair.re zero) (congrArg Pair.im zero))
  have lift (value : Canonical) :
      (⟨factor.re, factor.im⟩ : Pair Rational 1) * ⟨value.re, value.im⟩ =
        (⟨(factor * value).re, (factor * value).im⟩ : Pair Rational 1) := by
    apply Pair.ext
    · simp only [Pair.mul_re, Gaussian.Basic.mul_re]
      ring1
    · rfl
  have invariant := Turn.Differential.multiply (parameter := 1) (by decide)
    (⟨factor.re, factor.im⟩ : Pair Rational 1)
    ⟨(reading.point index time).re, (reading.point index time).im⟩
    ⟨(reading.tangent index time).re, (reading.tangent index time).im⟩ factorPair positionPair
  rewrite [lift, lift] at invariant
  have curveOriginal := original.trans (reading.physicalCurve_original index factor)
  have actualTangent := (reading.entry index).values.differential.tangent_scale
    (factor * reading.physicalPrefix index.val index.isLt.le) (differential.cast curveOriginal) time
  rewrite [differential.cast_tangent curveOriginal time] at actualTangent
  have physicalTangent : differential.tangent time = factor * reading.tangent index time :=
    actualTangent.trans (Gaussian.Basic.mul_assoc _ _ _)
  rewrite [physicalTangent, original, reading.physicalCurve_point]
  exact invariant

/-- The same original angular source programme admits the nonzero physical field with its saved initial vector.

The source cache's genuine factory equation derives its original admission.
The supplied physical curve and arbitrary genuine differential retain the
same original prefix and step owners. No derivative factory is executed or
assumed equal to the supplied cache. Constant nonzero multiplication preserves the whole-cell
negative turning form, including its actual signed parameter width.
-/
theorem physical_angularSource_admits (reading : Path coarse) (index : Index coarse)
    (retained : Entry.AngularSource (reading.entry index)) (factor : Canonical) (factorNonzero : factor ≠ 0)
    (target : RationalCurve) (original : target = reading.physicalCurve index factor)
    (differential : target.Differential)
    (circleDifferential : (Circle.circle 1).Differential) (start finish : Rational)
    (chain : Interval.Chain start finish (coarse.entries.map Entry.interval))
    (startDomain : Step.Domain scale map start)
    (domains : ∀ entry ∈ coarse.entries, Step.Domain scale map entry.interval.start ∧
      Step.Domain scale map entry.interval.finish)
    (physicalDomain : ∀ parameter : Rational, 0 ≤ parameter → parameter ≤ 1 →
      Step.Domain scale map (Affine.sourceParameter (reading.entry index).interval parameter)) :
    retained.program.Admits (fun parameter =>
      let span := (reading.entry index).interval.finish - (reading.entry index).interval.start
      let time := Affine.sourceParameter (reading.entry index).interval parameter
      let point := target.point time
      let tangent := differential.tangent time
      (⟨-span * Turn.Differential.eta (⟨point.re, point.im⟩ : Pair Rational 1)
        ⟨tangent.re, tangent.im⟩, 0⟩ : Canonical)) := by
  have admitted := retained.admits reading index circleDifferential start finish chain startDomain domains
    physicalDomain
  apply admitted.congr
  intro parameter lower upper
  dsimp only
  rewrite [reading.physicalDifferential_turning index factor factorNonzero target original differential
    (Affine.sourceParameter (reading.entry index).interval parameter) start finish chain
    startDomain (physicalDomain parameter lower upper) domains]
  rfl

/-- A conformal form measures constant Gaussian multiplication by the factor's exact squared norm. -/
private theorem multiply_quadrance (time : Rational) (factor : Canonical) (value : Point Rational) :
    ((Field.conformal (RationalFunction.mul scale scale)).formAt (map.eval ⟨time, 0⟩)).quadrance
      ⟨(factor * (⟨value.x, value.y⟩ : Canonical)).re,
        (factor * (⟨value.x, value.y⟩ : Canonical)).im⟩ =
      factor.normSq *
        ((Field.conformal (RationalFunction.mul scale scale)).formAt (map.eval ⟨time, 0⟩)).quadrance value := by
  rewrite [Field.Conformal.formAt]
  dsimp only [Gram.quadrance, Gram.pairing, Gram.ofCoefficients, Gram.ofMatrix, Canonical.normSq]
  simp only [Gaussian.Basic.mul_re, Gaussian.Basic.mul_im]
  ring1

/-- The supplied physical curve and its saved genuine differential have the factor-scaled original covariant residual.

Both original construction equations retain the actual curve and derivative
caches. The square-conformal connection and the original path tangent
supply the derivative identity, including a zero initial vector.
-/
theorem physicalDifferential_defect (reading : Path coarse) (index : Index coarse) (factor : Canonical)
    (target : RationalCurve) (original : target = reading.physicalCurve index factor)
    (differential : target.Differential)
    (differentialOriginal : differential = reading.physicalDifferential index factor target original)
    (time : Rational)
    {admitted : (Field.conformal (RationalFunction.mul scale scale)).Admitted (map.eval ⟨time, 0⟩)}
    {data : Field.Differential (Field.conformal (RationalFunction.mul scale scale)) (map.eval ⟨time, 0⟩) admitted}
    (connection : Connection data) (domain : Step.Domain scale map time) :
    connection.covariantDerivative ⟨(source.tangent time).re, (source.tangent time).im⟩
      ⟨(target.point time).re, (target.point time).im⟩
      ⟨(differential.tangent time).re, (differential.tangent time).im⟩ =
        let actual := reading.defect index time connection
        (⟨(factor * (⟨actual.x, actual.y⟩ : Canonical)).re,
          (factor * (⟨actual.x, actual.y⟩ : Canonical)).im⟩ : Point Rational) := by
  have point := (congrArg (fun curve : RationalCurve => curve.point time) original).trans
    (reading.physicalCurve_point index factor time)
  have tangent := (congrArg (fun actual : target.Differential => actual.tangent time) differentialOriginal).trans
    (reading.physicalDifferential_tangent index factor target original time)
  rewrite [point, tangent]
  exact Conformal.Square.covariantDerivative_mul connection
    ⟨(source.tangent time).re, (source.tangent time).im⟩ factor (reading.point index time)
    (reading.tangent index time) domain.2.1 domain.2.2.ne'

/-- The same actual physical field residual has its original metric quadrance scaled by the initial vector's norm.

The equality uses the supplied original metric, curve and derivative
caches; no approximate parallel equation or residual equality is an input.
-/
theorem physicalDifferential_defect_quadrance (reading : Path coarse) (index : Index coarse) (factor : Canonical)
    (target : RationalCurve) (original : target = reading.physicalCurve index factor)
    (differential : target.Differential)
    (differentialOriginal : differential = reading.physicalDifferential index factor target original)
    (time : Rational)
    {admitted : (Field.conformal (RationalFunction.mul scale scale)).Admitted (map.eval ⟨time, 0⟩)}
    {data : Field.Differential (Field.conformal (RationalFunction.mul scale scale)) (map.eval ⟨time, 0⟩) admitted}
    (connection : Connection data) (domain : Step.Domain scale map time) :
    data.form.quadrance (connection.covariantDerivative
      ⟨(source.tangent time).re, (source.tangent time).im⟩
      ⟨(target.point time).re, (target.point time).im⟩
      ⟨(differential.tangent time).re, (differential.tangent time).im⟩) =
        factor.normSq * data.form.quadrance (reading.defect index time connection) := by
  rewrite [reading.physicalDifferential_defect index factor target original differential differentialOriginal
    time connection domain, data.form_eq]
  exact multiply_quadrance time factor (reading.defect index time connection)

/-- A genuine zero initial field has zero covariant residual on the same original metric path and derivative caches. -/
theorem physicalDifferential_defect_zero (reading : Path coarse) (index : Index coarse)
    (target : RationalCurve) (original : target = reading.physicalCurve index 0)
    (differential : target.Differential)
    (differentialOriginal : differential = reading.physicalDifferential index 0 target original)
    (time : Rational)
    {admitted : (Field.conformal (RationalFunction.mul scale scale)).Admitted (map.eval ⟨time, 0⟩)}
    {data : Field.Differential (Field.conformal (RationalFunction.mul scale scale)) (map.eval ⟨time, 0⟩) admitted}
    (connection : Connection data) (domain : Step.Domain scale map time) :
    connection.covariantDerivative ⟨(source.tangent time).re, (source.tangent time).im⟩
      ⟨(target.point time).re, (target.point time).im⟩
      ⟨(differential.tangent time).re, (differential.tangent time).im⟩ = ⟨0, 0⟩ := by
  rewrite [reading.physicalDifferential_defect index 0 target original differential differentialOriginal
    time connection domain]
  dsimp only
  rewrite [Gaussian.Basic.zero_mul]
  rfl

/-- Two retained physical curves at the same time amplify the original field difference by the exact vector norm.

The two original bank, prefix and bounded occurrence owners remain
independent. Both supplied curve equations refer to the same constant
initial vector; no endpoint, field or refinement equality is assumed.
-/
theorem physicalCurve_difference_quadrance (reading : Path coarse) (refined : Path fine)
    (first : Index coarse) (second : Index fine) (factor : Canonical)
    (before after : RationalCurve)
    (beforeOriginal : before = reading.physicalCurve first factor)
    (afterOriginal : after = refined.physicalCurve second factor) (time : Rational) :
    let difference := before.point time - after.point time
    ((Field.conformal (RationalFunction.mul scale scale)).formAt (map.eval ⟨time, 0⟩)).quadrance
      ⟨difference.re, difference.im⟩ =
      factor.normSq *
        ((Field.conformal (RationalFunction.mul scale scale)).formAt (map.eval ⟨time, 0⟩)).quadrance
          ⟨(reading.point first time - refined.point second time).re,
            (reading.point first time - refined.point second time).im⟩ := by
  have same : before.point time - after.point time =
      factor * (reading.point first time - refined.point second time) := by
    rewrite [congrArg (fun curve : RationalCurve => curve.point time) beforeOriginal,
      congrArg (fun curve : RationalCurve => curve.point time) afterOriginal,
      reading.physicalCurve_point, refined.physicalCurve_point]
    ring1
  dsimp only
  rewrite [same]
  exact multiply_quadrance time factor
    ⟨(reading.point first time - refined.point second time).re,
      (reading.point first time - refined.point second time).im⟩

namespace Refinements

variable {values : At scale path source Grid.unitInterval}
  {banks : Nat → Bank scale path source} {origin : Nat} {stages : Bank.UnitStagesFrom values origin banks}
  {readings : Readings banks} {time : Rational} {locations : Locations banks time}

/-- Same-time finite refinement bounds apply to the supplied original physical curves for any fixed initial vector.

Both target curves retain their actual bank, bounded occurrence and scale
construction equations. The original adjacent estimates telescope on the
same saved prefixes, and the vector norm supplies exactly the amplification.
-/
theorem physical_later_curve_le (refinements : Refinements stages readings locations)
    (expression : RationalPolynomial) (original : expression = Step.angularExpression scale map)
    (floor secantBound valueBound : Rational) (bounds : UnitBounds scale map expression floor secantBound valueBound)
    {earlier later : Nat} (ordered : earlier ≤ later) (factor : Canonical) (before after : RationalCurve)
    (beforeOriginal : before = (readings earlier).physicalCurve (locations earlier).index factor)
    (afterOriginal : after = (readings later).physicalCurve (locations later).index factor) :
    let difference := before.point time - after.point time
    ((Field.conformal (RationalFunction.mul scale scale)).formAt (map.eval ⟨time, 0⟩)).quadrance
      ⟨difference.re, difference.im⟩ ≤
      factor.normSq * quarterRadius
        ((scale.eval (Point.environment (map.eval ⟨0, 0⟩))) ^ 2 *
          (4 * refinementScale floor secantBound valueBound)) (origin + earlier) := by
  have actual := refinements.physical_later_le expression original floor secantBound valueBound bounds ordered
  have scaled := Arithmetic.mul_le_mul_of_nonneg_left_direct actual (Canonical.normSq_nonneg factor)
  exact ((readings earlier).physicalCurve_difference_quadrance (readings later)
    (locations earlier).index (locations later).index factor before after beforeOriginal afterOriginal time).trans_le
      scaled

/-- One positive original request has a strict amplification margin even for a zero initial vector. -/
private theorem norm_margin (factor : Canonical) (target : Rational) (positive : 0 < target) :
    factor.normSq * target < (factor.normSq + 1) * target := by
  have shifted := Arithmetic.add_lt_add_left_direct positive (factor.normSq * target)
  exact ((show factor.normSq * target = factor.normSq * target + 0 by ring1).trans_lt shifted).trans_eq (by ring1)

/-- One retained mesh payment controls the actual nonunit field's finite refinement and its genuine covariant residual.

The original paid bank, prefix and time location remain runtime data. Both
physical curves and the supplied derivative cache retain their exact old
construction equations. No new mesh search, source observation or parallel
solution is constructed, and zero initial vectors use the same strict budget.
-/
theorem paid_curve_consistency (refinements : Refinements stages readings locations)
    (expression : RationalPolynomial) (original : expression = Step.angularExpression scale map)
    (floor secantBound valueBound : Rational) (bounds : UnitBounds scale map expression floor secantBound valueBound)
    {saved : Bank scale path source} {current : Nat} {target : Rational}
    (paid : Bank.Paid saved current ((scale.eval (Point.environment (map.eval ⟨0, 0⟩))) ^ 2 *
      (4 * refinementScale floor secantBound valueBound)) target) (targetPositive : 0 < target)
    (originalSaved : saved = (Bank.ofUnit values).advance current)
    (originalIndex : origin = paid.index) (originalPaid : banks 0 = paid.bank) (later : Nat)
    (factor : Canonical) (before after : RationalCurve)
    (beforeOriginal : before = ((originalPaid ▸ readings 0) : Path paid.bank).physicalCurve
      ((originalPaid ▸ locations 0) : Location paid.bank time).index factor)
    (afterOriginal : after = (readings later).physicalCurve (locations later).index factor)
    (differential : before.Differential)
    (differentialOriginal : differential = ((originalPaid ▸ readings 0) : Path paid.bank).physicalDifferential
      ((originalPaid ▸ locations 0) : Location paid.bank time).index factor before beforeOriginal)
    (circleDifferential : (Purelib.RationalFunctions.Curve.Canonical.Circle.circle 1).Differential)
    {admitted : (Field.conformal (RationalFunction.mul scale scale)).Admitted (map.eval ⟨time, 0⟩)}
    {data : Field.Differential (Field.conformal (RationalFunction.mul scale scale)) (map.eval ⟨time, 0⟩) admitted}
    (connection : Connection data) :
    let difference := before.point time - after.point time
    ((Field.conformal (RationalFunction.mul scale scale)).formAt (map.eval ⟨time, 0⟩)).quadrance
      ⟨difference.re, difference.im⟩ < (factor.normSq + 1) * target ∧
        data.form.quadrance (connection.covariantDerivative
          ⟨(source.tangent time).re, (source.tangent time).im⟩
          ⟨(before.point time).re, (before.point time).im⟩
          ⟨(differential.tangent time).re, (differential.tangent time).im⟩) <
            (factor.normSq + 1) * target := by
  let retained : Path paid.bank := originalPaid ▸ readings 0
  let location : Location paid.bank time := originalPaid ▸ locations 0
  have originalBounds := refinements.paid_consistency expression original floor secantBound valueBound bounds
    paid originalSaved originalIndex originalPaid later circleDifferential connection
  have within := stages.within 0 (locations 0).entry (List.getElem_mem (locations 0).index.isLt)
  have domain := bounds.2.2.2.1 time (within.1.trans (locations 0).lower)
    ((locations 0).upper.trans within.2.2)
  have beforeBound := Arithmetic.mul_le_mul_of_nonneg_left_direct originalBounds.1.le
    (Canonical.normSq_nonneg factor)
  have residualBound := Arithmetic.mul_le_mul_of_nonneg_left_direct originalBounds.2.le
    (Canonical.normSq_nonneg factor)
  dsimp only
  constructor
  · exact ((retained.physicalCurve_difference_quadrance (readings later) location.index (locations later).index
      factor before after beforeOriginal afterOriginal time).trans_le beforeBound).trans_lt
      (norm_margin factor target targetPositive)
  · exact ((retained.physicalDifferential_defect_quadrance location.index factor before beforeOriginal
      differential differentialOriginal time connection domain).trans_le residualBound).trans_lt
      (norm_margin factor target targetPositive)

/-- The same saved request pays any two later physical readings at their identical original time.

The genuine original finite-stage family retains the returned bank. Its
same-time comparison and decreasing quarter-radius allowance give one
uniform target for both later depths; no additional request is evaluated.
-/
theorem paid_between (refinements : Refinements stages readings locations)
    (expression : RationalPolynomial) (original : expression = Step.angularExpression scale map)
    (floor secantBound valueBound : Rational) (bounds : UnitBounds scale map expression floor secantBound valueBound)
    {saved : Bank scale path source} {current : Nat} {target : Rational}
    (paid : Bank.Paid saved current ((scale.eval (Point.environment (map.eval ⟨0, 0⟩))) ^ 2 *
      (4 * refinementScale floor secantBound valueBound)) target)
    (originalIndex : origin = paid.index) (_originalPaid : banks 0 = paid.bank)
    {earlier later : Nat} (ordered : earlier ≤ later) :
    let difference := (readings earlier).pointAt (locations earlier) - (readings later).pointAt (locations later)
    ((Field.conformal (RationalFunction.mul scale scale)).formAt (map.eval ⟨time, 0⟩)).quadrance
      ⟨difference.re, difference.im⟩ < target := by
  have bound := refinements.physical_later_le expression original floor secantBound valueBound bounds ordered
  have nonnegative := Arithmetic.mul_nonneg_direct
    (Arithmetic.sq_nonneg_direct (scale.eval (Point.environment (map.eval ⟨0, 0⟩))))
    (Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 4)
      (refinementScale_nonnegative bounds.1 bounds.2.1 bounds.2.2.1))
  have decay := quarterRadius_antitone nonnegative (Nat.le_add_right origin earlier)
  rewrite [originalIndex] at bound decay
  exact bound.trans_lt (decay.trans_lt paid.payment)

/-- The same saved request uniformly pays two independently located later physical readings.

Each original whole-word scan selects its actual earliest containing
occurrence, including shared endpoints. Original finite-index uniqueness
transports the synchronized geometric bound without replacing either
stored prefix, bank or physical reading.
-/
theorem paid_between_of_earliest (refinements : Refinements stages readings locations)
    (initial : (locations 0).Earliest) (independent : Locations banks time)
    (independentEarliest : ∀ depth, (independent depth).Earliest)
    (expression : RationalPolynomial) (original : expression = Step.angularExpression scale map)
    (floor secantBound valueBound : Rational) (bounds : UnitBounds scale map expression floor secantBound valueBound)
    {saved : Bank scale path source} {current : Nat} {target : Rational}
    (paid : Bank.Paid saved current ((scale.eval (Point.environment (map.eval ⟨0, 0⟩))) ^ 2 *
      (4 * refinementScale floor secantBound valueBound)) target)
    (originalIndex : origin = paid.index) (originalPaid : banks 0 = paid.bank)
    {earlier later : Nat} (ordered : earlier ≤ later) :
    let difference := (readings earlier).pointAt (independent earlier) - (readings later).pointAt (independent later)
    ((Field.conformal (RationalFunction.mul scale scale)).formAt (map.eval ⟨time, 0⟩)).quadrance
      ⟨difference.re, difference.im⟩ < target := by
  have actual := refinements.paid_between expression original floor secantBound valueBound bounds paid
    originalIndex originalPaid ordered
  have first := refinements.pointAt_eq_of_earliest initial earlier (independent earlier) (independentEarliest earlier)
  have last := refinements.pointAt_eq_of_earliest initial later (independent later) (independentEarliest later)
  dsimp only at actual ⊢
  rewrite [first, last] at actual
  exact actual

end Refinements

section GaussianCoordinates

variable {scale : RationalFunction 2} {map : RationalMap}
  {path : RationalMap.Horizontal map 0} {source : path.curve.Differential}
  {bank : Bank scale path source}

/-- Gaussian multiplication reads the same two retained coordinate pairs at parameter one. -/
private theorem product_pair_one (first last : Canonical) :
    (⟨(first * last).re, (first * last).im⟩ : Pair Rational 1) =
      (⟨first.re, first.im⟩ : Pair Rational 1) * ⟨last.re, last.im⟩ :=
  (congrArg (fun value : Canonical => (⟨value.re, value.im⟩ : Pair Rational 1))
    (Word.Quadratic.multiply_one first last)).symm.trans (Word.Quadratic.multiply_pair 1 first last)

/-- A genuine real Gaussian factor scales both original parameter-one coordinates. -/
private theorem real_product_pair_one (factor : Rational) (value : Canonical) :
    (⟨((⟨factor, 0⟩ : Canonical) * value).re, ((⟨factor, 0⟩ : Canonical) * value).im⟩ : Pair Rational 1) =
      Pair.scale factor (⟨value.re, value.im⟩ : Pair Rational 1) := by
  apply Pair.ext
  · change factor * value.re - 0 * value.im = factor * value.re
    ring1
  · change factor * value.im + 0 * value.re = factor * value.im
    ring1

/-- The same retained Gaussian coordinates have their actual parameter-one pair norm. -/
private theorem norm_pair_one (value : Canonical) :
    (⟨value.re, value.im⟩ : Pair Rational 1).norm = value.normSq := by
  change value.re * value.re + 1 * value.im * value.im = value.re * value.re + value.im * value.im
  ring1

/-- The original Gaussian rotation reads its same prefix and parameter-one quadratic local curve.

The cached prefix and local rotation remain original operands. The complete
rotation identity and executed scalar multiplication identity change only
this mathematical readback; no bank or cache index is transported.
-/
theorem rotation_one (reading : Path bank) (index : Index bank) (time : Rational) :
    reading.rotation index time = Word.Quadratic.multiply 1
      (reading.rotationPrefix index.val index.isLt.le)
      ((Step.Gram.rotation 1 (Conformal.Square.curveAngular scale source (reading.entry index).interval.start)
        (reading.entry index).interval.start).point time) := by
  rewrite [Word.Quadratic.multiply_one, Step.Gram.rotation_one]
  dsimp only [rotation]
  exact congrArg (reading.rotationPrefix index.val index.isLt.le * ·)
    (congrArg (fun curve : RationalCurve => curve.point time) (reading.entry index).values.rotation_eq)

/-- The original normalized Gaussian reading has unit norm in parameter one at every rational time. -/
theorem rotation_norm_one (reading : Path bank) (index : Index bank) (time : Rational) :
    (⟨(reading.rotation index time).re, (reading.rotation index time).im⟩ : Pair Rational 1).norm = 1 :=
  (norm_pair_one _).trans (reading.rotation_normSq index time)

/-- The original Gaussian path retains its genuine scale ratio in parameter-one coordinates.

The original chronological chain and true metric domains telescope the same
cached physical prefix and local step. No parameter-one replacement bank,
physical-field equality or endpoint relation is supplied.
-/
theorem normalization_pair_one (reading : Path bank) (index : Index bank) (start finish time : Rational)
    (chain : Interval.Chain start finish (bank.entries.map Entry.interval))
    (startDomain : Step.Domain scale map start) (domain : Step.Domain scale map time)
    (domains : ∀ entry ∈ bank.entries, Step.Domain scale map entry.interval.start ∧
      Step.Domain scale map entry.interval.finish) :
    (⟨(reading.point index time).re, (reading.point index time).im⟩ : Pair Rational 1) =
      Pair.scale (scale.eval (Point.environment (map.eval ⟨start, 0⟩)) /
        scale.eval (Point.environment (map.eval ⟨time, 0⟩)))
          (⟨(reading.rotation index time).re, (reading.rotation index time).im⟩ : Pair Rational 1) :=
  (congrArg (fun value : Canonical => (⟨value.re, value.im⟩ : Pair Rational 1))
    (reading.normalization index start finish time chain startDomain domain domains)).trans
      (real_product_pair_one _ _)

/-- An original Gaussian physical curve retains its actual initial phase and positive metric-scale ratio.

The exact original curve factory equation adopts the supplied target. Its
point is derived from the same retained prefix, step and initial vector;
the pair parameter is one, without coercing any original bank or field.
-/
theorem physicalCurve_frame_point_one (reading : Path bank) (index : Index bank) (factor : Canonical)
    (target : RationalCurve) (original : target = reading.physicalCurve index factor)
    (start finish time : Rational) (chain : Interval.Chain start finish (bank.entries.map Entry.interval))
    (startDomain : Step.Domain scale map start) (domain : Step.Domain scale map time)
    (domains : ∀ entry ∈ bank.entries, Step.Domain scale map entry.interval.start ∧
      Step.Domain scale map entry.interval.finish) :
    (⟨(target.point time).re, (target.point time).im⟩ : Pair Rational 1) =
      Pair.scale (scale.eval (Point.environment (map.eval ⟨start, 0⟩)) /
        scale.eval (Point.environment (map.eval ⟨time, 0⟩)))
          ((⟨(reading.rotation index time).re, (reading.rotation index time).im⟩ : Pair Rational 1) *
            ⟨factor.re, factor.im⟩) := by
  have point := (congrArg (fun curve : RationalCurve => curve.point time) original).trans
    (reading.physicalCurve_point index factor time)
  have coordinates := (congrArg (fun value : Canonical => (⟨value.re, value.im⟩ : Pair Rational 1)) point).trans
    (product_pair_one factor (reading.point index time))
  exact coordinates.trans ((congrArg (fun value : Pair Rational 1 => (⟨factor.re, factor.im⟩ : Pair Rational 1) * value)
    (reading.normalization_pair_one index start finish time chain startDomain domain domains)).trans
      ((Pair.mul_scale _ _ _).trans (congrArg (Pair.scale _) (mul_comm _ _))))

/-- The same original physical curve has the derived scale-squared initial-vector norm.

The normalized rotation's original unit norm removes only that rotation.
The genuine metric scale and arbitrary original initial phase remain in
the value, including a zero initial vector.
-/
theorem physicalCurve_frame_norm_one (reading : Path bank) (index : Index bank) (factor : Canonical)
    (target : RationalCurve) (original : target = reading.physicalCurve index factor)
    (start finish time : Rational) (chain : Interval.Chain start finish (bank.entries.map Entry.interval))
    (startDomain : Step.Domain scale map start) (domain : Step.Domain scale map time)
    (domains : ∀ entry ∈ bank.entries, Step.Domain scale map entry.interval.start ∧
      Step.Domain scale map entry.interval.finish) :
    (⟨(target.point time).re, (target.point time).im⟩ : Pair Rational 1).norm =
      (scale.eval (Point.environment (map.eval ⟨start, 0⟩)) /
        scale.eval (Point.environment (map.eval ⟨time, 0⟩))) *
      (scale.eval (Point.environment (map.eval ⟨start, 0⟩)) /
        scale.eval (Point.environment (map.eval ⟨time, 0⟩))) * (⟨factor.re, factor.im⟩ : Pair Rational 1).norm := by
  rewrite [reading.physicalCurve_frame_point_one index factor target original start finish time
    chain startDomain domain domains, Pair.norm_scale, Pair.norm_mul, reading.rotation_norm_one,
    Fraction.Field.one_mul]
  rfl

open Purelib.RationalFunctions.Curve.RationalCurve
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Data.Rat.Interval renaming Bounds → RationalBounds

/-- A positive original scalar multiplier preserves the actual constant-phase endpoint action. -/
private theorem scaled_phase_sample {firstEdge lastEdge :
    PolynomialEdge} {firstTime lastTime : Rational}
    (first : Turn.Path.Sample firstEdge 1 firstTime) (last : Turn.Path.Sample lastEdge 1 lastTime)
    (phase : Pair Rational 1) (nonzero : phase ≠ 0) (factor : Rational) (positive : 0 < factor)
    (actual : Turn.Path.value lastEdge 1 lastTime =
      Pair.scale factor (phase * Turn.Path.value firstEdge 1 firstTime)) :
    last.direction = Turn.Direction.multiply (by decide) (Turn.Direction.ofPair phase nonzero) first.direction := by
  have productNonzero := Pair.mul_ne_zero_of_pos_parameter (by decide : (0 : Rational) < 1)
    phase (Turn.Path.value firstEdge 1 firstTime) nonzero first.nonzero
  exact last.direction_eq.symm.trans ((Turn.Direction.ext
    (congrArg Turn.Direction.normalizedPair actual)).trans
      ((Turn.Direction.ofPair_scale factor positive _ productNonzero).trans
        ((Turn.Direction.ofPair_mul (by decide) phase _ nonzero first.nonzero).symm.trans
          (congrArg (Turn.Direction.multiply (by decide) (Turn.Direction.ofPair phase nonzero)) first.direction_eq))))

/-- Independent original Gaussian physical and based-unit scans retain their true initial phase and open cuts.

The same actual affine polynomial composes the retained physical curve and
the original prefix-scaled local rotation. Their genuine preparations,
denominator domains and independent Comparisons remain separate owners.
The original positive metric normalization derives the whole-path scalar
product, then finite similarity derives the full turn, both endpoint
directions, crossing correction and raw normalization. No scan, endpoint,
closing, winding or source-output equality is a premise.
-/
theorem physical_readings_one (reading : Path bank) (index : Index bank) (factor : Canonical)
    (factorNonzero : factor ≠ 0) (target : RationalCurve)
    (original : target = reading.physicalCurve index factor) (parameter : DensePolynomial Canonical)
    (parameterValue : ∀ time, parameter.eval (Gaussian.Cast.Path.ofCoordinate time) =
      Gaussian.Cast.Path.ofCoordinate ((reading.entry index).interval.start +
        ((reading.entry index).interval.finish - (reading.entry index).interval.start) * time))
    (physicalCurve basedCurve : RationalCurve)
    (physicalOriginal : physicalCurve = target.precompose parameter)
    (basedOriginal : basedCurve = ((reading.entry index).values.rotation.scale
      (reading.rotationPrefix index.val index.isLt.le)).precompose parameter)
    (physical : Turning.Prepared physicalCurve 0 1) (based : Turning.Prepared basedCurve 0 1)
    (physicalScan : Turn.Path.Winding.Comparison physical.edge 1)
    (basedScan : Turn.Path.Winding.Comparison based.edge 1)
    (start finish : Rational) (chain : Interval.Chain start finish (bank.entries.map Entry.interval))
    (startDomain : Step.Domain scale map start)
    (domains : ∀ entry ∈ bank.entries, Step.Domain scale map entry.interval.start ∧
      Step.Domain scale map entry.interval.finish)
    (curveDomains : ∀ time, basedScan.interval.Contains time → Step.Domain scale map
      ((reading.entry index).interval.start +
        ((reading.entry index).interval.finish - (reading.entry index).interval.start) * time))
    (physicalDefined : ∀ time, basedScan.interval.Contains time → physicalCurve.denominatorAt time ≠ 0)
    (basedDefined : ∀ time, basedScan.interval.Contains time → basedCurve.denominatorAt time ≠ 0) :
    ∃ nonzero : (⟨factor.re, factor.im⟩ : Pair Rational 1) ≠ 0,
      physicalScan.traversal.initial.direction = Turn.Direction.multiply basedScan.traversal.positive
        (Turn.Direction.ofPair (⟨factor.re, factor.im⟩ : Pair Rational 1) nonzero)
          basedScan.traversal.initial.direction ∧
      physicalScan.traversal.terminal.direction = Turn.Direction.multiply basedScan.traversal.positive
        (Turn.Direction.ofPair (⟨factor.re, factor.im⟩ : Pair Rational 1) nonzero)
          basedScan.traversal.terminal.direction ∧
      physicalScan.traversal.turn = basedScan.traversal.turn ∧
      physicalScan.traversal.crossings - basedScan.traversal.crossings =
        Turn.Direction.branchCarry physicalScan.traversal.initial.direction physicalScan.traversal.terminal.direction -
          Turn.Direction.branchCarry basedScan.traversal.initial.direction basedScan.traversal.terminal.direction ∧
      physical.edge.doubledWinding = based.edge.doubledWinding -
        (Sign.Jump.signJump 1 (physical.edge.imagPart.eval basedScan.interval.lower *
          (factor.im * based.edge.imagPart.eval basedScan.interval.lower)) : Int) +
        Sign.Jump.signJump 1 (physical.edge.imagPart.eval basedScan.interval.upper *
          (factor.im * based.edge.imagPart.eval basedScan.interval.upper)) := by
  have phaseNonzero : (⟨factor.re, factor.im⟩ : Pair Rational 1) ≠ 0 := by
    intro zero
    exact factorNonzero (Gaussian.Basic.ext (congrArg Pair.re zero) (congrArg Pair.im zero))
  have ext (first last : RationalBounds) (lower : first.lower = last.lower)
      (upper : first.upper = last.upper) : first = last := by
    cases first
    cases last
    cases lower
    cases upper
    rfl
  have interval : physicalScan.interval = basedScan.interval := ext _ _
    ((physicalScan.start_eq.trans physical.edge_start).trans (basedScan.start_eq.trans based.edge_start).symm)
    ((physicalScan.stop_eq.trans physical.edge_stop).trans (basedScan.stop_eq.trans based.edge_stop).symm)
  let timeMap (time : Rational) := (reading.entry index).interval.start +
    ((reading.entry index).interval.finish - (reading.entry index).interval.start) * time
  let phase : Pair Rational 1 := ⟨factor.re, factor.im⟩
  let ratio (time : Rational) := scale.eval (Point.environment (map.eval ⟨start, 0⟩)) /
    scale.eval (Point.environment (map.eval ⟨timeMap time, 0⟩))
  let clearing (time : Rational) := (physicalCurve.denominatorAt time).normSq * ratio time /
    (basedCurve.denominatorAt time).normSq
  have positive (time : Rational) (inside : basedScan.interval.Contains time) : 0 < clearing time := by
    have left : 0 < (physicalCurve.denominatorAt time).normSq :=
      (Gaussian.Norm.Basic.normSq_pos (physicalDefined time inside)).trans_eq
        (Gaussian.Norm.Basic.normSq_eq_canonical _)
    have right : 0 < (basedCurve.denominatorAt time).normSq :=
      (Gaussian.Norm.Basic.normSq_pos (basedDefined time inside)).trans_eq
        (Gaussian.Norm.Basic.normSq_eq_canonical _)
    have scalar : 0 < ratio time := Field.div_pos_direct startDomain.2.2 (curveDomains time inside).2.2
    exact Field.div_pos_direct (Arithmetic.mul_pos_direct left scalar) right
  have product (time : Rational) (inside : basedScan.interval.Contains time) :
      Turn.Path.value physical.edge 1 time =
        Pair.scale (clearing time) (phase * Turn.Path.value based.edge 1 time) := by
    have physicalPoint := (congrArg (fun curve : RationalCurve => curve.point time) physicalOriginal).trans
      (target.point_precompose parameter time (timeMap time) (parameterValue time))
    have basedPoint := (congrArg (fun curve : RationalCurve => curve.point time) basedOriginal).trans
      ((((reading.entry index).values.rotation.scale (reading.rotationPrefix index.val index.isLt.le)).point_precompose
        parameter time (timeMap time) (parameterValue time)).trans
          ((reading.entry index).values.rotation.scale_point _ _))
    change basedCurve.point time = reading.rotation index (timeMap time) at basedPoint
    have frame := reading.physicalCurve_frame_point_one index factor target original start finish (timeMap time)
      chain startDomain (curveDomains time inside) domains
    have physicalPair := congrArg (fun value : Canonical => (⟨value.re, value.im⟩ : Pair Rational 1)) physicalPoint
    have basedPair := congrArg (fun value : Canonical => (⟨value.re, value.im⟩ : Pair Rational 1)) basedPoint
    have actual : physical.position 1 time = Pair.scale (ratio time) (phase * based.position 1 time) :=
      physicalPair.trans (frame.trans ((congrArg (Pair.scale (ratio time)) (mul_comm _ _)).trans
        (congrArg (fun value : Pair Rational 1 => Pair.scale (ratio time) (phase * value)) basedPair.symm)))
    have left := physical.value_eq 1 time (physicalDefined time inside)
    have right := based.value_eq 1 time (basedDefined time inside)
    have denominatorPositive : 0 < (basedCurve.denominatorAt time).normSq :=
      (Gaussian.Norm.Basic.normSq_pos (basedDefined time inside)).trans_eq
        (Gaussian.Norm.Basic.normSq_eq_canonical _)
    have cancel : clearing time * (basedCurve.denominatorAt time).normSq =
        (physicalCurve.denominatorAt time).normSq * ratio time :=
      Fraction.Field.div_mul_cancel_of_ne _ _ denominatorPositive.ne'
    have transported :=
      (congrArg (fun value : Pair Rational 1 => Pair.scale (clearing time) (phase * value)) right).trans
      ((congrArg (Pair.scale (clearing time)) (Pair.mul_scale _ _ _)).trans
        ((Pair.scale_scale _ _ _).trans (congrArg (fun scalar =>
          Pair.scale scalar (phase * based.position 1 time)) cancel)))
    exact (left.trans ((congrArg (Pair.scale _) actual).trans (Pair.scale_scale _ _ _))).trans transported.symm
  have lower := congrArg RationalBounds.lower interval
  have upper := congrArg RationalBounds.upper interval
  have first := scaled_phase_sample basedScan.traversal.initial physicalScan.traversal.initial phase phaseNonzero
    (clearing basedScan.interval.lower) (positive _ ⟨Basic.le_refl _, basedScan.interval.valid⟩) (by
      rewrite [lower]
      exact product _ ⟨Basic.le_refl _, basedScan.interval.valid⟩)
  have last := scaled_phase_sample basedScan.traversal.terminal physicalScan.traversal.terminal phase phaseNonzero
    (clearing basedScan.interval.upper) (positive _ ⟨basedScan.interval.valid, Basic.le_refl _⟩) (by
      rewrite [upper]
      exact product _ ⟨basedScan.interval.valid, Basic.le_refl _⟩)
  have proper : basedScan.interval.lower < basedScan.interval.upper :=
    (basedScan.start_eq.trans based.edge_start).trans_lt
      ((by decide : (0 : Rational) < 1).trans_eq (basedScan.stop_eq.trans based.edge_stop).symm)
  exact ⟨phaseNonzero, first, last, basedScan.similarity_readings physicalScan interval proper phase
    phaseNonzero clearing positive product⟩

end GaussianCoordinates

end Purelib.Geometry.Plane.Metric.Connection.Transport.Word.Path

namespace Purelib.Geometry.Plane.Metric.Connection.Transport.Word.Path.Quadratic

section PhysicalComparisons

open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data.List
open Purelib.Geometry.Plane.Metric renaming Gram → GramForm
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Purelib.Integration.Partition (Interval)
open Purelib.Integration.Partition.Uniform
open Purelib.Approximation.Rational
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)

variable {scale : RationalFunction 2} {map : RationalMap}
  {path : RationalMap.Horizontal map 0} {source : path.curve.Differential}
  {form : GramForm Rational} {coefficient : Rational → Rational}
  {normalizerFamily : Rational → RationalMap}
  {coarse fine : Bank scale path source coefficient (Step.Gram.rotation form.determinant)
    (Word.Quadratic.multiply form.determinant) normalizerFamily}

/-- A quadratic time location is the exact original interval-location owner on its retained typed entries. -/
abbrev Location {parameter : Rational} (bank : Bank scale path source coefficient (Step.Gram.rotation parameter)
    (Word.Quadratic.multiply parameter) normalizerFamily) (time : Rational) : Type :=
  Interval.Location bank.entries Entry.interval time

/-- Read the actual normalized interval rotation through the same saved prefix and positive-parameter multiplication. -/
@[expose] def rotation {parameter : Rational}
    {coarse : Bank scale path source coefficient (Step.Gram.rotation parameter)
      (Word.Quadratic.multiply parameter) normalizerFamily}
    (reading : Path coarse) (index : Index coarse) (time : Rational) :
    Pair Rational parameter :=
  let previous := reading.rotationPrefix index.val index.isLt.le
  let current := (reading.entry index).values.rotation.point time
  (⟨previous.re, previous.im⟩ : Pair Rational parameter) * ⟨current.re, current.im⟩

/-- The same original arbitrary positive-parameter rotation has unit norm at every rational time. -/
theorem rotation_unit {parameter : Rational}
    {coarse : Bank scale path source coefficient (Step.Gram.rotation parameter)
      (Word.Quadratic.multiply parameter) normalizerFamily}
    (positive : 0 < parameter) (reading : Path coarse) (index : Index coarse) (time : Rational) :
    (rotation reading index time).norm = 1 := by
  dsimp only [rotation]
  rewrite [Pair.norm_mul, reading.quadratic_rotationPrefix_norm positive,
    (reading.entry index).values.rotation_eq, Step.Gram.rotation_norm positive]
  rfl

/-- The same original positive-parameter normalized interval reading has unit norm. -/
theorem rotation_norm (positive : form.Positive) (reading : Path coarse) (index : Index coarse) (time : Rational) :
    (rotation reading index time).norm = 1 := by
  exact rotation_unit positive.2 reading index time

/-- Select the true first child with the same original parent bound and retained refined inventory. -/
@[expose] def leftChildIndex {parameter : Rational}
    {coarse fine : Bank scale path source coefficient (Step.Gram.rotation parameter)
      (Word.Quadratic.multiply parameter) normalizerFamily}
    (original : fine.entries = Bank.refineEntries coarse.entries)
    (index : Index coarse) : Index fine :=
  ⟨2 * index.val, by
    have lengths := (congrArg List.length original).trans (Bank.refineEntries_length coarse.entries)
    have child : 2 * index.val < 2 * coarse.entries.length := by
      have bound := index.isLt
      omega0
    exact Nat.lt_of_lt_of_le child lengths.symm.le⟩

/-- Select the actual midpoint child with its same original parent and fine-bank owners. -/
@[expose] def rightChildIndex {parameter : Rational}
    {coarse fine : Bank scale path source coefficient (Step.Gram.rotation parameter)
      (Word.Quadratic.multiply parameter) normalizerFamily}
    (original : fine.entries = Bank.refineEntries coarse.entries)
    (index : Index coarse) : Index fine :=
  ⟨2 * index.val + 1, by
    have lengths := (congrArg List.length original).trans (Bank.refineEntries_length coarse.entries)
    have child : 2 * index.val + 1 < 2 * coarse.entries.length := by
      have bound := index.isLt
      omega0
    exact Nat.lt_of_lt_of_le child lengths.symm.le⟩

/-- The selected first child retains the complete original first-child entry and step cache. -/
theorem leftChild_entry {parameter : Rational}
    {coarse fine : Bank scale path source coefficient (Step.Gram.rotation parameter)
      (Word.Quadratic.multiply parameter) normalizerFamily} (reading : Path coarse) (refined : Path fine)
    (original : fine.entries = Bank.refineEntries coarse.entries) (index : Index coarse) :
    refined.entry (leftChildIndex original index) = (reading.entry index).refine.1 := by
  dsimp only [entry]
  apply (getElem_congr original rfl _).trans
  exact Bank.refineEntries_get_left coarse.entries index.val index.isLt _

/-- The selected midpoint child is the same original retained midpoint entry. -/
theorem rightChild_entry {parameter : Rational}
    {coarse fine : Bank scale path source coefficient (Step.Gram.rotation parameter)
      (Word.Quadratic.multiply parameter) normalizerFamily} (reading : Path coarse) (refined : Path fine)
    (original : fine.entries = Bank.refineEntries coarse.entries) (index : Index coarse) :
    refined.entry (rightChildIndex original index) = (reading.entry index).refine.2 := by
  dsimp only [entry]
  apply (getElem_congr original rfl _).trans
  exact Bank.refineEntries_get_right coarse.entries index.val index.isLt _

/-- Refine the original interval location by its actual midpoint, preserving the original entry spine.

The existing rational decision selects the first child at the midpoint and
the second strictly afterward. Only the original location and child indices
are computed; no bank, prefix, curve or derivative cache is reconstructed.
-/
def refineLocation {parameter : Rational}
    {coarse fine : Bank scale path source coefficient (Step.Gram.rotation parameter)
      (Word.Quadratic.multiply parameter) normalizerFamily} (reading : Path coarse) (refined : Path fine)
    (original : fine.entries = Bank.refineEntries coarse.entries) {time : Rational}
    (location : Location coarse time) : Location fine time :=
  match Basic.instDecidableLE time (Interval.midpoint location.entry.interval) with
  | isTrue before =>
      Interval.Location.ofIndex (leftChildIndex original location.index)
        (by
          have actual := leftChild_entry reading refined original location.index
          change (refined.entry (leftChildIndex original location.index)).interval.start ≤ time
          rewrite [actual]
          exact location.lower)
        (by
          have actual := leftChild_entry reading refined original location.index
          change time ≤ (refined.entry (leftChildIndex original location.index)).interval.finish
          rewrite [actual]
          exact before)
  | isFalse after =>
      Interval.Location.ofIndex (rightChildIndex original location.index)
        (by
          have actual := rightChild_entry reading refined original location.index
          change (refined.entry (rightChildIndex original location.index)).interval.start ≤ time
          rewrite [actual]
          exact (Basic.le_total time (Interval.midpoint location.entry.interval)).resolve_left after)
        (by
          have actual := rightChild_entry reading refined original location.index
          change time ≤ (refined.entry (rightChildIndex original location.index)).interval.finish
          rewrite [actual]
          exact location.upper)

/-- The actual midpoint decision selects the same retained first-child index at and before the midpoint. -/
theorem refineLocation_left {parameter : Rational}
    {coarse fine : Bank scale path source coefficient (Step.Gram.rotation parameter)
      (Word.Quadratic.multiply parameter) normalizerFamily} (reading : Path coarse) (refined : Path fine)
    (original : fine.entries = Bank.refineEntries coarse.entries) {time : Rational}
    (location : Location coarse time) (before : time ≤ Interval.midpoint location.entry.interval) :
    (refineLocation reading refined original location).index = leftChildIndex original location.index := by
  cases comparison : Basic.instDecidableLE time (Interval.midpoint location.entry.interval) with
  | isTrue actual =>
      dsimp only [refineLocation]
      rewrite [comparison]
      rfl
  | isFalse actual => exact False.elim (actual before)

/-- Strictly later original times select the same retained midpoint-child index. -/
theorem refineLocation_right {parameter : Rational}
    {coarse fine : Bank scale path source coefficient (Step.Gram.rotation parameter)
      (Word.Quadratic.multiply parameter) normalizerFamily} (reading : Path coarse) (refined : Path fine)
    (original : fine.entries = Bank.refineEntries coarse.entries) {time : Rational}
    (location : Location coarse time) (after : ¬time ≤ Interval.midpoint location.entry.interval) :
    (refineLocation reading refined original location).index = rightChildIndex original location.index := by
  cases comparison : Basic.instDecidableLE time (Interval.midpoint location.entry.interval) with
  | isTrue actual => exact False.elim (after actual)
  | isFalse actual =>
      dsimp only [refineLocation]
      rewrite [comparison]
      rfl

/-- The actual fine prefix groups precisely the retained adjacent children of the same preceding parents. -/
theorem rotationPrefix_children {parameter : Rational}
    {coarse fine : Bank scale path source coefficient (Step.Gram.rotation parameter)
      (Word.Quadratic.multiply parameter) normalizerFamily} (refined : Path fine)
    (original : fine.entries = Bank.refineEntries coarse.entries) (index : Index coarse) :
    (⟨(refined.rotationPrefix (leftChildIndex original index).val
      (leftChildIndex original index).isLt.le).re,
      (refined.rotationPrefix (leftChildIndex original index).val
        (leftChildIndex original index).isLt.le).im⟩ : Pair Rational parameter) =
      ((coarse.entries.take index.val).map (fun entry =>
        (⟨entry.refine.1.rotation.re, entry.refine.1.rotation.im⟩ : Pair Rational parameter) *
          ⟨entry.refine.2.rotation.re, entry.refine.2.rotation.im⟩)).prod := by
  rewrite [refined.quadratic_rotationPrefix_pair]
  change ((fine.entries.take (2 * index.val)).map
    (fun entry => (⟨entry.rotation.re, entry.rotation.im⟩ : Pair Rational parameter))).prod = _
  rewrite [original, Bank.refineEntries_take]
  exact Word.quadratic_refined_product _

/-- Original quotient and secant data pay the same stored coarse and fine quadratic prefixes. -/
theorem rotationPrefix_refinement_le (positive : form.Positive)
    (coefficientOriginal : coefficient = fun time => Conformal.Square.Gram.angular form scale (map.eval ⟨time, 0⟩)
      ⟨(source.tangent time).re, (source.tangent time).im⟩)
    (reading : Path coarse) (refined : Path fine)
    (original : fine.entries = Bank.refineEntries coarse.entries) (index : Index coarse) (width : Rational)
    (within : ∀ entry ∈ coarse.entries, entry.interval.Within 0 1)
    (widths : ∀ entry ∈ coarse.entries, entry.interval.finish - entry.interval.start ≤ width)
    (expression : RationalPolynomial) (originalExpression : expression = Step.Gram.angularExpression form scale map)
    (floor secantBound valueBound : Rational) (bounds : UnitBounds scale map expression floor secantBound valueBound) :
    ((⟨(reading.rotationPrefix index.val index.isLt.le).re,
      (reading.rotationPrefix index.val index.isLt.le).im⟩ : Pair Rational form.determinant) -
      ⟨(refined.rotationPrefix (leftChildIndex original index).val (leftChildIndex original index).isLt.le).re,
        (refined.rotationPrefix (leftChildIndex original index).val (leftChildIndex original index).isLt.le).im⟩).norm ≤
      (index.val : Rational) * ((index.val : Rational) *
        Word.Quadratic.refinementBound form.determinant width floor secantBound valueBound) := by
  rewrite [reading.quadratic_rotationPrefix_pair, rotationPrefix_children refined original index]
  have paid := Pair.Norm.Product.norm_prod_map_sub_le positive.2 (coarse.entries.take index.val)
    (fun entry => (⟨entry.rotation.re, entry.rotation.im⟩ : Pair Rational form.determinant))
    (fun entry => (⟨entry.refine.1.rotation.re, entry.refine.1.rotation.im⟩ : Pair Rational form.determinant) *
      ⟨entry.refine.2.rotation.re, entry.refine.2.rotation.im⟩)
    (Word.Quadratic.refinementBound form.determinant width floor secantBound valueBound)
    (fun entry _ => entry.quadratic_rotation_norm positive.2)
    (fun entry _ => by
      rewrite [Pair.norm_mul, entry.refine.1.quadratic_rotation_norm positive.2,
        entry.refine.2.quadratic_rotation_norm positive.2]
      rfl)
    (fun entry member => by
      have parent := within entry (List.mem_of_mem_take member)
      have middle := parent.midpoint
      have bounded := entry.quadratic_refinement_le positive coefficientOriginal
        (bounds.2.2.2.1 _ parent.1 (parent.2.1.trans parent.2.2))
        (bounds.2.2.2.1 _ middle.1 middle.2) expression originalExpression floor secantBound valueBound
        (bounds.2.2.2.2.1 _ _ middle.1 middle.2 parent.1 (parent.2.1.trans parent.2.2))
        (bounds.2.2.2.2.2 _ parent.1 (parent.2.1.trans parent.2.2)) (bounds.2.2.2.2.2 _ middle.1 middle.2)
      exact bounded.trans (Word.Quadratic.refinementBound_mono positive.2
        (Arithmetic.sub_nonneg_direct parent.2.1) (widths entry (List.mem_of_mem_take member))
        bounds.1 bounds.2.1 bounds.2.2.1))
  exact paid.trans_eq (by rewrite [Prefix.Take.length_take_of_le index.isLt.le]; rfl)

/-- The fine first-half normalized value keeps the exact original parent's frozen rotation. -/
theorem rotation_leftChild {parameter : Rational}
    {coarse fine : Bank scale path source coefficient (Step.Gram.rotation parameter)
      (Word.Quadratic.multiply parameter) normalizerFamily} (reading : Path coarse) (refined : Path fine)
    (original : fine.entries = Bank.refineEntries coarse.entries) (index : Index coarse) (time : Rational) :
    rotation refined (leftChildIndex original index) time =
      (⟨(refined.rotationPrefix (leftChildIndex original index).val
          (leftChildIndex original index).isLt.le).re,
        (refined.rotationPrefix (leftChildIndex original index).val
          (leftChildIndex original index).isLt.le).im⟩ : Pair Rational parameter) *
        ⟨((reading.entry index).values.rotation.point time).re,
          ((reading.entry index).values.rotation.point time).im⟩ := by
  dsimp only [rotation]
  rewrite [leftChild_entry reading refined original index]
  rfl

/-- The fine midpoint value reads the original complete first child and actual partial midpoint child. -/
theorem rotation_rightChild {parameter : Rational}
    {coarse fine : Bank scale path source coefficient (Step.Gram.rotation parameter)
      (Word.Quadratic.multiply parameter) normalizerFamily} (reading : Path coarse) (refined : Path fine)
    (original : fine.entries = Bank.refineEntries coarse.entries) (index : Index coarse) (time : Rational) :
    rotation refined (rightChildIndex original index) time =
      (⟨(refined.rotationPrefix (leftChildIndex original index).val
          (leftChildIndex original index).isLt.le).re,
        (refined.rotationPrefix (leftChildIndex original index).val
          (leftChildIndex original index).isLt.le).im⟩ : Pair Rational parameter) *
        ((⟨(reading.entry index).refine.1.rotation.re,
          (reading.entry index).refine.1.rotation.im⟩ : Pair Rational parameter) *
          ⟨((reading.entry index).refine.2.values.rotation.point time).re,
            ((reading.entry index).refine.2.values.rotation.point time).im⟩) := by
  dsimp only [rotation]
  change (⟨(refined.rotationPrefix ((leftChildIndex original index).val + 1) _).re,
      (refined.rotationPrefix ((leftChildIndex original index).val + 1) _).im⟩ : Pair Rational parameter) *
    ⟨((refined.entry (rightChildIndex original index)).values.rotation.point time).re,
      ((refined.entry (rightChildIndex original index)).values.rotation.point time).im⟩ = _
  rewrite [refined.rotationPrefix_succ, Word.Quadratic.multiply_pair,
    leftChild_entry reading refined original index, rightChild_entry reading refined original index]
  exact mul_assoc _ _ _

/-- First-half same-time refinement changes only the same original retained prefix. -/
theorem refinement_left_rotation_le (positive : form.Positive)
    (coefficientOriginal : coefficient = fun time => Conformal.Square.Gram.angular form scale (map.eval ⟨time, 0⟩)
      ⟨(source.tangent time).re, (source.tangent time).im⟩)
    (reading : Path coarse) (refined : Path fine)
    (original : fine.entries = Bank.refineEntries coarse.entries) (index : Index coarse) (time width : Rational)
    (within : ∀ entry ∈ coarse.entries, entry.interval.Within 0 1)
    (widths : ∀ entry ∈ coarse.entries, entry.interval.finish - entry.interval.start ≤ width)
    (expression : RationalPolynomial) (originalExpression : expression = Step.Gram.angularExpression form scale map)
    (floor secantBound valueBound : Rational) (bounds : UnitBounds scale map expression floor secantBound valueBound) :
    (rotation reading index time - rotation refined (leftChildIndex original index) time).norm ≤
      Word.Quadratic.refinementBound form.determinant width floor secantBound valueBound *
        (index.val : Rational) ^ 2 := by
  have previous := rotationPrefix_refinement_le positive coefficientOriginal reading refined original index width
    within widths expression originalExpression floor secantBound valueBound bounds
  have unit : (⟨((reading.entry index).values.rotation.point time).re,
      ((reading.entry index).values.rotation.point time).im⟩ : Pair Rational form.determinant).norm = 1 := by
    rewrite [(reading.entry index).values.rotation_eq]
    exact Step.Gram.rotation_norm positive.2 _ _ _
  rewrite [rotation_leftChild reading refined original index time]
  dsimp only [rotation]
  have difference (first last value : Pair Rational form.determinant) :
      first * value - last * value = (first - last) * value := by
    apply Pair.ext <;> simp only [Pair.sub_re, Pair.sub_im, Pair.mul_re, Pair.mul_im] <;> ring1
  rewrite [difference, Pair.norm_mul, unit, Fraction.Field.mul_one_direct]
  exact previous.trans_eq (by ring1)

/-- True right-half source and midpoint estimates pay the original partial reading with count-squared allowance. -/
theorem refinement_right_rotation_le (positive : form.Positive)
    (coefficientOriginal : coefficient = fun time => Conformal.Square.Gram.angular form scale (map.eval ⟨time, 0⟩)
      ⟨(source.tangent time).re, (source.tangent time).im⟩)
    (reading : Path coarse) (refined : Path fine)
    (original : fine.entries = Bank.refineEntries coarse.entries) (index : Index coarse) (time width : Rational)
    (within : ∀ entry ∈ coarse.entries, entry.interval.Within 0 1)
    (widths : ∀ entry ∈ coarse.entries, entry.interval.finish - entry.interval.start ≤ width)
    (lower : Interval.midpoint (reading.entry index).interval ≤ time)
    (upper : time ≤ (reading.entry index).interval.finish)
    (expression : RationalPolynomial) (originalExpression : expression = Step.Gram.angularExpression form scale map)
    (floor secantBound valueBound : Rational) (bounds : UnitBounds scale map expression floor secantBound valueBound) :
    (rotation reading index time - rotation refined (rightChildIndex original index) time).norm ≤
      Word.Quadratic.refinementBound form.determinant width floor secantBound valueBound *
        ((index.val : Rational) + 1) ^ 2 := by
  have previous := rotationPrefix_refinement_le positive coefficientOriginal reading refined original index width
    within widths expression originalExpression floor secantBound valueBound bounds
  have last := (reading.entry index).quadratic_refinement_right_unit_le positive coefficientOriginal
    (within (reading.entry index) (List.getElem_mem index.isLt)) time width lower upper
    (widths (reading.entry index) (List.getElem_mem index.isLt))
    expression originalExpression floor secantBound valueBound bounds
  let coarsePrevious : Pair Rational form.determinant :=
    ⟨(reading.rotationPrefix index.val index.isLt.le).re, (reading.rotationPrefix index.val index.isLt.le).im⟩
  let finePrevious : Pair Rational form.determinant :=
    ⟨(refined.rotationPrefix (leftChildIndex original index).val (leftChildIndex original index).isLt.le).re,
      (refined.rotationPrefix (leftChildIndex original index).val (leftChildIndex original index).isLt.le).im⟩
  let coarseCurrent : Pair Rational form.determinant :=
    ⟨((reading.entry index).values.rotation.point time).re, ((reading.entry index).values.rotation.point time).im⟩
  let fineCurrent : Pair Rational form.determinant :=
    (⟨(reading.entry index).refine.1.rotation.re, (reading.entry index).refine.1.rotation.im⟩ :
      Pair Rational form.determinant) *
      ⟨((reading.entry index).refine.2.values.rotation.point time).re,
        ((reading.entry index).refine.2.values.rotation.point time).im⟩
  have currentUnit : coarseCurrent.norm = 1 := by
    dsimp only [coarseCurrent]
    rewrite [(reading.entry index).values.rotation_eq]
    exact Step.Gram.rotation_norm positive.2 _ _ _
  have first : ((coarsePrevious - finePrevious) * coarseCurrent).norm ≤
      Word.Quadratic.refinementBound form.determinant width floor secantBound valueBound *
        (index.val : Rational) ^ 2 := by
    rewrite [Pair.norm_mul, currentUnit, Fraction.Field.mul_one_direct]
    exact previous.trans_eq (by ring1)
  have second : (finePrevious * (coarseCurrent - fineCurrent)).norm ≤
      Word.Quadratic.refinementBound form.determinant width floor secantBound valueBound * (1 : Rational) ^ 2 := by
    rewrite [Pair.norm_mul]
    have unit : finePrevious.norm = 1 := refined.quadratic_rotationPrefix_norm positive.2 _ _
    rewrite [unit, Fraction.Field.one_mul]
    exact last.trans_eq (by ring1)
  have weighted := Pair.norm_add_weighted positive.2
    (first := (coarsePrevious - finePrevious) * coarseCurrent)
    (last := finePrevious * (coarseCurrent - fineCurrent))
    (density := Word.Quadratic.refinementBound form.determinant width floor secantBound valueBound)
    (leftWeight := (index.val : Rational)) (rightWeight := 1)
    (Fraction.Cast.Order.natCast_le_direct (Nat.zero_le index.val)) (show (0 : Rational) ≤ 1 by decide) first second
  rewrite [rotation_rightChild reading refined original index time]
  change (coarsePrevious * coarseCurrent - finePrevious * fineCurrent).norm ≤ _
  have difference : coarsePrevious * coarseCurrent - finePrevious * fineCurrent =
      (coarsePrevious - finePrevious) * coarseCurrent + finePrevious * (coarseCurrent - fineCurrent) := by
    apply Pair.ext <;>
      simp only [Pair.sub_re, Pair.sub_im, Pair.mul_re, Pair.mul_im, Pair.add_re, Pair.add_im] <;> ring1
  rewrite [difference]
  exact weighted

/-- The actual same-time child location has a source-derived positive-parameter count-squared refinement bound. -/
theorem refinement_rotation_le (positive : form.Positive)
    (coefficientOriginal : coefficient = fun time => Conformal.Square.Gram.angular form scale (map.eval ⟨time, 0⟩)
      ⟨(source.tangent time).re, (source.tangent time).im⟩)
    (reading : Path coarse) (refined : Path fine)
    (original : fine.entries = Bank.refineEntries coarse.entries) {time : Rational}
    (location : Location coarse time) (width : Rational)
    (within : ∀ entry ∈ coarse.entries, entry.interval.Within 0 1)
    (widths : ∀ entry ∈ coarse.entries, entry.interval.finish - entry.interval.start ≤ width)
    (expression : RationalPolynomial) (originalExpression : expression = Step.Gram.angularExpression form scale map)
    (floor secantBound valueBound : Rational) (bounds : UnitBounds scale map expression floor secantBound valueBound) :
    (rotation reading location.index time -
      rotation refined (refineLocation reading refined original location).index time).norm ≤
        (coarse.entries.length : Rational) * ((coarse.entries.length : Rational) *
          Word.Quadratic.refinementBound form.determinant width floor secantBound valueBound) := by
  have allowanceNonnegative := Word.Quadratic.refinementBound_nonnegative positive.2
    bounds.1 bounds.2.1 bounds.2.2.1 (width := width)
  cases comparison : Basic.instDecidableLE time (Interval.midpoint location.entry.interval) with
  | isTrue before =>
      rewrite [refineLocation_left reading refined original location before]
      have localBound := refinement_left_rotation_le positive coefficientOriginal reading refined original
        location.index time width within widths expression originalExpression floor secantBound valueBound bounds
      have counts := Arithmetic.pow_le_pow_direct
        (Fraction.Cast.Order.natCast_le_direct (Nat.zero_le location.index.val))
        (Fraction.Cast.Order.natCast_le_direct location.index.isLt.le) 2
      exact localBound.trans ((Arithmetic.mul_le_mul_of_nonneg_left_direct counts allowanceNonnegative).trans_eq
        (by ring1))
  | isFalse after =>
      rewrite [refineLocation_right reading refined original location after]
      have lower : Interval.midpoint location.entry.interval ≤ time :=
        (Basic.le_total time (Interval.midpoint location.entry.interval)).resolve_left after
      have localBound := refinement_right_rotation_le positive coefficientOriginal reading refined original
        location.index time width within widths lower location.upper
        expression originalExpression floor secantBound valueBound bounds
      have cast := Fraction.Cast.Order.natCast_le_direct (Nat.succ_le_of_lt location.index.isLt)
      change ((location.index.val + 1 : Nat) : Rational) ≤ (coarse.entries.length : Rational) at cast
      rewrite [Fraction.Cast.natCast_add_direct] at cast
      change (location.index.val : Rational) + 1 ≤ (coarse.entries.length : Rational) at cast
      have counts := Arithmetic.pow_le_pow_direct
        (Arithmetic.add_le_add_direct
          (Fraction.Cast.Order.natCast_le_direct (Nat.zero_le location.index.val)) (show (0 : Rational) ≤ 1 by decide))
        cast 2
      exact localBound.trans ((Arithmetic.mul_le_mul_of_nonneg_left_direct counts allowanceNonnegative).trans_eq
        (by ring1))

/-- Read the same quadratic rotation coordinates without changing the original multiplication parameter. -/
@[expose] def coordinates {parameter : Rational}
    {coarse : Bank scale path source coefficient (Step.Gram.rotation parameter)
      (Word.Quadratic.multiply parameter) normalizerFamily}
    (reading : Path coarse) (index : Index coarse) (time : Rational) : Canonical :=
  let actual := rotation reading index time
  ⟨actual.re, actual.im⟩

/-- Actual same-time unit stages have the original positive-parameter dyadic norm allowance. -/
theorem adjacent_rotation_norm_le (positive : form.Positive)
    (coefficientOriginal : coefficient = fun time => Conformal.Square.Gram.angular form scale (map.eval ⟨time, 0⟩)
      ⟨(source.tangent time).re, (source.tangent time).im⟩)
    (values : At scale path source Grid.unitInterval coefficient (Step.Gram.rotation form.determinant) normalizerFamily)
    (reading : Path coarse) (refined : Path fine) (depth : Nat)
    (coarseOriginal : coarse.entries =
      ((Bank.ofUnit values (Word.Quadratic.multiply form.determinant)).advance depth).entries)
    (fineOriginal : fine.entries = Bank.refineEntries coarse.entries) {time : Rational}
    (location : Location coarse time)
    (expression : RationalPolynomial) (original : expression = Step.Gram.angularExpression form scale map)
    (floor secantBound valueBound : Rational) (bounds : UnitBounds scale map expression floor secantBound valueBound) :
    (rotation reading location.index time -
      rotation refined (refineLocation reading refined fineOriginal location).index time).norm ≤
        quarterRadius
          (Word.Quadratic.refinementScale form.determinant floor secantBound valueBound) depth := by
  have within : ∀ entry ∈ coarse.entries, entry.interval.Within 0 1 :=
    coarseOriginal.symm ▸ (Bank.ofUnit values (Word.Quadratic.multiply form.determinant)).advance_within 0 1
      (Bank.ofUnit_within values (Word.Quadratic.multiply form.determinant)) depth
  have widths : ∀ entry ∈ coarse.entries,
      entry.interval.finish - entry.interval.start = (1 / 2 : Rational) ^ depth :=
    coarseOriginal.symm ▸ (Bank.ofUnit values (Word.Quadratic.multiply form.determinant)).advance_width
      (Bank.ofUnit_width values (Word.Quadratic.multiply form.determinant)) depth
  have count : coarse.entries.length = 2 ^ depth := by
    rewrite [coarseOriginal, Bank.advance_length,
      Bank.ofUnit_length values (Word.Quadratic.multiply form.determinant), Nat.mul_one]
    rfl
  have actual := refinement_rotation_le positive coefficientOriginal reading refined fineOriginal location
    ((1 / 2 : Rational) ^ depth) within (fun entry member => (widths entry member).le)
    expression original floor secantBound valueBound bounds
  have widthBound := dyadic_width_bounds depth
  have fourth := Word.Quadratic.refinementBound_le_fourth positive.2 widthBound.1 widthBound.2
    bounds.1 bounds.2.1 bounds.2.2.1
  have paid := Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Arithmetic.mul_le_mul_of_nonneg_left_direct fourth
      (Fraction.Cast.Order.natCast_le_direct (Nat.zero_le coarse.entries.length)))
    (Fraction.Cast.Order.natCast_le_direct (Nat.zero_le coarse.entries.length))
  apply actual.trans (paid.trans_eq ?_)
  rewrite [count]
  exact dyadic_count_fourth _ _

/-- The same positive norm floor pays the actual coordinate error of adjacent same-time readings. -/
theorem adjacent_rotation_le (positive : form.Positive)
    (coefficientOriginal : coefficient = fun time => Conformal.Square.Gram.angular form scale (map.eval ⟨time, 0⟩)
      ⟨(source.tangent time).re, (source.tangent time).im⟩)
    (values : At scale path source Grid.unitInterval coefficient (Step.Gram.rotation form.determinant) normalizerFamily)
    (reading : Path coarse) (refined : Path fine) (depth : Nat)
    (coarseOriginal : coarse.entries =
      ((Bank.ofUnit values (Word.Quadratic.multiply form.determinant)).advance depth).entries)
    (fineOriginal : fine.entries = Bank.refineEntries coarse.entries) {time : Rational}
    (location : Location coarse time)
    (expression : RationalPolynomial) (original : expression = Step.Gram.angularExpression form scale map)
    (floor secantBound valueBound : Rational) (bounds : UnitBounds scale map expression floor secantBound valueBound) :
    Gaussian.Norm.Basic.normSq
      (coordinates refined (refineLocation reading refined fineOriginal location).index time -
        coordinates reading location.index time) ≤
      quarterRadius
        (Word.Quadratic.movement form.determinant floor secantBound valueBound) depth := by
  have paid := adjacent_rotation_norm_le positive coefficientOriginal values reading refined depth coarseOriginal
    fineOriginal location expression original floor secantBound valueBound bounds
  have floorBound := Pair.scaled_square_sum_le_norm
    (rotation reading location.index time -
      rotation refined (refineLocation reading refined fineOriginal location).index time)
  have reverse : min 1 form.determinant * Gaussian.Norm.Basic.normSq
      (coordinates refined (refineLocation reading refined fineOriginal location).index time -
        coordinates reading location.index time) =
      min 1 form.determinant *
        ((rotation reading location.index time -
          rotation refined (refineLocation reading refined fineOriginal location).index time).re ^ 2 +
        (rotation reading location.index time -
          rotation refined (refineLocation reading refined fineOriginal location).index time).im ^ 2) := by
    dsimp only [coordinates, Gaussian.Norm.Basic.normSq]
    simp only [Gaussian.Basic.sub_re, Gaussian.Basic.sub_im, Pair.sub_re, Pair.sub_im]
    ring1
  have bounded := (Fraction.Order.Field.le_div_iff_pos
    (Basic.lt_min (show (0 : Rational) < 1 by decide) positive.2)).mpr
      ((Fraction.Field.mul_comm _ _).trans_le (reverse.trans_le (floorBound.trans paid)))
  exact bounded.trans_eq (by
    rewrite [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow]
    dsimp only [Word.Quadratic.movement]
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    ring1)

/-- Original quadratic prefix caches remain indexed by the same supplied finite-stage bank family. -/
abbrev Readings {parameter : Rational} (banks : Nat → Bank scale path source coefficient (Step.Gram.rotation parameter)
    (Word.Quadratic.multiply parameter) normalizerFamily) : Type := ∀ depth, Path (banks depth)

/-- Same-time stage locations retain the original interval-location owner and actual bank indices. -/
abbrev Locations {parameter : Rational} (banks : Nat → Bank scale path source coefficient (Step.Gram.rotation parameter)
    (Word.Quadratic.multiply parameter)
      normalizerFamily) (time : Rational) : Type := ∀ depth, Location (banks depth) time

/-- Actual successive locations retain the midpoint-construction equation over the same original stage caches. -/
abbrev Refinements {parameter : Rational}
    {values : At scale path source Grid.unitInterval coefficient (Step.Gram.rotation parameter) normalizerFamily}
    {banks : Nat → Bank scale path source coefficient (Step.Gram.rotation parameter)
      (Word.Quadratic.multiply parameter)
      normalizerFamily} {origin : Nat} (stages : Bank.UnitStagesFrom values origin banks)
    (readings : Readings banks) {time : Rational} (locations : Locations banks time) : Prop :=
  ∀ depth, locations (depth + 1) =
    refineLocation (readings depth) (readings (depth + 1)) (stages.refine_entries depth) (locations depth)

/-- Factor the exact original next-location operation before recursive location construction. -/
private def nextLocation {parameter : Rational}
    {values : At scale path source Grid.unitInterval coefficient (Step.Gram.rotation parameter) normalizerFamily}
    {banks : Nat → Bank scale path source coefficient (Step.Gram.rotation parameter)
      (Word.Quadratic.multiply parameter)
      normalizerFamily} {origin : Nat} (stages : Bank.UnitStagesFrom values origin banks)
    (readings : Readings banks) (time : Rational) (depth : Nat) :
    Location (banks depth) time → Location (banks (depth + 1)) time :=
  refineLocation (readings depth) (readings (depth + 1)) (stages.refine_entries depth)

/-- Construct only original bounded locations while retaining every supplied stage bank and prefix cache. -/
def locationsOfFirst {parameter : Rational}
    {values : At scale path source Grid.unitInterval coefficient (Step.Gram.rotation parameter) normalizerFamily}
    {banks : Nat → Bank scale path source coefficient (Step.Gram.rotation parameter)
      (Word.Quadratic.multiply parameter)
      normalizerFamily} {origin : Nat} (stages : Bank.UnitStagesFrom values origin banks)
    (readings : Readings banks) (time : Rational) (first : Location (banks 0) time) : Locations banks time
  | 0 => first
  | depth + 1 => nextLocation stages readings time depth (locationsOfFirst stages readings time first depth)

/-- The initial constructed location is exactly the supplied original location. -/
theorem locationsOfFirst_zero {parameter : Rational}
    {values : At scale path source Grid.unitInterval coefficient (Step.Gram.rotation parameter) normalizerFamily}
    {banks : Nat → Bank scale path source coefficient (Step.Gram.rotation parameter)
      (Word.Quadratic.multiply parameter)
      normalizerFamily} {origin : Nat} (stages : Bank.UnitStagesFrom values origin banks)
    (readings : Readings banks) (time : Rational) (first : Location (banks 0) time) :
    locationsOfFirst stages readings time first 0 = first :=
  Eq.trans (show _ = first from rfl) (Eq.refl _)

/-- Every finite constructed successor keeps the same actual midpoint-location construction equation. -/
theorem locationsOfFirst_refinements {parameter : Rational}
    {values : At scale path source Grid.unitInterval coefficient (Step.Gram.rotation parameter) normalizerFamily}
    {banks : Nat → Bank scale path source coefficient (Step.Gram.rotation parameter)
      (Word.Quadratic.multiply parameter)
      normalizerFamily} {origin : Nat} (stages : Bank.UnitStagesFrom values origin banks)
    (readings : Readings banks) (time : Rational) (first : Location (banks 0) time) :
    Refinements stages readings (locationsOfFirst stages readings time first) := by
  intro depth
  exact Eq.trans (show _ = _ from rfl) (Eq.refl _)

namespace Refinements

variable {values : At scale path source Grid.unitInterval coefficient (Step.Gram.rotation form.determinant)
      normalizerFamily}
  {banks : Nat → Bank scale path source coefficient (Step.Gram.rotation form.determinant)
    (Word.Quadratic.multiply form.determinant)
      normalizerFamily} {origin : Nat} {stages : Bank.UnitStagesFrom values origin banks}
  {readings : Readings banks} {time : Rational} {locations : Locations banks time}

/-- Actual source coefficients and retained midpoint locations derive adjacent same-time coordinate payments. -/
theorem adjacent (positive : form.Positive)
    (coefficientOriginal : coefficient = fun time => Conformal.Square.Gram.angular form scale (map.eval ⟨time, 0⟩)
      ⟨(source.tangent time).re, (source.tangent time).im⟩)
    (refinements : Refinements stages readings locations)
    (expression : RationalPolynomial) (original : expression = Step.Gram.angularExpression form scale map)
    (floor secantBound valueBound : Rational) (bounds : UnitBounds scale map expression floor secantBound valueBound)
    (depth : Nat) :
    Gaussian.Norm.Basic.normSq
      (coordinates (readings (depth + 1)) (locations (depth + 1)).index time -
        coordinates (readings depth) (locations depth).index time) ≤
      quarterRadius
        (Word.Quadratic.movement form.determinant floor secantBound valueBound) (origin + depth) := by
  have actual := adjacent_rotation_le positive coefficientOriginal values (readings depth) (readings (depth + 1))
    (origin + depth) (stages depth) (stages.refine_entries depth) (locations depth)
    expression original floor secantBound valueBound bounds
  rewrite [← refinements depth] at actual
  exact actual

/-- Every finite later same-time coordinate reading has its derived original quadratic quarter-radius allowance. -/
theorem later_close (positive : form.Positive)
    (coefficientOriginal : coefficient = fun time => Conformal.Square.Gram.angular form scale (map.eval ⟨time, 0⟩)
      ⟨(source.tangent time).re, (source.tangent time).im⟩)
    (refinements : Refinements stages readings locations)
    (expression : RationalPolynomial) (original : expression = Step.Gram.angularExpression form scale map)
    (floor secantBound valueBound : Rational) (bounds : UnitBounds scale map expression floor secantBound valueBound)
    {earlier later : Nat} (ordered : earlier ≤ later) :
    Gaussian.Norm.Basic.normSq
      (coordinates (readings later) (locations later).index time -
        coordinates (readings earlier) (locations earlier).index time) ≤
      quarterRadius
        (4 * Word.Quadratic.movement form.determinant floor secantBound valueBound) (origin + earlier) := by
  have derived := GeometricApproximation.later_close_of_adjacent
    (fun depth => coordinates (readings depth) (locations depth).index time)
    (quarterRadius (Word.Quadratic.movement form.determinant floor secantBound valueBound) origin)
    (quarterRadius_nonneg
      (Word.Quadratic.movement_nonnegative positive.2 bounds.1 bounds.2.1 bounds.2.2.1) origin)
    (fun depth => (adjacent positive coefficientOriginal refinements expression original
      floor secantBound valueBound bounds depth).trans_eq (quarterRadius_add _ origin depth)) ordered
  exact derived.trans_eq (by
    rewrite [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow,
      quarterRadius_eq_mul_pow, _root_.pow_add]
    exact (show ∀ movement first second : Rational,
      (4 * (movement * first)) * second = (4 * movement) * (first * second) from
        fun movement first second => by ring1) _ _ _)

end Refinements

end PhysicalComparisons

section PhysicalComparisons

open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data.List
open Purelib.Geometry.Plane.Metric renaming Gram → GramForm
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Purelib.Integration.Partition (Interval)
open Purelib.Integration.Partition.Uniform
open Purelib.Approximation.Rational
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)

variable {scale : RationalFunction 2} {map : RationalMap}
  {path : RationalMap.Horizontal map 0} {source : path.curve.Differential}
  {form : GramForm Rational} {coefficient : Rational → Rational}
  {coarse fine : Bank scale path source coefficient (Step.Gram.rotation form.determinant)
    (Word.Quadratic.multiply form.determinant)}

/-- The same original physical reading retains its true initial-to-current scale and quadratic rotation.

Original prefix and occurrence scale ratios telescope at the retained
occurrence start. The actual product-curve domain and supplied quadratic
rotation exclude its denominator; no parameter-one point law is used.
-/
theorem normalization (positive : form.Positive) (reading : Path coarse) (index : Index coarse)
    (start finish time : Rational) (chain : Interval.Chain start finish (coarse.entries.map Entry.interval))
    (startDomain : Step.Domain scale map start) (domain : Step.Domain scale map time)
    (domains : ∀ entry ∈ coarse.entries, Step.Domain scale map entry.interval.start ∧
      Step.Domain scale map entry.interval.finish) :
    (⟨(reading.point index time).re, (reading.point index time).im⟩ : Pair Rational form.determinant) =
      Pair.scale (scale.eval (Point.environment (map.eval ⟨start, 0⟩)) /
        scale.eval (Point.environment (map.eval ⟨time, 0⟩))) (rotation reading index time) := by
  have normalizerDomain := Step.normalizer_defined scale map
    (scale.eval (Point.environment (map.eval ⟨(reading.entry index).interval.start, 0⟩)))
    ⟨time, 0⟩ domain.1 domain.2.1 domain.2.2.ne'
  have rotationDefined : (reading.entry index).values.rotation.denominatorAt time ≠ 0 := by
    rewrite [(reading.entry index).values.rotation_eq]
    exact Step.Gram.rotation_defined positive.2 _ _ _
  have scalar := (reading.entry index).values.normalizer.point time normalizerDomain
  rewrite [Step.normalizer_eval _ _ _ _ domain.1 domain.2.1 domain.2.2.ne'] at scalar
  have localPoint := RationalCurve.point_mul _ _ time
    ((reading.entry index).values.normalizer.defined time normalizerDomain) rotationDefined
  rewrite [← (reading.entry index).values.curve_eq, scalar] at localPoint
  dsimp only [Word.Path.point]
  rewrite [Word.Quadratic.multiply_pair,
    reading.quadratic_physicalPrefix_normalization positive.2 index start finish chain startDomain domains, localPoint]
  let initialScale := scale.eval (Point.environment (map.eval ⟨start, 0⟩))
  let parentScale := scale.eval (Point.environment (map.eval ⟨(reading.entry index).interval.start, 0⟩))
  let currentScale := scale.eval (Point.environment (map.eval ⟨time, 0⟩))
  let previous : Pair Rational form.determinant :=
    ⟨(reading.rotationPrefix index.val index.isLt.le).re, (reading.rotationPrefix index.val index.isLt.le).im⟩
  let current := (reading.entry index).values.rotation.point time
  let currentPair : Pair Rational form.determinant := ⟨current.re, current.im⟩
  have ratios := Fraction.Compatibility.div_mul_div_telescope initialScale parentScale currentScale
    (domains (reading.entry index) (List.getElem_mem index.isLt)).1.2.2.ne' domain.2.2.ne'
  change Pair.scale (initialScale / parentScale) previous *
    (⟨((⟨parentScale / currentScale, 0⟩ : Canonical) * current).re,
      ((⟨parentScale / currentScale, 0⟩ : Canonical) * current).im⟩ : Pair Rational form.determinant) =
      Pair.scale (initialScale / currentScale) (previous * currentPair)
  have product : Pair.scale (initialScale / parentScale) previous *
      (⟨((⟨parentScale / currentScale, 0⟩ : Canonical) * current).re,
        ((⟨parentScale / currentScale, 0⟩ : Canonical) * current).im⟩ : Pair Rational form.determinant) =
      Pair.scale ((initialScale / parentScale) * (parentScale / currentScale))
        (previous * currentPair) := by
    apply Pair.ext <;> dsimp only [Pair.scale] <;>
      simp only [Pair.mul_re, Pair.mul_im, Gaussian.Basic.mul_re, Gaussian.Basic.mul_im] <;> ring1
  exact product.trans (congrArg (fun ratio : Rational => Pair.scale ratio (previous * currentPair)) ratios)

section PhysicalDifference

variable {firstNormalizerStart firstNormalizerStop firstRotationStart firstRotationStop : Rational}
  {lastNormalizerStart lastNormalizerStop lastRotationStart lastRotationStop : Rational}

/-- Two actual same-time physical fields differ by the original normalized rotation error in the initial Gram units.

Both physical maps retain their own original preparations and same initial
vector. Their actual point readbacks, the original Gram matrix difference
law and the common physical density derive this metric identity.
-/
theorem difference_quadrance (positive : form.Positive) (reading : Path coarse) (refined : Path fine)
    (first : Index coarse) (last : Index fine)
    (firstNormalizer : RationalCurve.Turning.Prepared (reading.entry first).values.normalizer.curve
      firstNormalizerStart firstNormalizerStop)
    (firstRotation : RationalCurve.Turning.Prepared (reading.entry first).values.rotation
      firstRotationStart firstRotationStop)
    (lastNormalizer : RationalCurve.Turning.Prepared (refined.entry last).values.normalizer.curve
      lastNormalizerStart lastNormalizerStop)
    (lastRotation : RationalCurve.Turning.Prepared (refined.entry last).values.rotation
      lastRotationStart lastRotationStop) (vector : Point Rational)
    (firstTarget : RationalMap.Horizontal (reading.gramPhysicalMap form first firstNormalizer firstRotation vector) 0)
    (lastTarget : RationalMap.Horizontal (refined.gramPhysicalMap form last lastNormalizer lastRotation vector) 0)
    (start finish time : Rational)
    (coarseChain : Interval.Chain start finish (coarse.entries.map Entry.interval))
    (fineChain : Interval.Chain start finish (fine.entries.map Entry.interval))
    (startDomain : Step.Domain scale map start) (domain : Step.Domain scale map time)
    (coarseDomains : ∀ entry ∈ coarse.entries, Step.Domain scale map entry.interval.start ∧
      Step.Domain scale map entry.interval.finish)
    (fineDomains : ∀ entry ∈ fine.entries, Step.Domain scale map entry.interval.start ∧
      Step.Domain scale map entry.interval.finish) :
    let before := firstTarget.curve.point time
    let after := lastTarget.curve.point time
    ((Field.conformalGram form (RationalFunction.mul scale scale)).formAt (map.eval ⟨time, 0⟩)).quadrance
      ⟨before.re - after.re, before.im - after.im⟩ =
        (scale.eval (Point.environment (map.eval ⟨start, 0⟩))) ^ 2 *
          (rotation reading first time - rotation refined last time).norm * form.quadrance vector := by
  have before := reading.gramPhysical_point form positive first firstNormalizer firstRotation
    vector firstTarget time domain
  have after := refined.gramPhysical_point form positive last lastNormalizer lastRotation vector lastTarget time domain
  dsimp only at before after ⊢
  rewrite [before, after]
  change ((Field.conformalGram form (RationalFunction.mul scale scale)).formAt (map.eval ⟨time, 0⟩)).quadrance
    (⟨(Point.Vector.transform
        (Step.Gram.vectorMatrix form ⟨(reading.point first time).re, (reading.point first time).im⟩) vector).x -
        (Point.Vector.transform
          (Step.Gram.vectorMatrix form ⟨(refined.point last time).re, (refined.point last time).im⟩) vector).x,
      (Point.Vector.transform
        (Step.Gram.vectorMatrix form ⟨(reading.point first time).re, (reading.point first time).im⟩) vector).y -
        (Point.Vector.transform
          (Step.Gram.vectorMatrix form ⟨(refined.point last time).re, (refined.point last time).im⟩) vector).y⟩ :
            Point Rational) = _
  rewrite [Step.Gram.vectorMatrix_difference,
    normalization positive reading first start finish time coarseChain startDomain domain coarseDomains,
    normalization positive refined last start finish time fineChain startDomain domain fineDomains]
  have scaled (ratio : Rational) (first last : Pair Rational form.determinant) :
      Pair.scale ratio first - Pair.scale ratio last = Pair.scale ratio (first - last) := by
    apply Pair.ext <;> dsimp only [Pair.scale] <;> simp only [Pair.sub_re, Pair.sub_im] <;> ring1
  rewrite [scaled, Step.Gram.vectorMatrix_apply form positive, Step.Gram.action_scaled_rotation]
  exact (Step.Gram.action_metric form positive scale (map.eval ⟨time, 0⟩)
    (scale.eval (Point.environment (map.eval ⟨start, 0⟩)))
    (rotation reading first time - rotation refined last time) vector domain.2.2.ne').trans (by ring1)

namespace Refinements

variable {values : At scale path source Grid.unitInterval coefficient (Step.Gram.rotation form.determinant)}
  {banks : Nat → Bank scale path source coefficient (Step.Gram.rotation form.determinant)
    (Word.Quadratic.multiply form.determinant)} {origin : Nat} {stages : Bank.UnitStagesFrom values origin banks}
  {readings : Readings banks} {time : Rational} {locations : Locations banks time}

/-- Every finite later same-time physical field is controlled in the actual initial Gram metric units.

Both supplied physical fields retain their original normalizer and rotation
preparations. Genuine midpoint refinement and coefficient bounds derive
the coordinate allowance, which the actual Gram action transports.
-/
theorem physical_later_le (positive : form.Positive)
    (coefficientOriginal : coefficient = fun time => Conformal.Square.Gram.angular form scale (map.eval ⟨time, 0⟩)
      ⟨(source.tangent time).re, (source.tangent time).im⟩)
    (refinements : Refinements stages readings locations)
    (expression : RationalPolynomial) (original : expression = Step.Gram.angularExpression form scale map)
    (floor secantBound valueBound : Rational) (bounds : UnitBounds scale map expression floor secantBound valueBound)
    {earlier later : Nat} (ordered : earlier ≤ later)
    (firstNormalizer : RationalCurve.Turning.Prepared
      ((readings earlier).entry (locations earlier).index).values.normalizer.curve
      firstNormalizerStart firstNormalizerStop)
    (firstRotation : RationalCurve.Turning.Prepared
      ((readings earlier).entry (locations earlier).index).values.rotation firstRotationStart firstRotationStop)
    (lastNormalizer : RationalCurve.Turning.Prepared
      ((readings later).entry (locations later).index).values.normalizer.curve
      lastNormalizerStart lastNormalizerStop)
    (lastRotation : RationalCurve.Turning.Prepared
      ((readings later).entry (locations later).index).values.rotation lastRotationStart lastRotationStop)
    (vector : Point Rational)
    (before : RationalMap.Horizontal
      ((readings earlier).gramPhysicalMap form (locations earlier).index firstNormalizer firstRotation vector) 0)
    (after : RationalMap.Horizontal
      ((readings later).gramPhysicalMap form (locations later).index lastNormalizer lastRotation vector) 0) :
    ((Field.conformalGram form (RationalFunction.mul scale scale)).formAt (map.eval ⟨time, 0⟩)).quadrance
      ⟨(before.curve.point time).re - (after.curve.point time).re,
        (before.curve.point time).im - (after.curve.point time).im⟩ ≤
      (scale.eval (Point.environment (map.eval ⟨0, 0⟩))) ^ 2 * (form.determinant + 1) *
        quarterRadius
          (4 * Word.Quadratic.movement form.determinant floor secantBound valueBound) (origin + earlier) *
            form.quadrance vector := by
  have domains (depth : Nat) : ∀ entry ∈ (banks depth).entries,
      Step.Domain scale map entry.interval.start ∧ Step.Domain scale map entry.interval.finish := by
    intro entry member
    have within := stages.within depth entry member
    exact ⟨bounds.2.2.2.1 _ within.1 (within.2.1.trans within.2.2),
      bounds.2.2.2.1 _ (within.1.trans within.2.1) within.2.2⟩
  have within := stages.within earlier (locations earlier).entry (List.getElem_mem (locations earlier).index.isLt)
  have domain := bounds.2.2.2.1 time (within.1.trans (locations earlier).lower)
    ((locations earlier).upper.trans within.2.2)
  have identity := difference_quadrance positive (readings earlier) (readings later)
    (locations earlier).index (locations later).index firstNormalizer firstRotation lastNormalizer lastRotation
    vector before after 0 1 time (stages.chain earlier) (stages.chain later)
    (bounds.2.2.2.1 0 (by decide) (by decide)) domain (domains earlier) (domains later)
  have coordinateBound := later_close positive coefficientOriginal refinements expression original
    floor secantBound valueBound bounds ordered
  have coordinates_eq :
      (rotation (readings earlier) (locations earlier).index time -
        rotation (readings later) (locations later).index time).re ^ 2 +
      (rotation (readings earlier) (locations earlier).index time -
        rotation (readings later) (locations later).index time).im ^ 2 =
      Gaussian.Norm.Basic.normSq
        (coordinates (readings later) (locations later).index time -
          coordinates (readings earlier) (locations earlier).index time) := by
    dsimp only [coordinates, Gaussian.Norm.Basic.normSq, Canonical.normSq]
    simp only [Pair.sub_re, Pair.sub_im, Gaussian.Basic.sub_re, Gaussian.Basic.sub_im]
    ring1
  have normBound := Pair.norm_le_scaled_square_sum positive.2.le
    (rotation (readings earlier) (locations earlier).index time -
      rotation (readings later) (locations later).index time)
  rewrite [coordinates_eq] at normBound
  have factorPositive := Arithmetic.add_le_add_direct positive.2.le (by decide : (0 : Rational) ≤ 1)
  change 0 ≤ form.determinant + 1 at factorPositive
  have actual := normBound.trans
    (Arithmetic.mul_le_mul_of_nonneg_left_direct coordinateBound factorPositive)
  have weighted := Arithmetic.mul_le_mul_of_nonneg_right_direct
    (Arithmetic.mul_le_mul_of_nonneg_left_direct actual
      (Arithmetic.sq_nonneg_direct (scale.eval (Point.environment (map.eval ⟨0, 0⟩)))))
    (GramForm.quadrance_nonneg form positive vector)
  exact identity.trans_le (weighted.trans_eq (by ring1))

/-- The same original paid request controls two finite later physical fields at their identical actual time.

The retained stage family starts at the supplied paid bank and keeps its
original index. Its quarter-radius payment bounds the genuine Gram-frame
field difference without another request or a positive-width assumption.
-/
theorem paid_physical_between (positive : form.Positive)
    (coefficientOriginal : coefficient = fun time => Conformal.Square.Gram.angular form scale (map.eval ⟨time, 0⟩)
      ⟨(source.tangent time).re, (source.tangent time).im⟩)
    (refinements : Refinements stages readings locations)
    (expression : RationalPolynomial) (original : expression = Step.Gram.angularExpression form scale map)
    (floor secantBound valueBound : Rational) (bounds : UnitBounds scale map expression floor secantBound valueBound)
    {saved : Bank scale path source coefficient (Step.Gram.rotation form.determinant)
      (Word.Quadratic.multiply form.determinant)} {current : Nat} {target : Rational}
    (paid : Bank.Paid saved current
      (4 * Word.Quadratic.movement form.determinant floor secantBound valueBound) target)
    (originalIndex : origin = paid.index) (_originalPaid : banks 0 = paid.bank)
    {earlier later : Nat} (ordered : earlier ≤ later)
    (firstNormalizer : RationalCurve.Turning.Prepared
      ((readings earlier).entry (locations earlier).index).values.normalizer.curve
      firstNormalizerStart firstNormalizerStop)
    (firstRotation : RationalCurve.Turning.Prepared
      ((readings earlier).entry (locations earlier).index).values.rotation firstRotationStart firstRotationStop)
    (lastNormalizer : RationalCurve.Turning.Prepared
      ((readings later).entry (locations later).index).values.normalizer.curve
      lastNormalizerStart lastNormalizerStop)
    (lastRotation : RationalCurve.Turning.Prepared
      ((readings later).entry (locations later).index).values.rotation lastRotationStart lastRotationStop)
    (vector : Point Rational)
    (before : RationalMap.Horizontal
      ((readings earlier).gramPhysicalMap form (locations earlier).index firstNormalizer firstRotation vector) 0)
    (after : RationalMap.Horizontal
      ((readings later).gramPhysicalMap form (locations later).index lastNormalizer lastRotation vector) 0) :
    ((Field.conformalGram form (RationalFunction.mul scale scale)).formAt (map.eval ⟨time, 0⟩)).quadrance
      ⟨(before.curve.point time).re - (after.curve.point time).re,
        (before.curve.point time).im - (after.curve.point time).im⟩ ≤
      (scale.eval (Point.environment (map.eval ⟨0, 0⟩))) ^ 2 * (form.determinant + 1) *
        target * form.quadrance vector := by
  have actual := physical_later_le positive coefficientOriginal refinements expression original
    floor secantBound valueBound bounds ordered firstNormalizer firstRotation lastNormalizer lastRotation
    vector before after
  have nonnegative := Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 4)
    (Word.Quadratic.movement_nonnegative positive.2 bounds.1 bounds.2.1 bounds.2.2.1)
  have decay := quarterRadius_antitone nonnegative (Nat.le_add_right origin earlier)
  rewrite [originalIndex] at decay actual
  have radius := decay.trans paid.payment.le
  have factorPositive := Arithmetic.add_le_add_direct positive.2.le (by decide : (0 : Rational) ≤ 1)
  change 0 ≤ form.determinant + 1 at factorPositive
  have multiplierNonnegative := Arithmetic.mul_nonneg_direct
    (Arithmetic.sq_nonneg_direct (scale.eval (Point.environment (map.eval ⟨0, 0⟩)))) factorPositive
  have weighted := Arithmetic.mul_le_mul_of_nonneg_right_direct
    (Arithmetic.mul_le_mul_of_nonneg_left_direct radius multiplierNonnegative)
    (form.quadrance_nonneg positive vector)
  exact actual.trans weighted

end Refinements

end PhysicalDifference

end PhysicalComparisons

section Composition

open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane.Metric renaming Gram → GramForm
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.Integration.Partition (Interval)
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Purelib.Integration.Partition.Uniform
open Purelib.Approximation.Rational

variable {scale : RationalFunction 2} {map : RationalMap}
  {path : RationalMap.Horizontal map 0} {source : path.curve.Differential}
  {form : GramForm Rational} {coefficient : Rational → Rational}
  {bank other : Bank scale path source coefficient (Step.Gram.rotation form.determinant)
    (Word.Quadratic.multiply form.determinant)}

/-- Read the same saved terminal rotation in its original quadratic parameter, without another product fold. -/
@[expose] def terminal {parameter : Rational} {normalizerFamily : Rational → RationalMap}
    (bank : Bank scale path source coefficient (Step.Gram.rotation parameter)
    (Word.Quadratic.multiply parameter) normalizerFamily) : Pair Rational parameter :=
  ⟨bank.cached.rotationProduct.re, bank.cached.rotationProduct.im⟩

/-- The original positive-parameter terminal cache has unit norm. -/
theorem terminal_norm (positive : form.Positive)
    (bank : Bank scale path source coefficient (Step.Gram.rotation form.determinant)
      (Word.Quadratic.multiply form.determinant)) : (terminal bank).norm = 1 :=
  bank.cached.quadratic_rotationProduct_norm positive.2

/-- Continue the supplied normalized partial reading by the same preceding bank's saved terminal rotation.

Only the two original pair values are multiplied. Occurrences, prefix
caches, normalizer and rotation preparations remain with their original
owners; this operation does not append or rescan either bank.
-/
@[expose] def continued
    {previousScale : RationalFunction 2} {previousMap : RationalMap}
    {previousPath : RationalMap.Horizontal previousMap 0} {previousSource : previousPath.curve.Differential}
    {previousCoefficient : Rational → Rational}
    (previous : Bank previousScale previousPath previousSource previousCoefficient
      (Step.Gram.rotation form.determinant) (Word.Quadratic.multiply form.determinant))
    (reading : Path bank) (index : Index bank) (time : Rational) : Pair Rational form.determinant :=
  terminal previous * rotation reading index time

/-- Original unit terminal and partial readings give a unit continued reading. -/
theorem continued_norm (positive : form.Positive)
    {previousScale : RationalFunction 2} {previousMap : RationalMap}
    {previousPath : RationalMap.Horizontal previousMap 0} {previousSource : previousPath.curve.Differential}
    {previousCoefficient : Rational → Rational}
    (previous : Bank previousScale previousPath previousSource previousCoefficient
      (Step.Gram.rotation form.determinant) (Word.Quadratic.multiply form.determinant))
    (reading : Path bank) (index : Index bank) (time : Rational) :
    (continued previous reading index time).norm = 1 := by
  dsimp only [continued]
  rewrite [Pair.norm_mul, terminal_norm positive, rotation_norm positive]
  rfl

/-- Read terminal-normalized reversal at the true reflected time and the same original bounded occurrence.

The terminal conjugate is its genuine unit-norm inverse. The supplied
index belongs to the original occurrence at `center - time`; no Gaussian
curve scaling or replacement backward occurrence is constructed.
-/
@[expose] def reflected (reading : Path bank) (index : Index bank) (center time : Rational) :
    Pair Rational form.determinant :=
  (terminal bank).conjugate * rotation reading index (center - time)

/-- The original terminal conjugate is its actual quadratic inverse. -/
theorem terminal_inverse (positive : form.Positive)
    (bank : Bank scale path source coefficient (Step.Gram.rotation form.determinant)
      (Word.Quadratic.multiply form.determinant)) : (terminal bank).inverse = (terminal bank).conjugate := by
  dsimp only [Pair.inverse]
  rewrite [terminal_norm positive]
  apply Pair.ext <;> dsimp only [Pair.scale] <;>
    rewrite [show (1 : Rational)⁻¹ = 1 by decide, Fraction.Field.one_mul] <;> rfl

/-- Terminal-normalized reversal retains unit norm in the same positive quadratic parameter. -/
theorem reflected_norm (positive : form.Positive) (reading : Path bank) (index : Index bank)
    (center time : Rational) : (reflected reading index center time).norm = 1 := by
  dsimp only [reflected]
  rewrite [Pair.norm_mul, Pair.norm_conjugate, terminal_norm positive, rotation_norm positive]
  rfl

/-- Multiplying back by the same saved terminal recovers the original partial value at the reflected time. -/
theorem reflected_readback (positive : form.Positive) (reading : Path bank) (index : Index bank)
    (center time : Rational) : terminal bank * reflected reading index center time =
      rotation reading index (center - time) := by
  dsimp only [reflected]
  rewrite [← mul_assoc, Pair.product_conjugate, terminal_norm positive]
  exact one_mul _

/-- A fixed preceding terminal preserves the exact original partial-reading difference norm. -/
theorem continued_difference (positive : form.Positive)
    {previousScale : RationalFunction 2} {previousMap : RationalMap}
    {previousPath : RationalMap.Horizontal previousMap 0} {previousSource : previousPath.curve.Differential}
    {previousCoefficient : Rational → Rational}
    (previous : Bank previousScale previousPath previousSource previousCoefficient
      (Step.Gram.rotation form.determinant) (Word.Quadratic.multiply form.determinant))
    (reading : Path bank) (refined : Path other) (first : Index bank) (last : Index other) (time : Rational) :
    (continued previous reading first time - continued previous refined last time).norm =
      (rotation reading first time - rotation refined last time).norm := by
  dsimp only [continued]
  rewrite [← mul_sub, Pair.norm_mul, terminal_norm positive, Fraction.Field.one_mul]
  rfl

/-- Two independently changing unit factors have the sum of their actual squared errors with factor two. -/
private theorem product_difference_le (positive : form.Positive)
    (first last before after : Pair Rational form.determinant)
    (firstUnit : first.norm = 1) (afterUnit : after.norm = 1) :
    (first * before - last * after).norm ≤ 2 * ((first - last).norm + (before - after).norm) := by
  have difference : first * before - last * after =
      first * (before - after) + (first - last) * after := by
    apply Pair.ext <;>
      simp only [Pair.mul_re, Pair.mul_im, Pair.sub_re, Pair.sub_im, Pair.add_re, Pair.add_im] <;> ring1
  have square := Pair.norm_nonneg positive.2.le
    (first * (before - after) - (first - last) * after)
  have identity : (first * (before - after) - (first - last) * after).norm =
      2 * ((first * (before - after)).norm + ((first - last) * after).norm) -
        (first * (before - after) + (first - last) * after).norm := by
    dsimp only [Pair.norm]
    simp only [Pair.mul_re, Pair.mul_im, Pair.sub_re, Pair.sub_im, Pair.add_re, Pair.add_im]
    ring1
  rewrite [identity] at square
  have result := Arithmetic.le_of_sub_nonneg_direct square
  rewrite [← difference, Pair.norm_mul, Pair.norm_mul, firstUnit, afterUnit,
    Fraction.Field.one_mul, Fraction.Field.mul_one_direct] at result
  exact result.trans_eq (by ring1)

/-- Two continued readings retain both original terminal errors and both actual partial-reading errors. -/
theorem continued_difference_le (positive : form.Positive)
    {previousScale : RationalFunction 2} {previousMap : RationalMap}
    {previousPath : RationalMap.Horizontal previousMap 0} {previousSource : previousPath.curve.Differential}
    {previousCoefficient : Rational → Rational}
    (previous next : Bank previousScale previousPath previousSource previousCoefficient
      (Step.Gram.rotation form.determinant) (Word.Quadratic.multiply form.determinant))
    (reading : Path bank) (refined : Path other) (first : Index bank) (last : Index other) (time : Rational) :
    (continued previous reading first time - continued next refined last time).norm ≤
      2 * ((terminal previous - terminal next).norm +
        (rotation reading first time - rotation refined last time).norm) :=
  product_difference_le positive _ _ _ _ (terminal_norm positive previous) (rotation_norm positive refined last time)

/-- Stage-dependent reversal retains its terminal normalization error as well as the reflected same-time error. -/
theorem reflected_difference_le (positive : form.Positive)
    (reading : Path bank) (refined : Path other) (first : Index bank) (last : Index other)
    (center time : Rational) :
    (reflected reading first center time - reflected refined last center time).norm ≤
      2 * ((terminal bank - terminal other).norm +
        (rotation reading first (center - time) - rotation refined last (center - time)).norm) := by
  have result := product_difference_le positive (terminal bank).conjugate (terminal other).conjugate
    (rotation reading first (center - time)) (rotation refined last (center - time))
    ((Pair.norm_conjugate _).trans (terminal_norm positive bank))
    (rotation_norm positive refined last (center - time))
  have difference : (terminal bank).conjugate - (terminal other).conjugate =
      (terminal bank - terminal other).conjugate := by
    apply Pair.ext
    · rfl
    · change -(terminal bank).im - -(terminal other).im = -((terminal bank).im - (terminal other).im)
      ring1
  rewrite [difference, Pair.norm_conjugate] at result
  exact result

namespace Refinements

variable {values : At scale path source Grid.unitInterval coefficient (Step.Gram.rotation form.determinant)}
  {banks : Nat → Bank scale path source coefficient (Step.Gram.rotation form.determinant)
    (Word.Quadratic.multiply form.determinant)} {origin : Nat} {stages : Bank.UnitStagesFrom values origin banks}
  {readings : Readings banks} {time : Rational} {locations : Locations banks time}

/-- Actual same-time coordinate coherence controls the original quadratic difference, with its retained parameter. -/
theorem later_norm_le (positive : form.Positive)
    (coefficientOriginal : coefficient = fun time => Conformal.Square.Gram.angular form scale (map.eval ⟨time, 0⟩)
      ⟨(source.tangent time).re, (source.tangent time).im⟩)
    (refinements : Refinements stages readings locations)
    (expression : RationalPolynomial) (original : expression = Step.Gram.angularExpression form scale map)
    (floor secantBound valueBound : Rational) (bounds : UnitBounds scale map expression floor secantBound valueBound)
    {earlier later : Nat} (ordered : earlier ≤ later) :
    (rotation (readings earlier) (locations earlier).index time -
      rotation (readings later) (locations later).index time).norm ≤
        (form.determinant + 1) * quarterRadius
          (4 * Word.Quadratic.movement form.determinant floor secantBound valueBound) (origin + earlier) := by
  have bounded := later_close positive coefficientOriginal refinements expression original
    floor secantBound valueBound bounds ordered
  have norm := Pair.norm_le_scaled_square_sum positive.2.le
    (rotation (readings earlier) (locations earlier).index time -
      rotation (readings later) (locations later).index time)
  have coordinates :
      (rotation (readings earlier) (locations earlier).index time -
        rotation (readings later) (locations later).index time).re ^ 2 +
      (rotation (readings earlier) (locations earlier).index time -
        rotation (readings later) (locations later).index time).im ^ 2 =
      Gaussian.Norm.Basic.normSq
        (Quadratic.coordinates (readings later) (locations later).index time -
          Quadratic.coordinates (readings earlier) (locations earlier).index time) := by
    dsimp only [Quadratic.coordinates, Gaussian.Norm.Basic.normSq, Canonical.normSq]
    simp only [Pair.sub_re, Pair.sub_im, Gaussian.Basic.sub_re, Gaussian.Basic.sub_im]
    ring1
  rewrite [coordinates] at norm
  exact norm.trans (Arithmetic.mul_le_mul_of_nonneg_left_direct bounded
    (Arithmetic.add_le_add_direct positive.2.le (by decide : (0 : Rational) ≤ 1)))

/-- The independent saved terminal products obey the same original shifted source-derived dyadic allowance. -/
theorem terminal_later_norm_le (positive : form.Positive)
    (coefficientOriginal : coefficient = fun time => Conformal.Square.Gram.angular form scale (map.eval ⟨time, 0⟩)
      ⟨(source.tangent time).re, (source.tangent time).im⟩)
    (stages : Bank.UnitStagesFrom values origin banks)
    (expression : RationalPolynomial) (original : expression = Step.Gram.angularExpression form scale map)
    (floor secantBound valueBound : Rational) (bounds : UnitBounds scale map expression floor secantBound valueBound)
    {earlier later : Nat} (ordered : earlier ≤ later) :
    (terminal (banks earlier) - terminal (banks later)).norm ≤
      (form.determinant + 1) * quarterRadius
        (4 * Word.Quadratic.movement form.determinant floor secantBound valueBound) (origin + earlier) := by
  have originalStages : Bank.UnitStages values
      (Bank.ofUnit values (Word.Quadratic.multiply form.determinant)).advance := fun _ => rfl
  have bounded := originalStages.quadratic_later_close positive coefficientOriginal expression original
    floor secantBound valueBound bounds (Nat.add_le_add_left ordered origin)
  have retained (depth : Nat) : (banks depth).cached.rotationProduct =
      ((Bank.ofUnit values (Word.Quadratic.multiply form.determinant)).advance
        (origin + depth)).cached.rotationProduct := by
    rewrite [(banks depth).cached.rotationProduct_eq, (banks depth).cached.rotationFactors_eq,
      ((Bank.ofUnit values (Word.Quadratic.multiply form.determinant)).advance
        (origin + depth)).cached.rotationProduct_eq,
      ((Bank.ofUnit values (Word.Quadratic.multiply form.determinant)).advance
        (origin + depth)).cached.rotationFactors_eq]
    exact congrArg (fun entries => (entries.map Entry.rotation).foldr
      (Word.Quadratic.multiply form.determinant) 1) (stages depth)
  rewrite [← retained earlier, ← retained later] at bounded
  have norm := Pair.norm_le_scaled_square_sum positive.2.le
    (terminal (banks earlier) - terminal (banks later))
  have coordinates : (terminal (banks earlier) - terminal (banks later)).re ^ 2 +
      (terminal (banks earlier) - terminal (banks later)).im ^ 2 =
      Gaussian.Norm.Basic.normSq ((banks later).cached.rotationProduct - (banks earlier).cached.rotationProduct) := by
    dsimp only [terminal, Gaussian.Norm.Basic.normSq, Canonical.normSq]
    simp only [Pair.sub_re, Pair.sub_im, Gaussian.Basic.sub_re, Gaussian.Basic.sub_im]
    ring1
  rewrite [coordinates] at norm
  exact norm.trans (Arithmetic.mul_le_mul_of_nonneg_left_direct bounded
    (Arithmetic.add_le_add_direct positive.2.le (by decide : (0 : Rational) ≤ 1)))

/-- One original payment controls stage-dependent continuation or reversal after both genuine errors are retained.

The same-time and terminal estimates come from the same actual source
bounds and independent retained caches. The returned allowance does not
identify endpoint products at different refinement stages.
-/
private theorem paid_pair_bound (positive : form.Positive)
    (expression : RationalPolynomial)
    (floor secantBound valueBound : Rational) (bounds : UnitBounds scale map expression floor secantBound valueBound)
    {saved : Bank scale path source coefficient (Step.Gram.rotation form.determinant)
      (Word.Quadratic.multiply form.determinant)} {current : Nat} {target : Rational}
    (paid : Bank.Paid saved current
      (4 * Word.Quadratic.movement form.determinant floor secantBound valueBound) target)
    (originalIndex : origin = paid.index) (earlier : Nat) :
    2 * ((form.determinant + 1) * quarterRadius
      (4 * Word.Quadratic.movement form.determinant floor secantBound valueBound) (origin + earlier) +
      (form.determinant + 1) * quarterRadius
      (4 * Word.Quadratic.movement form.determinant floor secantBound valueBound) (origin + earlier)) ≤
        4 * (form.determinant + 1) * target := by
  have nonnegative := Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 4)
    (Word.Quadratic.movement_nonnegative positive.2 bounds.1 bounds.2.1 bounds.2.2.1)
  have decay := quarterRadius_antitone nonnegative (Nat.le_add_right origin earlier)
  rewrite [originalIndex] at decay
  have paidBound := decay.trans paid.payment.le
  have factor := Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 4)
    (Arithmetic.add_le_add_direct positive.2.le (by decide : (0 : Rational) ≤ 1))
  exact (show _ = 4 * (form.determinant + 1) * quarterRadius
      (4 * Word.Quadratic.movement form.determinant floor secantBound valueBound) (paid.index + earlier) by
        rewrite [originalIndex]; ring1).trans_le
    (Arithmetic.mul_le_mul_of_nonneg_left_direct paidBound factor)

/-- The original paid request controls composition of its retained terminal and same-time partial readings.

Both factors vary with the actual refinement stage. Their genuine
terminal and same-time source estimates are combined without another
request, prefix fold, curve preparation or assumed product agreement.
-/
theorem paid_repeat_between (positive : form.Positive)
    (coefficientOriginal : coefficient = fun time => Conformal.Square.Gram.angular form scale (map.eval ⟨time, 0⟩)
      ⟨(source.tangent time).re, (source.tangent time).im⟩)
    (refinements : Refinements stages readings locations)
    (expression : RationalPolynomial) (original : expression = Step.Gram.angularExpression form scale map)
    (floor secantBound valueBound : Rational) (bounds : UnitBounds scale map expression floor secantBound valueBound)
    {saved : Bank scale path source coefficient (Step.Gram.rotation form.determinant)
      (Word.Quadratic.multiply form.determinant)} {current : Nat} {target : Rational}
    (paid : Bank.Paid saved current
      (4 * Word.Quadratic.movement form.determinant floor secantBound valueBound) target)
    (originalIndex : origin = paid.index) (_originalPaid : banks 0 = paid.bank)
    {earlier later : Nat} (ordered : earlier ≤ later) :
    (continued (banks earlier) (readings earlier) (locations earlier).index time -
      continued (banks later) (readings later) (locations later).index time).norm ≤
        4 * (form.determinant + 1) * target := by
  have terminalBound := terminal_later_norm_le positive coefficientOriginal stages expression original
    floor secantBound valueBound bounds ordered
  have partialBound := later_norm_le positive coefficientOriginal refinements expression original
    floor secantBound valueBound bounds ordered
  have actual := continued_difference_le positive (banks earlier) (banks later)
    (readings earlier) (readings later) (locations earlier).index (locations later).index time
  exact actual.trans ((Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Arithmetic.add_le_add_direct terminalBound partialBound) (by decide : (0 : Rational) ≤ 2)).trans
      (paid_pair_bound positive expression floor secantBound valueBound bounds paid originalIndex earlier))

/-- Two original paid requests control continuation across independently retained source and occurrence owners.

The preceding path contributes its saved whole terminal and an actual
finite later terminal. The current path contributes its same-time bounded
locations. Each error uses its own coefficient, bounds and original
payment; neither bank is appended, refined or prepared by this theorem.
-/
theorem paid_continued_between (positive : form.Positive)
    (coefficientOriginal : coefficient = fun time => Conformal.Square.Gram.angular form scale (map.eval ⟨time, 0⟩)
      ⟨(source.tangent time).re, (source.tangent time).im⟩)
    (refinements : Refinements stages readings locations)
    (expression : RationalPolynomial) (original : expression = Step.Gram.angularExpression form scale map)
    (floor secantBound valueBound : Rational) (bounds : UnitBounds scale map expression floor secantBound valueBound)
    {saved : Bank scale path source coefficient (Step.Gram.rotation form.determinant)
      (Word.Quadratic.multiply form.determinant)} {current : Nat} {target : Rational}
    (paid : Bank.Paid saved current
      (4 * Word.Quadratic.movement form.determinant floor secantBound valueBound) target)
    (originalIndex : origin = paid.index) (_originalPaid : banks 0 = paid.bank)
    {previousScale : RationalFunction 2} {previousMap : RationalMap}
    {previousPath : RationalMap.Horizontal previousMap 0} {previousSource : previousPath.curve.Differential}
    {previousCoefficient : Rational → Rational}
    (previousCoefficientOriginal : previousCoefficient = fun time =>
      Conformal.Square.Gram.angular form previousScale (previousMap.eval ⟨time, 0⟩)
        ⟨(previousSource.tangent time).re, (previousSource.tangent time).im⟩)
    {previousValues : At previousScale previousPath previousSource Grid.unitInterval previousCoefficient
      (Step.Gram.rotation form.determinant)}
    {previousSaved : Bank previousScale previousPath previousSource previousCoefficient
      (Step.Gram.rotation form.determinant) (Word.Quadratic.multiply form.determinant)}
    {previousCurrent : Nat} {previousTarget : Rational}
    (previousExpression : RationalPolynomial)
    (previousOriginal : previousExpression = Step.Gram.angularExpression form previousScale previousMap)
    (previousFloor previousSecant previousValue : Rational)
    (previousBounds : UnitBounds previousScale previousMap previousExpression
      previousFloor previousSecant previousValue)
    (previousPaid : Bank.Paid previousSaved previousCurrent
      (4 * Word.Quadratic.movement form.determinant previousFloor previousSecant previousValue) previousTarget)
    (previousSeed : previousSaved =
      (Bank.ofUnit previousValues (Word.Quadratic.multiply form.determinant)).advance previousCurrent)
    (previousLater : Nat) {earlier later : Nat} (ordered : earlier ≤ later) :
    (continued previousPaid.bank (readings earlier) (locations earlier).index time -
      continued (previousPaid.bank.advance previousLater) (readings later) (locations later).index time).norm ≤
        2 * (form.determinant + 1) * (previousTarget + target) := by
  have terminalCoordinate := previousPaid.quadratic_normalized_tail positive previousCoefficientOriginal
    previousExpression previousOriginal previousFloor previousSecant previousValue previousBounds
    previousSeed previousLater
  have terminalNorm := Pair.norm_le_scaled_square_sum positive.2.le
    (terminal previousPaid.bank - terminal (previousPaid.bank.advance previousLater))
  have coordinates :
      (terminal previousPaid.bank - terminal (previousPaid.bank.advance previousLater)).re ^ 2 +
      (terminal previousPaid.bank - terminal (previousPaid.bank.advance previousLater)).im ^ 2 =
      Gaussian.Norm.Basic.normSq
        ((previousPaid.bank.advance previousLater).cached.rotationProduct -
          previousPaid.bank.cached.rotationProduct) := by
    dsimp only [terminal, Gaussian.Norm.Basic.normSq, Canonical.normSq]
    simp only [Pair.sub_re, Pair.sub_im, Gaussian.Basic.sub_re, Gaussian.Basic.sub_im]
    ring1
  rewrite [coordinates] at terminalNorm
  have factor := Arithmetic.add_le_add_direct positive.2.le (by decide : (0 : Rational) ≤ 1)
  have terminalPaid := terminalNorm.trans
    (Arithmetic.mul_le_mul_of_nonneg_left_direct terminalCoordinate.le factor)
  have partialNorm := later_norm_le positive coefficientOriginal refinements expression original
    floor secantBound valueBound bounds ordered
  have nonnegative := Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 4)
    (Word.Quadratic.movement_nonnegative positive.2 bounds.1 bounds.2.1 bounds.2.2.1)
  have decay := quarterRadius_antitone nonnegative (Nat.le_add_right origin earlier)
  rewrite [originalIndex] at decay partialNorm
  have partialPaid := partialNorm.trans
    (Arithmetic.mul_le_mul_of_nonneg_left_direct (decay.trans paid.payment.le) factor)
  have actual := continued_difference_le positive previousPaid.bank (previousPaid.bank.advance previousLater)
    (readings earlier) (readings later) (locations earlier).index (locations later).index time
  exact actual.trans ((Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Arithmetic.add_le_add_direct terminalPaid partialPaid) (by decide : (0 : Rational) ≤ 2)).trans_eq (by ring1))

/-- A true reflected-time location and the same original paid request control terminal-normalized reversal.

Each stage uses its own saved terminal inverse and original bounded
occurrence at `center - backwardTime`. Both endpoint and partial errors
are paid, including at zero-width or boundary occurrences.
-/
theorem paid_reflected_between (positive : form.Positive)
    (coefficientOriginal : coefficient = fun time => Conformal.Square.Gram.angular form scale (map.eval ⟨time, 0⟩)
      ⟨(source.tangent time).re, (source.tangent time).im⟩)
    (refinements : Refinements stages readings locations)
    (expression : RationalPolynomial) (original : expression = Step.Gram.angularExpression form scale map)
    (floor secantBound valueBound : Rational) (bounds : UnitBounds scale map expression floor secantBound valueBound)
    {saved : Bank scale path source coefficient (Step.Gram.rotation form.determinant)
      (Word.Quadratic.multiply form.determinant)} {current : Nat} {target : Rational}
    (paid : Bank.Paid saved current
      (4 * Word.Quadratic.movement form.determinant floor secantBound valueBound) target)
    (originalIndex : origin = paid.index) (_originalPaid : banks 0 = paid.bank)
    (center backwardTime : Rational) (reflectedTime : center - backwardTime = time)
    {earlier later : Nat} (ordered : earlier ≤ later) :
    (reflected (readings earlier) (locations earlier).index center backwardTime -
      reflected (readings later) (locations later).index center backwardTime).norm ≤
        4 * (form.determinant + 1) * target := by
  have terminalBound := terminal_later_norm_le positive coefficientOriginal stages expression original
    floor secantBound valueBound bounds ordered
  have partialBound := later_norm_le positive coefficientOriginal refinements expression original
    floor secantBound valueBound bounds ordered
  have actual := reflected_difference_le positive (readings earlier) (readings later)
    (locations earlier).index (locations later).index center backwardTime
  rewrite [reflectedTime] at actual
  exact actual.trans ((Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Arithmetic.add_le_add_direct terminalBound partialBound) (by decide : (0 : Rational) ≤ 2)).trans
      (paid_pair_bound positive expression floor secantBound valueBound bounds paid originalIndex earlier))

end Refinements

/-- Scaling two original quadratic factors scales their product by the actual scalar product. -/
private theorem scale_product (first last : Pair Rational form.determinant) (left right : Rational) :
    Pair.scale left first * Pair.scale right last = Pair.scale (left * right) (first * last) := by
  apply Pair.ext <;> dsimp only [Pair.scale] <;> simp only [Pair.mul_re, Pair.mul_im] <;> ring1

/-- Chronological continuation has the actual combined physical density ratio.

The original preceding endpoint chain and current occurrence chain meet
at the same supplied middle time. Their retained normalizer values, not a
Gaussian multiplication convention, derive the positive-parameter action.
-/
theorem continued_normalization (positive : form.Positive)
    (previous : Bank scale path source coefficient (Step.Gram.rotation form.determinant)
      (Word.Quadratic.multiply form.determinant))
    (reading : Path bank) (index : Index bank) (start middle finish time : Rational)
    (previousChain : Interval.Chain start middle (previous.entries.map Entry.interval))
    (chain : Interval.Chain middle finish (bank.entries.map Entry.interval))
    (startDomain : Step.Domain scale map start) (middleDomain : Step.Domain scale map middle)
    (domain : Step.Domain scale map time)
    (previousDomains : ∀ entry ∈ previous.entries, Step.Domain scale map entry.interval.start ∧
      Step.Domain scale map entry.interval.finish)
    (domains : ∀ entry ∈ bank.entries, Step.Domain scale map entry.interval.start ∧
      Step.Domain scale map entry.interval.finish) :
    (⟨previous.cached.physicalProduct.re, previous.cached.physicalProduct.im⟩ : Pair Rational form.determinant) *
      ⟨(reading.point index time).re, (reading.point index time).im⟩ =
        Pair.scale (scale.eval (Point.environment (map.eval ⟨start, 0⟩)) /
          scale.eval (Point.environment (map.eval ⟨time, 0⟩))) (continued previous reading index time) := by
  rewrite [previous.quadratic_physicalProduct_chain positive.2 start middle previousChain
    startDomain middleDomain previousDomains,
    normalization positive reading index middle finish time chain middleDomain domain domains, scale_product]
  exact congrArg (fun ratio : Rational => Pair.scale ratio (continued previous reading index time))
    (Fraction.Compatibility.div_mul_div_telescope _ _ _ middleDomain.2.2.ne' domain.2.2.ne')

/-- The actual saved terminal physical product normalizes reversal at the original terminal density.

Both source endpoints and the genuine reflected-time domain are explicit.
The physical inverse is the inverse of the original saved product in its
own quadratic parameter; no rational-curve representation is inferred.
-/
theorem reflected_normalization (positive : form.Positive) (reading : Path bank) (index : Index bank)
    (start finish center time : Rational) (chain : Interval.Chain start finish (bank.entries.map Entry.interval))
    (startDomain : Step.Domain scale map start) (finishDomain : Step.Domain scale map finish)
    (domain : Step.Domain scale map (center - time))
    (domains : ∀ entry ∈ bank.entries, Step.Domain scale map entry.interval.start ∧
      Step.Domain scale map entry.interval.finish) :
    (⟨bank.cached.physicalProduct.re, bank.cached.physicalProduct.im⟩ : Pair Rational form.determinant).inverse *
      ⟨(reading.point index (center - time)).re, (reading.point index (center - time)).im⟩ =
        Pair.scale (scale.eval (Point.environment (map.eval ⟨finish, 0⟩)) /
          scale.eval (Point.environment (map.eval ⟨center - time, 0⟩))) (reflected reading index center time) := by
  let endpoint : Pair Rational form.determinant :=
    ⟨bank.cached.physicalProduct.re, bank.cached.physicalProduct.im⟩
  have endpointOriginal := bank.quadratic_physicalProduct_chain positive.2 start finish chain
    startDomain finishDomain domains
  have ratioNonzero : scale.eval (Point.environment (map.eval ⟨start, 0⟩)) /
      scale.eval (Point.environment (map.eval ⟨finish, 0⟩)) ≠ 0 := by
    rewrite [Fraction.Field.div_eq_mul_inv_direct]
    exact Fraction.Field.mul_ne_zero_direct startDomain.2.2.ne'
      (Fraction.Field.inv_ne_zero_direct finishDomain.2.2.ne')
  have endpointNonzero : endpoint.norm ≠ 0 := by
    change (⟨bank.cached.physicalProduct.re, bank.cached.physicalProduct.im⟩ :
      Pair Rational form.determinant).norm ≠ 0
    rewrite [endpointOriginal, Pair.norm_scale, bank.cached.quadratic_rotationProduct_norm positive.2,
      Fraction.Field.mul_one_direct]
    exact Fraction.Field.mul_ne_zero_direct ratioNonzero ratioNonzero
  have product : endpoint *
      Pair.scale (scale.eval (Point.environment (map.eval ⟨finish, 0⟩)) /
        scale.eval (Point.environment (map.eval ⟨center - time, 0⟩))) (reflected reading index center time) =
      (⟨(reading.point index (center - time)).re,
        (reading.point index (center - time)).im⟩ : Pair Rational form.determinant) := by
    change (⟨bank.cached.physicalProduct.re, bank.cached.physicalProduct.im⟩ :
      Pair Rational form.determinant) * _ = _
    rewrite [endpointOriginal, scale_product]
    change Pair.scale _ (terminal bank * reflected reading index center time) = _
    rewrite [reflected_readback positive reading index center time,
      Fraction.Compatibility.div_mul_div_telescope _ _ _ finishDomain.2.2.ne' domain.2.2.ne']
    exact (normalization positive reading index start finish (center - time) chain startDomain domain domains).symm
  change endpoint.inverse * _ = _
  rewrite [← product, ← mul_assoc, Pair.inverse_mul endpoint endpointNonzero]
  exact one_mul _

section PhysicalReflection

variable {normalizerStart normalizerStop rotationStart rotationStop : Rational}

/-- A continued physical field retains the original preparations and the genuine combined Gram action.

The supplied field uses the preceding bank's actual physical matrix on
its initial vector. The two original chronological chains derive its
combined density ratio; only existing matrix-product and point readbacks
are used, without constructing another field or quotient preparation.
-/
theorem continued_physical_point (positive : form.Positive)
    (previous : Bank scale path source coefficient (Step.Gram.rotation form.determinant)
      (Word.Quadratic.multiply form.determinant))
    (reading : Path bank) (index : Index bank)
    (normalizer : RationalCurve.Turning.Prepared (reading.entry index).values.normalizer.curve
      normalizerStart normalizerStop)
    (rotationPreparation : RationalCurve.Turning.Prepared (reading.entry index).values.rotation
      rotationStart rotationStop) (vector : Point Rational)
    (target : RationalMap.Horizontal (reading.gramPhysicalMap form index normalizer rotationPreparation
      (Point.Vector.transform (previous.gramMatrix form) vector)) 0)
    (start middle finish time : Rational)
    (previousChain : Interval.Chain start middle (previous.entries.map Entry.interval))
    (chain : Interval.Chain middle finish (bank.entries.map Entry.interval))
    (startDomain : Step.Domain scale map start) (middleDomain : Step.Domain scale map middle)
    (domain : Step.Domain scale map time)
    (previousDomains : ∀ entry ∈ previous.entries, Step.Domain scale map entry.interval.start ∧
      Step.Domain scale map entry.interval.finish)
    (domains : ∀ entry ∈ bank.entries, Step.Domain scale map entry.interval.start ∧
      Step.Domain scale map entry.interval.finish) :
    target.curve.point time =
      let value := Step.Gram.action form (continued previous reading index time)
        (scale.eval (Point.environment (map.eval ⟨start, 0⟩)) /
          scale.eval (Point.environment (map.eval ⟨time, 0⟩))) vector
      (⟨value.x, value.y⟩ : Canonical) := by
  have actual := reading.gramPhysical_point form positive index normalizer rotationPreparation
    (Point.Vector.transform (previous.gramMatrix form) vector) target time domain
  apply actual.trans
  have action : Point.Vector.transform
      (Step.Gram.vectorMatrix form ⟨(reading.point index time).re, (reading.point index time).im⟩)
        (Point.Vector.transform (previous.gramMatrix form) vector) =
      Step.Gram.action form (continued previous reading index time)
        (scale.eval (Point.environment (map.eval ⟨start, 0⟩)) /
          scale.eval (Point.environment (map.eval ⟨time, 0⟩))) vector := by
    dsimp only [Bank.gramMatrix]
    rewrite [← Point.Vector.transform_mul, ← Step.Gram.vectorMatrix_product,
      mul_comm (⟨(reading.point index time).re, (reading.point index time).im⟩ : Pair Rational form.determinant),
      continued_normalization positive previous reading index start middle finish time
        previousChain chain startDomain middleDomain domain previousDomains domains,
      Step.Gram.vectorMatrix_apply form positive, Step.Gram.action_scaled_rotation]
    rfl
  exact congrArg (fun value : Point Rational => (⟨value.x, value.y⟩ : Canonical)) action

/-- The same supplied physical field reads terminal-normalized reflection by the genuine Gram matrix action.

The retained field and both original preparations are evaluated at the
actual reflected source time. Only the saved terminal inverse matrix acts
on that value; no backward curve or Differential is manufactured.
-/
theorem reflected_physical_point (positive : form.Positive) (reading : Path bank) (index : Index bank)
    (normalizer : RationalCurve.Turning.Prepared (reading.entry index).values.normalizer.curve
      normalizerStart normalizerStop)
    (rotationPreparation : RationalCurve.Turning.Prepared (reading.entry index).values.rotation
      rotationStart rotationStop) (vector : Point Rational)
    (target : RationalMap.Horizontal (reading.gramPhysicalMap form index normalizer rotationPreparation vector) 0)
    (start finish center time : Rational) (chain : Interval.Chain start finish (bank.entries.map Entry.interval))
    (startDomain : Step.Domain scale map start) (finishDomain : Step.Domain scale map finish)
    (domain : Step.Domain scale map (center - time))
    (domains : ∀ entry ∈ bank.entries, Step.Domain scale map entry.interval.start ∧
      Step.Domain scale map entry.interval.finish) :
    Point.Vector.transform (Step.Gram.vectorMatrix form
      (⟨bank.cached.physicalProduct.re, bank.cached.physicalProduct.im⟩ : Pair Rational form.determinant).inverse)
        ⟨(target.curve.point (center - time)).re, (target.curve.point (center - time)).im⟩ =
      Step.Gram.action form (reflected reading index center time)
        (scale.eval (Point.environment (map.eval ⟨finish, 0⟩)) /
          scale.eval (Point.environment (map.eval ⟨center - time, 0⟩))) vector := by
  have actual := reading.gramPhysical_point form positive index normalizer rotationPreparation vector target
    (center - time) domain
  rewrite [actual]
  change Point.Vector.transform _ (Point.Vector.transform _ vector) = _
  rewrite [← Point.Vector.transform_mul, ← Step.Gram.vectorMatrix_product,
    reflected_normalization positive reading index start finish center time chain
      startDomain finishDomain domain domains,
    Step.Gram.vectorMatrix_apply form positive, Step.Gram.action_scaled_rotation]
  rfl

end PhysicalReflection

end Composition

section CoefficientBounds

open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data.List
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Purelib.Integration.Partition (Interval)
open Purelib.Integration.Partition.Uniform
open Purelib.Approximation.Rational
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)

variable {scale : RationalFunction 2} {map : RationalMap}
  {path : RationalMap.Horizontal map 0} {source : path.curve.Differential}
  {parameter : Rational} {coefficient : Rational → Rational}
  {normalizerFamily : Rational → RationalMap}
  {coarse fine : Bank scale path source coefficient (Step.Gram.rotation parameter)
    (Word.Quadratic.multiply parameter) normalizerFamily}

/-- Actual coefficient-expression certificates pay the same retained coarse and fine quadratic prefixes. -/
theorem rotationPrefix_refinement_of_expression_le (positive : 0 < parameter)
    (reading : Path coarse) (refined : Path fine)
    (original : fine.entries = Bank.refineEntries coarse.entries) (index : Index coarse) (width : Rational)
    (within : ∀ entry ∈ coarse.entries, entry.interval.Within 0 1)
    (widths : ∀ entry ∈ coarse.entries, entry.interval.finish - entry.interval.start ≤ width)
    (expression : RationalPolynomial)
    (floor secantBound valueBound : Rational) (bounds : UnitBounds scale map expression floor secantBound valueBound)
    (defined : ∀ point, 0 ≤ point → point ≤ 1 → expression.Defined (Gaussian.Cast.Path.ofCoordinate point))
    (readback : ∀ point, 0 ≤ point → point ≤ 1 →
      expression.eval (Gaussian.Cast.Path.ofCoordinate point) = (⟨coefficient point, 0⟩ : Canonical)) :
    ((⟨(reading.rotationPrefix index.val index.isLt.le).re,
      (reading.rotationPrefix index.val index.isLt.le).im⟩ : Pair Rational parameter) -
      ⟨(refined.rotationPrefix (leftChildIndex original index).val (leftChildIndex original index).isLt.le).re,
        (refined.rotationPrefix (leftChildIndex original index).val (leftChildIndex original index).isLt.le).im⟩).norm ≤
      (index.val : Rational) * ((index.val : Rational) *
        Word.Quadratic.refinementBound parameter width floor secantBound valueBound) := by
  rewrite [reading.quadratic_rotationPrefix_pair, rotationPrefix_children refined original index]
  have paid := Pair.Norm.Product.norm_prod_map_sub_le positive (coarse.entries.take index.val)
    (fun entry => (⟨entry.rotation.re, entry.rotation.im⟩ : Pair Rational parameter))
    (fun entry => (⟨entry.refine.1.rotation.re, entry.refine.1.rotation.im⟩ : Pair Rational parameter) *
      ⟨entry.refine.2.rotation.re, entry.refine.2.rotation.im⟩)
    (Word.Quadratic.refinementBound parameter width floor secantBound valueBound)
    (fun entry _ => entry.quadratic_rotation_norm positive)
    (fun entry _ => by
      rewrite [Pair.norm_mul, entry.refine.1.quadratic_rotation_norm positive,
        entry.refine.2.quadratic_rotation_norm positive]
      rfl)
    (fun entry member => by
      have parent := within entry (List.mem_of_mem_take member)
      have middle := parent.midpoint
      have startUpper := parent.2.1.trans parent.2.2
      have bounded := entry.quadratic_refinement_of_expression_le positive
        expression floor secantBound valueBound
        (defined _ parent.1 startUpper) (defined _ middle.1 middle.2)
        (readback _ parent.1 startUpper) (readback _ middle.1 middle.2)
        (bounds.2.2.2.2.1 _ _ middle.1 middle.2 parent.1 startUpper)
        (bounds.2.2.2.2.2 _ parent.1 startUpper) (bounds.2.2.2.2.2 _ middle.1 middle.2)
      exact bounded.trans (Word.Quadratic.refinementBound_mono positive
        (Arithmetic.sub_nonneg_direct parent.2.1) (widths entry (List.mem_of_mem_take member))
        bounds.1 bounds.2.1 bounds.2.2.1))
  exact paid.trans_eq (by rewrite [Prefix.Take.length_take_of_le index.isLt.le]; rfl)

/-- First-half expression-controlled same-time refinement changes only the original retained prefix. -/
theorem refinement_left_rotation_of_expression_le (positive : 0 < parameter)
    (reading : Path coarse) (refined : Path fine)
    (original : fine.entries = Bank.refineEntries coarse.entries) (index : Index coarse) (time width : Rational)
    (within : ∀ entry ∈ coarse.entries, entry.interval.Within 0 1)
    (widths : ∀ entry ∈ coarse.entries, entry.interval.finish - entry.interval.start ≤ width)
    (expression : RationalPolynomial)
    (floor secantBound valueBound : Rational) (bounds : UnitBounds scale map expression floor secantBound valueBound)
    (defined : ∀ point, 0 ≤ point → point ≤ 1 → expression.Defined (Gaussian.Cast.Path.ofCoordinate point))
    (readback : ∀ point, 0 ≤ point → point ≤ 1 →
      expression.eval (Gaussian.Cast.Path.ofCoordinate point) = (⟨coefficient point, 0⟩ : Canonical)) :
    (rotation reading index time - rotation refined (leftChildIndex original index) time).norm ≤
      Word.Quadratic.refinementBound parameter width floor secantBound valueBound *
        (index.val : Rational) ^ 2 := by
  have previous := rotationPrefix_refinement_of_expression_le positive reading refined original index width
    within widths expression floor secantBound valueBound bounds defined readback
  have unit : (⟨((reading.entry index).values.rotation.point time).re,
      ((reading.entry index).values.rotation.point time).im⟩ : Pair Rational parameter).norm = 1 := by
    rewrite [(reading.entry index).values.rotation_eq]
    exact Step.Gram.rotation_norm positive _ _ _
  rewrite [rotation_leftChild reading refined original index time]
  dsimp only [rotation]
  have difference (first last value : Pair Rational parameter) :
      first * value - last * value = (first - last) * value := by
    apply Pair.ext <;> simp only [Pair.sub_re, Pair.sub_im, Pair.mul_re, Pair.mul_im] <;> ring1
  rewrite [difference, Pair.norm_mul, unit, Fraction.Field.mul_one_direct]
  exact previous.trans_eq (by ring1)

/-- Genuine expression and right-half membership pay the original prefix and partial midpoint rotation. -/
theorem refinement_right_rotation_of_expression_le (positive : 0 < parameter)
    (reading : Path coarse) (refined : Path fine)
    (original : fine.entries = Bank.refineEntries coarse.entries) (index : Index coarse) (time width : Rational)
    (within : ∀ entry ∈ coarse.entries, entry.interval.Within 0 1)
    (widths : ∀ entry ∈ coarse.entries, entry.interval.finish - entry.interval.start ≤ width)
    (lower : Interval.midpoint (reading.entry index).interval ≤ time)
    (upper : time ≤ (reading.entry index).interval.finish)
    (expression : RationalPolynomial)
    (floor secantBound valueBound : Rational) (bounds : UnitBounds scale map expression floor secantBound valueBound)
    (defined : ∀ point, 0 ≤ point → point ≤ 1 → expression.Defined (Gaussian.Cast.Path.ofCoordinate point))
    (readback : ∀ point, 0 ≤ point → point ≤ 1 →
      expression.eval (Gaussian.Cast.Path.ofCoordinate point) = (⟨coefficient point, 0⟩ : Canonical)) :
    (rotation reading index time - rotation refined (rightChildIndex original index) time).norm ≤
      Word.Quadratic.refinementBound parameter width floor secantBound valueBound *
        ((index.val : Rational) + 1) ^ 2 := by
  have previous := rotationPrefix_refinement_of_expression_le positive reading refined original index width
    within widths expression floor secantBound valueBound bounds defined readback
  have last := (reading.entry index).quadratic_refinement_right_of_expression_le positive
    (within (reading.entry index) (List.getElem_mem index.isLt)) time width lower upper
    (widths (reading.entry index) (List.getElem_mem index.isLt))
    expression floor secantBound valueBound bounds defined readback
  let coarsePrevious : Pair Rational parameter :=
    ⟨(reading.rotationPrefix index.val index.isLt.le).re, (reading.rotationPrefix index.val index.isLt.le).im⟩
  let finePrevious : Pair Rational parameter :=
    ⟨(refined.rotationPrefix (leftChildIndex original index).val (leftChildIndex original index).isLt.le).re,
      (refined.rotationPrefix (leftChildIndex original index).val (leftChildIndex original index).isLt.le).im⟩
  let coarseCurrent : Pair Rational parameter :=
    ⟨((reading.entry index).values.rotation.point time).re, ((reading.entry index).values.rotation.point time).im⟩
  let fineCurrent : Pair Rational parameter :=
    (⟨(reading.entry index).refine.1.rotation.re, (reading.entry index).refine.1.rotation.im⟩ :
      Pair Rational parameter) *
      ⟨((reading.entry index).refine.2.values.rotation.point time).re,
        ((reading.entry index).refine.2.values.rotation.point time).im⟩
  have currentUnit : coarseCurrent.norm = 1 := by
    dsimp only [coarseCurrent]
    rewrite [(reading.entry index).values.rotation_eq]
    exact Step.Gram.rotation_norm positive _ _ _
  have first : ((coarsePrevious - finePrevious) * coarseCurrent).norm ≤
      Word.Quadratic.refinementBound parameter width floor secantBound valueBound *
        (index.val : Rational) ^ 2 := by
    rewrite [Pair.norm_mul, currentUnit, Fraction.Field.mul_one_direct]
    exact previous.trans_eq (by ring1)
  have second : (finePrevious * (coarseCurrent - fineCurrent)).norm ≤
      Word.Quadratic.refinementBound parameter width floor secantBound valueBound * (1 : Rational) ^ 2 := by
    rewrite [Pair.norm_mul]
    have unit : finePrevious.norm = 1 := refined.quadratic_rotationPrefix_norm positive _ _
    rewrite [unit, Fraction.Field.one_mul]
    exact last.trans_eq (by ring1)
  have weighted := Pair.norm_add_weighted positive
    (first := (coarsePrevious - finePrevious) * coarseCurrent)
    (last := finePrevious * (coarseCurrent - fineCurrent))
    (density := Word.Quadratic.refinementBound parameter width floor secantBound valueBound)
    (leftWeight := (index.val : Rational)) (rightWeight := 1)
    (Fraction.Cast.Order.natCast_le_direct (Nat.zero_le index.val)) (show (0 : Rational) ≤ 1 by decide) first second
  rewrite [rotation_rightChild reading refined original index time]
  change (coarsePrevious * coarseCurrent - finePrevious * fineCurrent).norm ≤ _
  have difference : coarsePrevious * coarseCurrent - finePrevious * fineCurrent =
      (coarsePrevious - finePrevious) * coarseCurrent + finePrevious * (coarseCurrent - fineCurrent) := by
    apply Pair.ext <;>
      simp only [Pair.sub_re, Pair.sub_im, Pair.mul_re, Pair.mul_im, Pair.add_re, Pair.add_im] <;> ring1
  rewrite [difference]
  exact weighted

/-- The original midpoint decision and actual expression certificates pay the selected same-time child. -/
theorem refinement_rotation_of_expression_le (positive : 0 < parameter)
    (reading : Path coarse) (refined : Path fine)
    (original : fine.entries = Bank.refineEntries coarse.entries) {time : Rational}
    (location : Location coarse time) (width : Rational)
    (within : ∀ entry ∈ coarse.entries, entry.interval.Within 0 1)
    (widths : ∀ entry ∈ coarse.entries, entry.interval.finish - entry.interval.start ≤ width)
    (expression : RationalPolynomial)
    (floor secantBound valueBound : Rational) (bounds : UnitBounds scale map expression floor secantBound valueBound)
    (defined : ∀ point, 0 ≤ point → point ≤ 1 → expression.Defined (Gaussian.Cast.Path.ofCoordinate point))
    (readback : ∀ point, 0 ≤ point → point ≤ 1 →
      expression.eval (Gaussian.Cast.Path.ofCoordinate point) = (⟨coefficient point, 0⟩ : Canonical)) :
    (rotation reading location.index time -
      rotation refined (refineLocation reading refined original location).index time).norm ≤
        (coarse.entries.length : Rational) * ((coarse.entries.length : Rational) *
          Word.Quadratic.refinementBound parameter width floor secantBound valueBound) := by
  have allowanceNonnegative := Word.Quadratic.refinementBound_nonnegative positive
    bounds.1 bounds.2.1 bounds.2.2.1 (width := width)
  cases comparison : Basic.instDecidableLE time (Interval.midpoint location.entry.interval) with
  | isTrue before =>
      rewrite [refineLocation_left reading refined original location before]
      have localBound := refinement_left_rotation_of_expression_le positive reading refined original
        location.index time width within widths expression floor secantBound valueBound bounds defined readback
      have counts := Arithmetic.pow_le_pow_direct
        (Fraction.Cast.Order.natCast_le_direct (Nat.zero_le location.index.val))
        (Fraction.Cast.Order.natCast_le_direct location.index.isLt.le) 2
      exact localBound.trans ((Arithmetic.mul_le_mul_of_nonneg_left_direct counts allowanceNonnegative).trans_eq
        (by ring1))
  | isFalse after =>
      rewrite [refineLocation_right reading refined original location after]
      have lower : Interval.midpoint location.entry.interval ≤ time :=
        (Basic.le_total time (Interval.midpoint location.entry.interval)).resolve_left after
      have localBound := refinement_right_rotation_of_expression_le positive reading refined original
        location.index time width within widths lower location.upper
        expression floor secantBound valueBound bounds defined readback
      have cast := Fraction.Cast.Order.natCast_le_direct (Nat.succ_le_of_lt location.index.isLt)
      change ((location.index.val + 1 : Nat) : Rational) ≤ (coarse.entries.length : Rational) at cast
      rewrite [Fraction.Cast.natCast_add_direct] at cast
      change (location.index.val : Rational) + 1 ≤ (coarse.entries.length : Rational) at cast
      have counts := Arithmetic.pow_le_pow_direct
        (Arithmetic.add_le_add_direct
          (Fraction.Cast.Order.natCast_le_direct (Nat.zero_le location.index.val)) (show (0 : Rational) ≤ 1 by decide))
        cast 2
      exact localBound.trans ((Arithmetic.mul_le_mul_of_nonneg_left_direct counts allowanceNonnegative).trans_eq
        (by ring1))

/-- Original unit inventories and genuine expression bounds pay adjacent same-time quadratic readings. -/
theorem adjacent_rotation_norm_of_expression_le (positive : 0 < parameter)
    (values : At scale path source Grid.unitInterval coefficient (Step.Gram.rotation parameter) normalizerFamily)
    (reading : Path coarse) (refined : Path fine) (depth : Nat)
    (coarseOriginal : coarse.entries =
      ((Bank.ofUnit values (Word.Quadratic.multiply parameter)).advance depth).entries)
    (fineOriginal : fine.entries = Bank.refineEntries coarse.entries) {time : Rational}
    (location : Location coarse time)
    (expression : RationalPolynomial)
    (floor secantBound valueBound : Rational) (bounds : UnitBounds scale map expression floor secantBound valueBound)
    (defined : ∀ point, 0 ≤ point → point ≤ 1 → expression.Defined (Gaussian.Cast.Path.ofCoordinate point))
    (readback : ∀ point, 0 ≤ point → point ≤ 1 →
      expression.eval (Gaussian.Cast.Path.ofCoordinate point) = (⟨coefficient point, 0⟩ : Canonical)) :
    (rotation reading location.index time -
      rotation refined (refineLocation reading refined fineOriginal location).index time).norm ≤
        quarterRadius
          (Word.Quadratic.refinementScale parameter floor secantBound valueBound) depth := by
  have within : ∀ entry ∈ coarse.entries, entry.interval.Within 0 1 :=
    coarseOriginal.symm ▸ (Bank.ofUnit values (Word.Quadratic.multiply parameter)).advance_within 0 1
      (Bank.ofUnit_within values (Word.Quadratic.multiply parameter)) depth
  have widths : ∀ entry ∈ coarse.entries,
      entry.interval.finish - entry.interval.start = (1 / 2 : Rational) ^ depth :=
    coarseOriginal.symm ▸ (Bank.ofUnit values (Word.Quadratic.multiply parameter)).advance_width
      (Bank.ofUnit_width values (Word.Quadratic.multiply parameter)) depth
  have count : coarse.entries.length = 2 ^ depth := by
    rewrite [coarseOriginal, Bank.advance_length,
      Bank.ofUnit_length values (Word.Quadratic.multiply parameter), Nat.mul_one]
    rfl
  have actual := refinement_rotation_of_expression_le positive reading refined fineOriginal location
    ((1 / 2 : Rational) ^ depth) within (fun entry member => (widths entry member).le)
    expression floor secantBound valueBound bounds defined readback
  have widthBound := dyadic_width_bounds depth
  have fourth := Word.Quadratic.refinementBound_le_fourth positive widthBound.1 widthBound.2
    bounds.1 bounds.2.1 bounds.2.2.1
  have paid := Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Arithmetic.mul_le_mul_of_nonneg_left_direct fourth
      (Fraction.Cast.Order.natCast_le_direct (Nat.zero_le coarse.entries.length)))
    (Fraction.Cast.Order.natCast_le_direct (Nat.zero_le coarse.entries.length))
  apply actual.trans (paid.trans_eq ?_)
  rewrite [count]
  exact dyadic_count_fourth _ _

/-- The positive quadratic coordinate floor pays expression-derived adjacent same-time readings. -/
theorem adjacent_rotation_of_expression_le (positive : 0 < parameter)
    (values : At scale path source Grid.unitInterval coefficient (Step.Gram.rotation parameter) normalizerFamily)
    (reading : Path coarse) (refined : Path fine) (depth : Nat)
    (coarseOriginal : coarse.entries =
      ((Bank.ofUnit values (Word.Quadratic.multiply parameter)).advance depth).entries)
    (fineOriginal : fine.entries = Bank.refineEntries coarse.entries) {time : Rational}
    (location : Location coarse time)
    (expression : RationalPolynomial)
    (floor secantBound valueBound : Rational) (bounds : UnitBounds scale map expression floor secantBound valueBound)
    (defined : ∀ point, 0 ≤ point → point ≤ 1 → expression.Defined (Gaussian.Cast.Path.ofCoordinate point))
    (readback : ∀ point, 0 ≤ point → point ≤ 1 →
      expression.eval (Gaussian.Cast.Path.ofCoordinate point) = (⟨coefficient point, 0⟩ : Canonical)) :
    Gaussian.Norm.Basic.normSq
      (coordinates refined (refineLocation reading refined fineOriginal location).index time -
        coordinates reading location.index time) ≤
      quarterRadius
        (Word.Quadratic.movement parameter floor secantBound valueBound) depth := by
  have paid := adjacent_rotation_norm_of_expression_le positive values reading refined depth coarseOriginal
    fineOriginal location expression floor secantBound valueBound bounds defined readback
  have floorBound := Pair.scaled_square_sum_le_norm
    (rotation reading location.index time -
      rotation refined (refineLocation reading refined fineOriginal location).index time)
  have reverse : min 1 parameter * Gaussian.Norm.Basic.normSq
      (coordinates refined (refineLocation reading refined fineOriginal location).index time -
        coordinates reading location.index time) =
      min 1 parameter *
        ((rotation reading location.index time -
          rotation refined (refineLocation reading refined fineOriginal location).index time).re ^ 2 +
        (rotation reading location.index time -
          rotation refined (refineLocation reading refined fineOriginal location).index time).im ^ 2) := by
    dsimp only [coordinates, Gaussian.Norm.Basic.normSq]
    simp only [Gaussian.Basic.sub_re, Gaussian.Basic.sub_im, Pair.sub_re, Pair.sub_im]
    ring1
  have bounded := (Fraction.Order.Field.le_div_iff_pos
    (Basic.lt_min (show (0 : Rational) < 1 by decide) positive)).mpr
      ((Fraction.Field.mul_comm _ _).trans_le (reverse.trans_le (floorBound.trans paid)))
  exact bounded.trans_eq (by
    rewrite [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow]
    dsimp only [Word.Quadratic.movement]
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    ring1)

namespace Refinements

variable {values : At scale path source Grid.unitInterval coefficient (Step.Gram.rotation parameter)
      normalizerFamily}
  {banks : Nat → Bank scale path source coefficient (Step.Gram.rotation parameter)
    (Word.Quadratic.multiply parameter)
      normalizerFamily} {origin : Nat} {stages : Bank.UnitStagesFrom values origin banks}
  {readings : Readings banks} {time : Rational} {locations : Locations banks time}

/-- Original expression certificates and retained midpoint locations derive adjacent same-time payments. -/
theorem adjacent_of_expression (positive : 0 < parameter)
    (refinements : Refinements stages readings locations)
    (expression : RationalPolynomial)
    (floor secantBound valueBound : Rational) (bounds : UnitBounds scale map expression floor secantBound valueBound)
    (defined : ∀ point, 0 ≤ point → point ≤ 1 → expression.Defined (Gaussian.Cast.Path.ofCoordinate point))
    (readback : ∀ point, 0 ≤ point → point ≤ 1 →
      expression.eval (Gaussian.Cast.Path.ofCoordinate point) = (⟨coefficient point, 0⟩ : Canonical))
    (depth : Nat) :
    Gaussian.Norm.Basic.normSq
      (coordinates (readings (depth + 1)) (locations (depth + 1)).index time -
        coordinates (readings depth) (locations depth).index time) ≤
      quarterRadius
        (Word.Quadratic.movement parameter floor secantBound valueBound) (origin + depth) := by
  have actual := adjacent_rotation_of_expression_le positive values (readings depth) (readings (depth + 1))
    (origin + depth) (stages depth) (stages.refine_entries depth) (locations depth)
    expression floor secantBound valueBound bounds defined readback
  rewrite [← refinements depth] at actual
  exact actual

/-- Every finite later same-time reading is paid by the retained coefficient expression and original stages. -/
theorem later_close_of_expression (positive : 0 < parameter)
    (refinements : Refinements stages readings locations)
    (expression : RationalPolynomial)
    (floor secantBound valueBound : Rational) (bounds : UnitBounds scale map expression floor secantBound valueBound)
    (defined : ∀ point, 0 ≤ point → point ≤ 1 → expression.Defined (Gaussian.Cast.Path.ofCoordinate point))
    (readback : ∀ point, 0 ≤ point → point ≤ 1 →
      expression.eval (Gaussian.Cast.Path.ofCoordinate point) = (⟨coefficient point, 0⟩ : Canonical))
    {earlier later : Nat} (ordered : earlier ≤ later) :
    Gaussian.Norm.Basic.normSq
      (coordinates (readings later) (locations later).index time -
        coordinates (readings earlier) (locations earlier).index time) ≤
      quarterRadius
        (4 * Word.Quadratic.movement parameter floor secantBound valueBound) (origin + earlier) := by
  have derived := GeometricApproximation.later_close_of_adjacent
    (fun depth => coordinates (readings depth) (locations depth).index time)
    (quarterRadius (Word.Quadratic.movement parameter floor secantBound valueBound) origin)
    (quarterRadius_nonneg
      (Word.Quadratic.movement_nonnegative positive bounds.1 bounds.2.1 bounds.2.2.1) origin)
    (fun depth => (adjacent_of_expression positive refinements expression
      floor secantBound valueBound bounds defined readback depth).trans_eq
        (quarterRadius_add _ origin depth)) ordered
  exact derived.trans_eq (by
    rewrite [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow,
      quarterRadius_eq_mul_pow, _root_.pow_add]
    exact (show ∀ movement first second : Rational,
      (4 * (movement * first)) * second = (4 * movement) * (first * second) from
        fun movement first second => by ring1) _ _ _)

/-- Expression-derived same-time coordinate coherence controls the original positive-parameter norm. -/
theorem later_norm_of_expression_le (positive : 0 < parameter)
    (refinements : Refinements stages readings locations)
    (expression : RationalPolynomial)
    (floor secantBound valueBound : Rational) (bounds : UnitBounds scale map expression floor secantBound valueBound)
    (defined : ∀ point, 0 ≤ point → point ≤ 1 → expression.Defined (Gaussian.Cast.Path.ofCoordinate point))
    (readback : ∀ point, 0 ≤ point → point ≤ 1 →
      expression.eval (Gaussian.Cast.Path.ofCoordinate point) = (⟨coefficient point, 0⟩ : Canonical))
    {earlier later : Nat} (ordered : earlier ≤ later) :
    (rotation (readings earlier) (locations earlier).index time -
      rotation (readings later) (locations later).index time).norm ≤
        (parameter + 1) * quarterRadius
          (4 * Word.Quadratic.movement parameter floor secantBound valueBound) (origin + earlier) := by
  have bounded := later_close_of_expression positive refinements expression
    floor secantBound valueBound bounds defined readback ordered
  have norm := Pair.norm_le_scaled_square_sum positive.le
    (rotation (readings earlier) (locations earlier).index time -
      rotation (readings later) (locations later).index time)
  have coordinates :
      (rotation (readings earlier) (locations earlier).index time -
        rotation (readings later) (locations later).index time).re ^ 2 +
      (rotation (readings earlier) (locations earlier).index time -
        rotation (readings later) (locations later).index time).im ^ 2 =
      Gaussian.Norm.Basic.normSq
        (Quadratic.coordinates (readings later) (locations later).index time -
          Quadratic.coordinates (readings earlier) (locations earlier).index time) := by
    dsimp only [Quadratic.coordinates, Gaussian.Norm.Basic.normSq, Canonical.normSq]
    simp only [Pair.sub_re, Pair.sub_im, Gaussian.Basic.sub_re, Gaussian.Basic.sub_im]
    ring1
  rewrite [coordinates] at norm
  exact norm.trans (Arithmetic.mul_le_mul_of_nonneg_left_direct bounded
    (Arithmetic.add_le_add_direct positive.le (by decide : (0 : Rational) ≤ 1)))

end Refinements

/-- The normalized local reading starts at its same original saved preceding rotation prefix. -/
theorem rotation_start {parameter : Rational}
    {coarse : Bank scale path source coefficient (Step.Gram.rotation parameter)
      (Word.Quadratic.multiply parameter) normalizerFamily} (reading : Path coarse) (index : Index coarse) :
    rotation reading index (reading.entry index).interval.start =
      (⟨(reading.rotationPrefix index.val index.isLt.le).re,
        (reading.rotationPrefix index.val index.isLt.le).im⟩ : Pair Rational parameter) := by
  dsimp only [rotation]
  rewrite [(reading.entry index).values.rotation_eq, Step.Gram.rotation_initial]
  change _ * (1 : Pair Rational parameter) = _
  exact mul_one _

/-- The normalized local endpoint is the same original next saved rotation prefix. -/
theorem rotation_finish {parameter : Rational}
    {coarse : Bank scale path source coefficient (Step.Gram.rotation parameter)
      (Word.Quadratic.multiply parameter) normalizerFamily} (reading : Path coarse) (index : Index coarse) :
    rotation reading index (reading.entry index).interval.finish =
      (⟨(reading.rotationPrefix (index.val + 1) index.isLt).re,
        (reading.rotationPrefix (index.val + 1) index.isLt).im⟩ : Pair Rational parameter) := by
  rewrite [reading.rotationPrefix_succ, Word.Quadratic.multiply_pair]
  rfl

/-- The original chronological first occurrence has its actual identity rotation at the retained initial time. -/
theorem initial {parameter : Rational}
    {coarse : Bank scale path source coefficient (Step.Gram.rotation parameter)
      (Word.Quadratic.multiply parameter) normalizerFamily}
    (reading : Path coarse) (nonempty : 0 < coarse.entries.length) (start finish : Rational)
    (chain : Interval.Chain start finish (coarse.entries.map Entry.interval)) :
    rotation reading ⟨0, nonempty⟩ start = 1 := by
  have first := chain.first_start (by rewrite [Map.length_map]; exact nonempty)
  rewrite [Map.getElem_map Entry.interval coarse.entries 0 nonempty _] at first
  change (reading.entry ⟨0, nonempty⟩).interval.start = start at first
  rewrite (config := {transparency := .default}) [← first, rotation_start, reading.quadratic_rotationPrefix_pair]
  rfl

/-- The same original final occurrence reads its cached complete terminal rotation at the actual endpoint. -/
theorem endpoint {parameter : Rational}
    {coarse : Bank scale path source coefficient (Step.Gram.rotation parameter)
      (Word.Quadratic.multiply parameter) normalizerFamily}
    (reading : Path coarse) (index : Index coarse) (last : index.val + 1 = coarse.entries.length)
    (start finish : Rational) (chain : Interval.Chain start finish (coarse.entries.map Entry.interval)) :
    rotation reading index finish = terminal coarse := by
  have final := chain.last_finish index.val (by rewrite [Map.length_map]; exact index.isLt)
    (by rewrite [Map.length_map]; exact last)
  rewrite [Map.getElem_map Entry.interval coarse.entries index.val index.isLt _] at final
  change (reading.entry index).interval.finish = finish at final
  rewrite [← final, rotation_finish, reading.quadratic_rotationPrefix_pair, last, List.take_length]
  exact coarse.quadratic_rotationProduct_pair.symm

end CoefficientBounds

section RotationMaps

open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Fraction.Order
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane.Metric renaming Gram → GramForm
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Plane.Point.Vector (transform)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve

variable {scale : RationalFunction 2} {map : RationalMap} {path : RationalMap.Horizontal map 0}
  {source : path.curve.Differential} {form : GramForm Rational} {coefficient : Rational → Rational}
  {bank : Bank scale path source coefficient (Step.Gram.rotation form.determinant)
    (Word.Quadratic.multiply form.determinant)} {start finish : Rational}

/-- Construct the normalized original occurrence map from its supplied local preparation and saved Pair-D prefix.

The retained prefix acts through quadratic multiplication, so this map
works for every original positive determinant parameter. The local curve,
Differential and preparation remain supplied operands; Gaussian scaling
is not substituted for the Pair-D action.
-/
@[expose] def rotationMap (reading : Path bank) (index : Index bank)
    (prepared : Turning.Prepared (reading.entry index).values.rotation start finish) (coordinate : Fin 2) :
    RationalMap :=
  frameCoordinates (RationalFunction.constant 1) (prepared.rationalMap coordinate)
    (⟨(reading.rotationPrefix index.val index.isLt.le).re,
      (reading.rotationPrefix index.val index.isLt.le).im⟩ : Pair Rational form.determinant)

/-- The original rotation-map constructor retains its complete supplied preparation and prefix-factor equation. -/
theorem rotationMap_original (reading : Path bank) (index : Index bank)
    (prepared : Turning.Prepared (reading.entry index).values.rotation start finish) (coordinate : Fin 2) :
    rotationMap reading index prepared coordinate =
      frameCoordinates (RationalFunction.constant 1) (prepared.rationalMap coordinate)
        (⟨(reading.rotationPrefix index.val index.isLt.le).re,
          (reading.rotationPrefix index.val index.isLt.le).im⟩ : Pair Rational form.determinant) := rfl

/-- The original positive-parameter local Cayley domain gives the supplied preparation's true whole-point domain. -/
theorem local_defined (positive : form.Positive) (reading : Path bank) (index : Index bank)
    (prepared : Turning.Prepared (reading.entry index).values.rotation start finish) (coordinate : Fin 2)
    (point : Point Rational) : (prepared.rationalMap coordinate).Defined point := by
  apply prepared.rationalMap_defined
  rewrite [(reading.entry index).values.rotation_eq]
  exact Step.Gram.rotation_defined positive.2 _ _ _

/-- The normalized occurrence map is defined on its same supplied original parameter-plane point. -/
theorem rotationMap_defined (positive : form.Positive) (reading : Path bank) (index : Index bank)
    (prepared : Turning.Prepared (reading.entry index).values.rotation start finish) (coordinate : Fin 2)
    (point : Point Rational) : (rotationMap reading index prepared coordinate).Defined point :=
  frameCoordinates_defined (RationalFunction.defined_constant _ _) (local_defined positive reading index prepared _ _)

/-- Actual quotient tables read the same retained prefix and local rotation at the original coordinate time. -/
theorem rotationMap_eval (positive : form.Positive) (reading : Path bank) (index : Index bank)
    (prepared : Turning.Prepared (reading.entry index).values.rotation start finish) (coordinate : Fin 2)
    (point : Point Rational) :
    (⟨((rotationMap reading index prepared coordinate).eval point).x,
      ((rotationMap reading index prepared coordinate).eval point).y⟩ : Pair Rational form.determinant) =
        rotation reading index (Point.environment point coordinate) := by
  have domain : (reading.entry index).values.rotation.denominatorAt (Point.environment point coordinate) ≠ 0 := by
    rewrite [(reading.entry index).values.rotation_eq]
    exact Step.Gram.rotation_defined positive.2 _ _ _
  rewrite [rotationMap, frameCoordinates_eval (RationalFunction.defined_constant _ _)
    (local_defined positive reading index prepared coordinate point), RationalFunction.eval_constant,
    prepared.rationalMap_eval coordinate point domain]
  change Pair.scale 1 _ = _
  apply Pair.ext <;> dsimp only [Pair.scale, rotation, Pair.mul_re, Pair.mul_im] <;> ring1

/-- The same supplied Jacobians derive the actual constant-prefix first jet without differentiating a value identity. -/
theorem rotationMap_derivative (positive : form.Positive) (reading : Path bank) (index : Index bank)
    (prepared : Turning.Prepared (reading.entry index).values.rotation start finish) (coordinate : Fin 2)
    (localExpressions : RationalMap.Expressions (prepared.rationalMap coordinate))
    (expressions : RationalMap.Expressions (rotationMap reading index prepared coordinate))
    (point velocity : Point Rational) :
    let rate := transform (Matrix.RationalFunctions.eval (Point.environment point) localExpressions.jacobian) velocity
    let actual := transform (Matrix.RationalFunctions.eval (Point.environment point) expressions.jacobian) velocity
    (⟨actual.x, actual.y⟩ : Pair Rational form.determinant) =
      (⟨(reading.rotationPrefix index.val index.isLt.le).re,
        (reading.rotationPrefix index.val index.isLt.le).im⟩ : Pair Rational form.determinant) * ⟨rate.x, rate.y⟩ := by
  have actual := frameCoordinates_derivative (RationalFunction.defined_constant _ _)
    (local_defined positive reading index prepared coordinate point) localExpressions expressions velocity
  rewrite [RationalFunction.derivative_eval_constant, RationalFunction.derivative_eval_constant,
    RationalFunction.eval_constant] at actual
  dsimp only at actual ⊢
  apply (congrArg (fun value : Point Rational => (⟨value.x, value.y⟩ : Pair Rational form.determinant)) actual).trans
  apply Pair.ext <;> dsimp only [Pair.scale, Pair.add_re, Pair.add_im, Pair.mul_re, Pair.mul_im] <;> ring1

/-- One retained original map and its complete expression cache have their exact normalized-occurrence factory index. -/
abbrev RotationCache (reading : Path bank) (index : Index bank)
    (prepared : Turning.Prepared (reading.entry index).values.rotation start finish) (coordinate : Fin 2) : Type :=
  Σ retained : {actual : RationalMap // actual = rotationMap reading index prepared coordinate},
    RationalMap.Expressions retained.val

/-- Adopt supplied map and derivative caches without constructing either value again. -/
@[expose] def rotationOfCaches (reading : Path bank) (index : Index bank)
    (prepared : Turning.Prepared (reading.entry index).values.rotation start finish) (coordinate : Fin 2)
    (actual : RationalMap) (original : actual = rotationMap reading index prepared coordinate)
    (expressions : RationalMap.Expressions actual) : RotationCache reading index prepared coordinate :=
  ⟨⟨actual, original⟩, expressions⟩

/-- Construct only the missing normalized map and its derivative cache, retaining both original values together. -/
def prepareRotation (reading : Path bank) (index : Index bank)
    (prepared : Turning.Prepared (reading.entry index).values.rotation start finish) (coordinate : Fin 2) :
    RotationCache reading index prepared coordinate :=
  let actual := rotationMap reading index prepared coordinate
  let expressions := RationalMap.Expressions.ofMap actual
  rotationOfCaches reading index prepared coordinate actual rfl expressions

/-- The cache adopter returns the supplied original map pointer. -/
theorem rotationOfCaches_map (reading : Path bank) (index : Index bank)
    (prepared : Turning.Prepared (reading.entry index).values.rotation start finish) (coordinate : Fin 2)
    (actual : RationalMap) (original : actual = rotationMap reading index prepared coordinate)
    (expressions : RationalMap.Expressions actual) :
    (rotationOfCaches reading index prepared coordinate actual original expressions).1.val = actual := rfl

/-- The cache adopter retains the complete supplied expression record with all first and second jets. -/
theorem rotationOfCaches_expressions (reading : Path bank) (index : Index bank)
    (prepared : Turning.Prepared (reading.entry index).values.rotation start finish) (coordinate : Fin 2)
    (actual : RationalMap) (original : actual = rotationMap reading index prepared coordinate)
    (expressions : RationalMap.Expressions actual) :
    HEq (rotationOfCaches reading index prepared coordinate actual original expressions).2 expressions := HEq.rfl

/-- New normalized-map preparation retains the exact original map factory equation. -/
theorem prepareRotation_original (reading : Path bank) (index : Index bank)
    (prepared : Turning.Prepared (reading.entry index).values.rotation start finish) (coordinate : Fin 2) :
    prepareRotation reading index prepared coordinate =
      let actual := rotationMap reading index prepared coordinate
      let expressions := RationalMap.Expressions.ofMap actual
      rotationOfCaches reading index prepared coordinate actual rfl expressions := by
  exact Eq.trans (show _ = _ from rfl) (Eq.refl _)

/-- Read the same supplied map pointer from its original normalized-occurrence cache. -/
@[expose] def RotationCache.rationalMap {reading : Path bank} {index : Index bank}
    {prepared : Turning.Prepared (reading.entry index).values.rotation start finish} {coordinate : Fin 2}
    (saved : RotationCache reading index prepared coordinate) : RationalMap := saved.1.val

/-- The retained map preserves the exact original normalized-occurrence factory equation. -/
theorem RotationCache.rationalMap_original {reading : Path bank} {index : Index bank}
    {prepared : Turning.Prepared (reading.entry index).values.rotation start finish} {coordinate : Fin 2}
    (saved : RotationCache reading index prepared coordinate) :
    saved.rationalMap = rotationMap reading index prepared coordinate := saved.1.property

/-- Exact original cache-index transport retains the supplied map derivative bank without recomputing partials. -/
@[expose] def RotationCache.expressions {reading : Path bank} {index : Index bank}
    {prepared : Turning.Prepared (reading.entry index).values.rotation start finish} {coordinate : Fin 2}
    (saved : RotationCache reading index prepared coordinate) :
    RationalMap.Expressions (rotationMap reading index prepared coordinate) := saved.2.cast saved.1.property

/-- The transported cache is the same complete supplied expression record. -/
theorem RotationCache.expressions_original {reading : Path bank} {index : Index bank}
    {prepared : Turning.Prepared (reading.entry index).values.rotation start finish} {coordinate : Fin 2}
    (saved : RotationCache reading index prepared coordinate) : HEq saved.expressions saved.2 :=
  saved.2.cast_original saved.1.property

/-- The supplied local map Jacobian reads its actual retained curve Differential and selected coordinate velocity. -/
theorem local_tangent (positive : form.Positive) (reading : Path bank) (index : Index bank)
    (prepared : Turning.Prepared (reading.entry index).values.rotation start finish) (coordinate : Fin 2)
    (expressions : RationalMap.Expressions (prepared.rationalMap coordinate)) (point velocity : Point Rational) :
    transform (Matrix.RationalFunctions.eval (Point.environment point) expressions.jacobian) velocity =
      (⟨Point.environment velocity coordinate *
          (prepared.differential.tangent (Point.environment point coordinate)).re,
        Point.environment velocity coordinate *
          (prepared.differential.tangent (Point.environment point coordinate)).im⟩ : Point Rational) := by
  have domain : (reading.entry index).values.rotation.denominatorAt (Point.environment point coordinate) ≠ 0 := by
    rewrite [(reading.entry index).values.rotation_eq]
    exact Step.Gram.rotation_defined positive.2 _ _ _
  have p0 := prepared.rationalMap_first coordinate expressions 0 point domain
  have p1 := prepared.rationalMap_first coordinate expressions 1 point domain
  have positions : ∀ coordinate : Fin 2, coordinate = 0 ∨ coordinate = 1 := by decide
  rcases positions coordinate with same | same <;> cases same
  all_goals
    simp only [-eq_self, -iff_self, ite_eq_left rfl, ite_eq_right (show ¬ (0 : Fin 2) = 1 by decide),
      ite_eq_right (show ¬ (1 : Fin 2) = 0 by decide)] at p0 p1
    simp only [Point.environment_zero, Point.environment_one] at p0 p1 ⊢
    have x0 := congrArg Point.x p0
    have y0 := congrArg Point.y p0
    have x1 := congrArg Point.x p1
    have y1 := congrArg Point.y p1
    rewrite [expressions.jacobian_eq]
    apply Point.ext
    · dsimp only [Matrix.RationalFunctions.eval, Matrix.map, transform]
      dsimp only at x0 x1
      rewrite [x0, x1]
      ring1
    · dsimp only [Matrix.RationalFunctions.eval, Matrix.map, transform]
      dsimp only at y0 y1
      rewrite [y0, y1]
      ring1

/-- The original saved prefix acts on the actual local position at the same original parameter-plane point. -/
theorem rotationMap_position (positive : form.Positive) (reading : Path bank) (index : Index bank)
    (prepared : Turning.Prepared (reading.entry index).values.rotation start finish) (coordinate : Fin 2)
    (point : Point Rational) :
    (⟨((rotationMap reading index prepared coordinate).eval point).x,
      ((rotationMap reading index prepared coordinate).eval point).y⟩ : Pair Rational form.determinant) =
      (⟨(reading.rotationPrefix index.val index.isLt.le).re,
        (reading.rotationPrefix index.val index.isLt.le).im⟩ : Pair Rational form.determinant) *
        ⟨((prepared.rationalMap coordinate).eval point).x, ((prepared.rationalMap coordinate).eval point).y⟩ := by
  rewrite [rotationMap, frameCoordinates_eval (RationalFunction.defined_constant _ _)
    (local_defined positive reading index prepared coordinate point), RationalFunction.eval_constant]
  change Pair.scale 1 _ = _
  apply Pair.ext <;> dsimp only [Pair.scale, Pair.mul_re, Pair.mul_im] <;> ring1

/-- A saved unit prefix preserves the full actual angular-defect norm for arbitrary point and velocity owners.

Both Jacobians are the supplied formal expression banks. The coefficient
is an arbitrary actual scalar reading, so neither coefficient variation
nor the finite Cayley defect is suppressed by this identity.
-/
theorem rotationMap_angular_norm (positive : form.Positive) (reading : Path bank) (index : Index bank)
    (prepared : Turning.Prepared (reading.entry index).values.rotation start finish) (coordinate : Fin 2)
    (localExpressions : RationalMap.Expressions (prepared.rationalMap coordinate))
    (expressions : RationalMap.Expressions (rotationMap reading index prepared coordinate))
    (point velocity : Point Rational) (omega : Rational) :
    let before := (prepared.rationalMap coordinate).eval point
    let after := (rotationMap reading index prepared coordinate).eval point
    let localRate := transform (Matrix.RationalFunctions.eval (Point.environment point) localExpressions.jacobian)
      velocity
    let actualRate := transform (Matrix.RationalFunctions.eval (Point.environment point) expressions.jacobian)
      velocity
    ((⟨actualRate.x, actualRate.y⟩ : Pair Rational form.determinant) +
      (⟨0, omega⟩ : Pair Rational form.determinant) * ⟨after.x, after.y⟩).norm =
      ((⟨localRate.x, localRate.y⟩ : Pair Rational form.determinant) +
        (⟨0, omega⟩ : Pair Rational form.determinant) * ⟨before.x, before.y⟩).norm := by
  dsimp only
  rewrite [rotationMap_derivative positive reading index prepared coordinate localExpressions expressions
      point velocity,
    rotationMap_position positive reading index prepared coordinate point]
  have factor (p q r w : Pair Rational form.determinant) : r * q + w * (r * p) = r * (q + w * p) := by
    apply Pair.ext <;> dsimp only [Pair.add_re, Pair.add_im, Pair.mul_re, Pair.mul_im] <;> ring1
  rewrite [factor, Pair.norm_mul, reading.quadratic_rotationPrefix_norm positive.2, Fraction.Field.one_mul]
  rfl

/-- Genuine original metric and density jets transport the local angular defect to the normalized physical field.

The first metric form belongs to the physical point, independently of the
bank's reference Gram. Both retain the same positive determinant parameter.
The normalizer's radial rate and the local Cayley/coefficient angular rate
remain separate, using the same supplied rational-map expression caches.
-/
theorem rotationMap_covariant_norm_le (positive : form.Positive) (reading : Path bank) (index : Index bank)
    (prepared : Turning.Prepared (reading.entry index).values.rotation start finish) (coordinate : Fin 2)
    {metric : Field} {point : Point Rational} {admitted : metric.Admitted point}
    {density normalizer : RationalFunction 2} (data : Field.Differential metric point admitted)
    (factor : Field.DeterminantFactor metric form.determinant density)
    (frame : GramForm.Frame data.form (factor.parameterMap data) (⟨1, 0⟩ : Point Rational))
    (connection : Connection data) (initial : Pair Rational form.determinant)
    (normalizerDefined : normalizer.Defined (Point.environment point))
    (localExpressions : RationalMap.Expressions (prepared.rationalMap coordinate))
    (expressions : RationalMap.Expressions (rotationMap reading index prepared coordinate))
    (coordinateExpressions : RationalMap.Expressions
      (frameCoordinates normalizer (rotationMap reading index prepared coordinate) initial))
    (fieldExpressions : RationalMap.Expressions
      (frameField metric density
        (frameCoordinates normalizer (rotationMap reading index prepared coordinate) initial)))
    (velocity : Point Rational) :
    let value := (frameField metric density
      (frameCoordinates normalizer (rotationMap reading index prepared coordinate) initial)).eval point
    let derivative := transform (Matrix.RationalFunctions.eval (Point.environment point) fieldExpressions.jacobian)
      velocity
    let scalar := normalizer.eval (Point.environment point)
    let scalarRate := (normalizer.derivative 0).eval (Point.environment point) * velocity.x +
      (normalizer.derivative 1).eval (Point.environment point) * velocity.y
    let radial := scalarRate - (data.firstVariation velocity).a / (2 * data.form.matrix.a) * scalar
    let localRate := transform (Matrix.RationalFunctions.eval (Point.environment point) localExpressions.jacobian)
      velocity
    let localPoint := (prepared.rationalMap coordinate).eval point
    let omega := frame.map.matrix.d / data.form.matrix.a * (connection.along velocity).c
    let angular := (⟨localRate.x, localRate.y⟩ : Pair Rational form.determinant) +
      (⟨0, omega⟩ : Pair Rational form.determinant) * ⟨localPoint.x, localPoint.y⟩
    data.form.matrix.a * data.form.quadrance (connection.covariantDerivative velocity value derivative) ≤
      2 * (radial ^ 2 + scalar ^ 2 * angular.norm) * initial.norm := by
  have actual := frameField_covariant_norm_le data factor frame connection normalizerDefined
    (rotationMap_defined positive reading index prepared coordinate point) expressions coordinateExpressions
    fieldExpressions velocity
  have unit := (congrArg (fun value : Pair Rational form.determinant => value.norm)
    (rotationMap_eval positive reading index prepared coordinate point)).trans
      (rotation_norm positive reading index (Point.environment point coordinate))
  dsimp only at actual ⊢
  rewrite [unit, rotationMap_angular_norm positive reading index prepared coordinate localExpressions expressions]
    at actual
  exact actual.trans_eq (by ring1)

/-- Adjacent normalized occurrences agree at their genuine chronological meeting endpoint and same saved prefix. -/
theorem continuous (reading : Path bank) (index : Nat) (bound : index + 1 < bank.entries.length)
    (initial terminal : Rational) (chain : Purelib.Integration.Partition.Interval.Chain initial terminal
      (bank.entries.map Entry.interval)) :
    rotation reading ⟨index, Nat.lt_trans (Nat.lt_succ_self index) bound⟩
      (reading.entry ⟨index, Nat.lt_trans (Nat.lt_succ_self index) bound⟩).interval.finish =
      rotation reading ⟨index + 1, bound⟩
        (reading.entry ⟨index, Nat.lt_trans (Nat.lt_succ_self index) bound⟩).interval.finish := by
  have meeting := chain.adjacent index (by rewrite [Purelib.Data.List.Map.length_map]; exact bound)
  rewrite [Purelib.Data.List.Map.getElem_map Entry.interval bank.entries index _ _,
    Purelib.Data.List.Map.getElem_map Entry.interval bank.entries (index + 1) bound _] at meeting
  change (reading.entry ⟨index, Nat.lt_trans (Nat.lt_succ_self index) bound⟩).interval.finish =
    (reading.entry ⟨index + 1, bound⟩).interval.start at meeting
  rewrite (config := {transparency := .default}) [rotation_finish, meeting, rotation_start]
  rfl

end RotationMaps

section AlongImages

open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane.Metric renaming Gram → GramForm
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Plane.Point.Vector (transform)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.RationalFunctions.Curve.RationalCurve

variable {scale : RationalFunction 2} {map : RationalMap} {path : RationalMap.Horizontal map 0}
  {source : path.curve.Differential} {form : GramForm Rational} {coefficient : Rational → Rational}
  {bank : Bank scale path source coefficient (Step.Gram.rotation form.determinant)
    (Word.Quadratic.multiply form.determinant)} {start finish : Rational}

/-- A retained normalized occurrence controls its actual inverse-frame covariant residual along the original map.

The supplied image frame and metric/density jets are contracted with the
same map Jacobian and parameter velocity. Both formal expression banks
remain operands, including the original scalar radial rate and local
angular defect; no residual or nonsingular map Jacobian is assumed.
-/
theorem RotationCache.along_covariant_norm_le (positive : form.Positive)
    (reading : Path bank) (index : Index bank)
    (prepared : Turning.Prepared (reading.entry index).values.rotation start finish) (coordinate : Fin 2)
    (saved : RotationCache reading index prepared coordinate)
    {metric : Field} {point : Point Rational} {admitted : metric.Admitted (map.eval point)}
    {density normalizer : RationalFunction 2} (data : Field.Differential metric (map.eval point) admitted)
    (factor : Field.DeterminantFactor metric form.determinant density)
    (frame : GramForm.Frame data.form (factor.parameterMap data) (⟨1, 0⟩ : Point Rational))
    (connection : Connection data) (initial : Pair Rational form.determinant)
    (mapDefined : map.Defined point) (mapExpressions : RationalMap.Expressions map)
    (normalizerDefined : normalizer.Defined (Point.environment point))
    (localExpressions : RationalMap.Expressions (prepared.rationalMap coordinate))
    (coordinateExpressions : RationalMap.Expressions
      (frameCoordinates normalizer saved.rationalMap initial))
    (fieldExpressions : RationalMap.Expressions
      (frameField (metric.compose map) (density.compose (Point.environment map))
        (frameCoordinates normalizer saved.rationalMap initial))) (velocity : Point Rational) :
    let physicalVelocity :=
      transform (Matrix.RationalFunctions.eval (Point.environment point) mapExpressions.jacobian) velocity
    let value := (frameField (metric.compose map) (density.compose (Point.environment map))
      (frameCoordinates normalizer saved.rationalMap initial)).eval point
    let derivative := transform (Matrix.RationalFunctions.eval (Point.environment point) fieldExpressions.jacobian)
      velocity
    let scalar := normalizer.eval (Point.environment point)
    let scalarRate := (normalizer.derivative 0).eval (Point.environment point) * velocity.x +
      (normalizer.derivative 1).eval (Point.environment point) * velocity.y
    let radial := scalarRate - (data.firstVariation physicalVelocity).a / (2 * data.form.matrix.a) * scalar
    let localRate := transform (Matrix.RationalFunctions.eval (Point.environment point) localExpressions.jacobian)
      velocity
    let localPoint := (prepared.rationalMap coordinate).eval point
    let omega := frame.map.matrix.d / data.form.matrix.a * (connection.along physicalVelocity).c
    let angular := (⟨localRate.x, localRate.y⟩ : Pair Rational form.determinant) +
      (⟨0, omega⟩ : Pair Rational form.determinant) * ⟨localPoint.x, localPoint.y⟩
    data.form.matrix.a * data.form.quadrance (connection.covariantDerivative physicalVelocity value derivative) ≤
      2 * (radial ^ 2 + scalar ^ 2 * angular.norm) * initial.norm := by
  rcases saved with ⟨⟨actual, original⟩, expressions⟩
  cases original
  have actual := frameField_along_covariant_norm_le data factor frame connection mapDefined mapExpressions
    normalizerDefined (rotationMap_defined positive reading index prepared coordinate point) expressions
    coordinateExpressions fieldExpressions velocity
  have unit := (congrArg (fun value : Pair Rational form.determinant => value.norm)
    (rotationMap_eval positive reading index prepared coordinate point)).trans
      (rotation_norm positive reading index (Point.environment point coordinate))
  dsimp only [RotationCache.rationalMap] at actual ⊢
  rewrite [unit, rotationMap_angular_norm positive reading index prepared coordinate localExpressions expressions]
    at actual
  exact actual.trans_eq (by ring1)

/-- Original coefficient certificates pay the actual image-frame angular defect of a retained occurrence.

The coefficient is identified with the original connection contracted
with the supplied map Jacobian, rather than with a prescribed residual.
The same local Differential, normalized prefix map and physical formal
expression caches yield a squared-width angular payment. The scalar
normalization's genuine radial first-jet error remains separate.
-/
theorem RotationCache.along_covariant_of_expression_le (positive : form.Positive)
    (reading : Path bank) (index : Index bank)
    (prepared : Turning.Prepared (reading.entry index).values.rotation
      (reading.entry index).interval.start (reading.entry index).interval.finish)
    (preparedOriginal : prepared.differential = (reading.entry index).values.rotationDifferential)
    (saved : RotationCache reading index prepared 0) (time : Rational)
    {metric : Field} {admitted : metric.Admitted (map.eval (⟨time, 0⟩ : Point Rational))}
    {density normalizer : RationalFunction 2}
    (data : Field.Differential metric (map.eval (⟨time, 0⟩ : Point Rational)) admitted)
    (factor : Field.DeterminantFactor metric form.determinant density)
    (frame : GramForm.Frame data.form (factor.parameterMap data) (⟨1, 0⟩ : Point Rational))
    (connection : Connection data) (initial : Pair Rational form.determinant)
    (mapDefined : map.Defined (⟨time, 0⟩ : Point Rational)) (mapExpressions : RationalMap.Expressions map)
    (normalizerDefined : normalizer.Defined (Point.environment (⟨time, 0⟩ : Point Rational)))
    (localExpressions : RationalMap.Expressions (prepared.rationalMap 0))
    (coordinateExpressions : RationalMap.Expressions (frameCoordinates normalizer saved.rationalMap initial))
    (fieldExpressions : RationalMap.Expressions
      (frameField (metric.compose map) (density.compose (Point.environment map))
        (frameCoordinates normalizer saved.rationalMap initial)))
    (coefficientOriginal : coefficient time = frame.map.matrix.d / data.form.matrix.a *
      (connection.along (transform (Matrix.RationalFunctions.eval
        (Point.environment (⟨time, 0⟩ : Point Rational)) mapExpressions.jacobian) (⟨1, 0⟩ : Point Rational))).c)
    (circle : (Circle.quadratic form.determinant).Differential) (expression : RationalPolynomial)
    (floor secantBound valueBound : Rational) (secantNonnegative : 0 ≤ secantBound)
    (valueNonnegative : 0 ≤ valueBound)
    (lower : (reading.entry index).interval.start ≤ time) (upper : time ≤ (reading.entry index).interval.finish)
    (widthLe : (reading.entry index).interval.finish - (reading.entry index).interval.start ≤ 1)
    (startDefined : expression.Defined (Gaussian.Cast.Path.ofCoordinate (reading.entry index).interval.start))
    (timeDefined : expression.Defined (Gaussian.Cast.Path.ofCoordinate time))
    (startOriginal : expression.eval (Gaussian.Cast.Path.ofCoordinate (reading.entry index).interval.start) =
      (⟨coefficient (reading.entry index).interval.start, 0⟩ : Canonical))
    (timeOriginal : expression.eval (Gaussian.Cast.Path.ofCoordinate time) = (⟨coefficient time, 0⟩ : Canonical))
    (secant : expression.SecantBounds (Gaussian.Cast.Path.ofCoordinate time)
      (Gaussian.Cast.Path.ofCoordinate (reading.entry index).interval.start) floor secantBound)
    (value : expression.ValueBounds (Gaussian.Cast.Path.ofCoordinate (reading.entry index).interval.start)
      floor valueBound) :
    let point : Point Rational := ⟨time, 0⟩
    let physicalVelocity :=
      transform (Matrix.RationalFunctions.eval (Point.environment point) mapExpressions.jacobian)
        (⟨1, 0⟩ : Point Rational)
    let position := (frameField (metric.compose map) (density.compose (Point.environment map))
      (frameCoordinates normalizer saved.rationalMap initial)).eval point
    let derivative := transform (Matrix.RationalFunctions.eval (Point.environment point) fieldExpressions.jacobian)
      (⟨1, 0⟩ : Point Rational)
    let scalar := normalizer.eval (Point.environment point)
    let radial := (normalizer.derivative 0).eval (Point.environment point) -
      (data.firstVariation physicalVelocity).a / (2 * data.form.matrix.a) * scalar
    data.form.matrix.a * data.form.quadrance (connection.covariantDerivative physicalVelocity position derivative) ≤
      2 * (radial ^ 2 + scalar ^ 2 * Word.Quadratic.angularScale form.determinant floor secantBound valueBound *
        ((reading.entry index).interval.finish - (reading.entry index).interval.start) ^ 2) * initial.norm := by
  have actual := saved.along_covariant_norm_le positive reading index prepared 0 data factor frame connection initial
    mapDefined mapExpressions normalizerDefined localExpressions coordinateExpressions fieldExpressions
    (⟨1, 0⟩ : Point Rational)
  have localRate := local_tangent positive reading index prepared 0 localExpressions
    (⟨time, 0⟩ : Point Rational) (⟨1, 0⟩ : Point Rational)
  simp only [Point.environment_zero, Fraction.Field.one_mul] at localRate
  have retained := congrArg (fun differential =>
    (⟨(differential.tangent time).re, (differential.tangent time).im⟩ : Point Rational)) preparedOriginal
  have domain : (reading.entry index).values.rotation.denominatorAt time ≠ 0 := by
    rewrite [(reading.entry index).values.rotation_eq]
    exact Step.Gram.rotation_defined positive.2 _ _ _
  have position := prepared.rationalMap_eval 0 (⟨time, 0⟩ : Point Rational) domain
  dsimp only at actual ⊢
  rewrite [localRate.trans retained, position, ← coefficientOriginal,
    Fraction.Field.mul_one_direct, Fraction.Field.mul_zero_direct, _root_.add_zero] at actual
  have angular := (reading.entry index).quadratic_angular_defect_unit_le positive.2 circle expression
    floor secantBound valueBound secantNonnegative valueNonnegative time lower upper widthLe startDefined
    timeDefined startOriginal timeOriginal secant value
  have weighted := Arithmetic.mul_le_mul_of_nonneg_left_direct angular
    (Arithmetic.sq_nonneg_direct (normalizer.eval (Point.environment (⟨time, 0⟩ : Point Rational))))
  have added := Arithmetic.add_le_add_direct (Basic.le_refl
    (((normalizer.derivative 0).eval (Point.environment (⟨time, 0⟩ : Point Rational)) -
      (data.firstVariation (transform (Matrix.RationalFunctions.eval
        (Point.environment (⟨time, 0⟩ : Point Rational)) mapExpressions.jacobian)
          (⟨1, 0⟩ : Point Rational))).a / (2 * data.form.matrix.a) *
            normalizer.eval (Point.environment (⟨time, 0⟩ : Point Rational))) ^ 2)) weighted
  have twice := Arithmetic.mul_le_mul_of_nonneg_left_direct added (by decide : (0 : Rational) ≤ 2)
  exact actual.trans ((Arithmetic.mul_le_mul_of_nonneg_right_direct twice
    (Pair.norm_nonneg positive.2.le initial)).trans_eq (by ring1))

end AlongImages

section SourceDefects

open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane.Metric renaming Gram → GramForm
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Plane.Point.Vector (transform)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve
open Purelib.RationalFunctions.Curve.Canonical

variable {scale : RationalFunction 2} {map : RationalMap} {path : RationalMap.Horizontal map 0}
  {source : path.curve.Differential} {form : GramForm Rational} {coefficient : Rational → Rational}
  {bank : Bank scale path source coefficient (Step.Gram.rotation form.determinant)
    (Word.Quadratic.multiply form.determinant)} {start finish : Rational}

/-- The same original angular source measures the actual normalized occurrence's squared angular defect.

Both retained source tables and the supplied map's formal Jacobian are
operands. The original local Differential and unit prefix norm derive the
identity for every signed or zero source width, without dividing by that
width or assuming a source-output, winding or curvature balance.
-/
theorem RotationCache.angular_source_defect (positive : form.Positive)
    (reading : Path bank) (index : Index bank)
    (prepared : Turning.Prepared (reading.entry index).values.rotation start finish)
    (preparedOriginal : prepared.differential = (reading.entry index).values.rotationDifferential)
    (coordinate : Fin 2) (saved : RotationCache reading index prepared coordinate)
    (localExpressions : RationalMap.Expressions (prepared.rationalMap coordinate))
    (angular : Word.Entry.AngularSource (reading.entry index)
      ⟨Step.Angular.Quadratic.expression form.determinant,
        Step.Angular.Quadratic.ofExpression form.determinant positive.2⟩)
    (circle : (Circle.quadratic form.determinant).Differential)
    (point velocity : Point Rational) (parameter omega : Rational)
    (timeOriginal : Point.environment point coordinate = (reading.entry index).interval.start +
      angular.width * parameter) (velocityOriginal : Point.environment velocity coordinate = 1) :
    let value := saved.rationalMap.eval point
    let derivative := transform (Matrix.RationalFunctions.eval (Point.environment point) saved.2.jacobian) velocity
    form.determinant * (angular.width * omega - (angular.expression.eval ⟨parameter, 0⟩).re) ^ 2 =
      angular.width ^ 2 *
        ((⟨derivative.x, derivative.y⟩ : Pair Rational form.determinant) +
          (⟨0, omega⟩ : Pair Rational form.determinant) * ⟨value.x, value.y⟩).norm := by
  rcases saved with ⟨⟨actual, original⟩, expressions⟩
  cases original
  dsimp only [RotationCache.rationalMap]
  have action := rotationMap_angular_norm positive reading index prepared coordinate localExpressions expressions
    point velocity omega
  have rate := local_tangent positive reading index prepared coordinate localExpressions point velocity
  rewrite [velocityOriginal, Fraction.Field.one_mul, Fraction.Field.one_mul] at rate
  have retained := congrArg (fun differential =>
    (⟨(differential.tangent (Point.environment point coordinate)).re,
      (differential.tangent (Point.environment point coordinate)).im⟩ : Point Rational)) preparedOriginal
  have domain : (reading.entry index).values.rotation.denominatorAt (Point.environment point coordinate) ≠ 0 := by
    rewrite [(reading.entry index).values.rotation_eq]
    exact Step.Gram.rotation_defined positive.2 _ _ _
  have position := prepared.rationalMap_eval coordinate point domain
  dsimp only at action
  rewrite [rate.trans retained, position] at action
  have defect := Step.Gram.rotation_defect_norm positive.2 circle
    (coefficient (reading.entry index).interval.start) (reading.entry index).interval.start
    ((reading.entry index).values.rotationDifferential.cast (reading.entry index).values.rotation_eq)
    (Point.environment point coordinate) omega
  rewrite [Differential.cast_tangent,
    ← congrArg (fun curve => curve.point (Point.environment point coordinate))
      (reading.entry index).values.rotation_eq] at defect
  have frozen : angular.frozen = coefficient (reading.entry index).interval.start :=
    angular.frozen_eq.trans (reading.entry index).values.quadratic_frozenCoefficient_eq
  have value : (angular.expression.eval ⟨parameter, 0⟩).re =
      angular.frozen * angular.width /
        (1 + form.determinant * (angular.frozen * angular.width * parameter / 2) ^ 2) := by
    rewrite [angular.expression_eq]
    exact congrArg (fun value => value.re)
      (Step.Angular.Quadratic.eval form.determinant positive.2 angular.frozen angular.width parameter)
  rewrite [action, defect, value, timeOriginal, ← frozen]
  have half : (-angular.frozen * ((reading.entry index).interval.start + angular.width * parameter -
      (reading.entry index).interval.start) / 2) ^ 2 =
      (angular.frozen * angular.width * parameter / 2) ^ 2 := by
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    ring1
  rewrite [half]
  simp only [Fraction.Field.div_eq_mul_inv_direct]
  ring1

end SourceDefects

section FramePoint

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction.Order
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Curve.RationalCurve
open Purelib.Integration.Partition (Interval)
open Entry.AngularSource

variable {scale : RationalFunction 2} {map : RationalMap} {path : RationalMap.Horizontal map 0}
  {data : path.curve.Differential} {form : Gram Rational} {coefficient : Rational → Rational}
  {bank : Bank scale path data coefficient (Step.Gram.rotation form.determinant)
    (Word.Quadratic.multiply form.determinant)} {factory : Entry.AngularSource.Factory}
  {normalizerStart normalizerStop rotationStart rotationStop : Rational}

/-- The original physical field has the actual based unit rotation times its constant initial-vector phase.

The retained physical Horizontal, source tuple and both original unit
preparations remain independent operands. True original scale domains
and the chronological chain derive the initial-to-current scalar ratio;
that ratio is positive on these domains. The constant Gram turn of the
initial vector is retained explicitly, with no chosen unit phase or
physical-versus-frozen path identification.
-/
theorem physical_frame_point (positive : form.Positive) (reading : Path bank) (index : Index bank)
    (normalizer : Turning.Prepared (reading.entry index).values.normalizer.curve normalizerStart normalizerStop)
    (localRotation : Turning.Prepared (reading.entry index).values.rotation rotationStart rotationStop)
    (vector : Point Rational)
    (target : RationalMap.Horizontal (reading.gramPhysicalMap form index normalizer localRotation vector) 0)
    (source : Entry.AngularSource (reading.entry index) factory) (unit : Traversal.Preparation source)
    (based : Traversal.Based.Preparation reading index source unit) (parameter start finish : Rational)
    (chain : Interval.Chain start finish (bank.entries.map Entry.interval))
    (startDomain : Step.Domain scale map start)
    (domain : Step.Domain scale map ((reading.entry index).interval.start + source.width * parameter))
    (domains : ∀ entry ∈ bank.entries, Step.Domain scale map entry.interval.start ∧
      Step.Domain scale map entry.interval.finish) :
    let time := (reading.entry index).interval.start + source.width * parameter
    form.turn ⟨1, 0⟩ ⟨(target.curve.point time).re, (target.curve.point time).im⟩ =
      Pair.scale (scale.eval (Point.environment (map.eval ⟨start, 0⟩)) /
        scale.eval (Point.environment (map.eval ⟨time, 0⟩)))
        ((⟨((Traversal.Based.curve based).point parameter).re,
          ((Traversal.Based.curve based).point parameter).im⟩ : Pair Rational form.determinant) *
            form.turn ⟨1, 0⟩ vector) := by
  let time := (reading.entry index).interval.start + source.width * parameter
  let ratio := scale.eval (Point.environment (map.eval ⟨start, 0⟩)) /
    scale.eval (Point.environment (map.eval ⟨time, 0⟩))
  have physical := reading.gramPhysical_point form positive index normalizer localRotation vector target time domain
  have coordinates := (congrArg (fun value : Canonical => form.turn ⟨1, 0⟩ ⟨value.re, value.im⟩) physical).trans
    (Step.Gram.vectorMatrix_coordinates form _ vector)
  have normalized := normalization positive reading index start finish time chain startDomain domain domains
  let preceding : Pair Rational form.determinant :=
    ⟨(reading.rotationPrefix index.val index.isLt.le).re, (reading.rotationPrefix index.val index.isLt.le).im⟩
  have localPoint :
      (⟨((Traversal.curve source unit).point parameter).re,
        ((Traversal.curve source unit).point parameter).im⟩ : Pair Rational form.determinant) =
      ⟨((reading.entry index).values.rotation.point time).re,
        ((reading.entry index).values.rotation.point time).im⟩ :=
    congrArg (fun value : Canonical => (⟨value.re, value.im⟩ : Pair Rational form.determinant))
      (Traversal.point source unit parameter positive.2)
  have basedPoint :
      (⟨((Traversal.Based.curve based).point parameter).re,
        ((Traversal.Based.curve based).point parameter).im⟩ : Pair Rational form.determinant) =
      preceding * ⟨((Traversal.curve source unit).point parameter).re,
        ((Traversal.curve source unit).point parameter).im⟩ :=
    Traversal.Based.point (reading := reading) (index := index) (source := source) (unit := unit)
      based positive.2 parameter
  have rotationOriginal : rotation (parameter := form.determinant) reading index time =
      (⟨((Traversal.Based.curve based).point parameter).re,
        ((Traversal.Based.curve based).point parameter).im⟩ : Pair Rational form.determinant) :=
    (basedPoint.trans (congrArg (fun value : Pair Rational form.determinant => preceding * value) localPoint)).symm
  have pointOriginal : (⟨(reading.point index time).re,
      (reading.point index time).im⟩ : Pair Rational form.determinant) =
        Pair.scale ratio (⟨((Traversal.Based.curve based).point parameter).re,
          ((Traversal.Based.curve based).point parameter).im⟩ : Pair Rational form.determinant) :=
    normalized.trans (congrArg (Pair.scale ratio) rotationOriginal)
  exact coordinates.trans ((congrArg (fun value => value * form.turn ⟨1, 0⟩ vector) pointOriginal).trans
    (Pair.scale_mul _ _ _))

open Purelib.Data
open Purelib.Data.Rat.Interval renaming Bounds → RationalBounds
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.Geometry.Rational.Plane
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)

/-- A supplied physical composition reads its original field at the SAME retained unit parameter. -/
private theorem physical_unit_point (reading : Path bank) (index : Index bank)
    (normalizer : Turning.Prepared (reading.entry index).values.normalizer.curve normalizerStart normalizerStop)
    (localRotation : Turning.Prepared (reading.entry index).values.rotation rotationStart rotationStop)
    (vector : Point Rational)
    (target : RationalMap.Horizontal (reading.gramPhysicalMap form index normalizer localRotation vector) 0)
    (source : Entry.AngularSource (reading.entry index) factory) (unit : Traversal.Preparation source)
    (curve : RationalCurve)
    (original : curve = target.curve.precompose (Traversal.parameter source unit)) (time : Rational) :
    curve.point time = target.curve.point ((reading.entry index).interval.start + source.width * time) := by
  have parameter := (congrArg (fun polynomial =>
    polynomial.eval (Gaussian.Cast.Path.ofCoordinate time))
      (Traversal.parameter_original source unit)).trans (source.unitParameter_eval time)
  exact (congrArg (fun actual : RationalCurve => actual.point time) original).trans
    (target.curve.point_precompose (Traversal.parameter source unit) time _ parameter)

/-- Independent physical, Gram-coordinate and based scans retain their actual constant initial-vector phase.

The supplied physical curve has its genuine retained affine composition,
while the separate coordinate edge has the actual first-axis Gram row
values. Domain and denominator evidence concerns the same original times.
Positive triangular transport derives physical-to-coordinate raw and open
cut readings; actual field geometry derives constant-phase similarity
with the based scan. Both endpoint carries and the exact raw sign jumps
remain explicit, without identifying open physical full turns or supplying
any winding, source-output or curvature equality.
-/
theorem physical_frame_readings (positive : form.Positive) (reading : Path bank) (index : Index bank)
    (normalizer : Turning.Prepared (reading.entry index).values.normalizer.curve normalizerStart normalizerStop)
    (localRotation : Turning.Prepared (reading.entry index).values.rotation rotationStart rotationStop)
    (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩)
    (target : RationalMap.Horizontal (reading.gramPhysicalMap form index normalizer localRotation vector) 0)
    (source : Entry.AngularSource (reading.entry index) factory) (unit : Traversal.Preparation source)
    (based : Traversal.Based.Preparation reading index source unit) (curve : RationalCurve)
    (original : curve = target.curve.precompose (Traversal.parameter source unit))
    (physical : Turning.Prepared curve 0 1)
    (physicalScan : Comparison physical.edge form.determinant)
    (coordinates : PolynomialEdge)
    (coordinateScan : Comparison coordinates form.determinant)
    (coordinateInterval : coordinateScan.interval = physicalScan.interval)
    (coordinateValues : ∀ time, physicalScan.interval.Contains time →
      Turn.Path.value coordinates form.determinant time =
        ⟨form.matrix.a * (Turn.Path.value physical.edge form.determinant time).re +
          form.matrix.b * (Turn.Path.value physical.edge form.determinant time).im,
          (Turn.Path.value physical.edge form.determinant time).im⟩)
    (basedScan : Comparison (Traversal.Based.prepared based).edge form.determinant)
    (start finish : Rational) (chain : Interval.Chain start finish (bank.entries.map Entry.interval))
    (startDomain : Step.Domain scale map start)
    (domains : ∀ entry ∈ bank.entries, Step.Domain scale map entry.interval.start ∧
      Step.Domain scale map entry.interval.finish)
    (curveDomains : ∀ time, physicalScan.interval.Contains time →
      Step.Domain scale map ((reading.entry index).interval.start + source.width * time))
    (defined : ∀ time, physicalScan.interval.Contains time → curve.denominatorAt time ≠ 0) :
    form.turn ⟨1, 0⟩ vector ≠ 0 ∧
    (coordinateScan.traversal.crossings = physicalScan.traversal.crossings ∧
      coordinates.doubledWinding = physical.edge.doubledWinding ∧
      coordinateScan.traversal.turn.winding - physicalScan.traversal.turn.winding =
        Turn.Direction.branchCarry physicalScan.traversal.initial.direction physicalScan.traversal.terminal.direction -
          Turn.Direction.branchCarry coordinateScan.traversal.initial.direction
            coordinateScan.traversal.terminal.direction ∧
      (physicalScan.traversal.terminal.direction = physicalScan.traversal.initial.direction →
        coordinateScan.traversal.terminal.direction = coordinateScan.traversal.initial.direction →
        coordinateScan.traversal.turn = physicalScan.traversal.turn)) ∧
    (coordinateScan.traversal.turn = basedScan.traversal.turn ∧
      coordinateScan.traversal.crossings - basedScan.traversal.crossings =
        Turn.Direction.branchCarry coordinateScan.traversal.initial.direction
          coordinateScan.traversal.terminal.direction -
          Turn.Direction.branchCarry basedScan.traversal.initial.direction basedScan.traversal.terminal.direction ∧
      coordinates.doubledWinding = (Traversal.Based.prepared based).edge.doubledWinding -
        (Sign.Jump.signJump 1 (coordinates.imagPart.eval basedScan.interval.lower *
          ((form.turn ⟨1, 0⟩ vector).im *
            (Traversal.Based.prepared based).edge.imagPart.eval basedScan.interval.lower)) : Int) +
        Sign.Jump.signJump 1 (coordinates.imagPart.eval basedScan.interval.upper *
          ((form.turn ⟨1, 0⟩ vector).im *
            (Traversal.Based.prepared based).edge.imagPart.eval basedScan.interval.upper))) := by
  have phaseNonzero := form.turn_ne_zero positive (⟨1, 0⟩ : Point Rational) vector
    (by intro zero; exact (by decide : ¬ (1 : Rational) = 0) (congrArg Point.x zero)) nonzero
  have proper : physicalScan.interval.lower < physicalScan.interval.upper :=
    (physicalScan.start_eq.trans physical.edge_start).trans_lt
      ((by decide : (0 : Rational) < 1).trans_eq (physicalScan.stop_eq.trans physical.edge_stop).symm)
  have triangular := Comparison.positive_triangular_readings physicalScan coordinateScan
    coordinateInterval proper (fun _ => form.matrix.a) (fun _ => form.matrix.b) (fun _ => 1) (fun _ => 1)
    form.matrix.a 1 (form.matrix.b ^ 2) positive.1 (by decide) (Arithmetic.sq_nonneg_direct _)
    (fun _ _ => ⟨Basic.le_refl _, Basic.le_refl _, Basic.le_refl _⟩) (fun _ _ => by decide)
    (fun time inside => (coordinateValues time inside).trans (by
      apply Pair.ext <;> dsimp only [Pair.scale] <;> ring1))
  have ext (first last : RationalBounds) (lower : first.lower = last.lower)
      (upper : first.upper = last.upper) : first = last := by
    cases first
    cases last
    cases lower
    cases upper
    rfl
  have basedInterval : basedScan.interval = physicalScan.interval := ext _ _
    ((basedScan.start_eq.trans (Traversal.Based.prepared based).edge_start).trans
      (physicalScan.start_eq.trans physical.edge_start).symm)
    ((basedScan.stop_eq.trans (Traversal.Based.prepared based).edge_stop).trans
      (physicalScan.stop_eq.trans physical.edge_stop).symm)
  let ratio (time : Rational) := scale.eval (Point.environment (map.eval ⟨start, 0⟩)) /
    scale.eval (Point.environment (map.eval ⟨(reading.entry index).interval.start + source.width * time, 0⟩))
  let clearing (time : Rational) := (curve.denominatorAt time).normSq * ratio time /
    ((Traversal.Based.curve based).denominatorAt time).normSq
  have clearingPositive (time : Rational) (inside : basedScan.interval.Contains time) : 0 < clearing time := by
    have sourceInside : physicalScan.interval.Contains time := basedInterval ▸ inside
    have denominatorPositive : 0 < ((Traversal.Based.curve based).denominatorAt time).normSq :=
      (show (0 : Rational) < 1 by decide).trans_le
        (Traversal.Based.denominator_lower based positive.2 time)
    have sourcePositive : 0 < (curve.denominatorAt time).normSq :=
      (Gaussian.Norm.Basic.normSq_pos (source := curve.denominatorAt time)
        (defined time sourceInside)).trans_eq
          (Gaussian.Norm.Basic.normSq_eq_canonical (curve.denominatorAt time))
    have ratioPositive : 0 < ratio time :=
      Field.div_pos_direct startDomain.2.2 (curveDomains time sourceInside).2.2
    have numeratorPositive : 0 < (curve.denominatorAt time).normSq * ratio time :=
      Arithmetic.mul_pos_direct sourcePositive ratioPositive
    exact Field.div_pos_direct numeratorPositive denominatorPositive
  have product (time : Rational) (inside : basedScan.interval.Contains time) :
      Turn.Path.value coordinates form.determinant time =
        Pair.scale (clearing time)
          (form.turn ⟨1, 0⟩ vector * Turn.Path.value (Traversal.Based.prepared based).edge form.determinant time) := by
    have sourceInside : physicalScan.interval.Contains time := basedInterval ▸ inside
    let phase := form.turn ⟨1, 0⟩ vector
    let rotation := (Traversal.Based.prepared based).position form.determinant time
    let first := (curve.denominatorAt time).normSq
    let last := ((Traversal.Based.curve based).denominatorAt time).normSq
    have targetPoint := physical_frame_point positive reading index normalizer localRotation vector target source unit
      based time start finish chain startDomain (curveDomains time sourceInside) domains
    have fieldPoint := physical_unit_point reading index normalizer localRotation vector target source unit curve
      original time
    have frame : form.turn ⟨1, 0⟩ ⟨(curve.point time).re, (curve.point time).im⟩ =
        Pair.scale (ratio time) (phase * rotation) :=
      (congrArg (fun point : Canonical => form.turn ⟨1, 0⟩ ⟨point.re, point.im⟩) fieldPoint).trans
        (targetPoint.trans (congrArg (Pair.scale (ratio time)) (mul_comm _ _)))
    have sourceValue := physical.value_eq form.determinant time (defined time sourceInside)
    have action : Turn.Path.value coordinates form.determinant time =
        Pair.scale first (form.turn ⟨1, 0⟩ ⟨(curve.point time).re, (curve.point time).im⟩) := by
      apply (coordinateValues time sourceInside).trans
      apply (congrArg (fun value : Pair Rational form.determinant =>
        (⟨form.matrix.a * value.re + form.matrix.b * value.im, value.im⟩ : Pair Rational form.determinant))
          sourceValue).trans
      apply Pair.ext
      all_goals
        dsimp only [Turning.Prepared.position, Pair.scale, Gram.turn, Gram.pairing,
          Point.Determinant.positionDeterminant]
        ring1
    have basedValue := (Traversal.Based.prepared based).value_eq form.determinant time
      (Traversal.Based.defined based positive.2 time)
    have lastPositive := (show (0 : Rational) < 1 by decide).trans_le
      (Traversal.Based.denominator_lower based positive.2 time)
    have cancel : clearing time * last = first * ratio time :=
      Fraction.Field.div_mul_cancel_of_ne _ _ lastPositive.ne'
    have right := (congrArg (fun value => Pair.scale (clearing time) (phase * value)) basedValue).trans
      ((congrArg (Pair.scale (clearing time)) (Pair.mul_scale last phase rotation)).trans
        ((Pair.scale_scale _ _ _).trans (congrArg (fun scalar => Pair.scale scalar (phase * rotation)) cancel)))
    exact (action.trans (congrArg (Pair.scale first) frame)).trans ((Pair.scale_scale _ _ _).trans right.symm)
  have similarity := Comparison.similarity_readings basedScan coordinateScan
    (coordinateInterval.trans basedInterval.symm)
    (basedInterval.symm ▸ proper) (form.turn ⟨1, 0⟩ vector) phaseNonzero clearing clearingPositive product
  exact ⟨phaseNonzero, triangular, similarity⟩

end FramePoint

end Purelib.Geometry.Plane.Metric.Connection.Transport.Word.Path.Quadratic

public section

namespace Purelib.Geometry.Plane.Metric.Connection.Transport.Word.Path

open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat hiding Interval
open Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Data.List
open Purelib.Integration.Partition (Interval)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.RationalFunctions.Multivariate (RationalFunction)

variable {scale : RationalFunction 2} {map : RationalMap}
  {path : RationalMap.Horizontal map 0} {source : path.curve.Differential}
  {bank : Bank scale path source}

/-- A supplied original Gaussian physical curve starts at its same saved physical prefix action. -/
theorem physicalCurve_start (reading : Path bank) (index : Index bank) (factor : Canonical)
    (target : RationalCurve) (original : target = reading.physicalCurve index factor)
    (domain : Step.Domain scale map (reading.entry index).interval.start) :
    target.point (reading.entry index).interval.start =
      factor * reading.physicalPrefix index.val index.isLt.le := by
  rewrite [original, reading.physicalCurve_point, reading.point_start index domain]
  rfl

/-- A supplied original Gaussian physical curve finishes at its same next saved physical prefix action. -/
theorem physicalCurve_finish (reading : Path bank) (index : Index bank) (factor : Canonical)
    (target : RationalCurve) (original : target = reading.physicalCurve index factor) :
    target.point (reading.entry index).interval.finish =
      factor * reading.physicalPrefix (index.val + 1) index.isLt := by
  rewrite [original, reading.physicalCurve_point, reading.point_finish]
  rfl

/-- The actual cached prefix and current partial rotation inherit their finite count-squared displacement bound.

The preceding original occurrence factors and the same retained partial
step each have a supplied pointwise increment bound. Their genuine unit
norms, the original product telescope and finite weighted sum derive the
bound on the actual path reading. No prefix, curve, derivative or scan is
constructed, and no desired whole-product estimate is an input.
-/
theorem rotation_sub_one_le {scale : RationalFunction 2} {map : RationalMap}
    {path : RationalMap.Horizontal map 0} {source : path.curve.Differential} {bank : Bank scale path source}
    (reading : Path bank) (index : Index bank) (time bound : Rational)
    (full : ∀ entry ∈ bank.entries.take index.val, (entry.rotation - 1).normSq ≤ bound)
    (partialBound : ((reading.entry index).values.rotation.point time - 1).normSq ≤ bound) :
    (reading.rotation index time - 1).normSq ≤
      ((index.val : Rational) + 1) * (((index.val : Rational) + 1) * bound) := by
  have ones : ∀ entries : List (Entry scale path source),
      (entries.map (fun _ => (1 : Canonical))).prod = 1 := by
    intro entries
    induction entries with
    | nil => rfl
    | cons entry tail induction =>
        change (1 : Canonical) * (tail.map (fun _ => (1 : Canonical))).prod = 1
        rewrite [induction, Gaussian.Basic.one_mul]
        rfl
  have prefixBound : (reading.rotationPrefix index.val index.isLt.le - 1).normSq ≤
      (index.val : Rational) * ((index.val : Rational) * bound) := by
    have actual := Norm.Product.normSq_prod_map_sub_le (bank.entries.take index.val) Entry.rotation
      (fun _ => (1 : Canonical)) bound (fun entry _ => entry.rotation_normSq)
      (fun _ _ => by decide) full
    rewrite [ones] at actual
    rewrite [reading.rotationPrefix_eq, bank.cached.rotationFactors_eq, ← Map.map_take]
    exact actual.trans_eq (by rewrite [Prefix.Take.length_take_of_le index.isLt.le]; rfl)
  let prefixValue := reading.rotationPrefix index.val index.isLt.le
  let partialValue := (reading.entry index).values.rotation.point time
  have unit : partialValue.normSq = 1 := by
    dsimp only [partialValue]
    rewrite [(reading.entry index).values.rotation_eq, Step.rotation_normSq]
    rfl
  have firstBound : ((prefixValue - 1) * partialValue).normSq ≤ bound * (index.val : Rational) ^ 2 := by
    rewrite [Canonical.normSq_mul, unit, Fraction.Field.mul_one_direct]
    exact prefixBound.trans_eq (by ring1)
  have lastBound : (partialValue - 1).normSq ≤ bound * (1 : Rational) ^ 2 :=
    partialBound.trans_eq (by ring1)
  have actual := Norm.Weighted.normSq_add_weighted
    (x := (prefixValue - 1) * partialValue) (y := partialValue - 1)
    (density := bound) (a := (index.val : Rational)) (b := (1 : Rational))
    (Fraction.Cast.Order.natCast_le_direct (Nat.zero_le _)) (by decide)
    ((Norm.Basic.normSq_eq_canonical _).trans_le firstBound)
    ((Norm.Basic.normSq_eq_canonical _).trans_le lastBound)
  have identity (first last : Canonical) : first * last - 1 = (first - 1) * last + (last - 1) := by
    apply Canonical.ext <;>
      simp only [Gaussian.Basic.sub_re, Gaussian.Basic.sub_im, Gaussian.Basic.add_re, Gaussian.Basic.add_im,
        Gaussian.Basic.mul_re, Gaussian.Basic.mul_im, Gaussian.Basic.one_re, Gaussian.Basic.one_im] <;> ring1
  rewrite [Norm.Basic.normSq_eq_canonical, ← identity] at actual
  exact actual.trans_eq (by ring1)

end Purelib.Geometry.Plane.Metric.Connection.Transport.Word.Path

end
