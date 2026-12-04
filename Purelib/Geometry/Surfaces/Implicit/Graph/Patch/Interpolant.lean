module

public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch
public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.Interpolant.SegmentZero
import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.Interpolant.SegmentZero.Monotone
import Purelib.Data.Rat.List.Maximum
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.List.OfFn.Basic
import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.FaceValueRange
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Geometry.Surfaces.Implicit.Segment
import Purelib.Tactic.Ring

/-! # Exact sampled affine zeros over the base of an original implicit graph -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph.Patch

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open List.Maximum (nonnegativeMaximum le_nonnegativeMaximum_of_mem nonnegativeMaximum_le)
open Purelib.Data.List.OfFn.Basic (mem_ofFn)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Box.Partition (SegmentSplit)
open Purelib.Geometry.Space.Box.Partition.Tetrahedra (Location CheckedFaces locate)
open Purelib.Polynomial.Multivariate (Sparse)

variable {outer chart : Box} {partition : outer.Partition} {equation : Sparse Rational 3} {normal : Fin 3}

/-- Read the original physical side of the requested sign in a checked graph. -/
@[expose] public def signedSide (patch : Patch equation chart normal) (positive : Bool) : Bool :=
  match patch.orientation with
  | .positive _ => positive
  | .negative _ => !positive

/-- The exact full-wall margin from the checked opposing face bounds. -/
public def wallMargin (patch : Patch equation chart normal) (positive : Bool) : Rational :=
  let range := if patch.signedSide positive then patch.tests.upper.range else patch.tests.lower.range
  if positive then range.lower else -range.upper

/-- The transverse base point has an original endpoint on the wall with the selected sign. -/
@[expose] public def wallPoint (patch : Patch equation chart normal) (point : Point Rational)
    (inside : patch.Contains point)
    (positive : Bool) : Fin 3 → Rational :=
  (patch.fiber point inside).point (chart.endpoint normal (patch.signedSide positive))

/-- Each selected endpoint belongs to its exact original chart face. -/
public theorem wallPoint_on_face (patch : Patch equation chart normal) (point : Point Rational)
    (inside : patch.Contains point) (positive : Bool) :
    (chart.face normal (patch.signedSide positive)).Contains (patch.wallPoint point inside positive) := by
  let side := patch.signedSide positive
  let fiber := patch.fiber point inside
  exact (chart.face_contains_iff normal side _).mpr
    ⟨fiber.point_inside (chart.endpoint_contains normal side), fiber.point_direction _⟩

/-- Each selected wall point belongs to the original checked chart. -/
public theorem wallPoint_inside (patch : Patch equation chart normal) (point : Point Rational)
    (inside : patch.Contains point) (side : Bool) : chart.Contains (patch.wallPoint point inside side) :=
  ((chart.face_contains_iff normal (patch.signedSide side) _).mp (patch.wallPoint_on_face point inside side)).1

/-- The negative wall endpoint pays the uniform margin from its original whole-face interval. -/
public theorem negativeWall_le (patch : Patch equation chart normal) (point : Point Rational)
    (inside : patch.Contains point) :
    equation.eval (patch.wallPoint point inside false) ≤ -patch.wallMargin false := by
  cases patch with
  | mk tests orientation negative positive =>
    let patch : Patch equation chart normal := ⟨tests, orientation, negative, positive⟩
    have wall := patch.wallPoint_on_face point inside false
    cases orientation with
    | positive signed =>
      exact (tests.lower.contains wall).2.trans_eq (neg_neg _).symm
    | negative signed =>
      exact (tests.upper.contains wall).2.trans_eq (neg_neg _).symm

/-- The positive wall endpoint pays the uniform margin from its original whole-face interval. -/
public theorem positiveWall_ge (patch : Patch equation chart normal) (point : Point Rational)
    (inside : patch.Contains point) :
    patch.wallMargin true ≤ equation.eval (patch.wallPoint point inside true) := by
  cases patch with
  | mk tests orientation negative positive =>
    let patch : Patch equation chart normal := ⟨tests, orientation, negative, positive⟩
    have wall := patch.wallPoint_on_face point inside true
    cases orientation with
    | positive signed => exact (tests.upper.contains wall).1
    | negative signed => exact (tests.lower.contains wall).1

/-- Both original wall margins are strictly positive. -/
public theorem wallMargin_pos (patch : Patch equation chart normal) (positive : Bool) :
    0 < patch.wallMargin positive := by
  cases patch with
  | mk tests orientation lower upper =>
    cases orientation with
    | positive signed =>
      cases positive with
      | false => exact (show (0 : Rational) = -0 by decide +kernel).trans_lt (Arithmetic.neg_lt_neg_direct lower)
      | true => exact upper
    | negative signed =>
      cases positive with
      | false => exact (show (0 : Rational) = -0 by decide +kernel).trans_lt (Arithmetic.neg_lt_neg_direct upper)
      | true => exact lower

/-- One retained allowance pays every original leaf's sampled affine interpolation error. -/
public def affineAllowance (equation : Sparse Rational 3) (partition : outer.Partition) : Rational :=
  nonnegativeMaximum (List.ofFn fun leaf : Fin partition.leaves.length =>
    FaceValueRange.remainderBound equation (partition.leaves.get leaf))

/-- A nonnegative common allowance for the original leaves pays the entire partition. -/
public theorem affineAllowance_le (equation : Sparse Rational 3) (partition : outer.Partition) {bound : Rational}
    (nonnegative : 0 ≤ bound)
    (paid : ∀ leaf : Fin partition.leaves.length,
      FaceValueRange.remainderBound equation (partition.leaves.get leaf) ≤ bound) :
    affineAllowance equation partition ≤ bound := by
  apply nonnegativeMaximum_le _ nonnegative
  intro value member
  obtain ⟨leaf, read⟩ := mem_ofFn.mp member
  exact read.symm.trans_le (paid leaf)

/-- The computed allowance bounds the actual error at any retained location. -/
public theorem affineError_le (volume : SectionVolume equation partition) {point : Fin 3 → Rational}
    (location : Location partition point) :
    Fraction.abs (volume.affineValue location - equation.eval point) ≤ affineAllowance equation partition :=
  (volume.abs_affineValue_sub_equation_le location).trans
    (le_nonnegativeMaximum_of_mem (mem_ofFn.mpr ⟨location.1, rfl⟩))

set_option genInjectivity false in
/-- A check of the actual presentation-wide remainder against the original graph walls.

A blocked side keeps its original whole-wall bound and the computed
global allowance. A passed check applies to every point of the graph base.
-/
public inductive AffineWallCheck (patch : Patch equation chart normal) (partition : outer.Partition) where
  /-- One original wall's sign margin did not pay the computed interpolation allowance. -/
  | unpaid (positive : Bool)
      (failed : ¬ affineAllowance equation partition < patch.wallMargin positive)
  /-- Both original opposing endpoints preserve their signs after interpolation. -/
  | ready (paid : ∀ positive, affineAllowance equation partition < patch.wallMargin positive)

/-- Check both opposing wall margins using the same computed original allowance. -/
public def inspectAffineWalls (patch : Patch equation chart normal) (partition : outer.Partition) :
    patch.AffineWallCheck partition :=
  let error := affineAllowance equation partition
  if negative : error < patch.wallMargin false then
    if positive : error < patch.wallMargin true then .ready (fun side => Bool.rec negative positive side)
    else .unpaid true positive
  else .unpaid false negative

/-- The original wall check succeeds when both of its margins pay the original allowance. -/
public theorem inspectAffineWalls_of_paid (patch : Patch equation chart normal) (partition : outer.Partition)
    (paid : ∀ positive, affineAllowance equation partition < patch.wallMargin positive) :
    patch.inspectAffineWalls partition = .ready paid := by
  unfold inspectAffineWalls
  dsimp only
  rw [dite_eq_left (paid false), dite_eq_left (paid true)]

/-- A paid original negative wall gives a negative sampled affine reading at any of its locations. -/
public theorem affine_negative (patch : Patch equation chart normal) (volume : SectionVolume equation partition)
    (point : Point Rational) (inside : patch.Contains point)
    (location : Location partition (patch.wallPoint point inside false))
    (paid : affineAllowance equation partition < patch.wallMargin false) : volume.affineValue location < 0 := by
  let exactValue := equation.eval (patch.wallPoint point inside false)
  let interpolated := volume.affineValue location
  have residual : interpolated - exactValue ≤ affineAllowance equation partition :=
    (Basic.le_max_left _ _).trans (affineError_le volume location)
  calc
    interpolated = (interpolated - exactValue) + exactValue := by ring1
    _ ≤ affineAllowance equation partition + -patch.wallMargin false :=
      Arithmetic.add_le_add_direct residual (patch.negativeWall_le point inside)
    _ < 0 := (Arithmetic.add_lt_add_right_direct paid (-patch.wallMargin false)).trans_eq (by ring1)

/-- A paid original positive wall gives a positive sampled affine reading at any of its locations. -/
public theorem affine_positive (patch : Patch equation chart normal) (volume : SectionVolume equation partition)
    (point : Point Rational) (inside : patch.Contains point)
    (location : Location partition (patch.wallPoint point inside true))
    (paid : affineAllowance equation partition < patch.wallMargin true) : 0 < volume.affineValue location := by
  let exactValue := equation.eval (patch.wallPoint point inside true)
  let interpolated := volume.affineValue location
  have residual := affineError_le volume location
  rw [Bounds.Abs.abs_sub_comm_direct] at residual
  have gap : exactValue - interpolated ≤ affineAllowance equation partition :=
    (Basic.le_max_left _ _).trans residual
  calc
    0 < patch.wallMargin true - affineAllowance equation partition := Arithmetic.sub_pos_direct paid
    _ ≤ exactValue - (exactValue - interpolated) :=
      Arithmetic.sub_le_sub_direct (patch.positiveWall_ge point inside) gap
    _ = interpolated := by ring1

/-- The closed interval of the original oriented wall-to-wall segment. -/
public abbrev affineClock : Purelib.Data.Rat.Interval := ⟨0, 1, by decide +kernel⟩

/-- The original signed chart fiber has its own tetrahedral segment subdivision. -/
public abbrev WallSplit (patch : Patch equation chart normal) (partition : outer.Partition)
    (point : Point Rational) (inside : patch.Contains point) :=
  SegmentSplit partition (patch.wallPoint point inside false) (patch.wallPoint point inside true) affineClock

/-- Construct the wall-to-wall walk without choosing a root of its sampled values. -/
public def wallSplit (patch : Patch equation chart normal) (partition : outer.Partition)
    (covered : chart.Refines outer) (proper : outer.Proper) (point : Point Rational) (inside : patch.Contains point) :
    patch.WallSplit partition point inside :=
  partition.splitSegment proper (patch.wallPoint point inside false) (patch.wallPoint point inside true)
    (covered.contains (patch.wallPoint_inside point inside false))
    (covered.contains (patch.wallPoint_inside point inside true))
    affineClock (by decide +kernel) ⟨Basic.le_refl _, Basic.le_refl _⟩

/-- Every admitted clock of the original signed segment stays in the chart. -/
public theorem wallSegment_inside (patch : Patch equation chart normal) (point : Point Rational)
    (inside : patch.Contains point) {clock : Rational} (bounded : affineClock.Contains clock) :
    chart.Contains (Box.segmentPoint (patch.wallPoint point inside false) (patch.wallPoint point inside true) clock) :=
  chart.segmentPoint_contains (patch.wallPoint_inside point inside false)
    (patch.wallPoint_inside point inside true) bounded.1 bounded.2

/-- An ambient coordinate transverse to the signed segment stays exactly at its original base value. -/
public theorem wallSegment_transverse (patch : Patch equation chart normal) (point : Point Rational)
    (inside : patch.Contains point) (clock : Rational) (axis : Fin 3) (transverse : axis ≠ normal) :
    Box.segmentPoint (patch.wallPoint point inside false) (patch.wallPoint point inside true) clock axis =
      (patch.fiber point inside).base axis := by
  let fiber := patch.fiber point inside
  unfold Box.segmentPoint wallPoint
  rw [fiber.point_transverse _ axis transverse, fiber.point_transverse _ axis transverse]
  ring1

/-- The entire original signed segment projects to the exact same transverse coordinates. -/
public theorem wallSegment_project (patch : Patch equation chart normal) (point : Point Rational)
    (inside : patch.Contains point) (clock : Rational) :
    patch.project (Box.segmentPoint (patch.wallPoint point inside false) (patch.wallPoint point inside true) clock) =
      point := by
  let axes := graphAxes normal
  apply Point.ext
  · exact (patch.wallSegment_transverse point inside clock axes.t (graphAxes_distinct normal).2.1).trans
      (ite_eq_left rfl)
  · exact (patch.wallSegment_transverse point inside clock axes.r (graphAxes_distinct normal).2.2).trans
      (ite_eq_right (Ne.symm (graphAxes_distinct normal).1))

set_option genInjectivity false in
/-- The sampled level-set zero at one base point of an original graph.

The signed wall-to-wall segment keeps its complete exact tetrahedral
split. The interpolant zero includes its actual original location.
-/
public structure AffineRoot (patch : Patch equation chart normal) (volume : SectionVolume equation partition)
    (point : Point Rational) (inside : patch.Contains point) (proper : outer.Proper) where
  /-- The original target partition's complete wall-to-wall split. -/
  split : SegmentSplit partition (patch.wallPoint point inside false) (patch.wallPoint point inside true)
    affineClock
  /-- The exact original affine section zero on that split. -/
  root : SectionVolume.SegmentZero volume split proper

/-- Locate the actual affine section on a graph fiber when both wall allowances are paid.

This consumes the original box partition and its checked common faces.
The bracket uses the original orientation and both exact wall points.
-/
public def affineRoot (patch : Patch equation chart normal) (volume : SectionVolume equation partition)
    (covered : chart.Refines outer) (proper : outer.Proper) (faces : CheckedFaces partition)
    (point : Point Rational) (inside : patch.Contains point)
    (paid : ∀ positive, affineAllowance equation partition < patch.wallMargin positive) :
    patch.AffineRoot volume point inside proper := by
  let before := patch.wallPoint point inside false
  let after := patch.wallPoint point inside true
  have wallInside (side : Bool) : outer.Contains (patch.wallPoint point inside side) :=
    covered.contains (patch.wallPoint_inside point inside side)
  let start := locate partition proper before (wallInside false)
  let finish := locate partition proper after (wallInside true)
  let split := patch.wallSplit partition covered proper point inside
  let first : Location partition (Box.segmentPoint before after 0) :=
    start.ofEqualCoordinates (fun axis => by
      unfold Box.segmentPoint
      ring1)
  let last : Location partition (Box.segmentPoint before after 1) :=
    finish.ofEqualCoordinates (fun axis => by
      unfold Box.segmentPoint
      ring1)
  exact ⟨split, volume.segmentZero split proper faces first last
    (patch.affine_negative volume point inside start (paid false))
    (patch.affine_positive volume point inside finish (paid true))⟩

namespace AffineRoot

variable {patch : Patch equation chart normal} {volume : SectionVolume equation partition}
  {base : Point Rational} {inside : patch.Contains base} {proper : outer.Proper}

/-- The exact ambient coordinates of the retained affine zero. -/
public abbrev point (saved : AffineRoot patch volume base inside proper) : Fin 3 → Rational :=
  Box.segmentPoint (patch.wallPoint base inside false) (patch.wallPoint base inside true) saved.root.clock

/-- The original signed segment stays inside the graph box. -/
public theorem inside_chart (saved : AffineRoot patch volume base inside proper) : chart.Contains saved.point :=
  patch.wallSegment_inside base inside saved.root.clock_in_domain

/-- A transverse ambient coordinate stays fixed along the actual signed wall-to-wall ray. -/
public theorem point_transverse (saved : AffineRoot patch volume base inside proper) (axis : Fin 3)
    (transverse : axis ≠ normal) : saved.point axis = (patch.fiber base inside).base axis :=
  patch.wallSegment_transverse base inside saved.root.clock axis transverse

/-- The original affine zero projects to exactly the supplied transverse coordinates. -/
public theorem project_point (saved : AffineRoot patch volume base inside proper) :
    patch.project saved.point = base :=
  patch.wallSegment_project base inside saved.root.clock

/-- At the retained sampled zero the original polynomial residual is bounded by its own leaf's allowance. -/
public theorem residual_le (saved : AffineRoot patch volume base inside proper) :
    Fraction.abs (equation.eval saved.point) ≤
      FaceValueRange.remainderBound equation (partition.leaves.get saved.root.location.1) := by
  have paid := volume.abs_affineValue_sub_equation_le saved.root.location
  have actual : volume.affineValue saved.root.location - equation.eval saved.point = -equation.eval saved.point :=
    (congrArg (fun value => value - equation.eval saved.point) saved.root.zero).trans (by ring1)
  exact ((Bounds.Abs.abs_neg_direct (equation.eval saved.point)).symm.trans
    (congrArg Fraction.abs actual).symm).trans_le paid

/-- Two independently sampled sections over the same original chart tag are close in the normal coordinate.

The denominator is the original signed normal secant margin. The
numerator sums the actual Taylor allowances of the two located leaves.
-/
public theorem normal_gap_le {other : outer.Partition} {next : SectionVolume equation other}
    (first : AffineRoot patch volume base inside proper) (last : AffineRoot patch next base inside proper) :
    Fraction.abs (last.point normal - first.point normal) ≤
      (FaceValueRange.remainderBound equation (partition.leaves.get first.root.location.1) +
        FaceValueRange.remainderBound equation (other.leaves.get last.root.location.1)) / patch.orientation.margin := by
  obtain ⟨slope, enclosed, exactGap⟩ := patch.tests.secants.axisFactor normal first.inside_chart last.inside_chart
    (fun axis transverse => (first.point_transverse axis transverse).trans (last.point_transverse axis transverse).symm)
  apply (Field.le_div_iff_pos patch.orientation.margin_pos).mpr
  calc
    _ ≤ Fraction.abs (last.point normal - first.point normal) * Fraction.abs slope :=
      Arithmetic.mul_le_mul_of_nonneg_left_direct (patch.orientation.margin_le_abs enclosed)
        (Arithmetic.abs_nonneg_direct _)
    _ = Fraction.abs (equation.eval last.point - equation.eval first.point) := by
      rw [exactGap, Bounds.Abs.abs_mul_direct]
    _ ≤ Fraction.abs (equation.eval first.point) + Fraction.abs (equation.eval last.point) := by
      rw [Bounds.Abs.abs_sub_comm_direct,
        show equation.eval first.point - equation.eval last.point =
          equation.eval first.point + -equation.eval last.point by ring1]
      exact (Bounds.Abs.abs_add_le_direct _ _).trans_eq
        (congrArg (fun value => Fraction.abs (equation.eval first.point) + value) (Bounds.Abs.abs_neg_direct _))
    _ ≤ _ := Arithmetic.add_le_add_direct first.residual_le last.residual_le

end AffineRoot

end Purelib.Geometry.Surfaces.Implicit.Graph.Patch
