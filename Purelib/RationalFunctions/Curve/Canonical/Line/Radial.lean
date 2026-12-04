module

public import Purelib.RationalFunctions.Curve.Canonical.Line.Segment
public import Purelib.Geometry.Rectangle.Partition.PreparedSegmentCuts
public import Purelib.Geometry.Plane.Quadrant
public import Purelib.Geometry.Projective.Homography.Parameter
import Purelib.Data.List.Membership
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Map
import Purelib.Tactic.Ring
import Purelib.Tactic.QuotientFreeOmega

/-!
# Axis cuts and radial coordinates of original affine segments

The two original coordinate-zero crossing lists supply one original finite
axis partition. Each actual retained interval chooses its closed quadrant
from its midpoint; the same computed cuts prove the signs throughout that
closed cell, including points on either coordinate axis.
-/

public section

namespace Purelib.RationalFunctions.Curve.Canonical.Line.Radial

open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List
open Purelib.Data.List.OfFn.Basic (map_ofFn ofFn_map_cast)
open Purelib.Data.List.Map (map_id)
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Projective.Homography
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Purelib.Geometry.Rectangle (AxisPartition)
open Purelib.Geometry.Rectangle.Partition
open Purelib.Geometry.Rectangle.Partition.PreparedAxisPartitions (Interval)

/-- Retain both actual coordinate-zero crossing lists of the original affine segment. -/
@[expose] def cuts (start finish : Canonical) : List Rational :=
  PreparedSegmentCuts.crossings start.re (finish.re - start.re) [0] ++
    PreparedSegmentCuts.crossings start.im (finish.im - start.im) [0]

/-- At most two original coordinate-zero crossing occurrences are requested. -/
theorem cuts_length (start finish : Canonical) : (cuts start finish).length ≤ 2 := by
  have first := PreparedSegmentCuts.crossings_length start.re (finish.re - start.re) [0]
  have second := PreparedSegmentCuts.crossings_length start.im (finish.im - start.im) [0]
  dsimp only [cuts]
  rewrite [List.length_append]
  change _ ≤ 1 at first second
  omega0

/-- Compute the original sorted axis partition containing both original coordinate-zero crossing lists. -/
@[expose] def partition (start finish : Canonical) : AxisPartition 0 1 (cuts start finish) :=
  AxisPartition.build 0 1 (by decide) (cuts start finish)

/-- Every adopted original axis partition has at most three actual closed cells. -/
theorem count_le (start finish : Canonical) (actual : AxisPartition 0 1 (cuts start finish)) : actual.count ≤ 3 :=
  actual.count_le.trans (Nat.succ_le_succ (cuts_length start finish))

/-- Read the actual bounded occurrence of the original retained radial partition cell list. -/
@[expose] def cellAt {start finish : Canonical} (actual : AxisPartition 0 1 (cuts start finish))
    (index : Fin actual.count) : Interval :=
  let original := Fin.cast actual.count_eq index
  actual.intervals[original.val]'original.isLt

/-- Each bounded cell read is an occurrence of the same original retained partition list. -/
theorem cellAt_mem {start finish : Canonical} (actual : AxisPartition 0 1 (cuts start finish))
    (index : Fin actual.count) : cellAt actual index ∈ actual.intervals :=
  List.getElem_mem (Fin.cast actual.count_eq index).isLt

/-- The bounded occurrence enumeration reads the exact original cell word, including its original order. -/
theorem cellAt_word {start finish : Canonical} (actual : AxisPartition 0 1 (cuts start finish)) :
    (List.ofFn (fun index : Fin actual.count => index)).map (cellAt actual) = actual.intervals := by
  rewrite [map_ofFn]
  exact (ofFn_map_cast actual.intervals actual.count_eq id).trans (map_id actual.intervals)

/-- Read the same original segment point as Cartesian coordinates. -/
@[expose] def coordinates (start finish : Canonical) (time : Rational) : Point Rational :=
  let original := PreparedSegmentCuts.point start finish time
  ⟨original.re, original.im⟩

/-- The Cartesian view reads the two actual original affine endpoint interpolations. -/
theorem coordinates_eq (start finish : Canonical) (time : Rational) :
    coordinates start finish time =
      ⟨start.re + time * (finish.re - start.re), start.im + time * (finish.im - start.im)⟩ := by
  rfl

/-- The original affine coordinate map starts at its same original physical source point. -/
theorem coordinates_zero (start finish : Canonical) : coordinates start finish 0 = ⟨start.re, start.im⟩ := by
  rewrite [coordinates_eq]
  apply Point.ext <;> ring1

/-- The original affine coordinate map finishes at its same original physical target point. -/
theorem coordinates_one (start finish : Canonical) : coordinates start finish 1 = ⟨finish.re, finish.im⟩ := by
  rewrite [coordinates_eq]
  apply Point.ext <;> ring1

/-- The Cartesian geometry view agrees with the same original affine segment curve's actual point. -/
theorem coordinates_point (start finish : Canonical) (time : Rational) :
    coordinates start finish time =
      ⟨((segment start finish).point time).re, ((segment start finish).point time).im⟩ := by
  rewrite [segment_point]
  rfl

/-- A retained original whole-interval scan excludes the origin on the same actual affine segment.

The supplied preparation and independently computed comparison remain
indexed by their original curve. The original constant denominator domain
transports its zero exclusion to the same Cartesian coordinate reading;
no endpoint determinant or tangent orientation is assumed.
-/
theorem coordinates_nonzero_of_comparison (start finish : Canonical) (source : RationalCurve)
    (source_eq : source = segment start finish) (prepared : RationalCurve.Turning.Prepared source 0 1)
    (parameter : Rational)
    (comparison : Path.Winding.Comparison prepared.edge parameter)
    (time : Rational) (inside : 0 ≤ time ∧ time ≤ 1) : coordinates start finish time ≠ ⟨0, 0⟩ := by
  have defined : source.denominatorAt time ≠ 0 := by
    rewrite [source_eq]
    exact segment_defined start finish time
  have originalInside : prepared.edge.start ≤ time ∧ time ≤ prepared.edge.stop := by
    rewrite [prepared.edge_start, prepared.edge_stop]
    exact inside
  have original := prepared.point_nonzero_of_comparison parameter comparison time originalInside defined
  intro zero
  rewrite [coordinates_point, ← source_eq] at zero
  apply original
  exact Gaussian.Basic.ext (congrArg Point.x zero) (congrArg Point.y zero)

/-- Choose the original closed quadrant from the actual retained cell midpoint. -/
@[expose] def quadrant (start finish : Canonical) (cell : Interval) : Quadrant :=
  (Quadrant.select (coordinates start finish ((cell.lower + cell.upper) / 2))).val

/-- The actual midpoint-selected quadrant contains every point of the same original closed partition cell.

Both sign proofs consume the corresponding original zero-crossing occurrence
in the same supplied partition. The selected quadrant and the original cell
are unchanged, including stationary coordinates and shared-axis endpoints.
-/
theorem quadrant_contains (start finish : Canonical) (actual : AxisPartition 0 1 (cuts start finish))
    {cell : Interval} (member : cell ∈ actual.intervals) (time : Rational)
    (inside : cell.lower ≤ time ∧ time ≤ cell.upper) :
    Quadrant.Contains (quadrant start finish cell) (coordinates start finish time) := by
  have firstIncluded (parameter : Rational)
      (present : parameter ∈ PreparedSegmentCuts.crossings start.re (finish.re - start.re) [0]) :
      parameter ∈ cuts start finish := Membership.mem_append.mpr (.inl present)
  have secondIncluded (parameter : Rational)
      (present : parameter ∈ PreparedSegmentCuts.crossings start.im (finish.im - start.im) [0]) :
      parameter ∈ cuts start finish := Membership.mem_append.mpr (.inr present)
  dsimp only [quadrant, Quadrant.select]
  rewrite [coordinates_eq, coordinates_eq]
  split
  · next first =>
      split
      · next second =>
          exact ⟨PreparedSegmentCuts.coordinate_nonnegative actual member _ _ firstIncluded first time inside,
            PreparedSegmentCuts.coordinate_nonnegative actual member _ _ secondIncluded second time inside⟩
      · next second =>
          have nonpositive := Arithmetic.le_of_not_gt_direct (fun positive => second positive.le)
          have bound := PreparedSegmentCuts.coordinate_nonpositive actual member _ _ secondIncluded nonpositive
            time inside
          exact ⟨Arithmetic.neg_le_neg_direct bound,
            PreparedSegmentCuts.coordinate_nonnegative actual member _ _ firstIncluded first time inside⟩
  · next first =>
      have nonpositive := Arithmetic.le_of_not_gt_direct (fun positive => first positive.le)
      have bound := PreparedSegmentCuts.coordinate_nonpositive actual member _ _ firstIncluded nonpositive time inside
      split
      · next second =>
          exact ⟨PreparedSegmentCuts.coordinate_nonnegative actual member _ _ secondIncluded second time inside,
            Arithmetic.neg_le_neg_direct bound⟩
      · next second =>
          have lastNonpositive := Arithmetic.le_of_not_gt_direct (fun positive => second positive.le)
          have lastBound := PreparedSegmentCuts.coordinate_nonpositive actual member _ _ secondIncluded
            lastNonpositive time inside
          exact ⟨Arithmetic.neg_le_neg_direct bound, Arithmetic.neg_le_neg_direct lastBound⟩

/-- The original segment has no coordinate-origin reading when its original endpoint determinant is nonzero. -/
theorem coordinates_nonzero (start finish : Canonical)
    (oriented : start.re * finish.im - start.im * finish.re ≠ 0) (time : Rational) :
    coordinates start finish time ≠ ⟨0, 0⟩ := by
  intro zero
  have first := congrArg Point.x zero
  have second := congrArg Point.y zero
  rewrite [coordinates_eq] at first second
  have determinant :
      (start.re + time * (finish.re - start.re)) * (finish.im - start.im) -
          (start.im + time * (finish.im - start.im)) * (finish.re - start.re) =
        start.re * finish.im - start.im * finish.re := by ring1
  change start.re + time * (finish.re - start.re) = 0 at first
  change start.im + time * (finish.im - start.im) = 0 at second
  rewrite [first, second, show (0 : Rational) * (finish.im - start.im) -
    0 * (finish.re - start.re) = 0 by ring1] at determinant
  exact oriented determinant.symm

/-- A nonzero original endpoint determinant excludes either coordinate being a stationary zero. -/
private theorem coordinates_active (start finish : Canonical)
    (oriented : start.re * finish.im - start.im * finish.re ≠ 0) :
    (start.re ≠ 0 ∨ finish.re - start.re ≠ 0) ∧ (start.im ≠ 0 ∨ finish.im - start.im ≠ 0) := by
  have firstActive : start.re ≠ 0 ∨ finish.re - start.re ≠ 0 := by
    by_cases zero : start.re = 0
    · right
      intro stationary
      have last : finish.re = 0 := by
        calc
          finish.re = start.re + (finish.re - start.re) := by ring1
          _ = 0 := by rewrite [stationary, zero]; ring1
      apply oriented
      rewrite [zero, last]
      ring1
    · exact Or.inl zero
  have secondActive : start.im ≠ 0 ∨ finish.im - start.im ≠ 0 := by
    by_cases zero : start.im = 0
    · right
      intro stationary
      have last : finish.im = 0 := by
        calc
          finish.im = start.im + (finish.im - start.im) := by ring1
          _ = 0 := by rewrite [stationary, zero]; ring1
      apply oriented
      rewrite [zero, last]
      ring1
    · exact Or.inl zero
  exact ⟨firstActive, secondActive⟩

/-- Both actual coordinate axes are excluded in the strict interior of the same original retained cell.

The nonzero original endpoint determinant excludes stationary zero
coordinates. Each moving coordinate's original zero crossing is a
retained cut, so neither can occur in the strict cell interior.
-/
theorem coordinates_axes_nonzero (start finish : Canonical)
    (actual : AxisPartition 0 1 (cuts start finish))
    (oriented : start.re * finish.im - start.im * finish.re ≠ 0)
    {cell : Interval} (member : cell ∈ actual.intervals) (time : Rational)
    (inside : cell.lower < time ∧ time < cell.upper) :
    (coordinates start finish time).x ≠ 0 ∧ (coordinates start finish time).y ≠ 0 := by
  have active := coordinates_active start finish oriented
  constructor
  · exact PreparedSegmentCuts.coordinate_ne_zero actual member start.re (finish.re - start.re)
      (fun _ present => Membership.mem_append.mpr (.inl present)) active.1 time inside
  · exact PreparedSegmentCuts.coordinate_ne_zero actual member start.im (finish.im - start.im)
      (fun _ present => Membership.mem_append.mpr (.inr present)) active.2 time inside

/-- Every retained zero-crossing occurrence reads zero in the same original affine coordinate. -/
private theorem zero_of_crossing (start velocity : Rational) {time : Rational}
    (member : time ∈ PreparedSegmentCuts.crossings start velocity [0]) : start + time * velocity = 0 := by
  by_cases stationary : velocity = 0
  · dsimp only [PreparedSegmentCuts.crossings] at member
    rewrite [ite_eq_left stationary] at member
    exact (List.not_mem_nil member).elim
  · dsimp only [PreparedSegmentCuts.crossings] at member
    rewrite [ite_eq_right stationary] at member
    obtain ⟨cut, present, same⟩ := Map.mem_map.mp member
    have original := Membership.mem_singleton.mp present
    cases original
    rewrite [← same]
    exact PreparedSegmentCuts.crossing_eq start velocity 0 stationary

/-- The same original partition coordinates are exactly its endpoints and the actual in-range axis zeros.

Nonzero endpoint determinant excludes identically zero coordinates.
The actual original crossing procedure and retained coordinate-cache
specification prove both directions, including duplicate or endpoint cuts.
-/
theorem coordinates_spec (start finish : Canonical) (actual : AxisPartition 0 1 (cuts start finish))
    (oriented : start.re * finish.im - start.im * finish.re ≠ 0) (time : Rational) :
    time ∈ actual.coordinates ↔ time = 0 ∨ time = 1 ∨
      (0 ≤ time ∧ time ≤ 1) ∧ ((coordinates start finish time).x = 0 ∨ (coordinates start finish time).y = 0) := by
  constructor
  · intro member
    rcases (actual.coordinates_spec time).mp member with first | last | crossing
    · exact Or.inl first
    · exact Or.inr (Or.inl last)
    · refine Or.inr (Or.inr ⟨crossing.2, ?_⟩)
      rcases Membership.mem_append.mp crossing.1 with first | last
      · exact Or.inl (zero_of_crossing start.re (finish.re - start.re) first)
      · exact Or.inr (zero_of_crossing start.im (finish.im - start.im) last)
  · intro member
    rcases member with first | last | crossing
    · exact first ▸ actual.lower_mem
    · exact last ▸ actual.upper_mem
    · apply actual.cut_mem _ crossing.1
      have active := coordinates_active start finish oriented
      rcases crossing.2 with first | last
      · exact Membership.mem_append.mpr (.inl
          (PreparedSegmentCuts.mem_crossings_of_zero start.re (finish.re - start.re) active.1 time first))
      · exact Membership.mem_append.mpr (.inr
          (PreparedSegmentCuts.mem_crossings_of_zero start.im (finish.im - start.im) active.2 time last))

/-- The original midpoint-selected quadrant is the unique closed quadrant containing an actual strict cell point. -/
theorem quadrant_eq_of_contains (start finish : Canonical)
    (actual : AxisPartition 0 1 (cuts start finish))
    (oriented : start.re * finish.im - start.im * finish.re ≠ 0)
    {cell : Interval} (member : cell ∈ actual.intervals) (time : Rational)
    (inside : cell.lower < time ∧ time < cell.upper) (target : Quadrant)
    (contains : Quadrant.Contains target (coordinates start finish time)) : quadrant start finish cell = target :=
  let nonzero := coordinates_axes_nonzero start finish actual oriented member time inside
  Quadrant.eq_of_contains _ target _
    (quadrant_contains start finish actual member time ⟨inside.1.le, inside.2.le⟩) contains nonzero.1 nonzero.2

/-- Read the same original segment point in the supplied original quadrant's unrotated coordinates. -/
@[expose] def localCoordinates (index : Quadrant) (start finish : Canonical) (time : Rational) : Point Rational :=
  Quadrant.unrotate index (coordinates start finish time)

/-- The actual local coordinates retain the original affine interpolation of the two unrotated endpoints. -/
theorem localCoordinates_eq (index : Quadrant) (start finish : Canonical) (time : Rational) :
    localCoordinates index start finish time =
      ⟨(Quadrant.unrotate index ⟨start.re, start.im⟩).x + time *
          ((Quadrant.unrotate index ⟨finish.re, finish.im⟩).x - (Quadrant.unrotate index ⟨start.re, start.im⟩).x),
        (Quadrant.unrotate index ⟨start.re, start.im⟩).y + time *
          ((Quadrant.unrotate index ⟨finish.re, finish.im⟩).y - (Quadrant.unrotate index ⟨start.re, start.im⟩).y)⟩ := by
  dsimp only [localCoordinates]
  rewrite [coordinates_eq]
  exact Quadrant.unrotate_affine index ⟨start.re, start.im⟩ ⟨finish.re, finish.im⟩ time

/-- The original quadrant coordinates remain nonzero under the same original nonzero endpoint determinant. -/
theorem localCoordinates_nonzero (index : Quadrant) (start finish : Canonical)
    (oriented : start.re * finish.im - start.im * finish.re ≠ 0) (time : Rational) :
    localCoordinates index start finish time ≠ ⟨0, 0⟩ := by
  intro zero
  have unrotated := Quadrant.unrotate_scale index (⟨0, 0⟩ : Point Rational) 0
  rewrite [Point.Vector.scale_zero, Point.Vector.scale_zero] at unrotated
  have rotated := Quadrant.rotate_unrotate index (⟨0, 0⟩ : Point Rational)
  rewrite [unrotated] at rotated
  have original := congrArg (Quadrant.rotate index) zero
  change Quadrant.rotate index (Quadrant.unrotate index (coordinates start finish time)) = _ at original
  rewrite [Quadrant.rotate_unrotate, rotated] at original
  exact coordinates_nonzero start finish oriented time original

/-- Add the two actual unrotated coordinate readings to obtain the cell's radial denominator. -/
@[expose] def radius (index : Quadrant) (start finish : Canonical) (time : Rational) : Rational :=
  (localCoordinates index start finish time).x + (localCoordinates index start finish time).y

/-- The original radial denominator is affine in the same original segment parameter. -/
theorem radius_affine (index : Quadrant) (start finish : Canonical) (time : Rational) :
    radius index start finish time = radius index start finish 0 +
      time * (radius index start finish 1 - radius index start finish 0) := by
  dsimp only [radius]
  rewrite [localCoordinates_eq, localCoordinates_eq, localCoordinates_eq]
  ring1

/-- The actual radial denominator is strictly positive throughout every retained closed quadrant cell.

Both actual local coordinates are nonnegative by the original cut certificate.
Their simultaneous vanishing would be the original segment's excluded origin,
so this includes either shared-axis endpoint without additional zero evidence.
-/
theorem radius_positive (start finish : Canonical) (actual : AxisPartition 0 1 (cuts start finish))
    (oriented : start.re * finish.im - start.im * finish.re ≠ 0)
    {cell : Interval} (member : cell ∈ actual.intervals) (time : Rational)
    (inside : cell.lower ≤ time ∧ time ≤ cell.upper) :
    0 < radius (quadrant start finish cell) start finish time := by
  have signs := quadrant_contains start finish actual member time inside
  change 0 ≤ (localCoordinates (quadrant start finish cell) start finish time).x ∧
    0 ≤ (localCoordinates (quadrant start finish cell) start finish time).y at signs
  have nonzero := localCoordinates_nonzero (quadrant start finish cell) start finish oriented time
  by_cases firstZero : (localCoordinates (quadrant start finish cell) start finish time).x = 0
  · have positive : 0 < (localCoordinates (quadrant start finish cell) start finish time).y := by
      refine ⟨signs.2, ?_⟩
      intro reverse
      have secondZero := Basic.le_antisymm _ _ reverse signs.2
      exact nonzero (Point.ext firstZero secondZero)
    exact Arithmetic.add_pos_of_nonneg_of_pos_direct signs.1 positive
  · have positive : 0 < (localCoordinates (quadrant start finish cell) start finish time).x :=
      ⟨signs.1, fun reverse => firstZero (Basic.le_antisymm _ _ reverse signs.1)⟩
    exact Arithmetic.add_pos_of_pos_of_nonneg_direct positive signs.2

/-- Retain the smaller actual endpoint denominator as the closed cell's uniform radial floor. -/
@[expose] def floor (index : Quadrant) (start finish : Canonical) (cell : Interval) : Rational :=
  min (radius index start finish cell.lower) (radius index start finish cell.upper)

/-- The actual endpoint floor is no larger than any radial denominator on the same original closed cell. -/
theorem floor_le (index : Quadrant) (start finish : Canonical) (cell : Interval) (time : Rational)
    (inside : cell.lower ≤ time ∧ time ≤ cell.upper) :
    floor index start finish cell ≤ radius index start finish time := by
  by_cases increasing : 0 ≤ radius index start finish 1 - radius index start finish 0
  · have compared := Arithmetic.add_le_add_direct (Basic.le_refl (radius index start finish 0))
      (Arithmetic.mul_le_mul_of_nonneg_right_direct inside.1 increasing)
    rewrite [← radius_affine, ← radius_affine] at compared
    have endpoint : floor index start finish cell ≤ radius index start finish cell.lower := by
      change (if radius index start finish cell.lower ≤ radius index start finish cell.upper then
        radius index start finish cell.lower else radius index start finish cell.upper) ≤ _
      split
      · exact Basic.le_refl _
      · next reverse => exact (Arithmetic.lt_of_not_ge_direct reverse).le
    exact endpoint.trans compared
  · have nonpositive := Arithmetic.le_of_not_gt_direct (fun positive => increasing positive.le)
    have compared := Arithmetic.add_le_add_direct (Basic.le_refl (radius index start finish 0))
      (Arithmetic.mul_le_mul_of_nonpositive_right inside.2 nonpositive)
    rewrite [← radius_affine, ← radius_affine] at compared
    have endpoint : floor index start finish cell ≤ radius index start finish cell.upper := by
      change (if radius index start finish cell.lower ≤ radius index start finish cell.upper then
        radius index start finish cell.lower else radius index start finish cell.upper) ≤ _
      split
      · next ordered => exact ordered
      · exact Basic.le_refl _
    exact endpoint.trans compared

/-- The retained endpoint floor is strictly positive for the original nonzero segment on its actual quadrant cell. -/
theorem floor_positive (start finish : Canonical) (actual : AxisPartition 0 1 (cuts start finish))
    (oriented : start.re * finish.im - start.im * finish.re ≠ 0)
    {cell : Interval} (member : cell ∈ actual.intervals) :
    0 < floor (quadrant start finish cell) start finish cell := by
  have lower := radius_positive start finish actual oriented member cell.lower ⟨Basic.le_refl _, cell.ordered.le⟩
  have upper := radius_positive start finish actual oriented member cell.upper ⟨cell.ordered.le, Basic.le_refl _⟩
  change 0 < if radius (quadrant start finish cell) start finish cell.lower ≤
    radius (quadrant start finish cell) start finish cell.upper then
      radius (quadrant start finish cell) start finish cell.lower else
        radius (quadrant start finish cell) start finish cell.upper
  split
  · exact lower
  · exact upper

/-- Construct the actual fractional-linear diamond-side parameter from the original unrotated segment endpoints.

The original matrix is `[[Δv,v0],[Δ(u+v),u0+v0]]`. Its two endpoint
rotations and sums are computed once; the scalar homography and its
rational expression consume these same original matrix entries.
-/
@[expose] def parameterMatrix (index : Quadrant) (start finish : Canonical) : Matrix2 Rational :=
  let first := Quadrant.unrotate index (⟨start.re, start.im⟩ : Point Rational)
  let last := Quadrant.unrotate index (⟨finish.re, finish.im⟩ : Point Rational)
  let firstRadius := first.x + first.y
  let lastRadius := last.x + last.y
  ⟨last.y - first.y, first.y, lastRadius - firstRadius, firstRadius⟩

/-- The actual homography numerator is the same original unrotated second coordinate. -/
theorem parameterMatrix_numerator (index : Quadrant) (start finish : Canonical) (time : Rational) :
    Parameter.numerator (parameterMatrix index start finish) time = (localCoordinates index start finish time).y := by
  rewrite [localCoordinates_eq]
  dsimp only [Parameter.numerator, parameterMatrix]
  ring1

/-- The actual homography denominator is the same original radial denominator. -/
theorem parameterMatrix_denominator (index : Quadrant) (start finish : Canonical) (time : Rational) :
    Parameter.denominator (parameterMatrix index start finish) time = radius index start finish time := by
  dsimp only [radius]
  rewrite [localCoordinates_eq]
  dsimp only [Parameter.denominator, parameterMatrix]
  ring1

/-- The actual side-parameter matrix retains the same original endpoint determinant. -/
theorem parameterMatrix_determinant (index : Quadrant) (start finish : Canonical) :
    (parameterMatrix index start finish).determinant = start.re * finish.im - start.im * finish.re := by
  calc
    _ = (Quadrant.unrotate index (⟨start.re, start.im⟩ : Point Rational)).x *
          (Quadrant.unrotate index (⟨finish.re, finish.im⟩ : Point Rational)).y -
        (Quadrant.unrotate index (⟨start.re, start.im⟩ : Point Rational)).y *
          (Quadrant.unrotate index (⟨finish.re, finish.im⟩ : Point Rational)).x := by
      dsimp only [parameterMatrix, Matrix2.determinant]
      ring1
    _ = _ := Quadrant.unrotate_determinant index ⟨start.re, start.im⟩ ⟨finish.re, finish.im⟩

/-- The actual side parameter remains on the original closed unit diamond side throughout its retained cell. -/
theorem parameter_between (start finish : Canonical) (actual : AxisPartition 0 1 (cuts start finish))
    (oriented : start.re * finish.im - start.im * finish.re ≠ 0)
    {cell : Interval} (member : cell ∈ actual.intervals) (time : Rational)
    (inside : cell.lower ≤ time ∧ time ≤ cell.upper) :
    0 ≤ Parameter.value (parameterMatrix (quadrant start finish cell) start finish) time ∧
      Parameter.value (parameterMatrix (quadrant start finish cell) start finish) time ≤ 1 := by
  have signs := quadrant_contains start finish actual member time inside
  change 0 ≤ (localCoordinates (quadrant start finish cell) start finish time).x ∧
    0 ≤ (localCoordinates (quadrant start finish cell) start finish time).y at signs
  have positive := radius_positive start finish actual oriented member time inside
  dsimp only [Parameter.value]
  rewrite [parameterMatrix_numerator, parameterMatrix_denominator]
  constructor
  · exact Field.div_nonneg_direct signs.2 positive.le
  · apply (Field.div_le_iff_pos positive).mpr
    have compared := Arithmetic.add_le_add_direct signs.1
      (Basic.le_refl (localCoordinates (quadrant start finish cell) start finish time).y)
    change 0 + (localCoordinates (quadrant start finish cell) start finish time).y ≤
      radius (quadrant start finish cell) start finish time at compared
    rewrite [show 0 + (localCoordinates (quadrant start finish cell) start finish time).y =
      (localCoordinates (quadrant start finish cell) start finish time).y by ring1] at compared
    exact compared.trans_eq (by ring1)

/-- Actual coordinate nonvanishing is preserved by the same original cell quadrant rotation. -/
theorem localCoordinates_nonzero_of_coordinates (index : Quadrant) (start finish : Canonical) (time : Rational)
    (nonzero : coordinates start finish time ≠ ⟨0, 0⟩) :
    localCoordinates index start finish time ≠ ⟨0, 0⟩ :=
  fun same => nonzero ((Quadrant.unrotate_eq_origin index (coordinates start finish time)).mp same)

/-- A nonzero actual point in the original closed quadrant cell has a positive radial denominator.

The original axis partition supplies its two closed-coordinate signs.
Nonvanishing concerns the same actual point, so no orientation or nonzero
endpoint determinant is required, including stationary and axis paths.
-/
theorem radius_positive_of_coordinates (start finish : Canonical)
    (actual : AxisPartition 0 1 (cuts start finish)) {cell : Interval} (member : cell ∈ actual.intervals)
    (time : Rational) (inside : cell.lower ≤ time ∧ time ≤ cell.upper)
    (nonzero : coordinates start finish time ≠ ⟨0, 0⟩) :
    0 < radius (quadrant start finish cell) start finish time := by
  have signs := quadrant_contains start finish actual member time inside
  change 0 ≤ (localCoordinates (quadrant start finish cell) start finish time).x ∧
    0 ≤ (localCoordinates (quadrant start finish cell) start finish time).y at signs
  have localNonzero := localCoordinates_nonzero_of_coordinates (quadrant start finish cell) start finish time nonzero
  by_cases firstZero : (localCoordinates (quadrant start finish cell) start finish time).x = 0
  · have positive : 0 < (localCoordinates (quadrant start finish cell) start finish time).y := by
      refine ⟨signs.2, ?_⟩
      intro reverse
      have secondZero := Basic.le_antisymm _ _ reverse signs.2
      exact localNonzero (Point.ext firstZero secondZero)
    exact Arithmetic.add_pos_of_nonneg_of_pos_direct signs.1 positive
  · have positive : 0 < (localCoordinates (quadrant start finish cell) start finish time).x :=
      ⟨signs.1, fun reverse => firstZero (Basic.le_antisymm _ _ reverse signs.1)⟩
    exact Arithmetic.add_pos_of_pos_of_nonneg_direct positive signs.2

/-- Nonzero original endpoints of a retained closed cell give its same actual positive radial floor.

The original affine denominator is bounded below by its retained endpoint
minimum throughout that cell. The two actual endpoint nonvanishing facts
replace a determinant condition without excluding stationary or axis pieces.
-/
theorem floor_positive_of_coordinates (start finish : Canonical)
    (actual : AxisPartition 0 1 (cuts start finish)) {cell : Interval} (member : cell ∈ actual.intervals)
    (lowerNonzero : coordinates start finish cell.lower ≠ ⟨0, 0⟩)
    (upperNonzero : coordinates start finish cell.upper ≠ ⟨0, 0⟩) :
    0 < floor (quadrant start finish cell) start finish cell := by
  have lower := radius_positive_of_coordinates start finish actual member cell.lower
    ⟨Basic.le_refl _, cell.ordered.le⟩ lowerNonzero
  have upper := radius_positive_of_coordinates start finish actual member cell.upper
    ⟨cell.ordered.le, Basic.le_refl _⟩ upperNonzero
  change 0 < if radius (quadrant start finish cell) start finish cell.lower ≤
    radius (quadrant start finish cell) start finish cell.upper then
      radius (quadrant start finish cell) start finish cell.lower else
        radius (quadrant start finish cell) start finish cell.upper
  split
  · exact lower
  · exact upper

/-- The actual radial side parameter stays in the original closed unit side at every nonzero point of its retained cell.

The midpoint-selected quadrant and original coordinate-zero cuts supply
both signs. The same actual positive radial denominator permits rational
division even when the homography is decreasing or constant.
-/
theorem parameter_between_of_coordinates (start finish : Canonical)
    (actual : AxisPartition 0 1 (cuts start finish)) {cell : Interval} (member : cell ∈ actual.intervals)
    (time : Rational) (inside : cell.lower ≤ time ∧ time ≤ cell.upper)
    (nonzero : coordinates start finish time ≠ ⟨0, 0⟩) :
    0 ≤ Parameter.value (parameterMatrix (quadrant start finish cell) start finish) time ∧
      Parameter.value (parameterMatrix (quadrant start finish cell) start finish) time ≤ 1 := by
  have signs := quadrant_contains start finish actual member time inside
  change 0 ≤ (localCoordinates (quadrant start finish cell) start finish time).x ∧
    0 ≤ (localCoordinates (quadrant start finish cell) start finish time).y at signs
  have positive := radius_positive_of_coordinates start finish actual member time inside nonzero
  dsimp only [Parameter.value]
  rewrite [parameterMatrix_numerator, parameterMatrix_denominator]
  constructor
  · exact Field.div_nonneg_direct signs.2 positive.le
  · apply (Field.div_le_iff_pos positive).mpr
    have compared := Arithmetic.add_le_add_direct signs.1
      (Basic.le_refl (localCoordinates (quadrant start finish cell) start finish time).y)
    change 0 + (localCoordinates (quadrant start finish cell) start finish time).y ≤
      radius (quadrant start finish cell) start finish time at compared
    rewrite [show 0 + (localCoordinates (quadrant start finish cell) start finish time).y =
      (localCoordinates (quadrant start finish cell) start finish time).y by ring1] at compared
    exact compared.trans_eq (by ring1)

/-- Positive original endpoint orientation makes the actual side parameter strictly increase on its retained cell. -/
theorem parameter_increasing (start finish : Canonical) (actual : AxisPartition 0 1 (cuts start finish))
    (oriented : 0 < start.re * finish.im - start.im * finish.re)
    {cell : Interval} (member : cell ∈ actual.intervals) (first last : Rational)
    (firstInside : cell.lower ≤ first ∧ first ≤ cell.upper)
    (lastInside : cell.lower ≤ last ∧ last ≤ cell.upper) (ordered : first < last) :
    Parameter.value (parameterMatrix (quadrant start finish cell) start finish) first <
      Parameter.value (parameterMatrix (quadrant start finish cell) start finish) last := by
  apply Parameter.value_increasing _ first last _ _ _ ordered
  · rewrite [parameterMatrix_determinant]
    exact oriented
  · rewrite [parameterMatrix_denominator]
    exact radius_positive start finish actual oriented.ne' member first firstInside
  · rewrite [parameterMatrix_denominator]
    exact radius_positive start finish actual oriented.ne' member last lastInside

/-- The actual original quotient expression has its genuine positive determinant derivative on the retained cell. -/
theorem parameter_derivative (start finish : Canonical) (actual : AxisPartition 0 1 (cuts start finish))
    (oriented : start.re * finish.im - start.im * finish.re ≠ 0)
    {cell : Interval} (member : cell ∈ actual.intervals) (time : Rational)
    (inside : cell.lower ≤ time ∧ time ≤ cell.upper) :
    (Parameter.expression (parameterMatrix (quadrant start finish cell) start finish)).derivativeEval
        (⟨time, 0⟩ : Canonical) =
      ⟨(start.re * finish.im - start.im * finish.re) /
        (radius (quadrant start finish cell) start finish time) ^ 2, 0⟩ := by
  have defined : Parameter.denominator (parameterMatrix (quadrant start finish cell) start finish) time ≠ 0 := by
    rewrite [parameterMatrix_denominator]
    exact (radius_positive start finish actual oriented member time inside).ne'
  rewrite [Parameter.expression_derivative _ _ defined]
  dsimp only [Parameter.derivative]
  rewrite [parameterMatrix_determinant, parameterMatrix_denominator]
  rfl

/-- The actual adjugate parameter sends strict side-interior values back into the same original retained cell. -/
theorem parameter_inverse_inside (start finish : Canonical) (actual : AxisPartition 0 1 (cuts start finish))
    (oriented : 0 < start.re * finish.im - start.im * finish.re)
    {cell : Interval} (member : cell ∈ actual.intervals) (time : Rational)
    (inside :
      Parameter.value (parameterMatrix (quadrant start finish cell) start finish) cell.lower < time ∧
        time < Parameter.value (parameterMatrix (quadrant start finish cell) start finish) cell.upper) :
    cell.lower < Parameter.value (parameterMatrix (quadrant start finish cell) start finish).adjugate time ∧
      Parameter.value (parameterMatrix (quadrant start finish cell) start finish).adjugate time < cell.upper := by
  apply Parameter.inverse_inside _ cell.lower cell.upper time _ _ _ inside
  · rewrite [parameterMatrix_determinant]
    exact oriented
  · rewrite [parameterMatrix_denominator]
    exact radius_positive start finish actual oriented.ne' member cell.lower ⟨Basic.le_refl _, cell.ordered.le⟩
  · rewrite [parameterMatrix_denominator]
    exact radius_positive start finish actual oriented.ne' member cell.upper ⟨cell.ordered.le, Basic.le_refl _⟩

/-- The actual side parameter recovers every original closed image-interval value after its genuine rational inverse. -/
theorem parameter_inverse_image (start finish : Canonical) (actual : AxisPartition 0 1 (cuts start finish))
    (oriented : 0 < start.re * finish.im - start.im * finish.re)
    {cell : Interval} (member : cell ∈ actual.intervals) (time : Rational)
    (inside :
      Parameter.value (parameterMatrix (quadrant start finish cell) start finish) cell.lower ≤ time ∧
        time ≤ Parameter.value (parameterMatrix (quadrant start finish cell) start finish) cell.upper) :
    Parameter.value (parameterMatrix (quadrant start finish cell) start finish)
      (Parameter.value (parameterMatrix (quadrant start finish cell) start finish).adjugate time) = time := by
  have positive : 0 < (parameterMatrix (quadrant start finish cell) start finish).determinant := by
    rewrite [parameterMatrix_determinant]
    exact oriented
  have lower : 0 < Parameter.denominator (parameterMatrix (quadrant start finish cell) start finish) cell.lower := by
    rewrite [parameterMatrix_denominator]
    exact radius_positive start finish actual oriented.ne' member cell.lower ⟨Basic.le_refl _, cell.ordered.le⟩
  have upper : 0 < Parameter.denominator (parameterMatrix (quadrant start finish cell) start finish) cell.upper := by
    rewrite [parameterMatrix_denominator]
    exact radius_positive start finish actual oriented.ne' member cell.upper ⟨cell.ordered.le, Basic.le_refl _⟩
  have domain := Parameter.inverse_denominator_positive _ cell.lower cell.upper time positive lower upper inside
  exact Parameter.value_adjugate _ time positive.ne' domain.ne'

/-- The retained positive cell floor bounds the genuine original side-parameter derivative square. -/
theorem parameter_derivative_square_le (start finish : Canonical)
    (actual : AxisPartition 0 1 (cuts start finish))
    (oriented : start.re * finish.im - start.im * finish.re ≠ 0)
    {cell : Interval} (member : cell ∈ actual.intervals) (time : Rational)
    (inside : cell.lower ≤ time ∧ time ≤ cell.upper) :
    let matrix := parameterMatrix (quadrant start finish cell) start finish
    let minimum := floor (quadrant start finish cell) start finish cell
    (Parameter.derivative matrix time) ^ 2 ≤ matrix.determinant ^ 2 / minimum ^ 4 := by
  apply Parameter.derivative_square_le
  · exact floor_positive start finish actual oriented member
  · rewrite [parameterMatrix_denominator]
    exact floor_le _ start finish cell time inside

/-- The same original positive cell floor bounds actual side-parameter displacements between its original points. -/
theorem parameter_displacement_square_le (start finish : Canonical)
    (actual : AxisPartition 0 1 (cuts start finish))
    (oriented : start.re * finish.im - start.im * finish.re ≠ 0)
    {cell : Interval} (member : cell ∈ actual.intervals) (first last : Rational)
    (firstInside : cell.lower ≤ first ∧ first ≤ cell.upper)
    (lastInside : cell.lower ≤ last ∧ last ≤ cell.upper) :
    let matrix := parameterMatrix (quadrant start finish cell) start finish
    let minimum := floor (quadrant start finish cell) start finish cell
    (Parameter.value matrix first - Parameter.value matrix last) ^ 2 ≤
      (matrix.determinant ^ 2 / minimum ^ 4) * (first - last) ^ 2 := by
  apply Parameter.displacement_square_le
  · exact floor_positive start finish actual oriented member
  · rewrite [parameterMatrix_denominator]
    exact floor_le _ start finish cell first firstInside
  · rewrite [parameterMatrix_denominator]
    exact floor_le _ start finish cell last lastInside

/-- The same original positive cell floor bounds its true first-order parameter remainder by a fourth-power error. -/
theorem parameter_remainder_square_le (start finish : Canonical)
    (actual : AxisPartition 0 1 (cuts start finish))
    (oriented : start.re * finish.im - start.im * finish.re ≠ 0)
    {cell : Interval} (member : cell ∈ actual.intervals) (first last : Rational)
    (firstInside : cell.lower ≤ first ∧ first ≤ cell.upper)
    (lastInside : cell.lower ≤ last ∧ last ≤ cell.upper) :
    let matrix := parameterMatrix (quadrant start finish cell) start finish
    let minimum := floor (quadrant start finish cell) start finish cell
    (Parameter.value matrix first - Parameter.value matrix last -
        Parameter.derivative matrix last * (first - last)) ^ 2 ≤
      ((matrix.determinant * matrix.c) ^ 2 / minimum ^ 6) * (first - last) ^ 4 := by
  apply Parameter.remainder_square_le
  · exact floor_positive start finish actual oriented member
  · rewrite [parameterMatrix_denominator]
    exact floor_le _ start finish cell first firstInside
  · rewrite [parameterMatrix_denominator]
    exact floor_le _ start finish cell last lastInside

/-- The original side matrix reads the same actual point's local radial coordinate. -/
theorem parameterMatrix_value (index : Quadrant) (start finish : Canonical) (time : Rational) :
    Parameter.value (parameterMatrix index start finish) time =
      (Quadrant.unrotate index (coordinates start finish time)).y /
        ((Quadrant.unrotate index (coordinates start finish time)).x +
          (Quadrant.unrotate index (coordinates start finish time)).y) := by
  rewrite [Parameter.value, parameterMatrix_numerator, parameterMatrix_denominator]
  rfl

/-- The same nonzero actual endpoint in consecutive closed quadrants has exact terminal and initial radial readings. -/
private theorem parameterMatrix_forward (first second : Quadrant)
    (start finish nextStart nextFinish : Canonical) (firstTime secondTime : Rational)
    (same : coordinates start finish firstTime = coordinates nextStart nextFinish secondTime)
    (adjacent : second = Quadrant.next first)
    (firstContains : Quadrant.Contains first (coordinates start finish firstTime))
    (secondContains : Quadrant.Contains second (coordinates nextStart nextFinish secondTime))
    (nonzero : coordinates start finish firstTime ≠ ⟨0, 0⟩) :
    Parameter.value (parameterMatrix first start finish) firstTime = 1 ∧
      Parameter.value (parameterMatrix second nextStart nextFinish) secondTime = 0 := by
  have secondAt : Quadrant.Contains second (coordinates start finish firstTime) := by
    rewrite [same]
    exact secondContains
  have axes := Quadrant.intersection_forward first second (coordinates start finish firstTime)
    adjacent firstContains secondAt
  have verticalNonzero : (Quadrant.unrotate first (coordinates start finish firstTime)).y ≠ 0 := by
    intro zero
    exact nonzero ((Quadrant.unrotate_eq_origin first _).mp (Point.ext axes.1 zero))
  constructor
  · rewrite [parameterMatrix_value, axes.1, Rat.Fraction.zero_add]
    exact (Rat.Fraction.Field.div_eq_mul_inv_direct _ _).trans
      (Rat.Fraction.Field.mul_inv_cancel _ verticalNonzero)
  · rewrite [parameterMatrix_value, ← same, axes.2]
    exact Rat.Fraction.Field.zero_div_direct _

/-- Two original segment occurrences joined at one actual nonzero point have only the genuine canonical endpoint cases.

The original quadrant memberships force either one common radial reading
or exact terminal/initial axis readings in one direction. Original segment
parents and both original parameter occurrences remain in the conclusion;
no canonical boundary equality or source balance is supplied as a premise.
-/
theorem parameterMatrix_join (first second : Quadrant)
    (start finish nextStart nextFinish : Canonical) (firstTime secondTime : Rational)
    (same : coordinates start finish firstTime = coordinates nextStart nextFinish secondTime)
    (firstContains : Quadrant.Contains first (coordinates start finish firstTime))
    (secondContains : Quadrant.Contains second (coordinates nextStart nextFinish secondTime))
    (nonzero : coordinates start finish firstTime ≠ ⟨0, 0⟩) :
    (first = second ∧ Parameter.value (parameterMatrix first start finish) firstTime =
        Parameter.value (parameterMatrix second nextStart nextFinish) secondTime) ∨
      (second = Quadrant.next first ∧ Parameter.value (parameterMatrix first start finish) firstTime = 1 ∧
        Parameter.value (parameterMatrix second nextStart nextFinish) secondTime = 0) ∨
      (first = Quadrant.next second ∧ Parameter.value (parameterMatrix first start finish) firstTime = 0 ∧
        Parameter.value (parameterMatrix second nextStart nextFinish) secondTime = 1) := by
  have secondAt : Quadrant.Contains second (coordinates start finish firstTime) := by
    rewrite [same]
    exact secondContains
  rcases Quadrant.intersection_nonzero first second (coordinates start finish firstTime)
      firstContains secondAt nonzero with equal | forward | backward
  · left
    refine ⟨equal, ?_⟩
    rewrite [parameterMatrix_value, parameterMatrix_value, equal, same]
    rfl
  · exact Or.inr (Or.inl ⟨forward, parameterMatrix_forward first second start finish nextStart nextFinish
      firstTime secondTime same forward firstContains secondContains nonzero⟩)
  · have nextNonzero : coordinates nextStart nextFinish secondTime ≠ ⟨0, 0⟩ := by
      intro zero
      exact nonzero (same.trans zero)
    have reversed := parameterMatrix_forward second first nextStart nextFinish start finish secondTime firstTime
      same.symm backward secondContains firstContains nextNonzero
    exact Or.inr (Or.inr ⟨backward, reversed.2, reversed.1⟩)

/-- Consecutive cells of one original scanned segment derive their actual canonical endpoint joins.

Both cells retain membership in the same supplied original partition.
Their original shared endpoint supplies the join; the same independently
retained whole-path scan excludes its coordinate origin. The computed
quadrants and radial matrices are the actual original cell readings.
-/
theorem parameterMatrix_consecutive (start finish : Canonical) (source : RationalCurve)
    (source_eq : source = segment start finish) (whole : RationalCurve.Turning.Prepared source 0 1)
    (parameter : Rational) (comparison : Path.Winding.Comparison whole.edge parameter)
    (actual : AxisPartition 0 1 (cuts start finish)) (first second : Interval)
    (firstMember : first ∈ actual.intervals) (secondMember : second ∈ actual.intervals)
    (joined : first.upper = second.lower) :
    let firstQuadrant := quadrant start finish first
    let secondQuadrant := quadrant start finish second
    let firstReading := Parameter.value (parameterMatrix firstQuadrant start finish) first.upper
    let secondReading := Parameter.value (parameterMatrix secondQuadrant start finish) second.lower
    (firstQuadrant = secondQuadrant ∧ firstReading = secondReading) ∨
      (secondQuadrant = Quadrant.next firstQuadrant ∧ firstReading = 1 ∧ secondReading = 0) ∨
      (firstQuadrant = Quadrant.next secondQuadrant ∧ firstReading = 0 ∧ secondReading = 1) := by
  have bounds := actual.interval_bounds firstMember
  have nonzero := coordinates_nonzero_of_comparison start finish source source_eq whole parameter comparison first.upper
    ⟨bounds.1.trans first.ordered.le, bounds.2⟩
  exact parameterMatrix_join (quadrant start finish first) (quadrant start finish second)
    start finish start finish first.upper second.lower (congrArg (coordinates start finish) joined)
    (quadrant_contains start finish actual firstMember _ ⟨first.ordered.le, Basic.le_refl _⟩)
    (quadrant_contains start finish actual secondMember _ ⟨Basic.le_refl _, second.ordered.le⟩) nonzero

end Purelib.RationalFunctions.Curve.Canonical.Line.Radial
